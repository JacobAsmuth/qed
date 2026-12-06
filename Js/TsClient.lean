module
public import Lean.Environment
public import Lean.Expr
public import Lean.Declaration
public import QedElab.Server.Registry
public import QedElab.Schema.Registry
import Std.Data.HashMap.Basic
import Std.Data.HashSet.Basic

public section

namespace Js.TsClient
open Lean

def readNameMapExt {α : Type} [Inhabited α] (ext : SimplePersistentEnvExtension α (NameMap α))
    (keyOf : α → Name) (env : Environment) : NameMap α :=
  env.header.moduleNames.size.fold (init := {}) fun i _ acc =>
    (ext.getModuleEntries env i).foldl (fun m x => m.insert (keyOf x) x) acc

/-! ## Target Server Discovery -/

private def findTargetServer (env : Environment) (rootMod : String) (serverName? : Option String) :
    Except String Qed.ServerInfo := do
  let srvReg := readNameMapExt Qed.serverRegistry (·.serverName) env
  let fsReg := readNameMapExt Qed.Server.fullstackRegistry (·.fullstackName) env
  let modIdx? := env.getModuleIdx? rootMod.toName
  let inRoot (c : Name) : Bool := match modIdx?, env.getModuleIdxFor? c with
    | some ri, some di => ri == di
    | _, _ => rootMod.isEmpty || c.toString == rootMod || c.toString.startsWith (rootMod ++ ".")
  let allSrvs := srvReg.toList.map Prod.snd
  let rootSrvs := allSrvs.filter fun si => inRoot (si.serverName ++ `dispatchM)
  let rootFs := (fsReg.toList.map Prod.snd).filter fun fi => inRoot (fi.fullstackName ++ `title)
  let resolveName (want : String) (srvs : List Qed.ServerInfo) (fss : List Qed.Server.FullstackInfo) : Option Qed.ServerInfo :=
    (srvs.find? fun si => si.serverName.toString == want || si.shortName == want).orElse fun _ =>
      (fss.find? fun fi => fi.fullstackName.toString == want || fi.fullstackName.getString! == want).bind fun fi =>
        srvReg.find? fi.serverName
  match serverName? with
  | some want =>
      match resolveName want rootSrvs rootFs |>.orElse fun _ => resolveName want allSrvs (fsReg.toList.map Prod.snd) with
      | some si => .ok si
      | none =>
          let avail := String.intercalate ", " (allSrvs.map (·.shortName))
          .error s!"unknown server `{want}` in `{rootMod}` (available: {if avail.isEmpty then "none" else avail})"
  | none =>
      match rootSrvs with
      | [si] => .ok si
      | [] =>
          match rootFs with
          | [fi] => (srvReg.find? fi.serverName).elim (.error s!"unknown server `{fi.serverName}` referenced by `fullstack {fi.fullstackName}`") .ok
          | [] => .error s!"no `server` declaration found in `{rootMod}`"
          | many => .error s!"multiple `fullstack` blocks in `{rootMod}` ({String.intercalate ", " (many.map (·.fullstackName.getString!))}); pass `--server <Name>` to select one"
      | many =>
          match rootFs with
          | [fi] => (srvReg.find? fi.serverName).elim (.error s!"unknown server `{fi.serverName}`") .ok
          | _ => .error s!"multiple `server` blocks in `{rootMod}` ({String.intercalate ", " (many.map (·.shortName))}); pass `--server <Name>` to select one"

/-! ## Lean Type Reflection to TypeScript IR -/

private inductive TsType where
  | unit | bool | nat | int | uint8 | uint32 | uint64 | float | string | bytes
  | date | duration | timestamp | uuid | url | json | vector
  | option (inner : TsType)
  | list (inner : TsType)
  | array (inner : TsType)
  | prod (a b : TsType)
  | except (err ok : TsType)
  | dict (k v : TsType)
  | named (tsName : String)
deriving Inhabited, BEq

private structure TsField where
  (name : String) (ty : TsType)
deriving Inhabited

private structure TsVariant where
  (wireTag : String) (fields : Array TsField)
deriving Inhabited

private inductive TsDecl where
  | structDecl (tsName : String) (fields : Array TsField)
  | unitEnum (tsName : String) (variants : Array String)
  | taggedUnion (tsName tagKey : String) (variants : Array TsVariant)
deriving Inhabited

private structure TsRpcSpec where
  (name : String)
  (params : Array (String × TsType))
  (retTy : TsType)
  (errEnum? : Option TsType)
deriving Inhabited

private structure TsChannelSpec where
  (name : String)
  (params : Array (String × TsType))
  (eventTy : TsType)
  (joinTy? : Option TsType)
  (sendParams? : Option (Array (String × TsType)))
deriving Inhabited

private structure ReflectState where
  (leanToTs : Std.HashMap String String := {})
  (usedTsNames : Std.HashSet String := {})
  (decls : Array TsDecl := #[])
  (declPending : Std.HashSet String := {})
  (recursiveNames : Std.HashSet String := {})
  (usesDate : Bool := false)
  (usesJson : Bool := false)

private abbrev ReflectM := StateT ReflectState (Except String)

private def tsReserved : Array String := #[
  "break", "case", "catch", "class", "const", "continue", "debugger", "default", "delete", "do",
  "else", "enum", "export", "extends", "false", "finally", "for", "function", "if", "import", "in",
  "instanceof", "new", "null", "return", "super", "switch", "this", "throw", "true", "try", "typeof",
  "var", "void", "while", "with", "yield", "let", "static", "implements", "interface", "package",
  "private", "protected", "public", "await", "as", "async", "type", "from", "of", "arguments", "eval"]

private def tsBuiltinTypeNames : Array String := #[
  "QedDate", "JsonValue", "DomainResult", "QedRpcError", "CallOptions", "ClientOptions", "AuthUser", "SocketStatus"]

private def sanitizeParamIdent (s : String) : String :=
  let clean := String.ofList <| s.toList.map fun c => if c.isAlphanum || c == '_' || c == '$' then c else '_'
  let clean := if clean.isEmpty then "arg" else if (clean.front).isDigit then "_" ++ clean else clean
  if tsReserved.contains clean || clean == "opts" || clean == "handlers" then clean ++ "_" else clean

private def capitalizeFirst (s : String) : String :=
  match s.toList with
  | [] => ""
  | c :: rest => String.ofList (c.toUpper :: rest)

private def isJsIdent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: rest => (c.isAlpha || c == '_' || c == '$') && rest.all fun ch => ch.isAlphanum || ch == '_' || ch == '$'

private def tsPropKey (s : String) : String := if isJsIdent s then s else s!"\"{s.replace "\\" "\\\\" |>.replace "\"" "\\\""}\""

private def tsStrLit (s : String) : String :=
  let esc := s.foldl (init := "") fun acc c =>
    match c with
    | '\\' => acc ++ "\\\\"
    | '"' => acc ++ "\\\""
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | _ => acc.push c
  "\"" ++ esc ++ "\""

private def preferredTsName (rawNm : Name) : String :=
  let nm := privateToUserName rawNm
  let leaf := nm.getString!
  let parent := nm.getPrefix.getString!
  let base :=
    if leaf == "Error" && !parent.isEmpty then capitalizeFirst parent ++ "Error"
    else if (leaf.front).isLower && !parent.isEmpty then capitalizeFirst parent ++ capitalizeFirst leaf
    else capitalizeFirst leaf
  let clean := String.ofList <| base.toList.filter fun c => c.isAlphanum || c == '_'
  if clean.isEmpty || (clean.front).isDigit then "T" ++ clean else clean

private def allocTsName (key : String) (rawNm : Name) : ReflectM String := do
  let st ← get
  if let some existing := st.leanToTs[key]? then return existing
  let base := preferredTsName rawNm
  let altParent :=
    let p := (privateToUserName rawNm).getPrefix.getString!
    if p.isEmpty then base else capitalizeFirst p ++ base
  let isFree (cand : String) : Bool :=
    !st.usedTsNames.contains cand && !tsBuiltinTypeNames.contains cand && !tsReserved.contains cand
  let chosen :=
    if isFree base then base
    else if isFree altParent then altParent
    else
      let rec pick (n : Nat) : Nat → String
        | 0 => base ++ "_0"
        | fuel + 1 => let c := s!"{base}{n}"; if isFree c then c else pick (n + 1) fuel
      pick 2 1000
  set { st with leanToTs := st.leanToTs.insert key chosen, usedTsNames := st.usedTsNames.insert chosen }
  return chosen

private def stripMData : Expr → Expr
  | .mdata _ e => stripMData e
  | e => e

private def betaApply (fn : Expr) (args : Array Expr) : Expr :=
  let rec go (e : Expr) (i : Nat) : Expr :=
    if h : i < args.size then
      match stripMData e with
      | .lam _ _ body _ => go (body.instantiate1 args[i]) (i + 1)
      | other => mkAppN other (args.extract i args.size)
    else e
  termination_by args.size - i
  go fn 0

private def typeEndsInProp : Expr → Bool
  | .mdata _ e => typeEndsInProp e
  | .forallE _ _ b _ => typeEndsInProp b
  | .sort .zero => true
  | _ => false

private def isPropExpr (env : Environment) (e : Expr) : Bool :=
  let rec go (fuel : Nat) (cur : Expr) : Bool :=
    match fuel with
    | 0 => false
    | fuel' + 1 =>
        match stripMData cur with
        | .sort .zero => true
        | .forallE _ _ b _ => go fuel' b
        | other =>
            match stripMData other.getAppFn with
            | .const nm _ =>
                if [``Eq, ``Ne, ``And, ``Or, ``Not, ``Iff, ``Exists, ``True, ``False, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt].contains nm then true
                else match env.find? nm with
                  | some ci => typeEndsInProp ci.type
                  | none => false
            | _ => false
  go 16 e

private def ctorNumFields (env : Environment) (ctorNm : Name) : Nat :=
  match env.find? ctorNm with
  | some (.ctorInfo ci) => ci.numFields
  | _ => 0

private def extractToJsonStrTag (e : Expr) : Option String :=
  let rec go (fuel : Nat) (cur : Expr) : Option String :=
    match fuel with
    | 0 => none
    | fuel' + 1 =>
        match stripMData cur with
        | .lit (.strVal s) => if s != "t" && s != "_qed_tag" then some s else none
        | .app f a =>
            -- Look for `Prod.mk "t" (ToJson.toJson "wireTag")` or `Json.str "wireTag"`
            match stripMData f with
            | .app f2 tagKey =>
                match stripMData tagKey with
                | .lit (.strVal k) =>
                    if k == "t" || k == "_qed_tag" then go fuel' a
                    else (go fuel' f2).orElse fun _ => go fuel' a
                | _ => (go fuel' f).orElse fun _ => go fuel' a
            | _ => (go fuel' f).orElse fun _ => go fuel' a
        | .lam _ _ b _ | .letE _ _ _ b _ => go fuel' b
        | _ => none
  go 64 e

private def extractPayloadWireTags (env : Environment) (indNm : Name) (ctors : List Name) : Array String :=
  let fallback := ctors.toArray.map (·.getString!)
  match env.find? (indNm ++ `toJson) with
  | some (.defnInfo d) =>
      let rec peel (fuel : Nat) (e : Expr) : Expr :=
        match fuel with | 0 => e | f + 1 => match stripMData e with | .lam _ _ b _ => peel f b | other => other
      let body := peel 16 d.value
      let fn := stripMData body.getAppFn
      let args := body.getAppArgs
      if fn.isConstOf (indNm ++ `casesOn) && args.size >= ctors.length then
        let start := args.size - ctors.length
        ctors.toArray.mapIdx fun i c =>
          (extractToJsonStrTag args[start + i]!).getD c.getString!
      else fallback
  | _ => fallback

private def reflectExprAux (env : Environment) (unitEnums : NameMap Qed.UnitEnumInfo) :
    Nat → Expr → ReflectM TsType
  | 0, e => throw s!"type reflection depth limit exceeded while inspecting `{e}`"
  | fuel + 1, rawE => do
      let e := stripMData rawE
      let fn := stripMData e.getAppFn
      let args := e.getAppArgs
      let .const nm _ := fn | throw s!"unsupported non-constant type in Qed endpoint signature: `{e}`"
      if nm == ``Qed.Field || nm == ``Qed.Ensured then
        if h : 0 < args.size then return ← reflectExprAux env unitEnums fuel args[0]
        else throw s!"malformed `{nm}` type"
      if nm == ``Unit || nm == ``PUnit then return .unit
      if nm == ``Bool then return .bool
      if nm == ``Nat then return .nat
      if nm == ``Int then return .int
      if nm == ``UInt8 then return .uint8
      if nm == ``UInt32 then return .uint32
      if nm == ``UInt64 then return .uint64
      if nm == ``Float then return .float
      if nm == ``String || nm == `Qed.Server.Db.SqlIdent then return .string
      if nm == ``ByteArray || nm == `Qed.Bytes then return .bytes
      if nm == `Qed.Date then modify ({ · with usesDate := true }); return .date
      if nm == `Qed.Duration then return .duration
      if nm == `Qed.Timestamp then return .timestamp
      if nm == `Qed.Uuid then return .uuid
      if nm == `Qed.Url then return .url
      if nm == `Qed.Json then modify ({ · with usesJson := true }); return .json
      if nm == `Qed.Vector then return .vector
      if nm == ``Option then
        if h : 0 < args.size then return .option (← reflectExprAux env unitEnums fuel args[0])
        else throw "malformed `Option` type"
      if nm == ``List then
        if h : 0 < args.size then return .list (← reflectExprAux env unitEnums fuel args[0])
        else throw "malformed `List` type"
      if nm == ``Array then
        if h : 0 < args.size then return .array (← reflectExprAux env unitEnums fuel args[0])
        else throw "malformed `Array` type"
      if nm == ``Prod then
        if h : 1 < args.size then
          return .prod (← reflectExprAux env unitEnums fuel args[0]) (← reflectExprAux env unitEnums fuel args[1])
        else throw "malformed `Prod` type"
      if nm == ``Except then
        if h : 1 < args.size then
          return .except (← reflectExprAux env unitEnums fuel args[0]) (← reflectExprAux env unitEnums fuel args[1])
        else throw "malformed `Except` type"
      if nm == `Qed.RpcDomainError then
        if h : 0 < args.size then return .prod (← reflectExprAux env unitEnums fuel args[0]) .string
        else throw "malformed `RpcDomainError` type"
      if nm == `Qed.Dict then
        if h : 1 < args.size then
          return .dict (← reflectExprAux env unitEnums fuel args[0]) (← reflectExprAux env unitEnums fuel args[1])
        else throw "malformed `Dict` type"
      match env.find? nm with
      | some (.defnInfo d) =>
          reflectExprAux env unitEnums fuel (betaApply d.value args)
      | some (.inductInfo indVal) =>
          if indVal.numIndices > 0 then throw s!"indexed inductive type `{nm}` is not supported in TS client codegen"
          let key := if args.isEmpty then nm.toString else s!"{nm}#{args.map toString}"
          let st0 ← get
          if let some tsName := st0.leanToTs[key]? then
            if st0.declPending.contains tsName then
              modify fun s => { s with recursiveNames := s.recursiveNames.insert tsName }
            return .named tsName
          let tsName ← allocTsName key nm
          modify fun s => { s with declPending := s.declPending.insert tsName }
          let ctors := indVal.ctors
          let allUnit := !ctors.isEmpty && ctors.all fun c => ctorNumFields env c == 0
          let isStruct := ctors.length == 1 && !allUnit
          let reflectCtor (ctorNm : Name) (renameAnon : Bool) : ReflectM (Array TsField) := do
            let some (.ctorInfo ci) := env.find? ctorNm | throw s!"missing constructor `{ctorNm}`"
            let mut ty := ci.type
            for i in [:ci.numParams] do
              match stripMData ty with
              | .forallE _ _ b _ => ty := b.instantiate1 (args.getD i (.const ``Unit []))
              | _ => break
            let mut fields : Array TsField := #[]
            for fi in [:ci.numFields] do
              match stripMData ty with
              | .forallE fNm fTy body _ =>
                  if !isPropExpr env fTy then
                    let rTy ← reflectExprAux env unitEnums fuel fTy
                    let rawF := fNm.getString!
                    let fname := if renameAnon && (rawF.isEmpty || (rawF == "a" && ci.numFields > 1)) then s!"field{fi}" else rawF
                    fields := fields.push { name := fname, ty := rTy }
                  ty := body.instantiate1 (.fvar ⟨fNm⟩)
              | _ => break
            return fields
          let decl : TsDecl ←
            if allUnit then
              let variants := match unitEnums.find? nm with
                | some ui => ui.variants
                | none => ctors.toArray.map (·.getString!)
              pure (.unitEnum tsName variants)
            else if isStruct then
              pure (.structDecl tsName (← reflectCtor ctors[0]! false))
            else
              let wireTags := extractPayloadWireTags env nm ctors
              let mut variants : Array TsVariant := #[]
              let mut hasTagField := false
              for i in [:ctors.length] do
                let ctorNm := ctors[i]!
                let fields ← reflectCtor ctorNm true
                if fields.any (·.name == "tag") then hasTagField := true
                variants := variants.push { wireTag := wireTags.getD i ctorNm.getString!, fields }
              pure (.taggedUnion tsName (if hasTagField then "_tag" else "tag") variants)
          modify fun s => { s with declPending := s.declPending.erase tsName, decls := s.decls.push decl }
          return .named tsName
      | _ => throw s!"unsupported type `{nm}` in Qed endpoint signature"

private def reflectType (env : Environment) (unitEnums : NameMap Qed.UnitEnumInfo) (e : Expr) : ReflectM TsType :=
  reflectExprAux env unitEnums 64 e

private def extractRpcWireResp? (env : Environment) (rawRpcConst : Name) : Option Expr :=
  match env.find? rawRpcConst with
  | some ci =>
      let rec go : Nat → Expr → Option Expr
        | 0, _ => none
        | fuel + 1, e =>
            match stripMData e with
            | .forallE _ dom body _ =>
                let d := stripMData dom
                if (stripMData d.getAppFn).isConstOf `Qed.RpcCallback then d.getAppArgs[0]?
                else go fuel body
            | _ => none
      go 64 ci.type
  | none => none

private def extractSendParamNames (env : Environment) (sendHelperConst : Name) (n : Nat) : Array String :=
  match env.find? sendHelperConst with
  | some ci =>
      let rec go (fuel skip : Nat) (e : Expr) (acc : Array String) : Array String :=
        match fuel with
        | 0 => acc
        | f + 1 =>
            if acc.size >= n then acc
            else match stripMData e with
              | .forallE bNm _ body _ =>
                  if skip > 0 then go f (skip - 1) body acc
                  else go f 0 body (acc.push bNm.getString!)
              | _ => acc
      go 64 2 ci.type #[]
  | none => (Array.range n).map fun i => s!"arg{i}"

private def lookupDefVal (env : Environment) (c : Name) (what : String) : ReflectM Expr :=
  match env.find? c with
  | some (.defnInfo d) => pure d.value
  | _ => throw s!"missing compiled type alias `{c}` ({what})"

private def reflectServer (env : Environment) (srv : Qed.ServerInfo) :
    ReflectM (Array TsRpcSpec × Array TsChannelSpec × Option Qed.Auth.OidcAuthSpec) := do
  let unitEnums := readNameMapExt Qed.unitEnumRegistry (·.fullName) env
  let mut rpcs : Array TsRpcSpec := #[]
  for m in srv.methods do
    let mut params : Array (String × TsType) := #[]
    for i in [:m.paramCount] do
      let pNm := (m.paramNames[i]?.map (·.toString)).getD s!"arg{i}"
      let pConst := m.paramTypeConsts.getD i (srv.serverName ++ Name.mkSimple s!"{m.name}_Param_{i}")
      let pExpr ← lookupDefVal env pConst s!"RPC `{m.name}` param `{pNm}`"
      params := params.push (pNm, ← reflectType env unitEnums pExpr)
    let some wireResp := extractRpcWireResp? env m.rawRpcConst
      | throw s!"could not determine response type of RPC `{srv.shortName}.{m.name}`"
    let wr := stripMData wireResp
    let (retTy, errEnum?) ←
      if !m.domainErrTags.isEmpty && (stripMData wr.getAppFn).isConstOf ``Except && wr.getAppArgs.size >= 2 then
        let errWrap := stripMData wr.getAppArgs[0]!
        let errTyExpr := if (stripMData errWrap.getAppFn).isConstOf `Qed.RpcDomainError && errWrap.getAppArgs.size >= 1 then errWrap.getAppArgs[0]! else errWrap
        let errT ← reflectType env unitEnums errTyExpr
        let okT ← reflectType env unitEnums wr.getAppArgs[1]!
        pure (okT, some errT)
      else
        pure (← reflectType env unitEnums wr, none)
    rpcs := rpcs.push { name := m.name, params, retTy, errEnum? }
  let chReg := readNameMapExt Qed.channelRegistry (·.fullName) env
  let srvChans := (chReg.toList.map Prod.snd).filter fun ch =>
    match ch.kind with | .fullstack sn _ _ => sn == srv.serverName | _ => false
  let mut chans : Array TsChannelSpec := #[]
  for chName in srv.channels do
    if let some ch := srvChans.find? (·.channelName == chName) then
      let mut params : Array (String × TsType) := #[]
      for i in [:ch.paramCount] do
        let pNm := (ch.paramNames[i]?.map (·.toString)).getD s!"arg{i}"
        let pConst := ch.paramTypeConsts.getD i (srv.serverName ++ Name.mkSimple s!"{ch.channelName}_Param_{i}")
        params := params.push (pNm, ← reflectType env unitEnums (← lookupDefVal env pConst s!"channel `{ch.channelName}` param `{pNm}`"))
      let evTy ← reflectType env unitEnums (← lookupDefVal env ch.eventTypeConst s!"channel `{ch.channelName}` event")
      let joinTy? ← if ch.hasJoinSnapshot then
          some <$> reflectType env unitEnums (← lookupDefVal env ch.joinTypeConst s!"channel `{ch.channelName}` on_join")
        else pure none
      let sendParams? ← if ch.hasSend then
          let spNames := extractSendParamNames env ch.sendHelperConst ch.sendParamCount
          let mut sps : Array (String × TsType) := #[]
          for i in [:ch.sendParamCount] do
            let spNm := spNames.getD i s!"arg{i}"
            let spConst := ch.sendParamTypeConsts.getD i (srv.serverName ++ Name.mkSimple s!"{ch.channelName}_SendParam_{i}")
            sps := sps.push (spNm, ← reflectType env unitEnums (← lookupDefVal env spConst s!"channel `{ch.channelName}` on_send param `{spNm}`"))
          pure (some sps)
        else pure none
      chans := chans.push { name := ch.channelName, params, eventTy := evTy, joinTy?, sendParams? }
  let authSpec? := srv.authName?.bind fun an =>
    ((readNameMapExt Qed.Server.authRegistry (·.authName) env).find? an).map (·.spec)
  return (rpcs, chans, authSpec?)

/-! ## TypeScript Type & Codec Rendering -/

private def renderTsType : TsType → String
  | .unit => "void"
  | .bool => "boolean"
  | .nat | .int | .uint8 | .uint32 | .float | .duration | .timestamp => "number"
  | .uint64 => "bigint"
  | .string | .uuid | .url => "string"
  | .bytes => "Uint8Array"
  | .date => "QedDate"
  | .json => "JsonValue"
  | .vector => "number[]"
  | .option inner => match inner with
      | .except _ _ => s!"({renderTsType inner}) | null"
      | _ => s!"{renderTsType inner} | null"
  | .list inner | .array inner => s!"Array<{renderTsType inner}>"
  | .prod a b => s!"[{renderTsType a}, {renderTsType b}]"
  | .except e a => s!"\{ ok: true; value: {renderTsType a} } | \{ ok: false; error: {renderTsType e} }"
  | .dict .string v => s!"Record<string, {renderTsType v}>"
  | .dict k v => s!"Array<[{renderTsType k}, {renderTsType v}]>"
  | .named n => n

private def renderCodecExpr (recNames : Std.HashSet String) : TsType → String
  | .unit => "_cUnit"
  | .bool => "_cBool"
  | .nat | .duration => "_cNat"
  | .int | .timestamp => "_cInt"
  | .uint8 => "_cU8"
  | .uint32 => "_cU32"
  | .uint64 => "_cU64"
  | .float => "_cFloat"
  | .string | .uuid | .url => "_cStr"
  | .bytes => "_cBytes"
  | .date => "_cDate"
  | .json => "_cJson"
  | .vector => "_cArr(_cFloat)"
  | .option inner => s!"_cOpt({renderCodecExpr recNames inner})"
  | .list inner | .array inner => s!"_cArr({renderCodecExpr recNames inner})"
  | .prod a b => s!"_cProd({renderCodecExpr recNames a}, {renderCodecExpr recNames b})"
  | .except e a => s!"_cExcept({renderCodecExpr recNames e}, {renderCodecExpr recNames a})"
  | .dict .string v => s!"_cDictStr({renderCodecExpr recNames v})"
  | .dict k v => s!"_cArr(_cProd({renderCodecExpr recNames k}, {renderCodecExpr recNames v}))"
  | .named n => if recNames.contains n then s!"_cLazy(() => _c_{n})" else s!"_c_{n}"

private def packTupleCodec (recNames : Std.HashSet String) (tys : Array TsType) : String :=
  if tys.isEmpty then "_cUnit"
  else
    let rec go (i : Nat) : String :=
      if h : i + 1 < tys.size then s!"_cProd({renderCodecExpr recNames tys[i]}, {go (i + 1)})"
      else renderCodecExpr recNames (tys.getD i .unit)
    termination_by tys.size - i
    go 0

private def packTupleVal (args : Array String) : String :=
  if args.isEmpty then "undefined"
  else
    let rec go (i : Nat) : String :=
      if h : i + 1 < args.size then s!"[{args[i]}, {go (i + 1)}]"
      else args.getD i "undefined"
    termination_by args.size - i
    go 0

private def renderDeclType : TsDecl → String
  | .structDecl tsName fields =>
      if fields.isEmpty then s!"export interface {tsName} \{}\n"
      else
        let body := String.join (fields.toList.map fun f => s!"  {tsPropKey f.name}: {renderTsType f.ty};\n")
        s!"export interface {tsName} \{\n{body}}\n"
  | .unitEnum tsName variants =>
      let union := String.intercalate " | " (variants.toList.map tsStrLit)
      s!"export type {tsName} = {if union.isEmpty then "never" else union};\n"
  | .taggedUnion tsName tagKey variants =>
      let arms := variants.toList.map fun v =>
        let fs := (s!"{tagKey}: {tsStrLit v.wireTag}") :: v.fields.toList.map fun f => s!"{tsPropKey f.name}: {renderTsType f.ty}"
        s!"  | \{ {"; ".intercalate fs} }"
      s!"export type {tsName} =\n{"\n".intercalate arms};\n"

private def renderDeclCodec (recNames : Std.HashSet String) : TsDecl → String
  | .structDecl tsName fields =>
      let encLines := fields.toList.zipIdx.map fun (f, i) =>
        let prop := if isJsIdent f.name then s!"x.{f.name}" else s!"x[{tsStrLit f.name}]"
        s!"..._encField({i + 1}, {renderCodecExpr recNames f.ty}, {prop})"
      let decLines := fields.toList.zipIdx.map fun (f, i) =>
        s!"{tsPropKey f.name}: _decField({i + 1}, {renderCodecExpr recNames f.ty}, fs)"
      s!"const _c_{tsName}: _Codec<{tsName}> = _cMsg(\n  (x) => [{", ".intercalate encLines}],\n  (fs) => (\{ {", ".intercalate decLines} }),\n);\n"
  | .unitEnum tsName variants =>
      let list := ", ".intercalate (variants.toList.map tsStrLit)
      s!"const _c_{tsName}: _Codec<{tsName}> = _cEnum<{tsName}>([{list}], {tsStrLit tsName});\n"
  | .taggedUnion tsName tagKey variants =>
      let encCases := variants.toList.zipIdx.map fun (v, vi) =>
        let encFs := s!"[1, \{ tag: 0, v: {vi}n }]" :: v.fields.toList.zipIdx.map fun (f, fi) =>
          let prop := if isJsIdent f.name then s!"x.{f.name}" else s!"x[{tsStrLit f.name}]"
          s!"..._encField({fi + 2}, {renderCodecExpr recNames f.ty}, {prop})"
        s!"    case {tsStrLit v.wireTag}: return [{", ".intercalate encFs}];"
      let decCases := variants.toList.zipIdx.map fun (v, vi) =>
        let decFs := s!"{tagKey}: {tsStrLit v.wireTag}" :: v.fields.toList.zipIdx.map fun (f, fi) =>
          s!"{tsPropKey f.name}: _decField({fi + 2}, {renderCodecExpr recNames f.ty}, fs)"
        s!"    case {vi}: return \{ {", ".intercalate decFs} };"
      s!"const _c_{tsName}: _Codec<{tsName}> = _cMsg(\n  (x) => \{\n    switch (x.{tagKey}) \{\n{"\n".intercalate encCases}\n    }\n  },\n  (fs) => \{\n    const tag = _decField(1, _cNat, fs);\n    switch (tag) \{\n{"\n".intercalate decCases}\n    default: throw new Error({tsStrLit s!"protobuf: invalid {tsName} tag "} + String(tag));\n    }\n  },\n);\n"

/-! ## Embedded Zero-Dependency TypeScript Runtime -/

private def tsCoreRuntime (usesDate usesJson hasChannels hasDomainErr hasAuth : Bool) : String :=
  (if usesDate then "export interface QedDate {\n  year: number;\n  month: number;\n  day: number;\n}\n\n" else "") ++
  (if usesJson then "export type JsonValue = null | boolean | number | string | JsonValue[] | { [key: string]: JsonValue };\n\n" else "") ++
  (if hasDomainErr then "export type DomainResult<T, E extends string> =\n  | { ok: true; value: T }\n  | { ok: false; tag: E; message: string };\n\n" else "") ++
  (if hasAuth then "export interface AuthUser {\n  id: string;\n  claims: Record<string, string>;\n}\n\n" else "") ++
  (if hasChannels then "export type SocketStatus = \"connecting\" | \"connected\" | \"disconnected\" | \"error\";\n\n" else "") ++
"export class QedRpcError extends Error {
  readonly status: number;
  constructor(status: number, message: string) {
    super(message);
    this.name = \"QedRpcError\";
    this.status = status;
  }
}

export interface CallOptions {
  signal?: AbortSignal;
  headers?: Record<string, string>;
}

export interface ClientOptions {
  baseUrl?: string;
  token?: string | (() => string | null | undefined | Promise<string | null | undefined>);
  credentials?: RequestCredentials;
  headers?: Record<string, string>;
  fetch?: typeof fetch;
" ++ (if hasChannels then "  createWebSocket?: (url: string, headers: Record<string, string>) => WebSocket;\n" else "") ++
"}

type _WireVal =
  | { tag: 0; v: bigint }
  | { tag: 1; v: bigint }
  | { tag: 2; v: Uint8Array }
  | { tag: 5; v: number };
type _Field = [number, _WireVal];
interface _Codec<T> {
  toVal(x: T): _WireVal;
  fromVal(w: _WireVal): T;
  toMsg(x: T): _Field[];
  fromMsg(fs: _Field[]): T;
  toField?(k: number, x: T): _Field[];
  fromField?(k: number, fs: _Field[]): T;
}

const _te = new TextEncoder();
const _td = new TextDecoder(\"utf-8\", { fatal: true });
const _f64Buf = new ArrayBuffer(8);
const _f64View = new DataView(_f64Buf);

function _pushVarint(out: number[], n: bigint): void {
  if (n < 0n) throw new RangeError(\"protobuf: negative varint\");
  let x = n;
  while (x >= 128n) { out.push(Number((x & 127n) | 128n)); x >>= 7n; }
  out.push(Number(x));
}
function _readVarint(buf: Uint8Array, pos: number): [bigint, number] {
  let acc = 0n, shift = 0n;
  while (pos < buf.length) {
    const b = buf[pos++]!;
    acc |= BigInt(b & 127) << shift;
    if (b < 128) return [acc, pos];
    shift += 7n;
    if (shift > 512n) throw new Error(\"protobuf: varint too long\");
  }
  throw new Error(\"protobuf: truncated varint\");
}
function _encodeFields(fs: _Field[]): Uint8Array {
  const out: number[] = [];
  for (const [k, w] of fs) {
    _pushVarint(out, BigInt(k) * 8n + BigInt(w.tag));
    if (w.tag === 0) _pushVarint(out, w.v);
    else if (w.tag === 1) {
      _f64View.setBigUint64(0, w.v, true);
      for (let i = 0; i < 8; i++) out.push(_f64View.getUint8(i));
    } else if (w.tag === 2) {
      _pushVarint(out, BigInt(w.v.length));
      for (let i = 0; i < w.v.length; i++) out.push(w.v[i]!);
    } else {
      _f64View.setUint32(0, w.v >>> 0, true);
      for (let i = 0; i < 4; i++) out.push(_f64View.getUint8(i));
    }
  }
  return new Uint8Array(out);
}
function _decodeFields(buf: Uint8Array): _Field[] {
  const fs: _Field[] = [];
  let pos = 0;
  while (pos < buf.length) {
    const [tag, p1] = _readVarint(buf, pos);
    const k = Number(tag >> 3n), wt = Number(tag & 7n);
    if (k <= 0) throw new Error(\"protobuf: invalid field number 0\");
    if (wt === 0) { const [v, p2] = _readVarint(buf, p1); fs.push([k, { tag: 0, v }]); pos = p2; }
    else if (wt === 1) {
      if (p1 + 8 > buf.length) throw new Error(\"protobuf: truncated fixed64\");
      for (let i = 0; i < 8; i++) _f64View.setUint8(i, buf[p1 + i]!);
      fs.push([k, { tag: 1, v: _f64View.getBigUint64(0, true) }]); pos = p1 + 8;
    } else if (wt === 2) {
      const [lenBig, p2] = _readVarint(buf, p1);
      const len = Number(lenBig);
      if (p2 + len > buf.length) throw new Error(\"protobuf: truncated bytes\");
      fs.push([k, { tag: 2, v: buf.subarray(p2, p2 + len) }]); pos = p2 + len;
    } else if (wt === 5) {
      if (p1 + 4 > buf.length) throw new Error(\"protobuf: truncated fixed32\");
      for (let i = 0; i < 4; i++) _f64View.setUint8(i, buf[p1 + i]!);
      fs.push([k, { tag: 5, v: _f64View.getUint32(0, true) }]); pos = p1 + 4;
    } else throw new Error(`protobuf: unsupported wire type ${wt}`);
  }
  return fs;
}
function _lookup(k: number, fs: _Field[]): _WireVal | undefined {
  for (const [fk, w] of fs) if (fk === k) return w;
  return undefined;
}
function _encField<T>(k: number, c: _Codec<T>, x: T): _Field[] {
  return c.toField ? c.toField(k, x) : [[k, c.toVal(x)]];
}
function _decField<T>(k: number, c: _Codec<T>, fs: _Field[]): T {
  if (c.fromField) return c.fromField(k, fs);
  const w = _lookup(k, fs);
  if (w === undefined) throw new Error(`protobuf: missing field ${k}`);
  return c.fromVal(w);
}
function _encodeMsg<T>(c: _Codec<T>, x: T): Uint8Array { return _encodeFields(c.toMsg(x)); }
function _decodeMsg<T>(c: _Codec<T>, buf: Uint8Array): T { return c.fromMsg(_decodeFields(buf)); }
function _asVarint(w: _WireVal): bigint { if (w.tag !== 0) throw new Error(\"protobuf: expected varint\"); return w.v; }
function _asF64(w: _WireVal): bigint { if (w.tag !== 1) throw new Error(\"protobuf: expected fixed64\"); return w.v; }
function _asBytes(w: _WireVal): Uint8Array { if (w.tag !== 2) throw new Error(\"protobuf: expected bytes\"); return w.v; }
function _asF32(w: _WireVal): number { if (w.tag !== 5) throw new Error(\"protobuf: expected fixed32\"); return w.v; }
function _zzEnc(i: bigint): bigint { return i >= 0n ? i * 2n : (-i) * 2n - 1n; }
function _zzDec(n: bigint): bigint { return (n & 1n) === 0n ? (n >> 1n) : -((n >> 1n) + 1n); }
function _cScalar<T>(toVal: (x: T) => _WireVal, fromVal: (w: _WireVal) => T): _Codec<T> {
  return {
    toVal, fromVal,
    toMsg: (x) => [[1, toVal(x)]],
    fromMsg: (fs) => { const w = _lookup(1, fs); if (w === undefined) throw new Error(\"protobuf: missing value field 1\"); return fromVal(w); },
  };
}
function _cMsg<T>(toMsg: (x: T) => _Field[], fromMsg: (fs: _Field[]) => T): _Codec<T> {
  return {
    toMsg, fromMsg,
    toVal: (x) => ({ tag: 2, v: _encodeFields(toMsg(x)) }),
    fromVal: (w) => fromMsg(_decodeFields(_asBytes(w))),
  };
}
const _cUnit: _Codec<void> = {
  toVal: () => ({ tag: 2, v: new Uint8Array(0) }),
  fromVal: (w) => { _asBytes(w); },
  toMsg: () => [],
  fromMsg: () => undefined,
};
const _cBool: _Codec<boolean> = _cScalar(
  (b) => ({ tag: 0, v: b ? 1n : 0n }),
  (w) => { const v = _asVarint(w); if (v === 0n) return false; if (v === 1n) return true; throw new Error(\"protobuf: invalid bool\"); },
);
const _cNat: _Codec<number> = _cScalar((n) => ({ tag: 0, v: BigInt(Math.trunc(n)) }), (w) => Number(_asVarint(w)));
const _cInt: _Codec<number> = _cScalar((n) => ({ tag: 0, v: _zzEnc(BigInt(Math.trunc(n))) }), (w) => Number(_zzDec(_asVarint(w))));
const _cU8: _Codec<number> = _cScalar((n) => ({ tag: 0, v: BigInt(n & 255) }), (w) => { const v = _asVarint(w); if (v >= 256n) throw new Error(\"protobuf: UInt8 out of range\"); return Number(v); });
const _cU32: _Codec<number> = _cScalar((n) => ({ tag: 5, v: n >>> 0 }), (w) => _asF32(w) >>> 0);
const _cU64: _Codec<bigint> = _cScalar((n) => ({ tag: 1, v: BigInt.asUintN(64, n) }), _asF64);
const _cFloat: _Codec<number> = _cScalar(
  (x) => { _f64View.setFloat64(0, x, true); return { tag: 1, v: _f64View.getBigUint64(0, true) }; },
  (w) => { _f64View.setBigUint64(0, _asF64(w), true); return _f64View.getFloat64(0, true); },
);
const _cStr: _Codec<string> = _cScalar((s) => ({ tag: 2, v: _te.encode(s) }), (w) => _td.decode(_asBytes(w)));
const _cBytes: _Codec<Uint8Array> = _cScalar((b) => ({ tag: 2, v: b }), (w) => new Uint8Array(_asBytes(w)));
function _cOpt<T>(inner: _Codec<T>): _Codec<T | null> {
  const toMsg = (x: T | null): _Field[] => (x === null ? [] : [[1, inner.toVal(x)]]);
  const fromMsg = (fs: _Field[]): T | null => { const w = _lookup(1, fs); return w === undefined ? null : inner.fromVal(w); };
  return {
    toMsg, fromMsg,
    toVal: (x) => ({ tag: 2, v: _encodeFields(toMsg(x)) }),
    fromVal: (w) => fromMsg(_decodeFields(_asBytes(w))),
    toField: (k, x) => (x === null ? [] : [[k, inner.toVal(x)]]),
    fromField: (k, fs) => { const w = _lookup(k, fs); return w === undefined ? null : inner.fromVal(w); },
  };
}
function _cArr<T>(inner: _Codec<T>): _Codec<T[]> {
  return _cMsg(
    (xs) => xs.map((x): _Field => [1, inner.toVal(x)]),
    (fs) => { const out: T[] = []; for (const [k, w] of fs) if (k === 1) out.push(inner.fromVal(w)); return out; },
  );
}
function _cProd<A, B>(ca: _Codec<A>, cb: _Codec<B>): _Codec<[A, B]> {
  return _cMsg(
    ([a, b]) => [[1, ca.toVal(a)], [2, cb.toVal(b)]],
    (fs) => [_decField(1, ca, fs), _decField(2, cb, fs)],
  );
}
function _cExcept<E, A>(ce: _Codec<E>, ca: _Codec<A>): _Codec<{ ok: true; value: A } | { ok: false; error: E }> {
  return _cMsg(
    (r) => (r.ok ? [[1, ca.toVal(r.value)]] : [[2, ce.toVal(r.error)]]),
    (fs) => {
      const wo = _lookup(1, fs); if (wo !== undefined) return { ok: true, value: ca.fromVal(wo) };
      const we = _lookup(2, fs); if (we !== undefined) return { ok: false, error: ce.fromVal(we) };
      throw new Error(\"protobuf: invalid Except\");
    },
  );
}
function _cDictStr<V>(cv: _Codec<V>): _Codec<Record<string, V>> {
  const inner = _cArr(_cProd(_cStr, cv));
  return {
    toVal: (d) => inner.toVal(Object.entries(d)),
    fromVal: (w) => Object.fromEntries(inner.fromVal(w)),
    toMsg: (d) => inner.toMsg(Object.entries(d)),
    fromMsg: (fs) => Object.fromEntries(inner.fromMsg(fs)),
  };
}
function _cEnum<E extends string>(tags: readonly E[], name: string): _Codec<E> {
  return _cScalar(
    (x) => { const idx = tags.indexOf(x); if (idx < 0) throw new Error(`protobuf: invalid ${name} '${x}'`); return { tag: 0, v: BigInt(idx) }; },
    (w) => { const idx = Number(_asVarint(w)); const v = tags[idx]; if (v === undefined) throw new Error(`protobuf: invalid ${name} tag ${idx}`); return v; },
  );
}
function _cLazy<T>(get: () => _Codec<T>): _Codec<T> {
  return {
    toVal: (x) => get().toVal(x), fromVal: (w) => get().fromVal(w),
    toMsg: (x) => get().toMsg(x), fromMsg: (fs) => get().fromMsg(fs),
  };
}
" ++
  (if usesDate then "const _cDate: _Codec<QedDate> = _cMsg(\n  (d) => [[1, _cInt.toVal(d.year)], [2, _cNat.toVal(d.month)], [3, _cNat.toVal(d.day)]],\n  (fs) => ({ year: _decField(1, _cInt, fs), month: _decField(2, _cNat, fs), day: _decField(3, _cNat, fs) }),\n);\n" else "") ++
  (if usesJson then "const _cJson: _Codec<JsonValue> = _cScalar(\n  (v) => _cStr.toVal(JSON.stringify(v)),\n  (w) => JSON.parse(_cStr.fromVal(w)) as JsonValue,\n);\n" else "") ++
  (if hasDomainErr then
"function _cDomainResult<T, E extends string>(ce: _Codec<E>, ct: _Codec<T>): _Codec<DomainResult<T, E>> {
  const errPair = _cProd(ce, _cStr);
  return _cMsg(
    (r) => (r.ok ? [[1, ct.toVal(r.value)]] : [[2, errPair.toVal([r.tag, r.message])]]),
    (fs) => {
      const wo = _lookup(1, fs); if (wo !== undefined) return { ok: true, value: ct.fromVal(wo) };
      const we = _lookup(2, fs); if (we !== undefined) { const [tag, message] = errPair.fromVal(we); return { ok: false, tag, message }; }
      throw new Error(\"protobuf: invalid RPC domain result\");
    },
  );
}
" else "")

private def tsWsMuxRuntime : String :=
"function _wsMuxHdr(op: number, sid: number, bodyLen: number): Uint8Array {
  const out = new Uint8Array(5 + bodyLen);
  out[0] = op;
  out[1] = (sid >>> 24) & 255; out[2] = (sid >>> 16) & 255;
  out[3] = (sid >>> 8) & 255; out[4] = sid & 255;
  return out;
}
function _wsSubFrame(sid: number, ch: string, params: Uint8Array): Uint8Array {
  const chB = _te.encode(ch);
  const out = _wsMuxHdr(0x01, sid, 2 + chB.length + params.length);
  out[5] = (chB.length >>> 8) & 255; out[6] = chB.length & 255;
  out.set(chB, 7); out.set(params, 7 + chB.length);
  return out;
}
interface _WsSubEntry {
  sid: number;
  channel: string;
  params: Uint8Array;
  joined: boolean;
  pendingSends: Uint8Array[];
  onJoin(snap: Uint8Array): void;
  onEvent(payload: Uint8Array): void;
  onError?(msg: string): void;
  onStatus?(st: SocketStatus): void;
}
function _toWsUrl(baseUrl: string, path: string): string {
  if (!baseUrl) {
    const loc = (globalThis as { location?: { protocol?: string; host?: string } }).location;
    if (!loc?.host) throw new Error(\"Qed WebSocket client requires `baseUrl` outside a browser\");
    return `${loc.protocol === \"https:\" ? \"wss:\" : \"ws:\"}//${loc.host}${path}`;
  }
  if (baseUrl.startsWith(\"https://\")) return `wss://${baseUrl.slice(8)}${path}`;
  if (baseUrl.startsWith(\"http://\")) return `ws://${baseUrl.slice(7)}${path}`;
  return `${baseUrl}${path}`;
}
"

/-! ## Complete TypeScript Module Emitter -/

private def emitClientInterfaceAndFactory (srv : Qed.ServerInfo) (rpcs : Array TsRpcSpec)
    (chans : Array TsChannelSpec) (authSpec? : Option Qed.Auth.OidcAuthSpec) (recNames : Std.HashSet String) : String :=
  let clientIface := s!"{srv.shortName}Client"
  let chanSigArgs (ch : TsChannelSpec) : String :=
    let ps := ch.params.toList.map fun (n, t) => s!"{sanitizeParamIdent n}: {renderTsType t}"
    let joinSig := ch.joinTy?.elim "onJoin?: () => void" fun jt => s!"onJoin?: (snapshot: {renderTsType jt}) => void"
    let handlers := s!"handlers: \{ onEvent: (event: {renderTsType ch.eventTy}) => void; {joinSig}; onError?: (message: string) => void; onStatus?: (status: SocketStatus) => void }"
    ", ".intercalate (ps ++ [handlers])
  let rpcIfaceLines := rpcs.toList.map fun r =>
    let ps := r.params.toList.map fun (n, t) => s!"{sanitizeParamIdent n}: {renderTsType t}"
    let psStr := ", ".intercalate (ps ++ ["opts?: CallOptions"])
    let retStr := match r.errEnum? with
      | some e => s!"Promise<DomainResult<{renderTsType r.retTy}, {renderTsType e}>>"
      | none => s!"Promise<{renderTsType r.retTy}>"
    s!"  {r.name}({psStr}): {retStr};"
  let chanIfaceLines := chans.toList.map fun ch =>
    let handle := match ch.sendParams? with
      | some sps =>
          let spStr := ", ".intercalate (sps.toList.map fun (n, t) => s!"{sanitizeParamIdent n}: {renderTsType t}")
          s!"\{ send({spStr}): void; unsubscribe(): void }"
      | none => "{ unsubscribe(): void }"
    s!"    {ch.name}({chanSigArgs ch}): {handle};"
  let authIface := match authSpec? with
    | none => ""
    | some _ => "  readonly auth: {\n    me(opts?: CallOptions): Promise<AuthUser | null>;\n    logout(opts?: CallOptions): Promise<void>;\n    loginUrl(returnTo?: string): string;\n  };\n"
  let chansIface := if chans.isEmpty then "" else s!"  readonly channels: \{\n{"\n".intercalate chanIfaceLines}\n  };\n"
  let iface := s!"export interface {clientIface} \{\n{"\n".intercalate rpcIfaceLines}\n{chansIface}{authIface}  close(): void;\n}\n\n"
  let rpcImplLines := rpcs.toList.map fun r =>
    let pNames := r.params.map fun (n, _) => sanitizeParamIdent n
    let pTys := r.params.map Prod.snd
    let ps := r.params.toList.map fun (n, t) => s!"{sanitizeParamIdent n}: {renderTsType t}"
    let reqCodec := packTupleCodec recNames pTys
    let reqVal := packTupleVal pNames
    let respCodec := match r.errEnum? with
      | some e => s!"_cDomainResult({renderCodecExpr recNames e}, {renderCodecExpr recNames r.retTy})"
      | none => renderCodecExpr recNames r.retTy
    s!"    {r.name}({", ".intercalate (ps ++ ["opts?: CallOptions"])}) \{\n      return callRpc({tsStrLit r.name}, {reqCodec}, {respCodec}, {reqVal}, opts);\n    },"
  let wsBody := if chans.isEmpty then "" else
    let wsPath := s!"/_qed/ws/{srv.shortName}"
"  let _ws: WebSocket | null = null;
  let _wsConnecting = false;
  let _closed = false;
  let _nextSid = 1;
  let _retryAttempt = 0;
  let _retryTimer: ReturnType<typeof setTimeout> | null = null;
  const _subs = new Map<number, _WsSubEntry>();
  const _sendRaw = (frame: Uint8Array) => { if (_ws && _ws.readyState === 1) _ws.send(frame); };
  const _scheduleReconnect = () => {
    if (_closed || _subs.size === 0 || _retryTimer !== null) return;
    const delay = Math.min(30000, 250 * Math.pow(2, Math.min(_retryAttempt++, 8)));
    _retryTimer = setTimeout(() => { _retryTimer = null; void _ensureWs(); }, delay);
  };
  const _ensureWs = async () => {
    if (_closed || _subs.size === 0 || _wsConnecting || (_ws && (_ws.readyState === 0 || _ws.readyState === 1))) return;
    _wsConnecting = true;
    for (const s of _subs.values()) s.onStatus?.(\"connecting\");
    const hdrs = await buildHeaders();
    if (_closed || _subs.size === 0) { _wsConnecting = false; return; }
    const url = _toWsUrl(baseUrl, " ++ tsStrLit wsPath ++ ");
    const ws = options.createWebSocket ? options.createWebSocket(url, hdrs) : new WebSocket(url);
    ws.binaryType = \"arraybuffer\";
    _ws = ws;
    _wsConnecting = false;
    ws.addEventListener(\"open\", () => {
      _retryAttempt = 0;
      for (const s of _subs.values()) { s.joined = false; _sendRaw(_wsSubFrame(s.sid, s.channel, s.params)); }
    });
    ws.addEventListener(\"message\", (ev: MessageEvent) => {
      const raw = ev.data;
      const bytes = raw instanceof ArrayBuffer ? new Uint8Array(raw) : raw instanceof Uint8Array ? raw : null;
      if (!bytes || bytes.length < 5) return;
      const op = bytes[0]!;
      const sid = (((bytes[1]! << 24) | (bytes[2]! << 16) | (bytes[3]! << 8) | bytes[4]!) >>> 0);
      const sub = _subs.get(sid);
      if (!sub) return;
      const payload = bytes.subarray(5);
      if (op === 0x11) {
        sub.joined = true;
        sub.onStatus?.(\"connected\");
        sub.onJoin(payload);
        while (sub.pendingSends.length > 0) _sendRaw(sub.pendingSends.shift()!);
      } else if (op === 0x12) {
        sub.onEvent(payload);
      } else if (op === 0x13) {
        sub.onStatus?.(\"error\");
        sub.onError?.(_td.decode(payload));
      } else if (op === 0x14) {
        sub.joined = false;
        sub.onStatus?.(\"disconnected\");
        const reason = _td.decode(payload);
        if (reason) sub.onError?.(reason);
      }
    });
    ws.addEventListener(\"close\", () => {
      if (_ws === ws) _ws = null;
      for (const s of _subs.values()) { s.joined = false; s.onStatus?.(\"disconnected\"); }
      _scheduleReconnect();
    });
    ws.addEventListener(\"error\", () => {
      for (const s of _subs.values()) s.onStatus?.(\"error\");
    });
  };
  const _addSub = (channel: string, params: Uint8Array, onJoin: (s: Uint8Array) => void, onEvent: (p: Uint8Array) => void, onError?: (m: string) => void, onStatus?: (st: SocketStatus) => void) => {
    const sid = _nextSid++;
    const entry: _WsSubEntry = { sid, channel, params, joined: false, pendingSends: [], onJoin, onEvent, onError, onStatus };
    _subs.set(sid, entry);
    if (_ws && _ws.readyState === 1) _sendRaw(_wsSubFrame(sid, channel, params));
    else void _ensureWs();
    return {
      sendPayload(payload: Uint8Array) {
        if (!_subs.has(sid)) return;
        const f = _wsMuxHdr(0x03, sid, payload.length);
        f.set(payload, 5);
        if (entry.joined && _ws && _ws.readyState === 1) _sendRaw(f);
        else entry.pendingSends.push(f);
      },
      unsubscribe() {
        if (!_subs.delete(sid)) return;
        _sendRaw(_wsMuxHdr(0x02, sid, 0));
        if (_subs.size === 0) {
          if (_retryTimer !== null) { clearTimeout(_retryTimer); _retryTimer = null; }
          if (_ws) { const old = _ws; _ws = null; old.close(); }
        }
      },
    };
  };
"
  let chanImplLines := chans.toList.map fun ch =>
    let pNames := ch.params.map fun (n, _) => sanitizeParamIdent n
    let pTys := ch.params.map Prod.snd
    let pCodec := packTupleCodec recNames pTys
    let pVal := packTupleVal pNames
    let evCodec := renderCodecExpr recNames ch.eventTy
    let joinCb := match ch.joinTy? with
      | some jt => s!"(b) => handlers.onJoin?.(_decodeMsg({renderCodecExpr recNames jt}, b))"
      | none => "() => handlers.onJoin?.()"
    let retHandle : String := match (ch.sendParams? : Option (Array (String × TsType))) with
      | some (sps : Array (String × TsType)) =>
          let spNames := sps.map fun p => sanitizeParamIdent p.1
          let spTys := sps.map Prod.snd
          let spStr := ", ".intercalate (sps.toList.map fun p => s!"{sanitizeParamIdent p.1}: {renderTsType p.2}")
          s!"\{ send({spStr}) \{ h.sendPayload(_encodeMsg({packTupleCodec recNames spTys}, {packTupleVal spNames})); }, unsubscribe: h.unsubscribe }"
      | none => "{ unsubscribe: h.unsubscribe }"
    s!"      {ch.name}({chanSigArgs ch}) \{\n        const h = _addSub({tsStrLit ch.name}, _encodeMsg({pCodec}, {pVal}), {joinCb}, (b) => handlers.onEvent(_decodeMsg({evCodec}, b)), handlers.onError, handlers.onStatus);\n        return {retHandle};\n      },"
  let chansImpl := if chans.isEmpty then "" else s!"    channels: \{\n{"\n".intercalate chanImplLines}\n    },\n"
  let authImpl := match authSpec? with
    | none => ""
    | some a =>
        s!"    auth: \{\n      async me(opts?: CallOptions): Promise<AuthUser | null> \{\n        const res = await fetchFn(`$\{baseUrl}{a.mePath}`, \{ method: \"GET\", headers: await buildHeaders(opts), credentials, signal: opts?.signal });\n        if (res.status === 401) return null;\n        if (!res.ok) throw new QedRpcError(res.status, await res.text().catch(() => res.statusText));\n        const j = (await res.json()) as \{ authenticated?: boolean; id?: string; claims?: Record<string, string> };\n        return j.authenticated && typeof j.id === \"string\" ? \{ id: j.id, claims: j.claims ?? \{} } : null;\n      },\n      async logout(opts?: CallOptions): Promise<void> \{\n        const res = await fetchFn(`$\{baseUrl}{a.logoutPath}`, \{ method: \"POST\", headers: await buildHeaders(opts), credentials, signal: opts?.signal });\n        if (!res.ok) throw new QedRpcError(res.status, await res.text().catch(() => res.statusText));\n      },\n      loginUrl(returnTo?: string): string \{\n        const q = returnTo ? `?returnTo=$\{encodeURIComponent(returnTo)}` : \"\";\n        return `$\{baseUrl}{a.loginPath}$\{q}`;\n      },\n    },\n"
  let closeImpl := if chans.isEmpty then "    close() {}," else
    "    close() {\n      _closed = true;\n      if (_retryTimer !== null) { clearTimeout(_retryTimer); _retryTimer = null; }\n      _subs.clear();\n      if (_ws) { const old = _ws; _ws = null; old.close(); }\n    },"
  iface ++
  s!"export function create{srv.shortName}Client(options: ClientOptions = \{}): {clientIface} \{\n" ++
  "  const baseUrl = (options.baseUrl ?? \"\").replace(/\\/+$/, \"\");\n" ++
  "  const credentials: RequestCredentials = options.credentials ?? \"same-origin\";\n" ++
  "  const baseHeaders: Record<string, string> = options.headers ? { ...options.headers } : {};\n" ++
  "  const fetchFn: typeof fetch = options.fetch ?? globalThis.fetch.bind(globalThis);\n" ++
  "  const resolveToken = async (): Promise<string | null | undefined> =>\n" ++
  "    typeof options.token === \"function\" ? await options.token() : options.token;\n" ++
  "  const buildHeaders = async (callOpts?: CallOptions, extra?: Record<string, string>): Promise<Record<string, string>> => {\n" ++
  "    const hdrs: Record<string, string> = { ...baseHeaders, ...callOpts?.headers, ...extra };\n" ++
  "    const tok = await resolveToken();\n" ++
  "    if (tok) hdrs[\"Authorization\"] = `Bearer ${tok}`;\n" ++
  "    return hdrs;\n" ++
  "  };\n" ++
  s!"  const callRpc = async <Req, Resp>(method: string, reqC: _Codec<Req>, respC: _Codec<Resp>, reqVal: Req, callOpts?: CallOptions): Promise<Resp> => \{\n" ++
  s!"    const res = await fetchFn(`$\{baseUrl}/_qed/rpc/{srv.shortName}/$\{method}`, \{\n" ++
  "      method: \"POST\", headers: await buildHeaders(callOpts, { \"Content-Type\": \"application/x-protobuf\" }), body: _encodeMsg(reqC, reqVal), credentials, signal: callOpts?.signal,\n" ++
  "    });\n" ++
  "    if (!res.ok) {\n" ++
  "      const msg = await res.text().catch(() => res.statusText);\n" ++
  "      throw new QedRpcError(res.status, msg || `HTTP ${res.status}`);\n" ++
  "    }\n" ++
  "    return _decodeMsg(respC, new Uint8Array(await res.arrayBuffer()));\n" ++
  "  };\n" ++
  wsBody ++
  "  return {\n" ++
  (if rpcImplLines.isEmpty then "" else "\n".intercalate rpcImplLines ++ "\n") ++
  chansImpl ++ authImpl ++ closeImpl ++ "\n  };\n}\n"

def emitTsClient (env : Environment) (rootMod : String) (serverName? : Option String := none) :
    Except String (String × String) := do
  let srv ← findTargetServer env rootMod serverName?
  let ((rpcs, chans, authSpec?), st) ← (reflectServer env srv).run {}
  let hasDomainErr := rpcs.any (·.errEnum?.isSome)
  let header := s!"// Generated by Qed for server `{srv.shortName}` ({rootMod}). Do not edit.\n\n"
  let typeDecls := String.join (st.decls.toList.map fun d => renderDeclType d ++ "\n")
  let runtime := tsCoreRuntime st.usesDate st.usesJson (!chans.isEmpty) hasDomainErr authSpec?.isSome ++
    (if chans.isEmpty then "" else "\n" ++ tsWsMuxRuntime) ++ "\n"
  let codecDecls := String.join (st.decls.toList.map fun d => renderDeclCodec st.recursiveNames d)
  let clientCode := emitClientInterfaceAndFactory srv rpcs chans authSpec? st.recursiveNames
  let summary := s!"server={srv.shortName}, rpcs={rpcs.size}, channels={chans.size}, types={st.decls.size}"
  return (header ++ typeDecls ++ runtime ++ codecDecls ++ (if codecDecls.isEmpty then "" else "\n") ++ clientCode, summary)

end Js.TsClient

end
