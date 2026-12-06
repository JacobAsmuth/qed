module
prelude
public import Qed.Prelude
public import Qed.Html
import Init.Data.String.Lemmas

@[expose] public section

namespace Qed

@[inline] def isSafeCssAtomChar (c : Char) : Bool := c.toNat ≥ 32 && c.toNat != 127 && c != '{' && c != '}' && c != ';' && c != '<' && c != '>' && c != '\\'
@[inline] def isSafeCssSelectorChar (c : Char) : Bool := isSafeCssAtomChar c
@[inline] def isSafeInlineCssChar (c : Char) : Bool := isSafeCssAtomChar c && c != '"' && c != '\''
@[inline] def isSafeCssIdentChar (c : Char) : Bool := c.isAlphanum || c == '-' || c == '_'

def hasCommentOpenLoop (afterSlash : Bool) : List Char → Bool
  | [] => false | c :: cs => (afterSlash && c == '*') || hasCommentOpenLoop (c == '/') cs
def hasCommentOpen (cs : List Char) : Bool := hasCommentOpenLoop false cs

def stripCommentOpenLoop (afterSlash : Bool) : List Char → List Char
  | [] => [] | c :: cs => if afterSlash && c == '*' then stripCommentOpenLoop true cs else c :: stripCommentOpenLoop (c == '/') cs
def stripCommentOpen (cs : List Char) : List Char := stripCommentOpenLoop false cs

def noLtBytes : List UInt8 → Bool | [] => true | b :: bs => if b == 60 then false else noLtBytes bs
def sanitizeWith (p : Char → Bool) (s : String) : String := let cs := Str.toChars s; if cs.all p then s else String.ofList (cs.filter p)
def sanitizeNoLt (s : String) : String := if noLtBytes s.toByteArray.data.toList then s else sanitizeWith (· != '<') s
def sanitizeCssWith (p : Char → Bool) (s : String) : String :=
  let s1 := sanitizeWith p s; let cs := Str.toChars s1; if hasCommentOpen cs then String.ofList (stripCommentOpen cs) else s1
def sanitizeCssAtom (s : String) : String := sanitizeCssWith isSafeCssAtomChar s
def sanitizeCssSelector (s : String) : String := sanitizeCssAtom s
def sanitizeInlineCssAtom (s : String) : String := sanitizeCssWith isSafeInlineCssChar s
def sanitizeCssIdent (s : String) : String := sanitizeWith isSafeCssIdentChar s

inductive Item where | decl (property value : String) | nest (selector : String) (body : List Item) deriving Inhabited

mutual
  def Item.render : Item → String
    | .decl p v => sanitizeCssAtom p ++ ": " ++ sanitizeCssAtom v ++ ";"
    | .nest sel b => sanitizeCssSelector sel ++ " { " ++ Item.renderList b ++ " }"
  def Item.renderList : List Item → String | [] => "" | [i] => Item.render i | i :: is => Item.render i ++ " " ++ Item.renderList is
end

def takeVarName : List Char → List Char → List String
  | acc, [] => if acc.isEmpty then [] else [String.ofList acc.reverse]
  | acc, c :: cs => if c == ')' || c == ',' || c.isWhitespace then (if acc.isEmpty then [] else [String.ofList acc.reverse]) ++ extractVarNamesLoop cs else takeVarName (c :: acc) cs
where
  extractVarNamesLoop : List Char → List String
    | [] => [] | 'v' :: 'a' :: 'r' :: '(' :: '-' :: '-' :: rest => takeVarName [] rest | _ :: rest => extractVarNamesLoop rest

def extractVarNames (s : String) : List String := takeVarName.extractVarNamesLoop (Str.toChars s)
def dedupStrings (xs : List String) : List String := xs.eraseDups

mutual
  def Item.collectTokens : Item → List String | .decl _ v => extractVarNames v | .nest _ b => Item.collectTokensList b
  def Item.collectTokensList : List Item → List String | [] => [] | i :: is => Item.collectTokens i ++ Item.collectTokensList is
end
def collectItemTokens (items : List Item) : List String := dedupStrings (Item.collectTokensList items)

mutual
  def Item.mergeOne (base : List Item) : Item → List Item
    | .decl p v => (base.filter fun | .decl p' _ => p' != p | _ => true) ++ [.decl p v]
    | .nest sel body => Item.mergeNest sel body base
  termination_by i => (sizeOf i, 0)
  decreasing_by simp_wf; omega
  def Item.mergeNest (sel : String) (body : List Item) : List Item → List Item
    | [] => [.nest sel body]
    | .nest s b :: rs => if s == sel then .nest s (Item.mergeItems b body) :: rs else .nest s b :: Item.mergeNest sel body rs
    | o :: rs => o :: Item.mergeNest sel body rs
  termination_by rs => (sizeOf body, rs.length)
  decreasing_by all_goals (simp_wf; omega)
  def Item.mergeItems : List Item → List Item → List Item | base, [] => base | base, i :: is => Item.mergeItems (Item.mergeOne base i) is
  termination_by _ xs => (sizeOf xs, 0)
  decreasing_by all_goals (simp_wf; omega)
end

structure CssNum where raw : String deriving Inhabited, BEq
namespace CssNum
def ofMantissaExp (m e : Nat) : String :=
  if e == 0 then toString m else
  let ds := (toString m).toList; let ps := List.replicate (e + 1 - ds.length) '0' ++ ds
  let fp := ((ps.drop (ps.length - e)).reverse.dropWhile (· == '0')).reverse
  String.ofList (ps.take (ps.length - e)) ++ if fp.isEmpty then "" else "." ++ String.ofList fp
instance (n : Nat) : OfNat CssNum n := ⟨⟨toString n⟩⟩
instance : Coe Nat CssNum := ⟨(⟨toString ·⟩)⟩
instance : Coe Int CssNum := ⟨(⟨toString ·⟩)⟩
instance : ToString CssNum := ⟨CssNum.raw⟩
instance : Neg CssNum := ⟨fun x => ⟨if x.raw.startsWith "-" || x.raw == "0" then x.raw else "-" ++ x.raw⟩⟩
instance : OfScientific CssNum := ⟨fun m neg e => ⟨if neg then ofMantissaExp m e else toString (m * 10 ^ e)⟩⟩
end CssNum

structure Len where raw : String deriving Inhabited, BEq
instance : OfNat Len 0 := ⟨⟨"0"⟩⟩
instance : ToString Len := ⟨Len.raw⟩
def Len.auto : Len := ⟨"auto"⟩
def px  (n : CssNum) : Len := ⟨n.raw ++ "px"⟩
def rem (n : CssNum) : Len := ⟨n.raw ++ "rem"⟩
def em  (n : CssNum) : Len := ⟨n.raw ++ "em"⟩
def pct (n : CssNum) : Len := ⟨n.raw ++ "%"⟩
structure Time where raw : String deriving Inhabited, BEq
instance : ToString Time := ⟨Time.raw⟩

abbrev hexDigitVal? : Char → Option Nat := unhexNat?
def stripHashChars (raw : String) : List Char := match Str.toChars raw with | '#' :: cs => cs | cs => cs
def isValidHexColor (raw : String) : Bool := let cs := stripHashChars raw; [3, 4, 6, 8].contains cs.length && cs.all fun c => (hexDigitVal? c).isSome
def hexPair? (c1 c2 : Char) : Option Nat := do pure ((← hexDigitVal? c1) * 16 + (← hexDigitVal? c2))

def parseHexRgb? (raw : String) : Option (Nat × Nat × Nat) :=
  let rgb r1 r2 g1 g2 b1 b2 : Option (Nat × Nat × Nat) := do pure ((← hexPair? r1 r2), (← hexPair? g1 g2), (← hexPair? b1 b2))
  match stripHashChars raw with
  | [r, g, b] => rgb r r g g b b | [r, g, b, a] => do let c ← rgb r r g g b b; guard ((← hexDigitVal? a) == 15); pure c
  | [r1, r2, g1, g2, b1, b2] => rgb r1 r2 g1 g2 b1 b2
  | [r1, r2, g1, g2, b1, b2, a1, a2] => do let c ← rgb r1 r2 g1 g2 b1 b2; guard ((← hexPair? a1 a2) == 255); pure c
  | _ => none

structure Color where mk :: (raw : String) (rgb? : Option (Nat × Nat × Nat) := none) deriving Inhabited, BEq
instance : ToString Color := ⟨Color.raw⟩
def Color.transparent  : Color := ⟨"transparent", none⟩
def Color.currentColor : Color := ⟨"currentColor", none⟩
def Color.inherit      : Color := ⟨"inherit", none⟩
def Color.white        : Color := ⟨"#ffffff", some (255, 255, 255)⟩
def Color.black        : Color := ⟨"#000000", some (0, 0, 0)⟩
def hex (s : String) : Color := let clean := String.ofList (stripHashChars s); ⟨"#" ++ clean, parseHexRgb? clean⟩
def rgb (r g b : Nat) : Color := ⟨s!"rgb({r}, {g}, {b})", if r ≤ 255 && g ≤ 255 && b ≤ 255 then some (r, g, b) else none⟩

class CssValue (α : Type) where toCss : α → String
instance : CssValue Color  := ⟨Color.raw⟩
instance : CssValue Len    := ⟨Len.raw⟩
instance : CssValue CssNum := ⟨CssNum.raw⟩
instance : CssValue Time   := ⟨Time.raw⟩
instance : CssValue String := ⟨id⟩

structure TypedToken (α : Type) where mk :: (name : String) (lightVal : Option α := none) (darkVal : Option α := none) deriving Inhabited, BEq
instance {α : Type} : ToString (TypedToken α) := ⟨fun t => s!"var(--{t.name})"⟩
instance : Coe (TypedToken Color)  Color  := ⟨fun t => ⟨s!"var(--{t.name})", t.lightVal.bind Color.rgb?⟩⟩
instance : Coe (TypedToken Len)    Len    := ⟨fun t => ⟨s!"var(--{t.name})"⟩⟩
instance : Coe (TypedToken CssNum) CssNum := ⟨fun t => ⟨s!"var(--{t.name})"⟩⟩
instance : Coe (TypedToken Time)   Time   := ⟨fun t => ⟨s!"var(--{t.name})"⟩⟩
instance : Coe (TypedToken String) String := ⟨fun t => s!"var(--{t.name})"⟩
def TypedToken.set {α : Type} [CssValue α] (t : TypedToken α) (value : α) : Item := .decl ("--" ++ t.name) (CssValue.toCss value)
def cssVar {α : Type} [CssValue α] (t : TypedToken α) (value : α) : Item := t.set value

abbrev cssDecl {α : Type} [CssValue α] (p : String) (v : α) : Item := .decl p (CssValue.toCss v)
def width (v : Len) : Item := cssDecl "width" v
def height (v : Len) : Item := cssDecl "height" v
def padding (v : Len) : Item := cssDecl "padding" v
def paddingX (v : Len) : Item := cssDecl "padding-inline" v
def paddingY (v : Len) : Item := cssDecl "padding-block" v
def paddingTop (v : Len) : Item := cssDecl "padding-top" v
def paddingRight (v : Len) : Item := cssDecl "padding-right" v
def paddingBottom (v : Len) : Item := cssDecl "padding-bottom" v
def paddingLeft (v : Len) : Item := cssDecl "padding-left" v
def margin (v : Len) : Item := cssDecl "margin" v
def marginX (v : Len) : Item := cssDecl "margin-inline" v
def marginY (v : Len) : Item := cssDecl "margin-block" v
def marginTop (v : Len) : Item := cssDecl "margin-top" v
def marginRight (v : Len) : Item := cssDecl "margin-right" v
def marginBottom (v : Len) : Item := cssDecl "margin-bottom" v
def marginLeft (v : Len) : Item := cssDecl "margin-left" v
def letterSpacing (v : Len) : Item := cssDecl "letter-spacing" v
def color (v : Color) : Item := cssDecl "color" v
def backgroundColor (v : Color) : Item := cssDecl "background-color" v
def background (v : String) : Item := cssDecl "background" v
def transform (v : String) : Item := cssDecl "transform" v
def opacity (v : CssNum) : Item := cssDecl "opacity" v
def zIndex (v : CssNum) : Item := cssDecl "z-index" v

def cssHashLoop : List UInt8 → UInt64 → UInt64 | [], h => h | b :: bs, h => cssHashLoop bs ((h ^^^ UInt64.ofNat b.toNat) * 1099511628211)
def cssHash (s : String) : UInt64 := cssHashLoop s.toUTF8.data.toList 1469598103934665603
def shortHexHash (h : UInt64) : String := String.ofList ([28, 24, 20, 16, 12, 8, 4, 0].map fun sh => hexDigitLower (h.toNat >>> sh))

structure ThemeColorEntry where mk :: (cssName : String) (lightRgb : Nat × Nat × Nat) (darkRgb? : Option (Nat × Nat × Nat) := none) deriving Inhabited, BEq
structure StyleColorCheck where mk ::
  (scope fgCss bgCss : String) (fgRgb? bgRgb? : Option (Nat × Nat × Nat) := none) (fgTok? bgTok? : Option String := none) (forcedDark : Bool := false)
deriving Inhabited, BEq
structure Style where mk ::
  (className raw : String) (items : List Item := []) (usedTokens extraRules : List String := []) (isGlobal : Bool := false)
  (colorChecks : List StyleColorCheck := []) (themePalette : List ThemeColorEntry := [])
  (definedTokens darkTokens : List String := [])
deriving Inhabited
instance : Coe Style (Attr msg) := ⟨fun s => .cls s.className⟩

def cssJoinLines : List String → String | [] => "" | [s] => s | s :: ss => s ++ "\n" ++ cssJoinLines ss
def renderResetRule : Item → String
  | .nest s b =>
      let clean := sanitizeCssSelector s; let t := clean.trimmed
      if t.startsWith "@" || t.startsWith ":where(" then clean ++ " { " ++ Item.renderList b ++ " }"
      else ":where(" ++ clean ++ ") { " ++ Item.renderList b ++ " }"
  | i => i.render

def Style.keyframesRule (name : String) (steps : List (String × List Item)) : String :=
  "@keyframes " ++ sanitizeCssIdent name ++ " { " ++ Item.renderList (steps.map fun (s, b) => .nest s b) ++ " }"

def Style.renderGlobalParts (lightDecls darkDecls resets : List Item) : List String :=
  let lightPart := if lightDecls.isEmpty then [] else [":root { " ++ Item.renderList lightDecls ++ " }"]
  let darkPart := if darkDecls.isEmpty then [] else [
    "@media (prefers-color-scheme: dark) { :root:not([data-theme=\"light\"]) { " ++ Item.renderList darkDecls ++ " } }",
    "[data-theme=\"dark\"] { " ++ Item.renderList darkDecls ++ " }"
  ]
  lightPart ++ darkPart ++ resets.map renderResetRule

def Style.renderGlobal (lightDecls darkDecls resets : List Item) : String :=
  cssJoinLines (Style.renderGlobalParts lightDecls darkDecls resets)

def Style.coversStyle (th s : Style) : Bool := s.usedTokens.all th.definedTokens.contains
def Style.missingTokensForStyle (th s : Style) : List String := s.usedTokens.filter (!th.definedTokens.contains ·)
def Style.coversAll (th : Style) (styles : List Style) : Bool := styles.all th.coversStyle
def Style.missingTokens (th : Style) (styles : List Style) : List String := dedupStrings (styles.flatMap th.missingTokensForStyle)
def Style.darkComplete (th : Style) : Bool := th.darkTokens.all th.definedTokens.contains

def Style.rule (s : Style) : String := if s.isGlobal then sanitizeNoLt s.raw else "." ++ sanitizeNoLt s.className ++ " { " ++ sanitizeNoLt s.raw ++ " }"
def renderStyleSheet (styles : List Style) : String :=
  let seen := (styles.foldl (fun acc s => if acc.any (·.className == s.className) then acc else s :: acc) []).reverse
  let (globals, localStyles) := seen.partition (·.isGlobal)
  let globalRules := (globals.filter (!·.raw.isEmpty)).map Style.rule
  let extraRules  := (dedupStrings (seen.flatMap (·.extraRules))).map sanitizeNoLt
  let localRules  := (localStyles.filter (!·.raw.isEmpty)).map Style.rule
  let isLayer (r : String) : Bool := r.startsWith "@layer " && !Str.containsBytes r "{"
  cssJoinLines (extraRules.filter isLayer ++ globalRules ++ extraRules.filter (!isLayer ·) ++ localRules)

def inlineStyleItem : Item → String | .decl p v => sanitizeInlineCssAtom p ++ ": " ++ sanitizeInlineCssAtom v ++ ";" | .nest _ _ => ""
def inlineStyleStr : List Item → String
  | [] => "" | [i] => inlineStyleItem i | i :: is => let h := inlineStyleItem i; let t := inlineStyleStr is; if h.isEmpty then t else if t.isEmpty then h else h ++ " " ++ t
def inlineStyle (items : List Item) : Attr msg := .attr "style" (inlineStyleStr items)
def styleVars (vars : List Item) : Attr msg := inlineStyle vars

class ToStyleAttr (α msg : Type) where
  toStyleAttr : α → Attr msg

@[reducible] instance instToStyleAttrStyle {msg : Type} : ToStyleAttr Style msg := ⟨fun s => .cls s.className⟩
@[reducible] instance instToStyleAttrAttr {msg : Type} : ToStyleAttr (Attr msg) msg := ⟨id⟩
@[reducible] instance instToStyleAttrString {msg : Type} : ToStyleAttr String msg := ⟨fun s => if s == "" then .empty else .attr "style" s⟩
@[reducible] instance instToStyleAttrOptionStyle {msg : Type} : ToStyleAttr (Option Style) msg := ⟨fun | some s => .cls s.className | none => .empty⟩
@[reducible] instance instToStyleAttrOptionString {msg : Type} : ToStyleAttr (Option String) msg := ⟨fun | some s => if s == "" then .empty else .attr "style" s | none => .empty⟩

@[inline] def toStyleAttr {α msg : Type} [ToStyleAttr α msg] (a : α) : Attr msg := ToStyleAttr.toStyleAttr a

class ToStyleAttrs (α msg : Type) where
  toStyleAttrs : α → List (Attr msg)

@[reducible] instance (priority := high) instToStyleAttrsListAttr {msg : Type} : ToStyleAttrs (List (Attr msg)) msg := ⟨id⟩
@[reducible] instance (priority := high) instToStyleAttrsListStyle {msg : Type} : ToStyleAttrs (List Style) msg := ⟨fun ss => ss.map fun s => .cls s.className⟩
@[reducible] instance (priority := low) instToStyleAttrsOne {α msg : Type} [ToStyleAttr α msg] : ToStyleAttrs α msg := ⟨fun a => [ToStyleAttr.toStyleAttr a]⟩

@[inline] def toStyleAttrs {α msg : Type} [ToStyleAttrs α msg] (a : α) : List (Attr msg) := ToStyleAttrs.toStyleAttrs a

@[simp] theorem toStyleAttr_style {msg : Type} (s : Style) : (ToStyleAttr.toStyleAttr s : Attr msg) = .cls s.className := rfl
@[simp] theorem toStyleAttr_attr {msg : Type} (a : Attr msg) : (ToStyleAttr.toStyleAttr a : Attr msg) = a := rfl
@[simp] theorem toStyleAttr_string {msg : Type} (s : String) :
    (ToStyleAttr.toStyleAttr s : Attr msg) = (if s == "" then .empty else .attr "style" s) := rfl
@[simp] theorem toStyleAttr_optStyle {msg : Type} (s : Option Style) :
    (ToStyleAttr.toStyleAttr s : Attr msg) = (match s with | some x => .cls x.className | none => .empty) := rfl
@[simp] theorem toStyleAttr_optString {msg : Type} (s : Option String) :
    (ToStyleAttr.toStyleAttr s : Attr msg) = (match s with | some x => (if x == "" then .empty else .attr "style" x) | none => .empty) := rfl
@[simp] theorem toStyleAttrs_listAttr {msg : Type} (xs : List (Attr msg)) : (ToStyleAttrs.toStyleAttrs xs : List (Attr msg)) = xs := rfl
@[simp] theorem toStyleAttrs_listStyle {msg : Type} (ss : List Style) :
    (ToStyleAttrs.toStyleAttrs ss : List (Attr msg)) = ss.map (fun s => .cls s.className) := rfl
@[simp] theorem toStyleAttrs_one {α msg : Type} [inst : ToStyleAttr α msg] (a : α) :
    (@ToStyleAttrs.toStyleAttrs α msg (@instToStyleAttrsOne α msg inst) a) = [ToStyleAttr.toStyleAttr a] := rfl

end Qed

end
