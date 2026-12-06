module
prelude
public import Init.Prelude
public import Init.Notation
public import Init.Tactics

public section

namespace Qed.Lang
syntax (name := qedEqPropStx) "qedEqProp(" term ", " term ")" : term
syntax (name := qedAsPropStx) "qedAsProp(" term ")" : term
syntax (name := qedSeqLitStx) "qedSeqLit%[" term,* "]" : term
syntax (name := qedAutoFieldStx) "qedAutoField(" term ")" : term
syntax (name := qedRecUpdStx) "qedRecUpd(" term " with " "[" ident,* "]" "[" term,* "]" ")" : term
syntax (name := qedGetAtStx) "qedGetAt(" term ", " term ")" : term
syntax (name := qedSetAtStx) "qedSetAt(" term ", " term ", " term ")" : term
syntax (name := qedNamedCallStx) "qedNamedCall(" term "," "[" ident,* "]" "," "[" term,* "]" ")" : term
syntax (name := qedLengthStx) "qedLength(" term ("," ident)? ")" : term
end Qed.Lang

namespace Qed
syntax:max (name := qedArrType) term:max noWs "[" "]" : term
syntax:max (name := qedOptType) term:max noWs "?" : term

syntax (name := qedCheckRpcCallTerm) "qedCheckRpcCall% " ident ident "[" term,* "]" term : term
syntax (name := qedCheckPredictTerm) "qedCheckPredict% " ident ident "[" term,* "]" term : term
syntax (name := qedCheckChanSubTerm) "qedCheckChanSub% " ident "[" term,* "]" term:max "(" term "," term "," term "," term ")" : term
syntax (name := qedCheckChanSendTerm) "qedCheckChanSend% " ident "[" term,* "]" str : term

syntax (name := qedDischargeReachableTac) "qedDischargeReachable" term:max term:max ident str : tactic
syntax (name := forEachLiftTac) "forEachLift " ident ident term : tactic
syntax (name := qedDischargeForEachTac) "qedDischargeForEach" ident ident ident term : tactic
syntax (name := forEachStyleLiftTac) "forEachStyleLift " ident ident : tactic
syntax (name := qedDischargeStyledForEachTac) "qedDischargeStyledForEach" ident ident ident ident term : tactic

syntax qedProveCase := ident,+ " => " tacticSeq
syntax qedLoopProveArg := "(" tacticSeq ")"
syntax (name := qedDischargeInitTac) "qedDischargeInit " "[" term,* "]" term:max ident term:max : tactic
syntax (name := qedDischargePreservedTac) "qedDischargePreserved " "[" term,* "]" term:max ident term:max (" from " term)? (" _qedProve " "[" qedProveCase,* "]")? : tactic
syntax (name := qedProveFnEnsuresTac) "qedProveFnEnsures " ident ident (" _qedLoopProve " "[" qedLoopProveArg,* "]")? : tactic
syntax (name := qedProveFnLoopInvsTac) "qedProveFnLoopInvs " ident ident (" _qedLoopProve " "[" qedLoopProveArg,* "]")? : tactic
syntax (name := qedProveBlindToTac) "qedProveBlindTo " ident ident str : tactic
syntax (name := qedProveFnExampleTac) "qedProveFnExample " ("ground ")? ident ident : tactic

syntax (name := qedStyleReduceTac) "qedStyleReduce " ident : tactic
syntax (name := qedDischargeStylingTac) "qedDischargeStyling" ident ident str : tactic

syntax (name := qedDehydrateExceptTerm) "Dehydrate.except " term:max " [" ident,* "]" : term
syntax (name := qedInternalAutoDehydrateTerm) "qedInternalAutoDehydrate% " term:max term:max : term
syntax (name := qedProveValidHtmlTac) "qedProveValidHtml" : tactic
syntax (name := qedProveDehydrateViewTac) "qedProveDehydrateView" : tactic
syntax (name := qedProveDehydrateInvTac) "qedProveDehydrateInv" : tactic
syntax (name := qedProveViewEquivTac) "qedProveViewEquiv" ident ident : tactic
syntax (name := qedInternalChildTerm) "qedInternalChild% " "fun " ident " => " term : term
end Qed

namespace Qed.Internal
syntax (name := registrationsTerm) "qedInternalLocalRegistrations% " term:max : term
syntax (name := stylesTerm) "qedInternalStyles% " term:max : term
end Qed.Internal

namespace Qed.Jsx
syntax qedCompProp := str "=" term
syntax (name := qedCompTerm) "qedComp%" str str num "[" qedCompProp,* "]" term : term
syntax (name := qedCheckUrlValTerm) "qedCheckUrlVal%" str term:max : term
syntax (name := qedStyleAttrTerm) "qedStyleAttr%" term:max : term
syntax (name := qedStyleAttrsTerm) "qedStyleAttrs%" term:max : term
end Qed.Jsx

namespace Qed.Verify.Core
syntax (name := qedWithFreshHeartbeatsTac) "qedWithFreshHeartbeats" tacticSeq : tactic
syntax (name := qedNonlinearCloseTac) "qedNonlinearClose" : tactic
syntax (name := qedCloseGroundTac) "qedCloseGround" : tactic
syntax (name := qedCloseGroundKernelTac) "qedCloseGroundKernel" : tactic
syntax (name := qedCloseServerExampleTac) "qedCloseServerExample" : tactic
syntax (name := qedDiagnoseServerExampleTac) "qedDiagnoseServerExample" : tactic
syntax (name := qedUnfoldPresentTac) "qedUnfoldPresent" "[" term,* "]" : tactic
syntax (name := qedFastCloseTac) "qedFastClose" : tactic
syntax (name := qedAutoCloseTac) "qedAutoClose" : tactic
syntax (name := qedProveFieldTac) "qedProveField" (ident)? : tactic
end Qed.Verify.Core

namespace Qed.Server.Db
syntax (name := qedDbProveTac) "qedDbProve" "[" ident,* "]" str str str : tactic
end Qed.Server.Db

namespace Qed.Server
syntax (name := qedServerMainCmd) "qedServerMain " ident : command
syntax (name := qedServerMainDevCmd) "qedServerMainDev " ident : command
syntax (name := srvEnsureUnitStx) "srvEnsureUnit(" term ")" : term
syntax (name := srvRejectErrStx)  "srvRejectUnhandledErr(" term ")" : term
syntax (name := srvAwaitPlainStx) "srvAwaitPlain(" term ")" : term
syntax (name := srvLocalPlainStx) "srvLocalPlain(" term ")" : term
syntax (name := srvAutoFieldStx) "srvAutoField(" term ")" : term
syntax (name := srvAutoEmitStx)  "srvAutoEmit(" term ")" : term
syntax (name := srvTypedAsStx)   "srvTypedAs(" term ", " term ")" : term
syntax (name := srvGetElemStx)   "srvGetElem(" term ", " term ")" : term
syntax (name := srvSetElemStx)   "srvSetElem(" term ", " term ", " term ")" : term
syntax (name := qedSrvProveStepTac) "qedSrvProveStep " "[" ident,* "]" str str : tactic
syntax (name := qedSrvPrepStepTac) "qedSrvPrepStep " "[" ident,* "]" : tactic
syntax (name := qedSrvProveAsyncTac) "qedSrvProveAsync " ident "[" ident,* "]" str str : tactic
syntax (name := qedSrvProveAsyncEnsuresTac) "qedSrvProveAsyncEnsures " ident "[" ident,* "]" str str : tactic
syntax (name := qedSrvPrepAsyncEnsuresTac) "qedSrvPrepAsyncEnsures " ident "[" ident,* "]" : tactic
syntax (name := qedSrvProveEffSpecTac) "qedSrvProveEffSpec " ident "[" ident,* "]" str str : tactic
syntax (name := qedSrvPrepEffSpecTac) "qedSrvPrepEffSpec " ident "[" ident,* "]" : tactic
syntax (name := qedSrvProveSafeIOTac) "qedSrvProveSafeIO " ident : tactic
syntax (name := qedProveRpcReqTac) "qedProveRpcReq" : tactic
end Qed.Server

end
