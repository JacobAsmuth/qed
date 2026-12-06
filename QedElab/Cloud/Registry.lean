module
public import Qed.Cloud.Gcp
public import Lean.EnvExtension

public section

namespace Qed.Cloud

structure DeployInfo where
  (deployName specConst : Lean.Name) (spec : DeploySpec)
deriving Inhabited

initialize deployRegistry : Lean.SimplePersistentEnvExtension DeployInfo (Lean.NameMap DeployInfo) ←
  Lean.registerSimplePersistentEnvExtension {
    name := `Qed.Cloud.deployRegistry
    addImportedFn := fun arrs => arrs.foldl (fun acc arr => arr.foldl (fun m i => m.insert i.deployName i) acc) {}
    addEntryFn := fun m i => m.insert i.deployName i
  }

end Qed.Cloud

end
