import VjlCheck

open Lean VjlCheck

private def library : NameSet := (({} : NameSet).insert `Vjl).insert `Vjl.Model.IR

#guard allowedImport `Gen.Double library `Vjl.Model.IR
#guard allowedImport `Gen.Double library `Gen.Double
#guard allowedImport `Gen.Double library `Mathlib.Data.Real.Basic
#guard !allowedImport `Gen.Double library `Vjl.Model.Archived
#guard !allowedImport `Gen.Double library `Gen.Other
