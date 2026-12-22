module
import all F7Cert
import Lean

/-! Axiom audit for the generated F7 certificates. Run by `f7-certificates/verify.sh`. -/

open Lean Elab Command

run_cmd do
  let foundations := #[``propext, ``Classical.choice, ``Quot.sound]
  let env ← getEnv
  let mut checked : Nat := 0
  for (name, _) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    let module := env.allImportedModuleNames[idx]!
    unless `Emergence |>.isPrefixOf module do
      unless `F7Cert |>.isPrefixOf module do continue
    for ax in ← collectAxioms name do
      unless foundations.contains ax do
        throwError "{name} depends on unapproved axiom {ax}"
    checked := checked + 1
  if checked == 0 then throwError "no project declarations audited"
  logInfo m!"Audited {checked} declarations in the imported Emergence and F7Cert modules."

example : ∀ n : Nat, 967008 ≤ n → Nonempty (Emergence.Counts.Cert Emergence.F7.L Emergence.F7.R
    Emergence.F7.alpha Emergence.F7.beta Emergence.F7.Full n) := F7Cert.all_scales_from_967008

#print axioms F7Cert.scale_4
#print axioms F7Cert.scale_894
#print axioms F7Cert.scale_966117
#print axioms F7Cert.all_scales_from_967008
#print axioms F7Cert.common_divisor_eq_one
