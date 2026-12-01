import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_4864 : (¬ (let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 3, 5, 6, 9, 10, 13, 14, 17, 18, 19, 33, 34, 35, 49, 50, 77, 78, 92, 93, 94, 108, 109, 110, 113, 114, 117, 118, 121, 122, 124, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))
rel = hull 4 rel)) := by
  intro h
  have h2 := Finset.ext_iff.mp h (fun _ : Fin 7 => false)
  have hr : ¬ ((fun _ : Fin 7 => false) ∈ Finset.univ.filter (fun p : Fin 7 → Bool => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({1, 2, 3, 5, 6, 9, 10, 13, 14, 17, 18, 19, 33, 34, 35, 49, 50, 77, 78, 92, 93, 94, 108, 109, 110, 113, 114, 117, 118, 121, 122, 124, 125, 126} : Finset Nat) ↔ (1 : Nat) = 1))) := by
    decide +kernel
  apply hr
  apply h2.mpr
  rw [@Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun p => if (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 1 then 1 else if (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 2 then 1 else if (∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 3 then 3 else 0, ?_, ?_⟩
  · decide +kernel
  · intro i
    revert i
    decide +kernel
