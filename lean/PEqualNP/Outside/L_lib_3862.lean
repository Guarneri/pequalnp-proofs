import Mathlib
import PEqualNP.Defs

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_lib_3862 : (¬ (let rel : Finset (Fin 6 → Bool) :=
                                            Finset.univ.filter (fun p => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 7, 11, 12, 15, 18, 21, 25, 26, 30, 33, 37, 38, 42, 45, 48, 51, 52, 56, 60, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 6 → Bool) → (Fin 6 → Bool) → Prop := fun k R x => ∃ c : (Fin 6 → Bool) → ZMod k, (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 6 → Bool) → Finset (Fin 6 → Bool) := fun k R => @Finset.filter (Fin 6 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x)) Finset.univ
hull 3 rel = rel)) := by
  intro h
  have h2 := Finset.ext_iff.mp h (fun i : Fin 6 => decide (i = 2))
  have hr : ¬ ((fun i : Fin 6 => decide (i = 2)) ∈ Finset.univ.filter (fun p : Fin 6 → Bool => ((∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({0, 1, 2, 3, 7, 11, 12, 15, 18, 21, 25, 26, 30, 33, 37, 38, 42, 45, 48, 51, 52, 56, 60, 61, 62, 63} : Finset Nat) ↔ (1 : Nat) = 1))) := by
    decide +kernel
  apply hr
  apply h2.mp
  rw [@Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun p => if (∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 0 then 1 else if (∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 3 then 2 else if (∑ i : Fin 6, if p i = true then 2 ^ (i : Nat) else 0 : Nat) = 7 then 1 else 0, ?_, ?_⟩
  · decide +kernel
  · intro i
    revert i
    decide +kernel
