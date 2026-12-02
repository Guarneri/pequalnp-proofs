import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_gct_166 : (∀ (d q : ℕ) (g : Fin q → MvPolynomial (Fin d) ℂ), 1 ≤ q → (∀ j, MvPolynomial.constantCoeff (g j) = 1) → ∑ j, g j = MvPolynomial.C (q : ℂ) → ∃ s : Finset (MvPolynomial (Fin d) ℂ), Ideal.span (s : Set (MvPolynomial (Fin d) ℂ)) = Ideal.span (Set.range fun j => g j - 1) ∧ s.card + 1 ≤ Module.finrank ℂ (Submodule.span ℂ (Set.range g))) := by
  intro d q g hq h1 hsum
  set V : Submodule ℂ (MvPolynomial (Fin d) ℂ) := Submodule.span ℂ (Set.range g) with hV
  set W : Submodule ℂ (MvPolynomial (Fin d) ℂ) := Submodule.span ℂ (Set.range fun j => g j - 1) with hW
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hone : (1 : (MvPolynomial (Fin d) ℂ)) ∈ V := by
    have h : (1 : (MvPolynomial (Fin d) ℂ)) = (q : ℂ)⁻¹ • ∑ j, g j := by
      rw [hsum, MvPolynomial.smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ hq0, map_one]
    rw [h]
    exact V.smul_mem _ (V.sum_mem (fun j _ => Submodule.subset_span ⟨j, rfl⟩))
  have hWV : W ≤ V := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact V.sub_mem (Submodule.subset_span ⟨j, rfl⟩) hone
  have hkey : ∀ x ∈ W, MvPolynomial.constantCoeff x = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      simp [h1 j]
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul c a _ ha => simp [MvPolynomial.smul_eq_C_mul, ha]
  have hnot : (1 : (MvPolynomial (Fin d) ℂ)) ∉ W := by
    intro h
    have := hkey 1 h
    simp at this
  have hlt : W < V := lt_of_le_of_ne hWV (fun h => hnot (h ▸ hone))
  have hfinV : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ (Set.finite_range g)
  have hfinW : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hrank : Module.finrank ℂ W < Module.finrank ℂ V := Submodule.finrank_lt_finrank_of_lt hlt
  let b := Module.finBasis ℂ W
  have hWI : ∀ x ∈ W, x ∈ Ideal.span (Set.range fun j => g j - 1) := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Ideal.subset_span hy
    | zero => exact Ideal.zero_mem _
    | add a b _ _ ha hb => exact Ideal.add_mem _ ha hb
    | smul c a _ ha =>
      rw [MvPolynomial.smul_eq_C_mul]
      exact Ideal.mul_mem_left _ _ ha
  refine ⟨Finset.univ.image (fun i => ((b i : W) : (MvPolynomial (Fin d) ℂ))), ?_, ?_⟩
  · apply le_antisymm
    · refine Ideal.span_le.mpr ?_
      intro x hx
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
      obtain ⟨i, rfl⟩ := hx
      exact hWI _ (b i).2
    · refine Ideal.span_le.mpr ?_
      rintro _ ⟨j, rfl⟩
      have hjW : g j - 1 ∈ W := Submodule.subset_span ⟨j, rfl⟩
      have hrep := congrArg Subtype.val (b.sum_repr ⟨g j - 1, hjW⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at hrep
      beta_reduce
      rw [← hrep]
      refine Ideal.sum_mem _ (fun i _ => ?_)
      rw [MvPolynomial.smul_eq_C_mul]
      refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
      simp
  · have h1 : (Finset.univ.image (fun i => ((b i : W) : (MvPolynomial (Fin d) ℂ)))).card ≤ Module.finrank ℂ W := by
      calc _ ≤ (Finset.univ : Finset (Fin (Module.finrank ℂ W))).card := Finset.card_image_le
        _ = _ := by simp
    omega
