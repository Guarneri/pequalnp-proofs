import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_gct_137 : (∃ S : Finset ℝ, 4 ≤ S.card ∧ ∀ x ∈ S, 0 < x ∧ x < 1 ∧ 200 * x ^ 14 - 200 * x ^ 13 + 25 * x ^ 2 - 25 * x + 6 = 0) := by
  set f : ℝ → ℝ := fun x => 200 * x ^ 14 - 200 * x ^ 13 + 25 * x ^ 2 - 25 * x + 6 with hf
  have hc : Continuous f := by
    simp only [hf]; fun_prop
  have h0 : f 0 > 0 := by simp [hf]
  have h1 : f (1/2) < 0 := by simp only [hf]; norm_num
  have h2 : f (7/10) > 0 := by simp only [hf]; norm_num
  have h3 : f (9/10) < 0 := by simp only [hf]; norm_num
  have h4 : f 1 > 0 := by simp only [hf]; norm_num
  obtain ⟨r1, hr1, e1⟩ := intermediate_value_Ioo' (show (0:ℝ) ≤ 1/2 by norm_num) hc.continuousOn ⟨h1, h0⟩
  obtain ⟨r2, hr2, e2⟩ := intermediate_value_Ioo (show (1/2:ℝ) ≤ 7/10 by norm_num) hc.continuousOn ⟨h1, h2⟩
  obtain ⟨r3, hr3, e3⟩ := intermediate_value_Ioo' (show (7/10:ℝ) ≤ 9/10 by norm_num) hc.continuousOn ⟨h3, h2⟩
  obtain ⟨r4, hr4, e4⟩ := intermediate_value_Ioo (show (9/10:ℝ) ≤ 1 by norm_num) hc.continuousOn ⟨h3, h4⟩
  simp only [Set.mem_Ioo] at hr1 hr2 hr3 hr4
  have n12 : r1 ≠ r2 := by intro h; linarith [hr1.2, hr2.1]
  have n13 : r1 ≠ r3 := by intro h; linarith [hr1.2, hr3.1]
  have n14 : r1 ≠ r4 := by intro h; linarith [hr1.2, hr4.1]
  have n23 : r2 ≠ r3 := by intro h; linarith [hr2.2, hr3.1]
  have n24 : r2 ≠ r4 := by intro h; linarith [hr2.2, hr4.1]
  have n34 : r3 ≠ r4 := by intro h; linarith [hr3.2, hr4.1]
  refine ⟨{r1, r2, r3, r4}, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [n12, n13, n14]),
      Finset.card_insert_of_notMem (by simp [n23, n24]),
      Finset.card_insert_of_notMem (by simp [n34]), Finset.card_singleton]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨by linarith [hr1.1], by linarith [hr1.2], e1⟩
    · exact ⟨by linarith [hr2.1], by linarith [hr2.2], e2⟩
    · exact ⟨by linarith [hr3.1], by linarith [hr3.2], e3⟩
    · exact ⟨by linarith [hr4.1], by linarith [hr4.2], e4⟩
