import Mathlib
import PEqualNP.Defs
import PEqualNP.Defs.MetaComplexity
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.Represents

namespace PEqualNP.Outside.V_meta_123735__k11

namespace Sup

open PEqualNP.CircuitLowerBounds

def C0 : Circuit := ⟨[⟨GateOp.or, [1,8]⟩, ⟨GateOp.or, [2,10]⟩, ⟨GateOp.or, [3,5]⟩, ⟨GateOp.or, [7,12]⟩, ⟨GateOp.or, [10,12]⟩, ⟨GateOp.not, [14]⟩, ⟨GateOp.and, [6,15]⟩, ⟨GateOp.and, [4,14]⟩, ⟨GateOp.or, [16,17]⟩, ⟨GateOp.and, [11,13]⟩, ⟨GateOp.or, [18,19]⟩], 20⟩

theorem m0 : PEqualNP.MetaComplexity.FanInTwo C0 := by
  simp [PEqualNP.MetaComplexity.FanInTwo, C0]

theorem r0 : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C0 := by
  decide

def fullM : ℕ := 2 ^ 25 - 1

def evalOpN (m : ℕ) : GateOp → List ℕ → ℕ
  | GateOp.and, l => l.foldr (· &&& ·) m
  | GateOp.or, l => l.foldr (· ||| ·) 0
  | GateOp.not, l => m ^^^ l.headD 0
  | _, _ => 0

def evW (m : ℕ) (gs : List Gate) (w : List ℕ) : List ℕ :=
  gs.foldl (fun ws g => ws ++ [evalOpN m g.op (g.inputs.map fun i => ws.getD i 0)]) w

def initW : List ℕ :=
  (List.range 5).map (fun r => (List.range 5).foldl (fun acc c => acc ||| (1 <<< (5 * r + c))) 0) ++
  (List.range 5).map (fun c => (List.range 5).foldl (fun acc r => acc ||| (1 <<< (5 * r + c))) 0)

def outM : ℕ := (evW fullM C0.gates initW).getD C0.output 0

theorem testBit_evalOpN {m p : ℕ} (hm : m.testBit p = true) (op : GateOp)
    (hop : op = GateOp.and ∨ op = GateOp.or ∨ op = GateOp.not) (l : List ℕ) :
    (evalOpN m op l).testBit p = op.eval (l.map fun x => x.testBit p) := by
  rcases hop with rfl | rfl | rfl
  · induction l with
    | nil => simpa [evalOpN, GateOp.eval] using hm
    | cons x xs ih => simp only [evalOpN, List.foldr_cons, Nat.testBit_and, GateOp.eval, List.map_cons, List.all_cons, id_eq] at ih ⊢; rw [ih]
  · induction l with
    | nil => simp [evalOpN, GateOp.eval]
    | cons x xs ih => simp only [evalOpN, List.foldr_cons, Nat.testBit_or, GateOp.eval, List.map_cons, List.any_cons, id_eq] at ih ⊢; rw [ih]
  · cases l with
    | nil => simpa [evalOpN, GateOp.eval] using hm
    | cons x xs => simp [evalOpN, GateOp.eval, Nat.testBit_xor, hm]

theorem getD_map_tb (p : ℕ) (w : List ℕ) (i : ℕ) :
    (w.map fun x => x.testBit p).getD i false = (w.getD i 0).testBit p := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[i]? <;> simp

theorem evW_map {m p : ℕ} (hm : m.testBit p = true) (gs : List Gate) (w : List ℕ)
    (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not) :
    (evW m gs w).map (fun x => x.testBit p) =
      gs.foldl (fun bs g => bs ++ [g.op.eval (g.inputs.map fun i => bs.getD i false)]) (w.map fun x => x.testBit p) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [evW, List.foldl_cons] at ih ⊢
    have h1 := ih (w ++ [evalOpN m g.op (g.inputs.map fun i => w.getD i 0)]) (fun g' hg' => hgs g' (List.mem_cons.2 (Or.inr hg')))
    have hg0 := hgs g (List.mem_cons.2 (Or.inl rfl))
    have hstep : (w ++ [evalOpN m g.op (g.inputs.map fun i => w.getD i 0)]).map (fun x => x.testBit p) =
        w.map (fun x => x.testBit p) ++ [g.op.eval (g.inputs.map fun i => (w.map fun x => x.testBit p).getD i false)] := by
      rw [List.map_append, List.map_cons, List.map_nil, testBit_evalOpN hm g.op hg0]
      congr 3; rw [List.map_map]; apply List.map_congr_left; intro i _; exact (getD_map_tb p w i).symm
    rw [← hstep]
    exact h1

theorem h_ops : ∀ g ∈ C0.gates, g.op = GateOp.and ∨ g.op = GateOp.or ∨ g.op = GateOp.not := by
  simp [C0]

set_option maxHeartbeats 0 in
theorem h_init : ∀ (u : Fin 5) (v : Fin 5), initW.map (fun x => x.testBit (5 * u.val + v.val)) = PEqualNP.Represents.oneEach u v := by
  decide +kernel

theorem eval_eq_outM (u : Fin 5) (v : Fin 5) : C0.eval (PEqualNP.Represents.oneEach u v) = outM.testBit (5 * u.val + v.val) := by
  have hp : 5 * u.val + v.val < 25 := by have := u.isLt; have := v.isLt; omega
  have hm : fullM.testBit (5 * u.val + v.val) = true := by simp only [fullM, Nat.testBit_two_pow_sub_one, decide_eq_true hp]
  have h1 := evW_map hm C0.gates initW h_ops
  have h2 := congrArg (fun l => l.getD C0.output false) h1
  rw [h_init u v, getD_map_tb] at h2
  simpa [Circuit.eval, Circuit.wires, outM] using h2.symm

end Sup

set_option maxHeartbeats 0 in
theorem sup_main : ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803810 (5 * i.val + j.val)) C := by
  refine ⟨PEqualNP.Outside.V_meta_123735__k11.Sup.C0, PEqualNP.Outside.V_meta_123735__k11.Sup.m0, PEqualNP.Outside.V_meta_123735__k11.Sup.r0, by decide, ?_⟩
  intro u v
  rw [PEqualNP.Outside.V_meta_123735__k11.Sup.eval_eq_outM u v]
  refine congrArg (fun x : ℕ => Nat.testBit x _) (by decide +kernel)

namespace Inf

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def bop (d : Bool) (a b : ℕ) : ℕ := if d then a ||| b else a &&& b

theorem bop_comm (d : Bool) (a b : ℕ) : bop d a b = bop d b a := by
  cases d <;> simp [bop, Nat.lor_comm, Nat.land_comm]

theorem bop_self (d : Bool) (a : ℕ) : bop d a a = a := by
  cases d <;> simp [bop]

theorem bop_bit (d : Bool) (a b i : ℕ) :
    (bop d a b).testBit i = if d then (a.testBit i || b.testBit i) else (a.testBit i && b.testBit i) := by
  cases d <;> simp [bop]

theorem disjoint_add_eq_xor (x y : ℕ) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          simp only [Nat.testBit_xor, Nat.testBit_zero]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;>
            simp [h1, h2, Nat.add_mod] at h0 ⊢
        simpa [Nat.testBit_zero] using hb
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;>
          simp [Nat.testBit_zero, h1, h2] at h0 <;> omega
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega

theorem and_sub_eq_xor (a b : ℕ) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega

theorem ex_testBit_ne_zero {n : ℕ} (hn : n ≠ 0) : ∃ i, n.testBit i = true := by
  by_contra h
  apply hn
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.zero_testBit]
  cases hbi : n.testBit i
  · rfl
  · exact absurd ⟨i, hbi⟩ h

theorem nat_beq_false {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, Nat.beq_eq]

theorem nat_blt_false {a b : ℕ} : Nat.blt a b = false ↔ ¬ (a < b) := by
  rw [← Bool.not_eq_true, Nat.blt_eq]

theorem nat_ble_false {a b : ℕ} : Nat.ble a b = false ↔ ¬ (a ≤ b) := by
  rw [← Bool.not_eq_true, Nat.ble_eq]

def Rch (m T : ℕ) (u : Bool) : ℕ → Set ℕ → Prop
  | 0, S => T ∈ S
  | q + 1, S => T ∈ S ∨ (u = true ∧ ∃ a ∈ S, Rch m T u q (insert (a ^^^ m) S)) ∨
      (∃ d a b, a ∈ S ∧ b ∈ S ∧ Rch m T u q (insert (bop d a b) S))

theorem Rch.fin {m T q : ℕ} {u : Bool} {S : Set ℕ} (h : T ∈ S) : Rch m T u q S := by
  cases q with
  | zero => unfold Rch; exact h
  | succ q => unfold Rch; exact Or.inl h

theorem Rch.neg {m T q : ℕ} {u : Bool} {S : Set ℕ} (hu : u = true) (a : ℕ) (ha : a ∈ S)
    (h : Rch m T u q (insert (a ^^^ m) S)) : Rch m T u (q + 1) S := by
  unfold Rch; exact Or.inr (Or.inl ⟨hu, a, ha, h⟩)

theorem Rch.two {m T q : ℕ} {u : Bool} {S : Set ℕ} (d : Bool) (a b : ℕ) (ha : a ∈ S) (hb : b ∈ S)
    (h : Rch m T u q (insert (bop d a b) S)) : Rch m T u (q + 1) S := by
  unfold Rch; exact Or.inr (Or.inr ⟨d, a, b, ha, hb, h⟩)

theorem Rch.rec' {m T : ℕ} {u : Bool} {M : ℕ → Set ℕ → Prop}
    (h0 : ∀ q S, T ∈ S → M q S)
    (h1 : ∀ q S a, u = true → a ∈ S → Rch m T u q (insert (a ^^^ m) S) → M q (insert (a ^^^ m) S) →
      M (q + 1) S)
    (h2 : ∀ q S d a b, a ∈ S → b ∈ S → Rch m T u q (insert (bop d a b) S) →
      M q (insert (bop d a b) S) → M (q + 1) S) :
    ∀ q S, Rch m T u q S → M q S := by
  intro q
  induction q with
  | zero => intro S h; unfold Rch at h; exact h0 0 S h
  | succ q ih =>
    intro S h
    unfold Rch at h
    rcases h with h | ⟨hu, a, ha, h⟩ | ⟨d, a, b, ha, hb, h⟩
    · exact h0 _ S h
    · exact h1 q S a hu ha h (ih _ h)
    · exact h2 q S d a b ha hb h (ih _ h)

theorem Rch.mono {m T q : ℕ} {u : Bool} {S : Set ℕ} (h : Rch m T u q S) :
    ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Rch m T u q' S' := by
  refine Rch.rec' (M := fun q S => ∀ {q' : ℕ} {S' : Set ℕ}, q ≤ q' → S ⊆ S' → Rch m T u q' S')
    ?_ ?_ ?_ q S h
  · intro q S hT q' S' _ hS; exact .fin (hS hT)
  · intro q S a hu ha _ ih q' S' hq hS
    cases q' with
    | zero => omega
    | succ r => exact .neg hu a (hS ha) (ih (by omega) (Set.insert_subset_insert hS))
  · intro q S d a b ha hb _ ih q' S' hq hS
    cases q' with
    | zero => omega
    | succ r => exact .two d a b (hS ha) (hS hb) (ih (by omega) (Set.insert_subset_insert hS))

def Fr (m T : ℕ) : ℕ → ℕ → Finset ℕ → Prop
  | 0, t, S => t = 0 ∧ S = {T}
  | k + 1, t, S => (∃ s a U, t = s + 1 ∧ S = insert a U ∧ Fr m T k s (insert (a ^^^ m) U)) ∨
      (∃ d a b U, a ≠ b ∧ S = insert a (insert b U) ∧ Fr m T k t (insert (bop d a b) U))

theorem Fr.last {m T : ℕ} : Fr m T 0 0 {T} := by
  unfold Fr; exact ⟨rfl, rfl⟩

theorem Fr.neg {m T k t : ℕ} {U : Finset ℕ} (a : ℕ) (h : Fr m T k t (insert (a ^^^ m) U)) :
    Fr m T (k + 1) (t + 1) (insert a U) := by
  unfold Fr; exact Or.inl ⟨t, a, U, rfl, rfl, h⟩

theorem Fr.two {m T k t : ℕ} {U : Finset ℕ} (d : Bool) (a b : ℕ) (hab : a ≠ b)
    (h : Fr m T k t (insert (bop d a b) U)) : Fr m T (k + 1) t (insert a (insert b U)) := by
  unfold Fr; exact Or.inr ⟨d, a, b, U, hab, rfl, h⟩

theorem Fr.rec' {m T : ℕ} {M : ℕ → ℕ → Finset ℕ → Prop}
    (h0 : M 0 0 {T})
    (h1 : ∀ k t U a, Fr m T k t (insert (a ^^^ m) U) → M k t (insert (a ^^^ m) U) →
      M (k + 1) (t + 1) (insert a U))
    (h2 : ∀ k t U d a b, a ≠ b → Fr m T k t (insert (bop d a b) U) → M k t (insert (bop d a b) U) →
      M (k + 1) t (insert a (insert b U))) :
    ∀ k t S, Fr m T k t S → M k t S := by
  intro k
  induction k with
  | zero => intro t S h; unfold Fr at h; obtain ⟨rfl, rfl⟩ := h; exact h0
  | succ k ih =>
    intro t S h
    unfold Fr at h
    rcases h with ⟨s, a, U, rfl, rfl, h⟩ | ⟨d, a, b, U, hab, rfl, h⟩
    · exact h1 k s U a h (ih _ _ h)
    · exact h2 k t U d a b hab h (ih _ _ h)

theorem Fr.rch {m T k t : ℕ} {u : Bool} {S : Finset ℕ} (h : Fr m T k t S) (hu : t = 0 ∨ u = true) :
    Rch m T u k (S : Set ℕ) := by
  refine Fr.rec' (M := fun k t S => (t = 0 ∨ u = true) → Rch m T u k (S : Set ℕ)) ?_ ?_ ?_ k t S h hu
  · intro _; exact .fin (by simp)
  · intro k t U a _ ih hu
    have hu' : u = true := hu.resolve_left (Nat.succ_ne_zero t)
    refine .neg hu' a (by simp) ((ih (Or.inr hu')).mono le_rfl ?_)
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx ⊢
    tauto
  · intro k t U d a b _ _ ih hu
    refine .two d a b (by simp) (by simp) ((ih hu).mono le_rfl ?_)
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx ⊢
    tauto

theorem Rch.fr {m T q : ℕ} {u : Bool} {S : Set ℕ} (h : Rch m T u q S) :
    ∃ k ≤ q, ∃ t, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Fr m T k t S0 ∧ (t = 0 ∨ u = true) := by
  refine Rch.rec' (M := fun q S => ∃ k ≤ q, ∃ t, ∃ S0 : Finset ℕ, (S0 : Set ℕ) ⊆ S ∧ Fr m T k t S0 ∧
    (t = 0 ∨ u = true)) ?_ ?_ ?_ q S h
  · intro q S h
    exact ⟨0, Nat.zero_le _, 0, {T}, by simpa using h, .last, Or.inl rfl⟩
  · intro q S a hu ha _ ih
    obtain ⟨k, hk, t, S1, hS1, hF, _⟩ := ih
    by_cases hv : a ^^^ m ∈ S1
    · refine ⟨k + 1, by omega, t + 1, insert a (S1.erase (a ^^^ m)), ?_,
        .neg a (by rwa [Finset.insert_erase hv]), Or.inr hu⟩
      intro x hx
      simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
        Finset.mem_coe, Set.mem_singleton_iff] at hx
      rcases hx with rfl | ⟨h1, h2⟩
      · exact ha
      · have h3 := hS1 h1
        simp only [Set.mem_insert_iff] at h3
        tauto
    · refine ⟨k, by omega, t, S1, ?_, hF, Or.inr hu⟩
      intro x hx
      have h3 := hS1 hx
      simp only [Set.mem_insert_iff] at h3
      rcases h3 with rfl | h3
      · exact absurd hx hv
      · exact h3
  · intro q S d a b ha hb _ ih
    obtain ⟨k, hk, t, S1, hS1, hF, htu⟩ := ih
    by_cases hv : bop d a b ∈ S1
    · by_cases hab : a = b
      · subst hab
        refine ⟨k, by omega, t, S1, ?_, hF, htu⟩
        intro x hx
        have h3 := hS1 hx
        rw [bop_self] at h3
        simp only [Set.mem_insert_iff] at h3
        rcases h3 with rfl | h3
        · exact ha
        · exact h3
      · refine ⟨k + 1, by omega, t, insert a (insert b (S1.erase (bop d a b))), ?_,
          .two d a b hab (by rwa [Finset.insert_erase hv]), htu⟩
        intro x hx
        simp only [Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff, Set.mem_sdiff,
          Finset.mem_coe, Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl | ⟨h1, h2⟩
        · exact ha
        · exact hb
        · have h3 := hS1 h1
          simp only [Set.mem_insert_iff] at h3
          tauto
    · refine ⟨k, by omega, t, S1, ?_, hF, htu⟩
      intro x hx
      have h3 := hS1 hx
      simp only [Set.mem_insert_iff] at h3
      rcases h3 with rfl | h3
      · exact absurd hx hv
      · exact h3

def Cl (m : ℕ) (S : Finset ℕ) : Set ℕ := {x | x ∈ S ∨ x = 0 ∨ x = m}

theorem mem_Cl {m x : ℕ} {S : Finset ℕ} : x ∈ Cl m S ↔ x ∈ S ∨ x = 0 ∨ x = m := Iff.rfl

theorem fresh_neg {m T k t a : ℕ} {u : Bool} {U : Finset ℕ} (hu : u = true)
    (hm : ∀ q < k + 1, ¬ Rch m T u q (Cl m (insert a U))) (hF : Fr m T k t (insert (a ^^^ m) U)) :
    a ^^^ m ∉ Cl m (insert a U) ∧ ∀ q < k, ¬ Rch m T u q (Cl m (insert (a ^^^ m) U)) := by
  constructor
  · intro hv
    refine hm k (by omega) ((hF.rch (Or.inr hu)).mono le_rfl ?_)
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
    rcases hx with rfl | hx
    · exact hv
    · exact Or.inl (Finset.mem_insert_of_mem hx)
  · intro q hq hr
    refine hm (q + 1) (by omega) (.neg hu a (Or.inl (Finset.mem_insert_self a U)) (hr.mono le_rfl ?_))
    intro x hx
    simp only [mem_Cl, Finset.mem_insert] at hx
    simp only [Set.mem_insert_iff, mem_Cl, Finset.mem_insert]
    tauto

theorem fresh_two {m T k t a b : ℕ} {u : Bool} {d : Bool} {U : Finset ℕ} (htu : t = 0 ∨ u = true)
    (hm : ∀ q < k + 1, ¬ Rch m T u q (Cl m (insert a (insert b U))))
    (hF : Fr m T k t (insert (bop d a b) U)) :
    bop d a b ∉ Cl m (insert a (insert b U)) ∧ ∀ q < k, ¬ Rch m T u q (Cl m (insert (bop d a b) U)) := by
  constructor
  · intro hv
    refine hm k (by omega) ((hF.rch htu).mono le_rfl ?_)
    intro x hx
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
    rcases hx with rfl | hx
    · exact hv
    · exact Or.inl (by simp [hx])
  · intro q hq hr
    refine hm (q + 1) (by omega) (.two d a b (Or.inl (by simp)) (Or.inl (by simp)) (hr.mono le_rfl ?_))
    intro x hx
    simp only [mem_Cl, Finset.mem_insert] at hx
    simp only [Set.mem_insert_iff, mem_Cl, Finset.mem_insert]
    tauto

theorem fr_size {m T : ℕ} {u : Bool} : ∀ {k t : ℕ} {S : Finset ℕ}, (t = 0 ∨ u = true) → Fr m T k t S →
    (∀ q < k, ¬ Rch m T u q (Cl m S)) → S.card + t ≤ k + 1 := by
  intro k t S htu h
  refine Fr.rec' (M := fun k t S => (t = 0 ∨ u = true) → (∀ q < k, ¬ Rch m T u q (Cl m S)) →
    S.card + t ≤ k + 1) ?_ ?_ ?_ k t S h htu
  · intro _ _; simp
  · intro k t U a hF ih htu hm
    have hu : u = true := htu.resolve_left (Nat.succ_ne_zero t)
    obtain ⟨hv, hm'⟩ := fresh_neg hu hm hF
    have h1 := ih (Or.inr hu) hm'
    have hvU : a ^^^ m ∉ U := fun h => hv (Or.inl (Finset.mem_insert_of_mem h))
    rw [Finset.card_insert_of_notMem hvU] at h1
    have h2 := Finset.card_insert_le a U
    omega
  · intro k t U d a b _ hF ih htu hm
    obtain ⟨hv, hm'⟩ := fresh_two htu hm hF
    have h1 := ih htu hm'
    have hvU : bop d a b ∉ U := fun h => hv (Or.inl (by simp [h]))
    rw [Finset.card_insert_of_notMem hvU] at h1
    have h2 := Finset.card_insert_le a (insert b U)
    have h3 := Finset.card_insert_le b U
    omega

theorem fr_t {m T k t : ℕ} {S : Finset ℕ} (h : Fr m T k t S) : t ≤ k := by
  refine Fr.rec' (M := fun k t _ => t ≤ k) (le_refl 0) ?_ ?_ k t S h
  · intro k t U a _ ih; omega
  · intro k t U d a b _ _ ih; omega

def accZ (p : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | w :: l, acc => if Nat.beq acc 0 then 0 else accZ p l (if w.testBit p then acc &&& w else acc)

def covS (ones : List ℕ) (zers _m : ℕ) (l : List ℕ) : Bool :=
  ones.all fun p => Nat.beq (accZ p l zers) 0

theorem accZ_zero {p q : ℕ} : ∀ (l : List ℕ) (acc : ℕ), acc.testBit q = false →
    (accZ p l acc).testBit q = false
  | [], acc, h => h
  | w :: l, acc, h => by
    simp only [accZ, Nat.beq_eq]
    split_ifs with h0 hp
    · simp
    · exact accZ_zero l _ (by simp [Nat.testBit_and, h])
    · exact accZ_zero l _ h

theorem accZ_false {p q : ℕ} : ∀ (l : List ℕ) (acc : ℕ),
    (∃ w ∈ l, w.testBit p = true ∧ w.testBit q = false) → (accZ p l acc).testBit q = false
  | [], _, ⟨_, h, _⟩ => by simp at h
  | w :: l, acc, ⟨u, hu, hp, hq⟩ => by
    by_cases h0 : acc = 0
    · simp [accZ, h0]
    · simp only [accZ, Nat.beq_eq, h0, ite_false]
      rcases List.mem_cons.1 hu with rfl | hu
      · simp only [hp, ite_true]
        exact accZ_zero l _ (by simp [Nat.testBit_and, hq])
      · exact accZ_false l _ ⟨u, hu, hp, hq⟩

theorem covS_ok {ones : List ℕ} {zers m : ℕ} {l : List ℕ}
    (h : ∀ p ∈ ones, ∀ q, zers.testBit q = true → ∃ w ∈ l, w.testBit p = true ∧ w.testBit q = false) :
    covS ones zers m l = true := by
  rw [covS, List.all_eq_true]
  intro p hp
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq
  intro q
  simp only [Nat.zero_testBit]
  by_cases hq : zers.testBit q = true
  · exact accZ_false l zers (h p hp q hq)
  · simp only [Bool.not_eq_true] at hq
    exact accZ_zero l zers hq

def covM : List ℕ → ℕ → ℕ → Bool
  | [], o, t0 => Nat.beq o 0 || Nat.beq t0 0
  | w :: l, o, t0 =>
    if Nat.beq o 0 || Nat.beq t0 0 then true
    else
      let ow := o &&& w
      covM l ow (t0 &&& w) && covM l (o - ow) t0

theorem covM_ok : ∀ (l : List ℕ) (o t0 : ℕ),
    (∀ p q, o.testBit p = true → t0.testBit q = true →
      ∃ w ∈ l, w.testBit p = true ∧ w.testBit q = false) →
    covM l o t0 = true
  | [], o, t0, h => by
    unfold covM
    by_cases ho : o = 0
    · simp [Nat.beq_eq, ho]
    · by_cases ht : t0 = 0
      · simp [Nat.beq_eq, ht]
      · obtain ⟨p, hp⟩ := ex_testBit_ne_zero ho
        obtain ⟨q, hq⟩ := ex_testBit_ne_zero ht
        obtain ⟨w, hw, _⟩ := h p q hp hq
        simp at hw
  | w :: l, o, t0, h => by
    unfold covM
    by_cases h0 : (Nat.beq o 0 || Nat.beq t0 0) = true
    · simp [h0]
    · have h0f : (Nat.beq o 0 || Nat.beq t0 0) = false := Bool.eq_false_iff.2 h0
      simp only [h0f, Bool.false_eq_true, ite_false, Bool.and_eq_true]
      constructor
      · refine covM_ok l (o &&& w) (t0 &&& w) ?_
        intro p q hp hq
        simp only [Nat.testBit_and, Bool.and_eq_true] at hp hq
        obtain ⟨w', hw', hwp, hwq⟩ := h p q hp.1 hq.1
        rcases List.mem_cons.1 hw' with rfl | hw'
        · rw [hq.2] at hwq; exact Bool.noConfusion hwq
        · exact ⟨w', hw', hwp, hwq⟩
      · rw [Nat.and_comm o w, and_sub_eq_xor w o]
        refine covM_ok l ((w &&& o) ^^^ o) t0 ?_
        intro p q hp hq
        simp only [Nat.testBit_xor, Nat.testBit_and] at hp
        have hop : o.testBit p = true := by revert hp; cases w.testBit p <;> cases o.testBit p <;> decide
        have hwp : w.testBit p = false := by revert hp; cases w.testBit p <;> cases o.testBit p <;> decide
        obtain ⟨w', hw', hwp', hwq⟩ := h p q hop hq
        rcases List.mem_cons.1 hw' with rfl | hw'
        · rw [hwp] at hwp'; exact Bool.noConfusion hwp'
        · exact ⟨w', hw', hwp', hwq⟩

theorem fr_covM {m T zers : ℕ}
    (hT0 : ∀ q, zers.testBit q = true → T.testBit q = false) :
    ∀ {k : ℕ} {S : Finset ℕ}, Fr m T k 0 S → ∀ p q, T.testBit p = true → zers.testBit q = true →
      ∃ w ∈ S, w.testBit p = true ∧ w.testBit q = false := by
  intro k S h
  refine Fr.rec' (M := fun k t S => t = 0 → ∀ p q, T.testBit p = true → zers.testBit q = true →
      ∃ w ∈ S, w.testBit p = true ∧ w.testBit q = false) ?_ ?_ ?_ k 0 S h rfl
  · intro _ p q hp hq
    exact ⟨T, Finset.mem_singleton_self T, hp, hT0 q hq⟩
  · intro _ t _ _ _ _ ht
    exact absurd ht (Nat.succ_ne_zero t)
  · intro k t U d a b _ _ ih ht p q hp hq
    obtain ⟨w, hw, hwp, hwq⟩ := ih ht p q hp hq
    rcases Finset.mem_insert.1 hw with rfl | hw
    · by_cases hap : a.testBit p = true
      · by_cases haq : a.testBit q = false
        · exact ⟨a, by simp, hap, haq⟩
        · refine ⟨b, by simp, ?_, ?_⟩
          · cases d <;> simp only [bop_bit, Bool.false_eq_true, ite_false, ite_true] at hwp hwq <;>
              cases ha : a.testBit p <;> cases hq1 : a.testBit q <;> cases hb : b.testBit p <;>
              cases hq2 : b.testBit q <;> simp_all
          · cases d <;> simp only [bop_bit, Bool.false_eq_true, ite_false, ite_true] at hwp hwq <;>
              cases ha : a.testBit p <;> cases hq1 : a.testBit q <;> cases hb : b.testBit p <;>
              cases hq2 : b.testBit q <;> simp_all
      · refine ⟨b, by simp, ?_, ?_⟩
        · cases d <;> simp only [bop_bit, Bool.false_eq_true, ite_false, ite_true] at hwp hwq <;>
            cases ha : a.testBit p <;> cases hq1 : a.testBit q <;> cases hb : b.testBit p <;>
            cases hq2 : b.testBit q <;> simp_all
        · cases d <;> simp only [bop_bit, Bool.false_eq_true, ite_false, ite_true] at hwp hwq <;>
            cases ha : a.testBit p <;> cases hq1 : a.testBit q <;> cases hb : b.testBit p <;>
            cases hq2 : b.testBit q <;> simp_all
    · exact ⟨w, by simp [hw], hwp, hwq⟩

theorem fr_covS {m T zers : ℕ} {ones : List ℕ}
    (hT1 : ∀ p ∈ ones, T.testBit p = true)
    (hT0 : ∀ q, zers.testBit q = true → T.testBit q = false) :
    ∀ {k : ℕ} {S : Finset ℕ}, Fr m T k 0 S → ∀ p ∈ ones, ∀ q, zers.testBit q = true →
      ∃ w ∈ S, w.testBit p = true ∧ w.testBit q = false := by
  intro k S h
  refine Fr.rec' (M := fun k t S => t = 0 → ∀ p ∈ ones, ∀ q, zers.testBit q = true →
      ∃ w ∈ S, w.testBit p = true ∧ w.testBit q = false) ?_ ?_ ?_ k 0 S h rfl
  · intro _ p hp q hq
    exact ⟨T, Finset.mem_singleton_self T, hT1 p hp, hT0 q hq⟩
  · intro _ t _ _ _ _ ht
    exact absurd ht (Nat.succ_ne_zero t)
  · intro k t U d a b _ _ ih ht p hp q hq
    obtain ⟨w, hw, hwp, hwq⟩ := ih ht p hp q hq
    rcases Finset.mem_insert.1 hw with rfl | hw
    · by_cases hap : a.testBit p = true
      · by_cases haq : a.testBit q = false
        · exact ⟨a, by simp, hap, haq⟩
        · refine ⟨b, by simp, ?_, ?_⟩
          · cases d <;> simp only [bop_bit, Bool.false_eq_true, ite_false, ite_true] at hwp hwq <;>
              cases ha : a.testBit p <;> cases hq1 : a.testBit q <;> cases hb : b.testBit p <;>
              cases hq2 : b.testBit q <;> simp_all
          · cases d <;> simp only [bop_bit, Bool.false_eq_true, ite_false, ite_true] at hwp hwq <;>
              cases ha : a.testBit p <;> cases hq1 : a.testBit q <;> cases hb : b.testBit p <;>
              cases hq2 : b.testBit q <;> simp_all
      · refine ⟨b, by simp, ?_, ?_⟩
        · cases d <;> simp only [bop_bit, Bool.false_eq_true, ite_false, ite_true] at hwp hwq <;>
            cases ha : a.testBit p <;> cases hq1 : a.testBit q <;> cases hb : b.testBit p <;>
            cases hq2 : b.testBit q <;> simp_all
        · cases d <;> simp only [bop_bit, Bool.false_eq_true, ite_false, ite_true] at hwp hwq <;>
            cases ha : a.testBit p <;> cases hq1 : a.testBit q <;> cases hb : b.testBit p <;>
            cases hq2 : b.testBit q <;> simp_all
    · exact ⟨w, by simp [hw], hwp, hwq⟩

def accSep (p : ℕ) : List (ℕ × ℕ) → ℕ → ℕ
  | [], acc => acc
  | (w, wn) :: l, acc => if acc = 0 then 0 else accSep p l (acc &&& (if w.testBit p then w else wn))

def accSepF (bp m : ℕ) : List ℕ → ℕ → ℕ
  | [], acc => acc
  | w :: l, acc =>
    if Nat.beq acc 0 then 0
    else accSepF bp m l (acc &&& (if Nat.beq (w &&& bp) 0 then w ^^^ m else w))

theorem and_one_shl_beq_zero (x p : ℕ) : Nat.beq (x &&& (2 ^ p)) 0 = !(x.testBit p) := by
  by_cases hxp : x.testBit p = true
  · rw [hxp]; simp only [Bool.not_true]
    rw [nat_beq_false]
    intro h
    have hb := congrArg (fun t => t.testBit p) h
    simp only [Nat.testBit_and, Nat.testBit_two_pow, beq_self_eq_true, hxp, Bool.and_true,
      Nat.zero_testBit] at hb
    exact Bool.false_ne_true hb.symm
  · have hxpf : x.testBit p = false := Bool.eq_false_iff.2 hxp
    rw [hxpf]; simp only [Bool.not_false]
    rw [Nat.beq_eq]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hi : p = i
    · subst hi; simp [hxpf]
    · simp [hi]

theorem accSepF_eq (p m : ℕ) : ∀ (l : List ℕ) (acc : ℕ),
    accSepF (2 ^ p) m l acc = accSep p (l.map fun w => (w, w ^^^ m)) acc
  | [], acc => by simp [accSepF, accSep]
  | w :: l, acc => by
    simp only [List.map_cons, accSepF, accSep]
    by_cases h0 : acc = 0
    · simp [Nat.beq_eq, h0]
    · have h0b : Nat.beq acc 0 = false := nat_beq_false.2 h0
      simp only [h0b, Bool.false_eq_true, ite_false, h0]
      rw [and_one_shl_beq_zero w p]
      cases hw : w.testBit p <;> simp [accSepF_eq p m l]

def sepS (ones : List ℕ) (zers m : ℕ) (l : List ℕ) : Bool :=
  ones.all fun p => Nat.beq (accSepF (2 ^ p) m l zers) 0

theorem accSep_zero {p q : ℕ} : ∀ (l : List (ℕ × ℕ)) (acc : ℕ), acc.testBit q = false →
    (accSep p l acc).testBit q = false
  | [], acc, h => h
  | (w, wn) :: l, acc, h => by
    simp only [accSep]
    split_ifs with h0 hp
    · simp
    · exact accSep_zero l _ (by simp [Nat.testBit_and, h])
    · exact accSep_zero l _ (by simp [Nat.testBit_and, h])

theorem accSep_false {p q m : ℕ} (hmq : m.testBit q = true) : ∀ (l : List ℕ) (acc : ℕ),
    (∃ w ∈ l, w.testBit p ≠ w.testBit q) →
    (accSep p (l.map fun w => (w, w ^^^ m)) acc).testBit q = false
  | [], _, ⟨_, h, _⟩ => by simp at h
  | w :: l, acc, ⟨u, hu, hne⟩ => by
    by_cases h0 : acc = 0
    · simp [accSep, h0]
    · simp only [List.map_cons, accSep, h0, ite_false]
      rcases List.mem_cons.1 hu with h | hu
      · rw [h] at hne
        by_cases hp : w.testBit p = true
        · have hq : w.testBit q = false := by cases hq' : w.testBit q <;> simp_all
          simp only [hp, ite_true]
          exact accSep_zero (l.map fun w => (w, w ^^^ m)) _ (by simp [Nat.testBit_and, hq])
        · have hnp : w.testBit p = false := Bool.eq_false_iff.2 hp
          have hq : w.testBit q = true := by cases hq' : w.testBit q <;> simp_all
          simp only [hnp, Bool.false_eq_true, ite_false]
          exact accSep_zero (l.map fun w => (w, w ^^^ m)) _ (by simp [Nat.testBit_and, Nat.testBit_xor, hq, hmq])
      · exact accSep_false hmq l _ ⟨u, hu, hne⟩

theorem sepS_ok {ones : List ℕ} {zers m : ℕ} {l : List ℕ}
    (hm0 : ∀ q, zers.testBit q = true → m.testBit q = true)
    (h : ∀ p ∈ ones, ∀ q, zers.testBit q = true → ∃ w ∈ l, w.testBit p ≠ w.testBit q) :
    sepS ones zers m l = true := by
  rw [sepS, List.all_eq_true]
  intro p hp
  rw [Nat.beq_eq, accSepF_eq]
  apply Nat.eq_of_testBit_eq
  intro q
  simp only [Nat.zero_testBit]
  by_cases hq : zers.testBit q = true
  · exact accSep_false (hm0 q hq) l zers (h p hp q hq)
  · simp only [Bool.not_eq_true] at hq
    exact accSep_zero (l.map fun w => (w, w ^^^ m)) zers hq

theorem fr_sepS {m T zers : ℕ} {ones : List ℕ}
    (hT1 : ∀ p ∈ ones, T.testBit p = true)
    (hT0 : ∀ q, zers.testBit q = true → T.testBit q = false)
    (hm1 : ∀ p ∈ ones, m.testBit p = true)
    (hm0 : ∀ q, zers.testBit q = true → m.testBit q = true) :
    ∀ {k t : ℕ} {S : Finset ℕ}, Fr m T k t S → ∀ p ∈ ones, ∀ q, zers.testBit q = true →
      ∃ w ∈ S, w.testBit p ≠ w.testBit q := by
  intro k t S h
  refine Fr.rec' (M := fun k t S => ∀ p ∈ ones, ∀ q, zers.testBit q = true →
      ∃ w ∈ S, w.testBit p ≠ w.testBit q) ?_ ?_ ?_ k t S h
  · intro p hp q hq
    exact ⟨T, Finset.mem_singleton_self T, by simp [hT1 p hp, hT0 q hq]⟩
  · intro k t U a _ ih p hp q hq
    obtain ⟨w, hw, hne⟩ := ih p hp q hq
    rcases Finset.mem_insert.1 hw with rfl | hw
    · refine ⟨a, by simp, ?_⟩
      simp only [Nat.testBit_xor, hm1 p hp, hm0 q hq] at hne
      cases ha : a.testBit p <;> cases hq' : a.testBit q <;> simp_all
    · exact ⟨w, by simp [hw], hne⟩
  · intro k t U d a b _ _ ih p hp q hq
    obtain ⟨w, hw, hne⟩ := ih p hp q hq
    rcases Finset.mem_insert.1 hw with rfl | hw
    · by_cases ha : a.testBit p ≠ a.testBit q
      · exact ⟨a, by simp, ha⟩
      · refine ⟨b, by simp, ?_⟩
        cases d <;> simp only [bop_bit, Bool.false_eq_true, ite_false, ite_true] at hne <;>
          cases ha1 : a.testBit p <;> cases hq1 : a.testBit q <;> cases hb1 : b.testBit p <;>
          cases hq2 : b.testBit q <;> simp_all
    · exact ⟨w, by simp [hw], hne⟩

def cstz (z w : ℕ) : Bool := let wz := w &&& z; Nat.beq wz 0 || Nat.beq wz z

def Im (z : ℕ) (S : Finset ℕ) : Finset ℕ := S.image fun w => w &&& z

theorem mem_ClIm {z x : ℕ} {S : Finset ℕ} : x ∈ Cl z (Im z S) ↔ (∃ w ∈ S, w &&& z = x) ∨ x = 0 ∨ x = z := by
  simp [mem_Cl, Im]

theorem land_assoc (a b c : ℕ) : a &&& b &&& c = a &&& (b &&& c) := by
  apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_assoc]

theorem and_bop (d : Bool) (a b z : ℕ) : bop d a b &&& z = bop d (a &&& z) (b &&& z) := by
  apply Nat.eq_of_testBit_eq; intro i
  cases d <;> simp only [bop, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases a.testBit i <;> cases b.testBit i <;> cases z.testBit i <;> rfl

theorem and_xm {m z : ℕ} (hz : z &&& m = z) (a : ℕ) : (a ^^^ m) &&& z = (a &&& z) ^^^ z := by
  apply Nat.eq_of_testBit_eq; intro i
  have h := congrArg (fun x => x.testBit i) hz
  simp only [Nat.testBit_and] at h
  simp only [Nat.testBit_and, Nat.testBit_xor]
  revert h
  cases a.testBit i <;> cases z.testBit i <;> cases m.testBit i <;> simp

theorem cstz_xm {m z : ℕ} (hz : z &&& m = z) (a : ℕ) : cstz z (a ^^^ m) = cstz z a := by
  unfold cstz; dsimp only
  rw [and_xm hz]
  by_cases h0 : a &&& z = 0
  · rw [h0]; simp
  · by_cases h1 : a &&& z = z
    · rw [h1]; simp
    · have e0 : (a &&& z) ^^^ z ≠ 0 := by
        intro e; apply h1; have := congrArg (· ^^^ z) e; simpa using this
      have e1 : (a &&& z) ^^^ z ≠ z := by
        intro e; apply h0; have := congrArg (· ^^^ z) e; simpa using this
      rw [nat_beq_false.2 e0, nat_beq_false.2 e1, nat_beq_false.2 h0, nat_beq_false.2 h1]

theorem bop_cstz {z a b : ℕ} (d : Bool) (ha : cstz z a = true) :
    bop d a b &&& z = 0 ∨ bop d a b &&& z = z ∨ bop d a b &&& z = b &&& z := by
  rw [and_bop]
  simp only [cstz, Bool.or_eq_true, Nat.beq_eq] at ha
  have hz : z &&& z = z := Nat.and_self z
  rcases ha with h | h <;> rw [h] <;> cases d
  · left; simp [bop]
  · right; right; simp [bop]
  · right; right; simp only [bop, Bool.false_eq_true, ite_false]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and]; cases b.testBit i <;> cases z.testBit i <;> rfl
  · right; left; simp only [bop, ite_true]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_or, Nat.testBit_and]; cases b.testBit i <;> cases z.testBit i <;> rfl

theorem bop_cstz2 {z a b : ℕ} (d : Bool) (ha : cstz z a = true) (hb : cstz z b = true) :
    cstz z (bop d a b) = true := by
  rcases bop_cstz (b := b) d ha with h | h | h
  · simp [cstz, Nat.beq_eq, h]
  · simp [cstz, Nat.beq_eq, h]
  · unfold cstz; rw [h]; exact hb

theorem card_ins_le (z x : ℕ) (U : Finset ℕ) :
    ((insert x U).filter fun w => cstz z w = true).card ≤
      (U.filter fun w => cstz z w = true).card + (if cstz z x = true then 1 else 0) := by
  rw [Finset.filter_insert]
  split_ifs with h
  · exact Finset.card_insert_le _ _
  · omega

theorem card_ins_nc (z x : ℕ) (U : Finset ℕ) (h : cstz z x = false) :
    ((insert x U).filter fun w => cstz z w = true).card = (U.filter fun w => cstz z w = true).card := by
  rw [Finset.filter_insert]; simp [h]

theorem card_ins_c (z x : ℕ) (U : Finset ℕ) (h : cstz z x = true) (hx : x ∉ U) :
    ((insert x U).filter fun w => cstz z w = true).card = (U.filter fun w => cstz z w = true).card + 1 := by
  rw [Finset.filter_insert, if_pos h, Finset.card_insert_of_notMem (by simp [hx])]

theorem card_mono_ins (z x : ℕ) (U : Finset ℕ) :
    (U.filter fun w => cstz z w = true).card ≤ ((insert x U).filter fun w => cstz z w = true).card :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))

theorem proj {m T z : ℕ} {u : Bool} (hz : z &&& m = z) (hT0 : T &&& z ≠ 0) (hT1 : T &&& z ≠ z) :
    ∀ {k t : ℕ} {S : Finset ℕ}, (t = 0 ∨ u = true) → Fr m T k t S → (∀ q < k, ¬ Rch m T u q (Cl m S)) →
      ∃ q, q + (S.filter fun w => cstz z w = true).card ≤ k ∧ Rch z (T &&& z) u q (Cl z (Im z S)) := by
  intro k t S htu h hmin
  refine Fr.rec' (M := fun k t S => (t = 0 ∨ u = true) → (∀ q < k, ¬ Rch m T u q (Cl m S)) →
    ∃ q, q + (S.filter fun w => cstz z w = true).card ≤ k ∧ Rch z (T &&& z) u q (Cl z (Im z S)))
    ?_ ?_ ?_ k t S h htu hmin
  · intro _ _
    refine ⟨0, ?_, .fin (mem_ClIm.2 (Or.inl ⟨T, Finset.mem_singleton_self T, rfl⟩))⟩
    have hc : cstz z T = false := by simp [cstz, nat_beq_false, hT0, hT1]
    rw [Finset.filter_singleton, if_neg (by simp [hc])]; simp
  · intro k t U a hF ih htu hm
    have hu : u = true := htu.resolve_left (Nat.succ_ne_zero t)
    obtain ⟨hv, hm'⟩ := fresh_neg hu hm hF
    have hvU : a ^^^ m ∉ U := fun h => hv (Or.inl (Finset.mem_insert_of_mem h))
    obtain ⟨q, hq, hr⟩ := ih (Or.inr hu) hm'
    by_cases hca : cstz z a = true
    · have hcv : cstz z (a ^^^ m) = true := by rw [cstz_xm hz]; exact hca
      refine ⟨q, ?_, hr.mono le_rfl ?_⟩
      · have h1 := card_ins_le z a U
        rw [if_pos hca] at h1
        rw [card_ins_c z _ U hcv hvU] at hq
        omega
      · intro x hx
        rcases mem_ClIm.1 hx with ⟨w, hw, rfl⟩ | h0 | h1
        · rcases Finset.mem_insert.1 hw with rfl | hw
          · simp only [cstz, Bool.or_eq_true, Nat.beq_eq] at hcv
            rcases hcv with e | e <;> rw [e]
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          · exact mem_ClIm.2 (Or.inl ⟨w, Finset.mem_insert_of_mem hw, rfl⟩)
        · exact Or.inr (Or.inl h0)
        · exact Or.inr (Or.inr h1)
    · simp only [Bool.not_eq_true] at hca
      refine ⟨q + 1, ?_, ?_⟩
      · rw [card_ins_nc z a U hca]
        have := card_mono_ins z (a ^^^ m) U
        omega
      · refine .neg hu (a &&& z) (mem_ClIm.2 (Or.inl ⟨a, Finset.mem_insert_self a U, rfl⟩)) (hr.mono le_rfl ?_)
        intro x hx
        rcases mem_ClIm.1 hx with ⟨w, hw, rfl⟩ | h0 | h1
        · rcases Finset.mem_insert.1 hw with rfl | hw
          · exact Set.mem_insert_iff.2 (Or.inl (and_xm hz a))
          · exact Set.mem_insert_iff.2 (Or.inr (mem_ClIm.2 (Or.inl ⟨w, Finset.mem_insert_of_mem hw, rfl⟩)))
        · exact Set.mem_insert_iff.2 (Or.inr (Or.inr (Or.inl h0)))
        · exact Set.mem_insert_iff.2 (Or.inr (Or.inr (Or.inr h1)))
  · intro k t U d a b _ hF ih htu hm
    obtain ⟨hv, hm'⟩ := fresh_two htu hm hF
    have hvU : bop d a b ∉ U := fun h => hv (Or.inl (by simp [h]))
    obtain ⟨q, hq, hr⟩ := ih htu hm'
    have hS : ∀ w ∈ insert (bop d a b) U, w &&& z ∈ Cl z (Im z (insert a (insert b U))) ∨
        (w = bop d a b) := by
      intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact Or.inr rfl
      · exact Or.inl (mem_ClIm.2 (Or.inl ⟨w, by simp [hw], rfl⟩))
    by_cases hc : cstz z a = true ∨ cstz z b = true
    · have hvin : bop d a b &&& z ∈ Cl z (Im z (insert a (insert b U))) := by
        rcases hc with hca | hcb
        · rcases bop_cstz d hca with e | e | e <;> rw [e]
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact mem_ClIm.2 (Or.inl ⟨b, by simp, rfl⟩)
        · rw [bop_comm]
          rcases bop_cstz d hcb with e | e | e <;> rw [e]
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
          · exact mem_ClIm.2 (Or.inl ⟨a, by simp, rfl⟩)
      refine ⟨q, ?_, hr.mono le_rfl ?_⟩
      · have h1 := card_ins_le z a (insert b U)
        have h2 := card_ins_le z b U
        by_cases hcv : cstz z (bop d a b) = true
        · rw [card_ins_c z _ U hcv hvU] at hq
          split_ifs at h1 h2 <;> omega
        · simp only [Bool.not_eq_true] at hcv
          rw [card_ins_nc z _ U hcv] at hq
          rcases hc with hca | hcb
          · by_cases hcb : cstz z b = true
            · exact absurd (bop_cstz2 d hca hcb) (by rw [hcv]; simp)
            · rw [if_pos hca] at h1; rw [if_neg hcb] at h2; omega
          · by_cases hca : cstz z a = true
            · exact absurd (bop_cstz2 d hca hcb) (by rw [hcv]; simp)
            · rw [if_neg hca] at h1; rw [if_pos hcb] at h2; omega
      · intro x hx
        rcases mem_ClIm.1 hx with ⟨w, hw, rfl⟩ | h0 | h1
        · rcases hS w hw with h | rfl
          · exact h
          · exact hvin
        · exact Or.inr (Or.inl h0)
        · exact Or.inr (Or.inr h1)
    · push Not at hc
      simp only [Bool.not_eq_true] at hc
      refine ⟨q + 1, ?_, ?_⟩
      · have e1 : ((insert a (insert b U)).filter fun w => cstz z w = true).card =
            (U.filter fun w => cstz z w = true).card := by
          rw [card_ins_nc z a _ hc.1, card_ins_nc z b _ hc.2]
        rw [e1]
        have := card_mono_ins z (bop d a b) U
        omega
      · refine .two d (a &&& z) (b &&& z) (mem_ClIm.2 (Or.inl ⟨a, by simp, rfl⟩))
          (mem_ClIm.2 (Or.inl ⟨b, by simp, rfl⟩)) (hr.mono le_rfl ?_)
        intro x hx
        rcases mem_ClIm.1 hx with ⟨w, hw, rfl⟩ | h0 | h1
        · rcases hS w hw with h | rfl
          · exact Set.mem_insert_iff.2 (Or.inr h)
          · exact Set.mem_insert_iff.2 (Or.inl (and_bop d a b z))
        · exact Set.mem_insert_iff.2 (Or.inr (Or.inr (Or.inl h0)))
        · exact Set.mem_insert_iff.2 (Or.inr (Or.inr (Or.inr h1)))

section S
variable (m T : ℕ) (ones : List ℕ) (zers : ℕ) (R : List (ℕ × ℕ))

def nw (v : ℕ) (l : List ℕ) : Bool :=
  !(Nat.beq v 0) && !(Nat.beq v m) && !(l.any fun x => Nat.beq x v)

def rmv (a b : ℕ) (l : List ℕ) : List ℕ := l.filter fun x => !(Nat.beq x a) && !(Nat.beq x b)

def isT (l : List ℕ) : Bool :=
  match l with
  | [x] => Nat.beq x T
  | _ => false

def klt (d a b d' a' b' : ℕ) : Bool :=
  Nat.blt a a' || (Nat.beq a a' && (Nat.blt b b' || (Nat.beq b b' && Nat.blt d d')))

def alw (pr : ℕ × ℕ × ℕ × ℕ) (d a b : ℕ) : Bool :=
  Nat.beq pr.1 0 || Nat.beq a pr.1 || Nat.beq b pr.1 || klt pr.2.1 pr.2.2.1 pr.2.2.2 d a b

def trivz (z v : ℕ) (l : List ℕ) : Bool :=
  let vz := v &&& z; Nat.beq vz 0 || Nat.beq vz z || l.any fun w => Nat.beq (w &&& z) vz

def upd (v : ℕ) (l : List ℕ) (nz : List ℕ) : List ℕ :=
  (R.zip nz).map fun e => if trivz e.1.1 v l = true then e.2 else e.2 + 1

def czc (z : ℕ) (l : List ℕ) : ℕ := l.countP fun w => cstz z w

def bok (k : ℕ) (l : List ℕ) (nz : List ℕ) : Bool :=
  (R.zip nz).all fun e => Nat.ble (e.1.2 + czc e.1.1 l) (e.2 + k)

def kN (k t a : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) :
    List (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  match t with
  | 0 => []
  | s + 1 => if (alw pr 2 a a && nw m (a ^^^ m) l) = true then
      ([(s, (a ^^^ m) :: rmv a a l, (a ^^^ m, 2, a, a), upd R (a ^^^ m) l nz),
        (s, (a ^^^ m) :: a :: rmv a a l, (a ^^^ m, 2, a, a), upd R (a ^^^ m) l nz)].filter
        fun e => Nat.ble (e.2.1.length + e.1) (k + 1))
      else []

def kB (k t a b : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) (d : Bool) :
    List (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  let d' := if d then 1 else 0
  if (alw pr d' a b && nw m (bop d a b) l) = true then
    let v := bop d a b
    let pr2 := (v, d', a, b)
    let nz2 := upd R v l nz
    let rem := rmv a b l
    ([(t, v :: rem, pr2, nz2),
      (t, v :: a :: rem, pr2, nz2),
      (t, v :: b :: rem, pr2, nz2),
      (t, v :: a :: b :: rem, pr2, nz2)].filter
      fun e => Nat.ble (e.2.1.length + e.1) (k + 1))
  else []

def kids (k t : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) :
    List (ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  l.flatMap fun a => kN m R k t a l pr nz ++
    l.flatMap fun b => if Nat.blt a b then kB m R k t a b l pr nz false ++ kB m R k t a b l pr nz true else []

def chkKB (Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool)
    (k t a b : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) (d : Bool) : Bool :=
  let d' := if d then 1 else 0
  if (alw pr d' a b && nw m (bop d a b) l) = true then
    let v := bop d a b
    let pr2 := (v, d', a, b)
    let nz2 := upd R v l nz
    let rem := rmv a b l
    let s := rem.length + t
    (if Nat.ble s k then Rec t (v :: rem) pr2 nz2 else true) &&
    (if Nat.ble (s + 1) k then Rec t (v :: a :: rem) pr2 nz2 && Rec t (v :: b :: rem) pr2 nz2 else true) &&
    (if Nat.ble (s + 2) k then Rec t (v :: a :: b :: rem) pr2 nz2 else true)
  else true

def chkKN (Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool)
    (k t a : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) : Bool :=
  match t with
  | 0 => true
  | s + 1 =>
    let v := a ^^^ m
    if (alw pr 2 a a && nw m v l) = true then
      let pr2 := (v, 2, a, a)
      let nz2 := upd R v l nz
      let rem := rmv a a l
      let sz := rem.length + 1 + s
      (if Nat.ble sz (k + 1) then Rec s (v :: rem) pr2 nz2 else true) &&
      (if Nat.ble (sz + 1) (k + 1) then Rec s (v :: a :: rem) pr2 nz2 else true)
    else true

def chkKids (Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool)
    (k t : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) : Bool :=
  l.all fun a =>
    (match t with
     | 0 => true
     | _ => chkKN m R Rec k t a l pr nz) &&
    l.all fun b => if Nat.blt a b then
      chkKB m R Rec k t a b l pr nz false && chkKB m R Rec k t a b l pr nz true
    else true

def prn (k t : ℕ) (l : List ℕ) (nz : List ℕ) : Bool :=
  Nat.blt (k + 2) (l.length + t) || !(bok R (k + 1) l nz) ||
    (if Nat.beq t 0 then !(covM l T zers) else !(sepS ones zers m l))

def srch1 (T : ℕ) (l : List ℕ) : Bool :=
  match l with
  | [a, b] => !(Nat.beq (a &&& b) T || Nat.beq (a ||| b) T)
  | _ => true

def srch1N (m T : ℕ) (l : List ℕ) : Bool :=
  match l with
  | [a] => !Nat.beq (a ^^^ m) T
  | _ => true

def chk2p (T a b c : ℕ) : Bool :=
  let u := a &&& b
  let v := a ||| b
  Nat.beq u T || Nat.beq v T || Nat.beq (u &&& c) T || Nat.beq (u ||| c) T ||
    Nat.beq (v &&& c) T || Nat.beq (v ||| c) T

def srch2 (T : ℕ) (l : List ℕ) : Bool :=
  match l with
  | [a, b, c] => !(chk2p T a b c || chk2p T a c b || chk2p T b c a)
  | [a, b] => !(Nat.beq (a &&& b) T || Nat.beq (a ||| b) T)
  | [a] => !Nat.beq a T
  | _ => true

def srch (k : ℕ) : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool)
    (fun t l _ _ => !(Nat.beq t 0 && isT T l))
    (fun k Rec t l pr nz =>
      if Nat.beq k 0 && Nat.beq t 0 then srch1 T l
      else if Nat.beq k 0 && Nat.beq t 1 then srch1N m T l
      else if Nat.beq k 1 && Nat.beq t 0 then srch2 T l
      else prn m T ones zers R k t l nz || chkKids m R Rec k t l pr nz) k

def sJ (j : ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) : Bool :=
  srch m T ones zers R j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2

def ex1 (j : ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  match j with
  | (0, t, l, pr, nz) => [(0, t, l, pr, nz)]
  | (k + 1, t, l, pr, nz) =>
    if k = 0 ∧ t = 0 then [(1, 0, l, pr, nz)]
    else if k = 0 ∧ t = 1 then [(1, 1, l, pr, nz)]
    else if k = 1 ∧ t = 0 then [(2, 0, l, pr, nz)]
    else if prn m T ones zers R k t l nz = true then []
    else (kids m R k t l pr nz).map fun e => (k, e.1, e.2.1, e.2.2.1, e.2.2.2)

def exN : ℕ → List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) →
    List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)
  | 0, J => J
  | d + 1, J => exN d (J.flatMap (ex1 m T ones zers R))

end S

def getNth : List (ℕ × ℕ) → List ℕ → ℕ → (ℕ × ℕ × ℕ)
  | (z, lb) :: _, n :: _, 0 => (z, lb, n)
  | _ :: rs, _ :: ns, i + 1 => getNth rs ns i
  | _, _, _ => (0, 0, 0)

def chkBok1 : List (ℕ × ℕ) → List ℕ → ℕ → ℕ → List ℕ → Bool
  | (z, lb) :: _, n :: _, 0, k, l => Nat.blt (n + k) (lb + czc z l)
  | _ :: rs, _ :: ns, i + 1, k, l => chkBok1 rs ns i k l
  | _, _, _, _, _ => false

def chkMvBok1 : List (ℕ × ℕ) → List ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | (z, lb) :: _, n :: _, 0, k, v, l, vrem =>
    Nat.blt ((if trivz z v l then n else n + 1) + k) (lb + czc z vrem)
  | _ :: rs, _ :: ns, i + 1, k, v, l, vrem => chkMvBok1 rs ns i k v l vrem
  | _, _, _, _, _, _, _ => false

def chkCov1 (T zers code : ℕ) (l : List ℕ) : Bool :=
  let mp := 2 ^ (code / 64)
  let mq := 2 ^ (code % 64)
  !(Nat.beq (T &&& mp) 0) && !(Nat.beq (zers &&& mq) 0) &&
    l.all fun w => Nat.beq (w &&& mp) 0 || !(Nat.beq (w &&& mq) 0)

def chkList (f : ℕ → List ℕ → Option (List ℕ)) : List ℕ → List ℕ → Option (List ℕ)
  | [], tr => some tr
  | x :: xs, tr =>
    match f x tr with
    | none => none
    | some tr1 => chkList f xs tr1

theorem ite_true_eq (p : Prop) [Decidable p] (y : Bool) :
    (if p then y else true) = (!decide p || y) := by
  by_cases hp : p <;> simp [hp]

theorem or_and_eq (b x y : Bool) : (b || (x && y)) = ((b || x) && (b || y)) := by
  cases b <;> cases x <;> cases y <;> rfl

theorem nat_ble_eq_decide (u v : ℕ) : Nat.ble u v = decide (u ≤ v) :=
  Bool.eq_iff_iff.2 (by simp [Nat.ble_eq])

theorem chkKB_eq (m : ℕ) (R : List (ℕ × ℕ)) (Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool)
    (k t a b : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) (d : Bool) :
    chkKB m R Rec k t a b l pr nz d = (kB m R k t a b l pr nz d).all fun e => Rec e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  by_cases h : (alw pr (if d then 1 else 0) a b && nw m (bop d a b) l) = true
  · simp only [chkKB, kB, h, ite_true, List.all_filter, List.all_cons, List.all_nil,
      List.length_cons, Bool.and_true]
    have h1 : Nat.ble ((rmv a b l).length + 1 + t) (k + 1) = decide ((rmv a b l).length + t ≤ k) := by
      rw [nat_ble_eq_decide]; exact decide_eq_decide.2 (by omega)
    have h2 : Nat.ble ((rmv a b l).length + 1 + 1 + t) (k + 1) = decide ((rmv a b l).length + t + 1 ≤ k) := by
      rw [nat_ble_eq_decide]; exact decide_eq_decide.2 (by omega)
    have h3 : Nat.ble ((rmv a b l).length + 1 + 1 + 1 + t) (k + 1) = decide ((rmv a b l).length + t + 2 ≤ k) := by
      rw [nat_ble_eq_decide]; exact decide_eq_decide.2 (by omega)
    have b1 : Nat.ble ((rmv a b l).length + t) k = decide ((rmv a b l).length + t ≤ k) :=
      nat_ble_eq_decide _ _
    have b2 : Nat.ble ((rmv a b l).length + t + 1) k = decide ((rmv a b l).length + t + 1 ≤ k) :=
      nat_ble_eq_decide _ _
    have b3 : Nat.ble ((rmv a b l).length + t + 2) k = decide ((rmv a b l).length + t + 2 ≤ k) :=
      nat_ble_eq_decide _ _
    simp only [h1, h2, h3, b1, b2, b3, ite_true_eq, or_and_eq, Bool.and_assoc, decide_eq_true_eq]
  · simp [chkKB, kB, h]

theorem chkKN_eq (m : ℕ) (R : List (ℕ × ℕ)) (Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool)
    (k t a : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) :
    chkKN m R Rec k t a l pr nz = (kN m R k t a l pr nz).all fun e => Rec e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  cases t with
  | zero => simp [chkKN, kN]
  | succ s =>
    by_cases h : (alw pr 2 a a && nw m (a ^^^ m) l) = true
    · simp only [chkKN, kN, h, ite_true, List.all_filter, List.all_cons, List.all_nil,
        List.length_cons, Bool.and_true]
      have h1 : Nat.ble ((rmv a a l).length + 1 + 1 + s) (k + 1) =
          decide ((rmv a a l).length + 1 + s + 1 ≤ k + 1) := by
        rw [nat_ble_eq_decide]; exact decide_eq_decide.2 (by omega)
      have b0 : Nat.ble ((rmv a a l).length + 1 + s) (k + 1) =
          decide ((rmv a a l).length + 1 + s ≤ k + 1) :=
        nat_ble_eq_decide _ _
      have b1 : Nat.ble ((rmv a a l).length + 1 + s + 1) (k + 1) =
          decide ((rmv a a l).length + 1 + s + 1 ≤ k + 1) :=
        nat_ble_eq_decide _ _
      simp only [h1, b0, b1, ite_true_eq, or_and_eq, Bool.and_assoc, decide_eq_true_eq]
    · simp [chkKN, kN, h]

theorem chkKids_eq (m : ℕ) (R : List (ℕ × ℕ)) (Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → Bool)
    (k t : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) :
    chkKids m R Rec k t l pr nz = (kids m R k t l pr nz).all fun e => Rec e.1 e.2.1 e.2.2.1 e.2.2.2 := by
  simp only [chkKids, kids, List.all_flatMap, List.all_append]
  congr 1; funext a
  congr 1
  · cases t <;> simp [kN, chkKN_eq]
  · congr 1; funext b
    by_cases h : Nat.blt a b = true <;> simp [h, List.all_append, chkKB_eq]

def pcs {α : Type} : List ℕ → List α → List (List α)
  | [], _ => []
  | s :: ss, l => l.take s :: pcs ss (l.drop s)

def subs : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: l => (subs l).flatMap fun x => [x, a :: x]

def jobs0 (R : List (ℕ × ℕ)) (b : List ℕ) (L : ℕ) (u : Bool) :
    List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (subs b).flatMap fun l => (List.range L).flatMap fun k =>
    (if u then List.range (k + 1) else [0]).map fun t => (k, t, l, ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), R.map fun _ => 0)

def reqOf (ones : List ℕ) (zers m : ℕ) (b : List ℕ) : List ℕ :=
  b.filter fun w => !(covS ones zers m (b.filter fun x => !decide (x = w)))

def optOf (ones : List ℕ) (zers m : ℕ) (b : List ℕ) : List ℕ :=
  b.filter fun w => !decide (w = 0) && !decide (w = m) && covS ones zers m (b.filter fun x => !decide (x = w))

def jobs0R (ones : List ℕ) (zers m : ℕ) (R : List (ℕ × ℕ)) (b : List ℕ) (L : ℕ) :
    List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  (subs (optOf ones zers m b)).flatMap fun o => (List.range L).map fun k =>
    (k, 0, reqOf ones zers m b ++ o, ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), R.map fun _ => 0)

def bnc (m : ℕ) (b : List ℕ) : List ℕ :=
  b.filter fun w => !decide (w = 0) && !decide (w = m)

def subsSep (ones : List ℕ) (zers m : ℕ) (b : List ℕ) : List (List ℕ) :=
  (subs (bnc m b)).filter fun l => sepS ones zers m l

def jobs0N (ones : List ℕ) (zers m : ℕ) (R : List (ℕ × ℕ)) (b : List ℕ) (L : ℕ) :
    List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  ((subs (bnc m b)).filter fun l => Nat.ble l.length L && sepS ones zers m l).flatMap fun l =>
    (List.range L).flatMap fun k =>
      ((List.range (k + 1)).filter fun t => Nat.ble (l.length + t) (k + 1)).map fun t =>
        (k, t, l, ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), R.map fun _ => 0)

theorem filter_subs (p : ℕ → Bool) : ∀ l : List ℕ, l.filter p ∈ subs l
  | [] => by simp [subs]
  | a :: l => by
    have ih := filter_subs p l
    simp only [subs, List.mem_flatMap]
    refine ⟨l.filter p, ih, ?_⟩
    by_cases h : p a = true
    · simp [List.filter_cons, h]
    · simp [List.filter_cons, h]

theorem all_pcs {α : Type} (f : α → Bool) : ∀ (ss : List ℕ) (l : List α), l.length ≤ ss.sum →
    (∀ i < ss.length, ((pcs ss l).getD i []).all f = true) → l.all f = true
  | [], l, h, _ => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by simpa using h)
    subst this; rfl
  | s :: ss, l, h, hp => by
    rw [← List.take_append_drop s l, List.all_append, Bool.and_eq_true]
    refine ⟨by simpa [pcs] using hp 0 (by simp), all_pcs f ss (l.drop s) ?_ ?_⟩
    · simp only [List.sum_cons, List.length_drop] at h ⊢; omega
    · intro i hi
      simpa [pcs] using hp (i + 1) (by simp; omega)

def skipJ (m T : ℕ) (ones : List ℕ) (zers : ℕ) (R : List (ℕ × ℕ))
    (j : ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) : Bool :=
  match j.1 with
  | 0 => true
  | k + 1 =>
    if Nat.beq k 0 && Nat.beq j.2.1 0 then srch1 T j.2.2.1
    else if Nat.beq k 0 && Nat.beq j.2.1 1 then srch1N m T j.2.2.1
    else if Nat.beq k 1 && Nat.beq j.2.1 0 then srch2 T j.2.2.1
    else prn m T ones zers R k j.2.1 j.2.2.1 j.2.2.2.2

theorem mem_of_mem_subs {a : ℕ} : ∀ {b l : List ℕ}, l ∈ subs b → a ∈ l → a ∈ b
  | [], l, hl, ha => by simp [subs] at hl; subst hl; simp at ha
  | x :: b, l, hl, ha => by
    simp only [subs, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false] at hl
    rcases hl with ⟨y, hy, rfl | rfl⟩
    · exact List.mem_cons_of_mem x (mem_of_mem_subs hy ha)
    · rcases List.mem_cons.1 ha with rfl | ha'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem x (mem_of_mem_subs hy ha')

theorem sJ_of_skip {m T : ℕ} {ones : List ℕ} {zers : ℕ} {R : List (ℕ × ℕ)}
    {j : ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ}
    (hT : T ∉ j.2.2.1) (hs : skipJ m T ones zers R j = true) : sJ m T ones zers R j = true := by
  rcases j with ⟨k, t, l, pr, nz⟩
  cases k with
  | zero =>
    change !(Nat.beq t 0 && isT T l) = true
    cases l with
    | nil => simp [isT]
    | cons x xs =>
      cases xs with
      | nil =>
        have hnx : x ≠ T := fun h => hT (h ▸ List.mem_cons_self ..)
        simp [isT, Nat.beq_eq, hnx]
      | cons y ys => simp [isT]
  | succ k =>
    simp only [skipJ] at hs
    simp only [sJ, srch]
    split_ifs at hs ⊢
    · exact hs
    · exact hs
    · exact hs
    · simp [hs]

theorem chk_of_live {m T zers L : ℕ} {ones : List ℕ} {u : Bool} {R : List (ℕ × ℕ)} {b : List ℕ}
    {J1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)}
    (hTb : T ∉ b)
    (hfilt : (jobs0 R b L u).filter (fun j => !(skipJ m T ones zers R j)) = J1)
    (hJ1 : J1.all (sJ m T ones zers R) = true) :
    (jobs0 R b L u).all (sJ m T ones zers R) = true := by
  rw [List.all_eq_true]
  intro j hj
  by_cases hs : skipJ m T ones zers R j = true
  · have hsub : j.2.2.1 ∈ subs b := by
      simp only [jobs0, List.mem_flatMap, List.mem_map] at hj
      rcases hj with ⟨l, hl, _, _, _, _, rfl⟩
      exact hl
    exact sJ_of_skip (fun h => hTb (mem_of_mem_subs hsub h)) hs
  · have hmem : j ∈ J1 := by
      rw [← hfilt, List.mem_filter]
      exact ⟨hj, by simp [hs]⟩
    exact List.all_eq_true.1 hJ1 j hmem

theorem chk_of_liveR {m T zers L : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} {b : List ℕ}
    {J1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)}
    (hTb : T ∉ b)
    (hfilt : (jobs0R ones zers m R b L).filter (fun j => !(skipJ m T ones zers R j)) = J1)
    (hJ1 : J1.all (sJ m T ones zers R) = true) :
    (jobs0R ones zers m R b L).all (sJ m T ones zers R) = true := by
  rw [List.all_eq_true]
  intro j hj
  by_cases hs : skipJ m T ones zers R j = true
  · simp only [jobs0R, List.mem_flatMap, List.mem_map] at hj
    rcases hj with ⟨o, ho, k, _, rfl⟩
    refine sJ_of_skip (fun h => hTb ?_) hs
    rcases List.mem_append.1 h with hreq | hop
    · exact (List.mem_filter.1 hreq).1
    · exact (List.mem_filter.1 (mem_of_mem_subs ho hop)).1
  · have hmem : j ∈ J1 := by
      rw [← hfilt, List.mem_filter]
      exact ⟨hj, by simp [hs]⟩
    exact List.all_eq_true.1 hJ1 j hmem

theorem chk_of_liveN {m T zers L : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} {b : List ℕ}
    {J1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)}
    (hTb : T ∉ b)
    (hfilt : (jobs0N ones zers m R b L).filter (fun j => !(skipJ m T ones zers R j)) = J1)
    (hJ1 : J1.all (sJ m T ones zers R) = true) :
    (jobs0N ones zers m R b L).all (sJ m T ones zers R) = true := by
  rw [List.all_eq_true]
  intro j hj
  by_cases hs : skipJ m T ones zers R j = true
  · simp only [jobs0N, List.mem_flatMap, List.mem_map, List.mem_filter] at hj
    rcases hj with ⟨l, ⟨hl', _⟩, k, _, t, _, rfl⟩
    refine sJ_of_skip (fun h => hTb ?_) hs
    exact (List.mem_filter.1 (mem_of_mem_subs hl' h)).1
  · have hmem : j ∈ J1 := by
      rw [← hfilt, List.mem_filter]
      exact ⟨hj, by simp [hs]⟩
    exact List.all_eq_true.1 hJ1 j hmem

theorem and_beq_false (a b c d : ℕ) (h : ¬(a = b ∧ c = d)) :
    (Nat.beq a b && Nat.beq c d) = false := by
  rw [Bool.and_eq_false_iff]
  by_cases hab : a = b
  · exact Or.inr (nat_beq_false.2 fun hcd => h ⟨hab, hcd⟩)
  · exact Or.inl (nat_beq_false.2 hab)

theorem exN_ok {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} :
    ∀ (d : ℕ) (J : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)),
    (exN m T ones zers R d J).all (sJ m T ones zers R) = true → J.all (sJ m T ones zers R) = true := by
  intro d
  induction d with
  | zero => intro J h; exact h
  | succ d ih =>
    intro J h
    have h1 := ih _ h
    rw [List.all_eq_true] at h1 ⊢
    intro j hj
    have h2 : (ex1 m T ones zers R j).all (sJ m T ones zers R) = true := by
      rw [List.all_eq_true]
      intro x hx
      exact h1 x (List.mem_flatMap.2 ⟨j, hj, hx⟩)
    obtain ⟨k, t, l, pr, nz⟩ := j
    cases k with
    | zero => simpa [ex1] using h2
    | succ k =>
      show srch m T ones zers R (k + 1) t l pr nz = true
      have e : srch m T ones zers R (k + 1) t l pr nz =
          (if Nat.beq k 0 && Nat.beq t 0 then srch1 T l
           else if Nat.beq k 0 && Nat.beq t 1 then srch1N m T l
           else if Nat.beq k 1 && Nat.beq t 0 then srch2 T l
           else prn m T ones zers R k t l nz ||
             (kids m R k t l pr nz).all fun e => srch m T ones zers R k e.1 e.2.1 e.2.2.1 e.2.2.2) := by
        show (if Nat.beq k 0 && Nat.beq t 0 then srch1 T l
           else if Nat.beq k 0 && Nat.beq t 1 then srch1N m T l
           else if Nat.beq k 1 && Nat.beq t 0 then srch2 T l
           else prn m T ones zers R k t l nz ||
             chkKids m R (srch m T ones zers R k) k t l pr nz) = _
        rw [chkKids_eq]
      rw [e]
      by_cases hk0 : k = 0 ∧ t = 0
      · obtain ⟨rfl, rfl⟩ := hk0
        simp only [ex1, sJ, and_self, ite_true, List.all_cons, List.all_nil, Bool.and_true] at h2
        exact h2
      · have hkb0 : (Nat.beq k 0 && Nat.beq t 0) = false := and_beq_false _ _ _ _ hk0
        simp only [hkb0, Bool.false_eq_true, ite_false]
        by_cases hk1 : k = 0 ∧ t = 1
        · obtain ⟨rfl, rfl⟩ := hk1
          simp only [ex1, sJ, Nat.one_ne_zero, true_and, and_self, ite_false, ite_true,
            List.all_cons, List.all_nil, Bool.and_true] at h2
          exact h2
        · have hkb1 : (Nat.beq k 0 && Nat.beq t 1) = false := and_beq_false _ _ _ _ hk1
          simp only [hkb1, Bool.false_eq_true, ite_false]
          by_cases hk2 : k = 1 ∧ t = 0
          · obtain ⟨rfl, rfl⟩ := hk2
            simp only [ex1, sJ, Nat.one_ne_zero, false_and, and_self, ite_false, ite_true,
              List.all_cons, List.all_nil, Bool.and_true] at h2
            exact h2
          · have hkb2 : (Nat.beq k 1 && Nat.beq t 0) = false := and_beq_false _ _ _ _ hk2
            simp only [hkb2, Bool.false_eq_true, ite_false]
            by_cases hp : prn m T ones zers R k t l nz = true
            · simp [hp]
            · simp only [ex1, hk0, hk1, hk2, ite_false, hp, Bool.false_eq_true, List.all_map] at h2
              have h3 : (kids m R k t l pr nz).all (fun e => srch m T ones zers R k e.1 e.2.1 e.2.2.1 e.2.2.2) = true := by
                simpa [Function.comp_def, sJ] using h2
              simp [h3]

theorem getNth_mem : ∀ (R : List (ℕ × ℕ)) (nz : List ℕ) (i : ℕ), nz.length = R.length → i < R.length →
    (((getNth R nz i).1, (getNth R nz i).2.1), (getNth R nz i).2.2) ∈ R.zip nz
  | [], _, _, _, hi => by simp at hi
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | (z, lb) :: _, n :: _, 0, _, _ => by simp [getNth]
  | _ :: rs, _ :: ns, i + 1, hlen, hi => by
    simp only [getNth, List.zip_cons_cons, List.mem_cons]
    right
    exact getNth_mem rs ns i (by simpa using hlen) (by simp at hi; omega)

theorem getNth_upd (v : ℕ) (l : List ℕ) : ∀ (R : List (ℕ × ℕ)) (nz : List ℕ) (i : ℕ),
    nz.length = R.length → i < R.length →
    getNth R (upd R v l nz) i =
      ((getNth R nz i).1, (getNth R nz i).2.1,
        if trivz (getNth R nz i).1 v l = true then (getNth R nz i).2.2 else (getNth R nz i).2.2 + 1)
  | [], _, _, _, hi => by simp at hi
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | (z, lb) :: _, n :: _, 0, _, _ => rfl
  | (z, lb) :: rs, n :: ns, i + 1, hlen, hi => by
    have ih := getNth_upd v l rs ns i (by simpa using hlen) (by simp at hi; omega)
    simp only [upd, List.zip_cons_cons, List.map_cons, getNth] at ih ⊢
    exact ih

theorem bok_false_of_mem {R : List (ℕ × ℕ)} {k : ℕ} {l nz : List ℕ} {e : (ℕ × ℕ) × ℕ}
    (he : e ∈ R.zip nz) (hlt : e.2 + k < e.1.2 + czc e.1.1 l) : bok R k l nz = false := by
  rw [bok, List.all_eq_false]
  refine ⟨e, he, ?_⟩
  simp only [Bool.not_eq_true, nat_ble_false]
  omega

theorem chkBok1_mem : ∀ (R : List (ℕ × ℕ)) (nz l : List ℕ) (i k : ℕ),
    chkBok1 R nz i k l = true → ∃ e ∈ R.zip nz, e.2 + k < e.1.2 + czc e.1.1 l
  | (z, lb) :: _, n :: _, l, 0, k, hc =>
    ⟨((z, lb), n), List.mem_cons_self, by simpa [chkBok1, Nat.blt_eq] using hc⟩
  | _ :: rs, _ :: ns, l, i + 1, k, hc =>
    let ⟨e, hm, hlt⟩ := chkBok1_mem rs ns l i k hc
    ⟨e, List.mem_cons_of_mem _ hm, hlt⟩
  | [], _, _, _, _, hc => by simp [chkBok1] at hc
  | _ :: _, [], _, _, _, hc => by simp [chkBok1] at hc

theorem bok_false_of_chkBok1 {R : List (ℕ × ℕ)} {nz l : List ℕ} {i k : ℕ}
    (_ : nz.length = R.length) (hc : chkBok1 R nz i k l = true) : bok R k l nz = false :=
  let ⟨_, hm, hlt⟩ := chkBok1_mem R nz l i k hc
  bok_false_of_mem hm hlt

theorem len_upd (v : ℕ) (l : List ℕ) (R : List (ℕ × ℕ)) (nz : List ℕ) (h : nz.length = R.length) :
    (upd R v l nz).length = R.length := by
  simp [upd, List.length_zip, h]

theorem chkMvBok1_mem : ∀ (R : List (ℕ × ℕ)) (nz l vrem : List ℕ) (i k v : ℕ),
    chkMvBok1 R nz i k v l vrem = true →
    ∃ e ∈ R.zip (upd R v l nz), e.2 + k < e.1.2 + czc e.1.1 vrem
  | (z, lb) :: _, n :: _, l, vrem, 0, k, v, hc => by
    simp only [upd, List.zip_cons_cons, List.map_cons]
    exact ⟨((z, lb), if trivz z v l then n else n + 1), List.mem_cons_self, by
      simpa [chkMvBok1, Nat.blt_eq] using hc⟩
  | _ :: rs, _ :: ns, l, vrem, i + 1, k, v, hc => by
    obtain ⟨e, hm, hlt⟩ := chkMvBok1_mem rs ns l vrem i k v hc
    simp only [upd, List.zip_cons_cons, List.map_cons, List.mem_cons]
    exact ⟨e, Or.inr hm, hlt⟩
  | [], _, _, _, _, _, _, hc => by simp [chkMvBok1] at hc
  | _ :: _, [], _, _, _, _, _, hc => by simp [chkMvBok1] at hc

theorem bok_false_of_chkMvBok1 {R : List (ℕ × ℕ)} {nz l : List ℕ} {i k v a b : ℕ}
    (_ : nz.length = R.length) (hc : chkMvBok1 R nz i k v l (v :: rmv a b l) = true) :
    bok R k (v :: rmv a b l) (upd R v l nz) = false ∧
    bok R k (v :: a :: rmv a b l) (upd R v l nz) = false ∧
    bok R k (v :: b :: rmv a b l) (upd R v l nz) = false ∧
    bok R k (v :: a :: b :: rmv a b l) (upd R v l nz) = false := by
  obtain ⟨e, hmem, hlt0⟩ := chkMvBok1_mem R nz l (v :: rmv a b l) i k v hc
  have hcz1 : czc e.1.1 (v :: rmv a b l) ≤ czc e.1.1 (v :: a :: rmv a b l) := by
    simp only [czc, List.countP_cons]; split_ifs <;> omega
  have hcz2 : czc e.1.1 (v :: rmv a b l) ≤ czc e.1.1 (v :: b :: rmv a b l) := by
    simp only [czc, List.countP_cons]; split_ifs <;> omega
  have hcz3 : czc e.1.1 (v :: rmv a b l) ≤ czc e.1.1 (v :: a :: b :: rmv a b l) := by
    simp only [czc, List.countP_cons]; split_ifs <;> omega
  exact ⟨bok_false_of_mem hmem hlt0,
    bok_false_of_mem hmem (Nat.lt_of_lt_of_le hlt0 (Nat.add_le_add_left hcz1 _)),
    bok_false_of_mem hmem (Nat.lt_of_lt_of_le hlt0 (Nat.add_le_add_left hcz2 _)),
    bok_false_of_mem hmem (Nat.lt_of_lt_of_le hlt0 (Nat.add_le_add_left hcz3 _))⟩

theorem covM_false_of_wit : ∀ (l : List ℕ) (P Q p q : ℕ),
    P.testBit p = true → Q.testBit q = true →
    (∀ w ∈ l, w.testBit p = false ∨ w.testBit q = true) → covM l P Q = false
  | [], P, Q, p, q, hP, hQ, _ => by
    have hP0 : P ≠ 0 := by intro h; subst h; simp at hP
    have hQ0 : Q ≠ 0 := by intro h; subst h; simp at hQ
    simp [covM, nat_beq_false.2 hP0, nat_beq_false.2 hQ0]
  | w :: l, P, Q, p, q, hP, hQ, hw => by
    have hP0 : P ≠ 0 := by intro h; subst h; simp at hP
    have hQ0 : Q ≠ 0 := by intro h; subst h; simp at hQ
    simp only [covM, nat_beq_false.2 hP0, nat_beq_false.2 hQ0, Bool.or_self,
      Bool.false_eq_true, ite_false, Bool.and_eq_false_iff]
    have hw' : ∀ u ∈ l, u.testBit p = false ∨ u.testBit q = true :=
      fun u hu => hw u (List.mem_cons_of_mem w hu)
    by_cases hwp : w.testBit p = true
    · left
      have hwq : w.testBit q = true := (hw w List.mem_cons_self).resolve_left (by simp [hwp])
      exact covM_false_of_wit l (P &&& w) (Q &&& w) p q
        (by simp [Nat.testBit_and, hP, hwp]) (by simp [Nat.testBit_and, hQ, hwq]) hw'
    · right
      have hwpf : w.testBit p = false := Bool.eq_false_iff.2 hwp
      rw [Nat.and_comm P w, and_sub_eq_xor w P]
      exact covM_false_of_wit l ((w &&& P) ^^^ P) Q p q
        (by simp [Nat.testBit_xor, Nat.testBit_and, hP, hwpf]) hQ hw'

theorem covM_false_of_chkCov1 {T zers code : ℕ} {l : List ℕ}
    (hc : chkCov1 T zers code l = true) : covM l T zers = false := by
  simp only [chkCov1, Bool.and_eq_true, Bool.not_eq_true', and_one_shl_beq_zero,
    Bool.not_eq_false', Bool.or_eq_true, List.all_eq_true] at hc
  obtain ⟨⟨hTp, hzq⟩, hl⟩ := hc
  refine covM_false_of_wit l T zers (code / 64) (code % 64) hTp hzq ?_
  intro w hw
  rcases hl w hw with h1 | h2
  · left; simpa using h1
  · right; exact h2

theorem chkList_ok {f : ℕ → List ℕ → Option (List ℕ)} : ∀ (xs tr tr1 : List ℕ),
    chkList f xs tr = some tr1 → ∀ x ∈ xs, ∃ t0 t1, f x t0 = some t1
  | [], _, _, _, _, hx => by simp at hx
  | a :: xs, tr, tr1, h, x, hx => by
    simp only [chkList] at h
    cases hf : f a tr with
    | none => simp [hf] at h
    | some tm =>
      simp only [hf] at h
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact ⟨tr, tm, hf⟩
      · exact chkList_ok xs tm tr1 h x hx'

theorem srch_mvBok {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} {k : ℕ}
    {l : List ℕ} {pr : ℕ × ℕ × ℕ × ℕ} {nz : List ℕ}
    (hk : 3 ≤ k) (hb : bok R k l nz = false) :
    srch m T ones zers R k 0 l pr nz = true := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  have h0 : (Nat.beq r 0 && Nat.beq 0 0) = false := and_beq_false _ _ _ _ (by omega)
  have h1 : (Nat.beq r 0 && Nat.beq 0 1) = false := and_beq_false _ _ _ _ (by omega)
  have h2 : (Nat.beq r 1 && Nat.beq 0 0) = false := and_beq_false _ _ _ _ (by omega)
  change (if Nat.beq r 0 && Nat.beq 0 0 then srch1 T l
    else if Nat.beq r 0 && Nat.beq 0 1 then srch1N m T l
    else if Nat.beq r 1 && Nat.beq 0 0 then srch2 T l
    else prn m T ones zers R r 0 l nz || chkKids m R (srch m T ones zers R r) r 0 l pr nz) = true
  rw [h0, h1, h2]
  simp only [Bool.false_eq_true, ite_false, prn, hb, Bool.not_false, Bool.true_or, Bool.or_true]

def chkSep1 (ones : List ℕ) (m zers idx : ℕ) (l : List ℕ) : Bool :=
  Nat.blt idx ones.length && !(Nat.beq (accSepF (2 ^ (ones.getD idx 0)) m l zers) 0)

def chkKNT (m : ℕ) (R : List (ℕ × ℕ))
    (Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ))
    (mv : Bool) (k t a : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) (tr : List ℕ) : Option (List ℕ) :=
  match t with
  | 0 => some tr
  | s + 1 =>
    let v := a ^^^ m
    if alw pr 2 a a && nw m v l then
      let rem := rmv a a l
      let vrem := v :: rem
      let pr2 := (v, 2, a, a)
      let sz := rem.length + 1 + s
      if mv && Nat.ble 3 k then
        match tr with
        | [] => none
        | tag :: tr1 =>
          if Nat.beq tag 0 then
            let nz2 := upd R v l nz
            match (if Nat.ble sz (k + 1) then Rec s vrem pr2 nz2 tr1 else some tr1) with
            | none => none
            | some tr2 =>
              if Nat.ble (sz + 1) (k + 1) then Rec s (v :: a :: rem) pr2 nz2 tr2 else some tr2
          else
            if chkMvBok1 R nz (tag - 1) k v l vrem then some tr1 else none
      else
        let nz2 := upd R v l nz
        match (if Nat.ble sz (k + 1) then Rec s vrem pr2 nz2 tr else some tr) with
        | none => none
        | some tr2 =>
          if Nat.ble (sz + 1) (k + 1) then Rec s (v :: a :: rem) pr2 nz2 tr2 else some tr2
    else some tr

def chkKBT_N (m : ℕ) (R : List (ℕ × ℕ))
    (Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ))
    (mv : Bool) (k t a b : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) (d : Bool) (tr : List ℕ) : Option (List ℕ) :=
  let d' := if d then 1 else 0
  if alw pr d' a b && nw m (bop d a b) l then
    let v := bop d a b
    let rem := rmv a b l
    let vrem := v :: rem
    let pr2 := (v, d', a, b)
    let s := rem.length + t
    if mv && Nat.ble 3 k then
      match tr with
      | [] => none
      | tag :: tr1 =>
        if Nat.beq tag 0 then
          let nz2 := upd R v l nz
          match (if Nat.ble s k then Rec t vrem pr2 nz2 tr1 else some tr1) with
          | none => none
          | some tr2 =>
            match (if Nat.ble (s + 1) k then Rec t (v :: a :: rem) pr2 nz2 tr2 else some tr2) with
            | none => none
            | some tr3 =>
              match (if Nat.ble (s + 1) k then Rec t (v :: b :: rem) pr2 nz2 tr3 else some tr3) with
              | none => none
              | some tr4 =>
                if Nat.ble (s + 2) k then Rec t (v :: a :: b :: rem) pr2 nz2 tr4 else some tr4
        else
          if chkMvBok1 R nz (tag - 1) k v l vrem then some tr1 else none
    else
      let nz2 := upd R v l nz
      match (if Nat.ble s k then Rec t vrem pr2 nz2 tr else some tr) with
      | none => none
      | some tr2 =>
        match (if Nat.ble (s + 1) k then Rec t (v :: a :: rem) pr2 nz2 tr2 else some tr2) with
        | none => none
        | some tr3 =>
          match (if Nat.ble (s + 1) k then Rec t (v :: b :: rem) pr2 nz2 tr3 else some tr3) with
          | none => none
          | some tr4 =>
            if Nat.ble (s + 2) k then Rec t (v :: a :: b :: rem) pr2 nz2 tr4 else some tr4
  else some tr

def chkKidsTN (m : ℕ) (R : List (ℕ × ℕ))
    (Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ))
    (mv : Bool) (k t : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ) (tr : List ℕ) : Option (List ℕ) :=
  chkList (fun a trA =>
    let rN := match t with
      | 0 => some trA
      | _ => chkKNT m R Rec mv k t a l pr nz trA
    match rN with
    | none => none
    | some trN =>
      chkList (fun b trB =>
        if Nat.blt a b then
          match chkKBT_N m R Rec mv k t a b l pr nz false trB with
          | none => none
          | some tr1 => chkKBT_N m R Rec mv k t a b l pr nz true tr1
        else some trB) l trN) l tr

def chkTN (m T : ℕ) (ones : List ℕ) (zers : ℕ) (R : List (ℕ × ℕ)) (mv : Bool) (k : ℕ) :
    ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ) :=
  Nat.rec (motive := fun _ => ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ))
    (fun t l _ _ tr => if !(Nat.beq t 0 && isT T l) then some tr else none)
    (fun k Rec t l pr nz tr =>
      if Nat.beq k 0 && Nat.beq t 0 then (if srch1 T l then some tr else none)
      else if Nat.beq k 0 && Nat.beq t 1 then (if srch1N m T l then some tr else none)
      else if Nat.beq k 1 && Nat.beq t 0 then (if srch2 T l then some tr else none)
      else if Nat.blt (k + 2) (l.length + t) then some tr
      else match tr with
        | [] => none
        | tag :: tr1 =>
          if Nat.beq tag 0 then chkKidsTN m R Rec mv k t l pr nz tr1
          else if Nat.blt tag 64 then (if chkBok1 R nz (tag - 1) (k + 1) l then some tr1 else none)
          else (if (if Nat.beq t 0 then chkCov1 T zers (tag - 64) l else chkSep1 ones m zers (tag - 64) l) then some tr1 else none)) k

def unp9 : List ℕ → List ℕ
  | [] => []
  | w :: ws =>
    (w % 96) :: ((w / 96) % 96) :: ((w / 9216) % 96) :: ((w / 884736) % 96) ::
    ((w / 84934656) % 96) :: ((w / 8153726976) % 96) :: ((w / 782757789696) % 96) ::
    ((w / 75144747810816) % 96) :: (w / 7213895789838336) :: unp9 ws

def rep0 : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | n + 1, acc => 0 :: rep0 n acc

def decRGo : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | 0, _, s :: rest =>
    if Nat.blt s 48 then s :: decRGo 0 0 rest
    else if Nat.blt s 73 then (64 + (s - 48)) :: decRGo 0 0 rest
    else if Nat.blt s 94 then rep0 (s - 71) (decRGo 0 0 rest)
    else if Nat.beq s 94 then decRGo 1 0 rest
    else decRGo 3 0 rest
  | 1, _, p :: rest => decRGo 2 p rest
  | 2, p, q :: rest => (64 + p * 64 + q) :: decRGo 0 0 rest
  | _, _, x :: rest => x :: decRGo 0 0 rest

def decR (l : List ℕ) : List ℕ := decRGo 0 0 l

def chkJobsTN (m T : ℕ) (ones : List ℕ) (zers : ℕ) (R : List (ℕ × ℕ)) (mv : Bool) :
    List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) → List ℕ → Bool
  | [], _ => true
  | (k, t, l, pr, nz) :: js, tr =>
    match chkTN m T ones zers R mv k t l pr nz tr with
    | none => false
    | some tr1 => chkJobsTN m T ones zers R mv js tr1

theorem getD_mem_of_lt : ∀ (xs : List ℕ) (i : ℕ), i < xs.length → xs.getD i 0 ∈ xs
  | _ :: _, 0, _ => List.mem_cons_self
  | _ :: xs, i + 1, hi => List.mem_cons_of_mem _ (getD_mem_of_lt xs i (by simp at hi; omega))

theorem sepS_false_of_chkSep1 {ones : List ℕ} {m zers idx : ℕ} {l : List ℕ}
    (hc : chkSep1 ones m zers idx l = true) : sepS ones zers m l = false := by
  simp only [chkSep1, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', nat_beq_false] at hc
  obtain ⟨hlt, hnz⟩ := hc
  rw [sepS, List.all_eq_false]
  refine ⟨ones.getD idx 0, getD_mem_of_lt ones idx hlt, ?_⟩
  simp only [Nat.beq_eq]
  exact hnz

theorem bok_false_of_chkMvBok1N {R : List (ℕ × ℕ)} {nz l : List ℕ} {i k v a : ℕ}
    (_ : nz.length = R.length) (hc : chkMvBok1 R nz i k v l (v :: rmv a a l) = true) :
    bok R k (v :: rmv a a l) (upd R v l nz) = false ∧
    bok R k (v :: a :: rmv a a l) (upd R v l nz) = false := by
  obtain ⟨e, hmem, hlt0⟩ := chkMvBok1_mem R nz l (v :: rmv a a l) i k v hc
  have hcz1 : czc e.1.1 (v :: rmv a a l) ≤ czc e.1.1 (v :: a :: rmv a a l) := by
    simp only [czc, List.countP_cons]; split_ifs <;> omega
  exact ⟨bok_false_of_mem hmem hlt0,
    bok_false_of_mem hmem (Nat.lt_of_lt_of_le hlt0 (Nat.add_le_add_left hcz1 _))⟩

theorem srch_mvBokN {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} {k t : ℕ}
    {l : List ℕ} {pr : ℕ × ℕ × ℕ × ℕ} {nz : List ℕ}
    (hk : 3 ≤ k) (hb : bok R k l nz = false) :
    srch m T ones zers R k t l pr nz = true := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  have h0 : (Nat.beq r 0 && Nat.beq t 0) = false := and_beq_false _ _ _ _ (by omega)
  have h1 : (Nat.beq r 0 && Nat.beq t 1) = false := and_beq_false _ _ _ _ (by omega)
  have h2 : (Nat.beq r 1 && Nat.beq t 0) = false := and_beq_false _ _ _ _ (by omega)
  change (if Nat.beq r 0 && Nat.beq t 0 then srch1 T l
    else if Nat.beq r 0 && Nat.beq t 1 then srch1N m T l
    else if Nat.beq r 1 && Nat.beq t 0 then srch2 T l
    else prn m T ones zers R r t l nz || chkKids m R (srch m T ones zers R r) r t l pr nz) = true
  rw [h0, h1, h2]
  simp only [Bool.false_eq_true, ite_false, prn, hb, Bool.not_false, Bool.true_or, Bool.or_true]

theorem chkKN_of_chkKNT {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)}
    {Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ)}
    {mv : Bool} {k t a : ℕ} {l : List ℕ} {pr : ℕ × ℕ × ℕ × ℕ} {nz : List ℕ} {tr tr' : List ℕ}
    (ih : ∀ t1 l1 pr1 nz1 t0 t2, nz1.length = R.length →
      Rec t1 l1 pr1 nz1 t0 = some t2 → srch m T ones zers R k t1 l1 pr1 nz1 = true)
    (hlen : nz.length = R.length)
    (ht : chkKNT m R Rec mv k t a l pr nz tr = some tr') :
    chkKN m R (srch m T ones zers R k) k t a l pr nz = true := by
  cases t with
  | zero => simp [chkKN]
  | succ s =>
    unfold chkKNT at ht
    unfold chkKN
    dsimp only at ht ⊢
    by_cases hg : (alw pr 2 a a && nw m (a ^^^ m) l) = true
    · simp only [hg, ite_true] at ht ⊢
      have hlen2 : (upd R (a ^^^ m) l nz).length = R.length := len_upd _ _ _ _ hlen
      by_cases hmvk : (mv && Nat.ble 3 k) = true
      · simp only [hmvk, ite_true] at ht
        cases tr with
        | nil => simp at ht
        | cons tag tr1 =>
          dsimp only at ht
          by_cases htag : tag = 0
          · have hb : Nat.beq tag 0 = true := by rw [Nat.beq_eq]; exact htag
            simp only [hb, ite_true] at ht
            cases h1 : (if Nat.ble ((rmv a a l).length + 1 + s) (k + 1) = true then
                Rec s ((a ^^^ m) :: rmv a a l) (a ^^^ m, 2, a, a) (upd R (a ^^^ m) l nz) tr1
                else some tr1) with
            | none => rw [h1] at ht; simp at ht
            | some tr2 =>
              rw [h1] at ht; dsimp only at ht
              simp only [Bool.and_eq_true]
              constructor
              · by_cases hs1 : Nat.ble ((rmv a a l).length + 1 + s) (k + 1) = true
                · simp only [hs1, ite_true] at h1 ⊢; exact ih _ _ _ _ _ _ hlen2 h1
                · simp [hs1]
              · by_cases hs2 : Nat.ble ((rmv a a l).length + 1 + s + 1) (k + 1) = true
                · simp only [hs2, ite_true] at ht ⊢; exact ih _ _ _ _ _ _ hlen2 ht
                · simp [hs2]
          · have hbf : Nat.beq tag 0 = false := nat_beq_false.2 htag
            simp only [hbf, Bool.false_eq_true, ite_false] at ht
            by_cases hm : chkMvBok1 R nz (tag - 1) k (a ^^^ m) l ((a ^^^ m) :: rmv a a l) = true
            · have hk3 : 3 ≤ k := by simp only [Bool.and_eq_true, Nat.ble_eq] at hmvk; exact hmvk.2
              obtain ⟨hb1, hb2⟩ := bok_false_of_chkMvBok1N hlen hm
              simp only [Bool.and_eq_true]
              constructor
              · by_cases hs1 : Nat.ble ((rmv a a l).length + 1 + s) (k + 1) = true
                · simp only [hs1, ite_true]; exact srch_mvBokN hk3 hb1
                · simp [hs1]
              · by_cases hs2 : Nat.ble ((rmv a a l).length + 1 + s + 1) (k + 1) = true
                · simp only [hs2, ite_true]; exact srch_mvBokN hk3 hb2
                · simp [hs2]
            · simp [hm] at ht
      · have hmvkf : (mv && Nat.ble 3 k) = false := Bool.eq_false_iff.2 hmvk
        simp only [hmvkf, Bool.false_eq_true, ite_false] at ht
        cases h1 : (if Nat.ble ((rmv a a l).length + 1 + s) (k + 1) = true then
            Rec s ((a ^^^ m) :: rmv a a l) (a ^^^ m, 2, a, a) (upd R (a ^^^ m) l nz) tr
            else some tr) with
        | none => rw [h1] at ht; simp at ht
        | some tr2 =>
          rw [h1] at ht; dsimp only at ht
          simp only [Bool.and_eq_true]
          constructor
          · by_cases hs1 : Nat.ble ((rmv a a l).length + 1 + s) (k + 1) = true
            · simp only [hs1, ite_true] at h1 ⊢; exact ih _ _ _ _ _ _ hlen2 h1
            · simp [hs1]
          · by_cases hs2 : Nat.ble ((rmv a a l).length + 1 + s + 1) (k + 1) = true
            · simp only [hs2, ite_true] at ht ⊢; exact ih _ _ _ _ _ _ hlen2 ht
            · simp [hs2]
    · simp [hg]

theorem chkKB_of_chkKBT_N {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)}
    {Rec : ℕ → List ℕ → (ℕ × ℕ × ℕ × ℕ) → List ℕ → List ℕ → Option (List ℕ)}
    {mv : Bool} {k t a b : ℕ} {l : List ℕ} {pr : ℕ × ℕ × ℕ × ℕ} {nz : List ℕ} {d : Bool} {tr tr' : List ℕ}
    (ih : ∀ t1 l1 pr1 nz1 t0 t2, nz1.length = R.length →
      Rec t1 l1 pr1 nz1 t0 = some t2 → srch m T ones zers R k t1 l1 pr1 nz1 = true)
    (hlen : nz.length = R.length)
    (ht : chkKBT_N m R Rec mv k t a b l pr nz d tr = some tr') :
    chkKB m R (srch m T ones zers R k) k t a b l pr nz d = true := by
  unfold chkKBT_N at ht
  unfold chkKB
  dsimp only at ht ⊢
  by_cases hg : (alw pr (if d then 1 else 0) a b && nw m (bop d a b) l) = true
  · simp only [hg, ite_true] at ht ⊢
    have hlen2 : (upd R (bop d a b) l nz).length = R.length := len_upd _ _ _ _ hlen
    by_cases hmvk : (mv && Nat.ble 3 k) = true
    · simp only [hmvk, ite_true] at ht
      cases tr with
      | nil => simp at ht
      | cons tag tr1 =>
        dsimp only at ht
        by_cases htag : tag = 0
        · have hb : Nat.beq tag 0 = true := by rw [Nat.beq_eq]; exact htag
          simp only [hb, ite_true] at ht
          cases h1 : (if Nat.ble ((rmv a b l).length + t) k = true then
              Rec t (bop d a b :: rmv a b l) (bop d a b, if d then 1 else 0, a, b) (upd R (bop d a b) l nz) tr1
              else some tr1) with
          | none => rw [h1] at ht; simp at ht
          | some tr2 =>
            rw [h1] at ht; dsimp only at ht
            cases h2 : (if Nat.ble ((rmv a b l).length + t + 1) k = true then
                Rec t (bop d a b :: a :: rmv a b l) (bop d a b, if d then 1 else 0, a, b) (upd R (bop d a b) l nz) tr2
                else some tr2) with
            | none => rw [h2] at ht; simp at ht
            | some tr3 =>
              rw [h2] at ht; dsimp only at ht
              cases h3 : (if Nat.ble ((rmv a b l).length + t + 1) k = true then
                  Rec t (bop d a b :: b :: rmv a b l) (bop d a b, if d then 1 else 0, a, b) (upd R (bop d a b) l nz) tr3
                  else some tr3) with
              | none => rw [h3] at ht; simp at ht
              | some tr4 =>
                rw [h3] at ht; dsimp only at ht
                simp only [Bool.and_eq_true]
                refine ⟨⟨?_, ?_⟩, ?_⟩
                · by_cases hs1 : Nat.ble ((rmv a b l).length + t) k = true
                  · simp only [hs1, ite_true] at h1 ⊢; exact ih _ _ _ _ _ _ hlen2 h1
                  · simp [hs1]
                · by_cases hs2 : Nat.ble ((rmv a b l).length + t + 1) k = true
                  · simp only [hs2, ite_true] at h2 h3 ⊢
                    exact Bool.and_eq_true_iff.2 ⟨ih _ _ _ _ _ _ hlen2 h2, ih _ _ _ _ _ _ hlen2 h3⟩
                  · simp [hs2]
                · by_cases hs3 : Nat.ble ((rmv a b l).length + t + 2) k = true
                  · simp only [hs3, ite_true] at ht ⊢; exact ih _ _ _ _ _ _ hlen2 ht
                  · simp [hs3]
        · have hbf : Nat.beq tag 0 = false := nat_beq_false.2 htag
          simp only [hbf, Bool.false_eq_true, ite_false] at ht
          by_cases hm : chkMvBok1 R nz (tag - 1) k (bop d a b) l (bop d a b :: rmv a b l) = true
          · have hk3 : 3 ≤ k := by simp only [Bool.and_eq_true, Nat.ble_eq] at hmvk; exact hmvk.2
            obtain ⟨hb1, hb2, hb3, hb4⟩ := bok_false_of_chkMvBok1 hlen hm
            simp only [Bool.and_eq_true]
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · by_cases hs1 : Nat.ble ((rmv a b l).length + t) k = true
              · simp only [hs1, ite_true]; exact srch_mvBokN hk3 hb1
              · simp [hs1]
            · by_cases hs2 : Nat.ble ((rmv a b l).length + t + 1) k = true
              · simp only [hs2, ite_true]
                exact Bool.and_eq_true_iff.2 ⟨srch_mvBokN hk3 hb2, srch_mvBokN hk3 hb3⟩
              · simp [hs2]
            · by_cases hs3 : Nat.ble ((rmv a b l).length + t + 2) k = true
              · simp only [hs3, ite_true]; exact srch_mvBokN hk3 hb4
              · simp [hs3]
          · simp [hm] at ht
    · have hmvkf : (mv && Nat.ble 3 k) = false := Bool.eq_false_iff.2 hmvk
      simp only [hmvkf, Bool.false_eq_true, ite_false] at ht
      cases h1 : (if Nat.ble ((rmv a b l).length + t) k = true then
          Rec t (bop d a b :: rmv a b l) (bop d a b, if d then 1 else 0, a, b) (upd R (bop d a b) l nz) tr
          else some tr) with
      | none => rw [h1] at ht; simp at ht
      | some tr2 =>
        rw [h1] at ht; dsimp only at ht
        cases h2 : (if Nat.ble ((rmv a b l).length + t + 1) k = true then
            Rec t (bop d a b :: a :: rmv a b l) (bop d a b, if d then 1 else 0, a, b) (upd R (bop d a b) l nz) tr2
            else some tr2) with
        | none => rw [h2] at ht; simp at ht
        | some tr3 =>
          rw [h2] at ht; dsimp only at ht
          cases h3 : (if Nat.ble ((rmv a b l).length + t + 1) k = true then
              Rec t (bop d a b :: b :: rmv a b l) (bop d a b, if d then 1 else 0, a, b) (upd R (bop d a b) l nz) tr3
              else some tr3) with
          | none => rw [h3] at ht; simp at ht
          | some tr4 =>
            rw [h3] at ht; dsimp only at ht
            simp only [Bool.and_eq_true]
            refine ⟨⟨?_, ?_⟩, ?_⟩
            · by_cases hs1 : Nat.ble ((rmv a b l).length + t) k = true
              · simp only [hs1, ite_true] at h1 ⊢; exact ih _ _ _ _ _ _ hlen2 h1
              · simp [hs1]
            · by_cases hs2 : Nat.ble ((rmv a b l).length + t + 1) k = true
              · simp only [hs2, ite_true] at h2 h3 ⊢
                exact Bool.and_eq_true_iff.2 ⟨ih _ _ _ _ _ _ hlen2 h2, ih _ _ _ _ _ _ hlen2 h3⟩
              · simp [hs2]
            · by_cases hs3 : Nat.ble ((rmv a b l).length + t + 2) k = true
              · simp only [hs3, ite_true] at ht ⊢; exact ih _ _ _ _ _ _ hlen2 ht
              · simp [hs3]
  · simp [hg]

theorem srch_of_chkTN {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} {mv : Bool} :
    ∀ (k t : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz tr tr' : List ℕ),
      nz.length = R.length → chkTN m T ones zers R mv k t l pr nz tr = some tr' →
      srch m T ones zers R k t l pr nz = true
  | 0, t, l, pr, nz, tr, tr', _, ht => by
    have ht' : (if !(Nat.beq t 0 && isT T l) = true then some tr else none) = some tr' := ht
    show !(Nat.beq t 0 && isT T l) = true
    cases h : Nat.beq t 0 && isT T l with
    | true => simp [h] at ht'
    | false => rfl
  | k + 1, t, l, pr, nz, tr, tr', hlen, ht => by
    have hchk : chkTN m T ones zers R mv (k + 1) t l pr nz tr =
        (if Nat.beq k 0 && Nat.beq t 0 then (if srch1 T l then some tr else none)
         else if Nat.beq k 0 && Nat.beq t 1 then (if srch1N m T l then some tr else none)
         else if Nat.beq k 1 && Nat.beq t 0 then (if srch2 T l then some tr else none)
         else if Nat.blt (k + 2) (l.length + t) then some tr
         else match tr with
           | [] => none
           | tag :: tr1 =>
             if Nat.beq tag 0 then chkKidsTN m R (chkTN m T ones zers R mv k) mv k t l pr nz tr1
             else if Nat.blt tag 64 then (if chkBok1 R nz (tag - 1) (k + 1) l then some tr1 else none)
             else (if (if Nat.beq t 0 then chkCov1 T zers (tag - 64) l else chkSep1 ones m zers (tag - 64) l) then some tr1 else none)) := by
      cases tr <;> simp only [chkTN]
    have hsrch : srch m T ones zers R (k + 1) t l pr nz =
        (if Nat.beq k 0 && Nat.beq t 0 then srch1 T l
         else if Nat.beq k 0 && Nat.beq t 1 then srch1N m T l
         else if Nat.beq k 1 && Nat.beq t 0 then srch2 T l
         else prn m T ones zers R k t l nz || chkKids m R (srch m T ones zers R k) k t l pr nz) := by
      simp only [srch]
    rw [hchk] at ht
    rw [hsrch]
    by_cases hk0 : (Nat.beq k 0 && Nat.beq t 0) = true
    · simp only [hk0, ite_true] at ht ⊢
      by_cases h : srch1 T l = true
      · exact h
      · simp [h] at ht
    · have hk0f : (Nat.beq k 0 && Nat.beq t 0) = false := Bool.eq_false_iff.2 hk0
      simp only [hk0f, Bool.false_eq_true, ite_false] at ht ⊢
      by_cases hk1 : (Nat.beq k 0 && Nat.beq t 1) = true
      · simp only [hk1, ite_true] at ht ⊢
        by_cases h : srch1N m T l = true
        · exact h
        · simp [h] at ht
      · have hk1f : (Nat.beq k 0 && Nat.beq t 1) = false := Bool.eq_false_iff.2 hk1
        simp only [hk1f, Bool.false_eq_true, ite_false] at ht ⊢
        by_cases hk2 : (Nat.beq k 1 && Nat.beq t 0) = true
        · simp only [hk2, ite_true] at ht ⊢
          by_cases h : srch2 T l = true
          · exact h
          · simp [h] at ht
        · have hk2f : (Nat.beq k 1 && Nat.beq t 0) = false := Bool.eq_false_iff.2 hk2
          simp only [hk2f, Bool.false_eq_true, ite_false] at ht ⊢
          by_cases hlenl : Nat.blt (k + 2) (l.length + t) = true
          · simp only [prn, hlenl, Bool.true_or]
          · have hlenlf : Nat.blt (k + 2) (l.length + t) = false := Bool.eq_false_iff.2 hlenl
            simp only [hlenlf, Bool.false_eq_true, ite_false] at ht
            cases tr with
            | nil => simp at ht
            | cons tag tr1 =>
              dsimp only at ht
              by_cases htag : tag = 0
              · have htb : Nat.beq tag 0 = true := by rw [Nat.beq_eq]; exact htag
                simp only [htb, ite_true] at ht
                unfold chkKidsTN at ht
                have ih := fun t1 l1 pr1 nz1 t0 t2 hl1 h => @srch_of_chkTN m T zers ones R mv k t1 l1 pr1 nz1 t0 t2 hl1 h
                apply Bool.or_eq_true_iff.2; right
                simp only [chkKids, List.all_eq_true, Bool.and_eq_true]
                intro a ha
                obtain ⟨tA, tA', htA⟩ := chkList_ok l tr1 tr' ht a ha
                dsimp only at htA
                cases hrN : (match t with | 0 => some tA | _ => chkKNT m R (chkTN m T ones zers R mv k) mv k t a l pr nz tA) with
                | none => rw [hrN] at htA; simp at htA
                | some trN =>
                  rw [hrN] at htA; dsimp only at htA
                  constructor
                  · cases t with
                    | zero => simp at hrN ⊢
                    | succ s => exact chkKN_of_chkKNT ih hlen hrN
                  · intro b hb
                    by_cases hab : Nat.blt a b = true
                    · simp only [hab, ite_true, Bool.and_eq_true]
                      obtain ⟨tB, tB', htB⟩ := chkList_ok l trN tA' htA b hb
                      simp only [hab, ite_true] at htB
                      cases hf : chkKBT_N m R (chkTN m T ones zers R mv k) mv k t a b l pr nz false tB with
                      | none => rw [hf] at htB; simp at htB
                      | some t1 =>
                        rw [hf] at htB; dsimp only at htB
                        exact ⟨chkKB_of_chkKBT_N ih hlen hf, chkKB_of_chkKBT_N ih hlen htB⟩
                    · simp [hab]
              · have htbf : Nat.beq tag 0 = false := nat_beq_false.2 htag
                simp only [htbf, Bool.false_eq_true, ite_false] at ht
                apply Bool.or_eq_true_iff.2; left
                by_cases hlt64 : Nat.blt tag 64 = true
                · simp only [hlt64, ite_true] at ht
                  by_cases hb1 : chkBok1 R nz (tag - 1) (k + 1) l = true
                  · simp only [prn, bok_false_of_chkBok1 hlen hb1, Bool.not_false, Bool.true_or, Bool.or_true]
                  · simp [hb1] at ht
                · have hlt64f : Nat.blt tag 64 = false := Bool.eq_false_iff.2 hlt64
                  simp only [hlt64f, Bool.false_eq_true, ite_false] at ht
                  by_cases ht0 : Nat.beq t 0 = true
                  · simp only [ht0, ite_true] at ht
                    by_cases hc1 : chkCov1 T zers (tag - 64) l = true
                    · simp only [prn, ht0, ite_true, covM_false_of_chkCov1 hc1, Bool.not_false, Bool.or_true]
                    · simp [hc1] at ht
                  · have ht0f : Nat.beq t 0 = false := Bool.eq_false_iff.2 ht0
                    simp only [ht0f, Bool.false_eq_true, ite_false] at ht
                    by_cases hs1 : chkSep1 ones m zers (tag - 64) l = true
                    · simp only [prn, ht0f, Bool.false_eq_true, ite_false, sepS_false_of_chkSep1 hs1, Bool.not_false, Bool.or_true]
                    · simp [hs1] at ht

theorem all_sJ_of_chkJobsTN {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} {mv : Bool} :
    ∀ (J : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)) (tr : List ℕ),
      (∀ j ∈ J, j.2.2.2.2.length = R.length) →
      chkJobsTN m T ones zers R mv J tr = true →
      J.all (sJ m T ones zers R) = true
  | [], _, _, _ => rfl
  | (k, t, l, pr, nz) :: js, tr, hinv, hchk => by
    simp only [chkJobsTN] at hchk
    cases h0 : chkTN m T ones zers R mv k t l pr nz tr with
    | none => simp [h0] at hchk
    | some tr1 =>
      simp only [h0] at hchk
      have hhead := hinv (k, t, l, pr, nz) List.mem_cons_self
      have hs := @srch_of_chkTN m T zers ones R mv k t l pr nz tr tr1 hhead h0
      have htail : js.all (sJ m T ones zers R) = true :=
        all_sJ_of_chkJobsTN js tr1 (fun j hj => hinv j (List.mem_cons_of_mem _ hj)) hchk
      simp [sJ, hs, htail]

theorem jobs0N_len (ones : List ℕ) (zers m : ℕ) (R : List (ℕ × ℕ)) (b : List ℕ) (L : ℕ) :
    ∀ j ∈ jobs0N ones zers m R b L, j.2.2.2.2.length = R.length := by
  intro j hj
  simp only [jobs0N, List.mem_flatMap, List.mem_map, List.mem_filter] at hj
  rcases hj with ⟨_, _, _, _, _, _, rfl⟩
  simp

theorem all_len_of_decide {R : List (ℕ × ℕ)} {J : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)}
    (h : J.all (fun j => Nat.beq j.2.2.2.2.length R.length) = true) :
    ∀ j ∈ J, j.2.2.2.2.length = R.length :=
  fun j hj => by simpa [Nat.beq_eq] using List.all_eq_true.1 h j hj

theorem exN_len {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} :
    ∀ (d : ℕ) (J : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)),
      (∀ j ∈ J, j.2.2.2.2.length = R.length) →
      ∀ j ∈ exN m T ones zers R d J, j.2.2.2.2.length = R.length
  | 0, _, hJ, j, hj => hJ j hj
  | d + 1, J, hJ, j, hj => by
    refine exN_len d _ ?_ j hj
    intro x hx
    simp only [List.mem_flatMap] at hx
    rcases hx with ⟨⟨k, t, l, pr, nz⟩, hy, hxy⟩
    have hlen := hJ _ hy
    cases k with
    | zero =>
      simp only [ex1, List.mem_singleton] at hxy
      subst hxy; exact hlen
    | succ k =>
      simp only [ex1] at hxy
      split_ifs at hxy with hk0 hk1 hk2 hp
      · simp only [List.mem_singleton] at hxy; subst hxy; exact hlen
      · simp only [List.mem_singleton] at hxy; subst hxy; exact hlen
      · simp only [List.mem_singleton] at hxy; subst hxy; exact hlen
      · simp at hxy
      · simp only [List.mem_map] at hxy
        rcases hxy with ⟨e, he, rfl⟩
        simp only [kids, List.mem_flatMap, List.mem_append] at he
        rcases he with ⟨a, _, he | he⟩
        · cases t with
          | zero => simp [kN] at he
          | succ s =>
            simp only [kN] at he
            by_cases hal : (alw pr 2 a a && nw m (a ^^^ m) l) = true
            · simp only [hal, ite_true, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at he
              rcases he.1 with rfl | rfl <;> exact len_upd _ _ _ _ hlen
            · simp only [hal, ite_false] at he; simp at he
        · rcases he with ⟨b, _, he⟩
          by_cases hab : Nat.blt a b = true
          · simp only [hab, ite_true] at he
            rcases List.mem_append.1 he with h | h
            · simp only [kB, Bool.false_eq_true, ite_false] at h
              by_cases hal : (alw pr 0 a b && nw m (bop false a b) l) = true
              · simp only [hal, ite_true, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at h
                rcases h.1 with rfl | rfl | rfl | rfl <;> exact len_upd _ _ _ _ hlen
              · simp only [hal, ite_false] at h; simp at h
            · simp only [kB, ite_true] at h
              by_cases hal : (alw pr 1 a b && nw m (bop true a b) l) = true
              · simp only [hal, ite_true, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at h
                rcases h.1 with rfl | rfl | rfl | rfl <;> exact len_upd _ _ _ _ hlen
              · simp only [hal, ite_false] at h; simp at h
          · simp only [hab, ite_false] at he; simp at he

theorem exN_filter_jobs0N_len {m T zers : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)}
    {b : List ℕ} {d L : ℕ} {p : (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) → Bool} :
    ∀ j ∈ exN m T ones zers R d ((jobs0N ones zers m R b L).filter p),
      j.2.2.2.2.length = R.length :=
  fun j hj => exN_len d _ (fun x hx => jobs0N_len ones zers m R b L x (List.mem_filter.1 hx).1) j hj

theorem mem_rmv {a b x : ℕ} {l : List ℕ} : x ∈ rmv a b l ↔ x ∈ l ∧ x ≠ a ∧ x ≠ b := by
  simp [rmv, List.mem_filter, Nat.beq_eq, nat_beq_false]

theorem nw_ok {m v : ℕ} {l : List ℕ} {S : Finset ℕ} (hS : l.toFinset = S) (h : v ∉ Cl m S) :
    nw m v l = true := by
  simp only [mem_Cl, not_or] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h4 : (l.any fun x => Nat.beq x v) = false := by
    rw [List.any_eq_false]
    intro x hx e
    rw [Nat.beq_eq] at e
    subst e
    exact h1 (by rw [← hS]; exact List.mem_toFinset.2 hx)
  simp [nw, nat_beq_false, h2, h3, h4]

theorem nodup_single {l : List ℕ} {T : ℕ} (hl : l.Nodup) (h : l.toFinset = {T}) : l = [T] := by
  have hc := List.toFinset_card_of_nodup hl
  rw [h, Finset.card_singleton] at hc
  rcases l with _ | ⟨x, _ | ⟨y, l'⟩⟩
  · simp at hc
  · have hx : x ∈ ({T} : Finset ℕ) := by rw [← h]; simp
    simp only [Finset.mem_singleton] at hx
    rw [hx]
  · simp at hc

theorem mem_kN {m k t a : ℕ} {R : List (ℕ × ℕ)} {l nz : List ℕ} {pr : ℕ × ℕ × ℕ × ℕ} (ha : a ∈ l)
    (hnw : nw m (a ^^^ m) l = true) (hal : alw pr 2 a a = true) :
    ∀ c ∈ [(a ^^^ m) :: rmv a a l, (a ^^^ m) :: a :: rmv a a l], c.length + t ≤ k + 1 →
      (t, c, (a ^^^ m, 2, a, a), upd R (a ^^^ m) l nz) ∈ kids m R k (t + 1) l pr nz := by
  intro c hc hlen
  simp only [kids, List.mem_flatMap]
  refine ⟨a, ha, List.mem_append_left _ ?_⟩
  simp only [kN, hnw, hal, Bool.and_self, ite_true, List.mem_filter, List.mem_cons, List.mem_nil_iff,
    or_false, Prod.mk.injEq, true_and, and_true, Nat.ble_eq]
  exact ⟨by simpa using hc, hlen⟩

theorem mem_kB {m k t a b : ℕ} {d : Bool} {R : List (ℕ × ℕ)} {l nz : List ℕ} {pr : ℕ × ℕ × ℕ × ℕ}
    (ha : a ∈ l) (hb : b ∈ l) (hlt : a < b) (hnw : nw m (bop d a b) l = true)
    (hal : alw pr (if d then 1 else 0) a b = true) :
    ∀ c ∈ [bop d a b :: rmv a b l, bop d a b :: a :: rmv a b l, bop d a b :: b :: rmv a b l,
      bop d a b :: a :: b :: rmv a b l], c.length + t ≤ k + 1 →
      (t, c, (bop d a b, if d then 1 else 0, a, b), upd R (bop d a b) l nz) ∈ kids m R k t l pr nz := by
  intro c hc hlen
  simp only [kids, List.mem_flatMap]
  refine ⟨a, ha, List.mem_append_right _ (List.mem_flatMap.2 ⟨b, hb, ?_⟩)⟩
  have hltb : Nat.blt a b = true := by simp [Nat.blt_eq, hlt]
  rw [if_pos hltb]
  have hc' : (t, c, (bop d a b, if d then 1 else 0, a, b), upd R (bop d a b) l nz) ∈ kB m R k t a b l pr nz d := by
    simp only [kB, hnw, hal, Bool.and_self, ite_true, List.mem_filter, List.mem_cons, List.mem_nil_iff,
      or_false, Prod.mk.injEq, true_and, and_true, Nat.ble_eq]
    exact ⟨by simpa using hc, hlen⟩
  cases d
  · exact List.mem_append_left _ hc'
  · exact List.mem_append_right _ hc'

theorem pick1 {l : List ℕ} {U : Finset ℕ} {a v : ℕ} {R : List ℕ → Prop} (hl : l.Nodup)
    (hS : ∀ x, x ∈ l ↔ x = a ∨ x ∈ U) (hv : v ∉ l)
    (h1 : R (v :: rmv a a l)) (h2 : R (v :: a :: rmv a a l)) :
    ∃ c : List ℕ, c.Nodup ∧ c.toFinset = insert v U ∧ R c := by
  have ha : a ∈ l := (hS a).2 (Or.inl rfl)
  have hva : v ≠ a := fun e => hv (e ▸ ha)
  have hvr : v ∉ rmv a a l := fun h => hv (mem_rmv.1 h).1
  have har : a ∉ rmv a a l := fun h => (mem_rmv.1 h).2.1 rfl
  have hr : (rmv a a l).Nodup := hl.filter _
  by_cases haU : a ∈ U
  · refine ⟨_, ?_, ?_, h2⟩
    · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨har, hr⟩⟩
      simp only [List.mem_cons, not_or]
      exact ⟨hva, hvr⟩
    · ext x
      simp only [List.mem_toFinset, List.mem_cons, mem_rmv, hS, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [haU]
      · simp [hxa]
  · refine ⟨_, ?_, ?_, h1⟩
    · exact List.nodup_cons.2 ⟨hvr, hr⟩
    · ext x
      simp only [List.mem_toFinset, List.mem_cons, mem_rmv, hS, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [haU]
      · simp [hxa]

theorem pick2 {l : List ℕ} {U : Finset ℕ} {a b v : ℕ} {R : List ℕ → Prop} (hab : a ≠ b) (hl : l.Nodup)
    (hS : ∀ x, x ∈ l ↔ x = a ∨ x = b ∨ x ∈ U) (hv : v ∉ l)
    (h1 : R (v :: rmv a b l)) (h2 : R (v :: a :: rmv a b l)) (h3 : R (v :: b :: rmv a b l))
    (h4 : R (v :: a :: b :: rmv a b l)) :
    ∃ c : List ℕ, c.Nodup ∧ c.toFinset = insert v U ∧ R c := by
  have ha : a ∈ l := (hS a).2 (Or.inl rfl)
  have hb : b ∈ l := (hS b).2 (Or.inr (Or.inl rfl))
  have hva : v ≠ a := fun e => hv (e ▸ ha)
  have hvb : v ≠ b := fun e => hv (e ▸ hb)
  have hvr : v ∉ rmv a b l := fun h => hv (mem_rmv.1 h).1
  have har : a ∉ rmv a b l := fun h => (mem_rmv.1 h).2.1 rfl
  have hbr : b ∉ rmv a b l := fun h => (mem_rmv.1 h).2.2 rfl
  have hr : (rmv a b l).Nodup := hl.filter _
  by_cases haU : a ∈ U <;> by_cases hbU : b ∈ U
  · refine ⟨_, ?_, ?_, h4⟩
    · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨hbr, hr⟩⟩⟩
      · simp only [List.mem_cons, not_or]; exact ⟨hva, hvb, hvr⟩
      · simp only [List.mem_cons, not_or]; exact ⟨hab, har⟩
    · ext x
      simp only [List.mem_toFinset, List.mem_cons, mem_rmv, hS, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [haU]
      · by_cases hxb : x = b
        · subst hxb; simp [hbU]
        · simp [hxa, hxb]
  · refine ⟨_, ?_, ?_, h2⟩
    · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨har, hr⟩⟩
      simp only [List.mem_cons, not_or]; exact ⟨hva, hvr⟩
    · ext x
      simp only [List.mem_toFinset, List.mem_cons, mem_rmv, hS, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [haU]
      · by_cases hxb : x = b
        · subst hxb; simp [hbU, hxa]
        · simp [hxa, hxb]
  · refine ⟨_, ?_, ?_, h3⟩
    · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨hbr, hr⟩⟩
      simp only [List.mem_cons, not_or]; exact ⟨hvb, hvr⟩
    · ext x
      simp only [List.mem_toFinset, List.mem_cons, mem_rmv, hS, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [haU, hab]
      · by_cases hxb : x = b
        · subst hxb; simp [hbU]
        · simp [hxa, hxb]
  · refine ⟨_, ?_, ?_, h1⟩
    · exact List.nodup_cons.2 ⟨hvr, hr⟩
    · ext x
      simp only [List.mem_toFinset, List.mem_cons, mem_rmv, hS, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [haU, hab]
      · by_cases hxb : x = b
        · subst hxb; simp [hbU, hxa]
        · simp [hxa, hxb]

def mvv (m d a b : ℕ) : ℕ := if d = 2 then a ^^^ m else bop (decide (d = 1)) a b

def dt (d : ℕ) : ℕ := if d = 2 then 1 else 0

def St (m : ℕ) (S S' : Finset ℕ) (d a b : ℕ) : Prop :=
  ∃ U, S = insert a (insert b U) ∧ S' = insert (mvv m d a b) U ∧ ((d = 2 ∧ b = a) ∨ (d < 2 ∧ a < b))

def FMv (m T k t : ℕ) (S : Finset ℕ) (d a b : ℕ) : Prop :=
  ∃ S', St m S S' d a b ∧ dt d ≤ t ∧ Fr m T k (t - dt d) S'

theorem mvv_bool (m a b : ℕ) (d : Bool) : mvv m (if d then 1 else 0) a b = bop d a b := by
  cases d <;> simp [mvv]

theorem fr_fm {m T k t : ℕ} {S : Finset ℕ} (h : Fr m T (k + 1) t S) : ∃ d a b, FMv m T k t S d a b := by
  unfold Fr at h
  rcases h with ⟨s, a, U, rfl, rfl, h⟩ | ⟨d, a, b, U, hab, rfl, h⟩
  · refine ⟨2, a, a, insert (a ^^^ m) U, ⟨U, by simp, by simp [mvv], Or.inl ⟨rfl, rfl⟩⟩, by simp [dt], ?_⟩
    simpa [dt] using h
  · rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · refine ⟨if d then 1 else 0, a, b, insert (bop d a b) U, ⟨U, rfl, by rw [mvv_bool], Or.inr ⟨?_, hlt⟩⟩,
        by cases d <;> simp [dt], ?_⟩
      · cases d <;> simp
      · cases d <;> simpa [dt] using h
    · refine ⟨if d then 1 else 0, b, a, insert (bop d a b) U, ⟨U, Finset.insert_comm _ _ _,
        by rw [mvv_bool, bop_comm], Or.inr ⟨?_, hlt⟩⟩, by cases d <;> simp [dt], ?_⟩
      · cases d <;> simp
      · cases d <;> simpa [dt] using h

theorem fm_fr {m T k t : ℕ} {S : Finset ℕ} {d a b : ℕ} (h : FMv m T k t S d a b) : Fr m T (k + 1) t S := by
  obtain ⟨S', ⟨U, rfl, rfl, hc⟩, hdt, hF⟩ := h
  rcases hc with ⟨rfl, hba⟩ | ⟨hd, hab⟩
  · subst b
    simp only [dt, ite_true] at hdt hF
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have e : insert a (insert a U) = insert a U := Finset.insert_eq_of_mem (Finset.mem_insert_self a U)
    rw [e]
    exact Fr.neg a (by simpa [mvv] using hF)
  · have hd2 : d ≠ 2 := by omega
    simp only [dt, hd2, ite_false, Nat.sub_zero] at hF
    exact Fr.two (decide (d = 1)) a b (by omega) (by simpa [mvv, hd2] using hF)

theorem st_swap {m : ℕ} {S S1 S2 : Finset ℕ} {d1 a1 b1 d2 a2 b2 : ℕ}
    (h1 : St m S S1 d1 a1 b1) (h2 : St m S1 S2 d2 a2 b2)
    (ha : a2 ≠ mvv m d1 a1 b1) (hb : b2 ≠ mvv m d1 a1 b1) :
    ∃ S1', St m S S1' d2 a2 b2 ∧ St m S1' S2 d1 a1 b1 := by
  classical
  obtain ⟨U1, hS, hS1, hc1⟩ := h1
  obtain ⟨U2, hS1', hS2, hc2⟩ := h2
  generalize hv1 : mvv m d1 a1 b1 = v1 at hS1 ha hb
  generalize hv2 : mvv m d2 a2 b2 = v2 at hS2
  have mS : ∀ x, x ∈ S ↔ x = a1 ∨ x = b1 ∨ x ∈ U1 := fun x => by rw [hS]; simp
  have mS1 : ∀ x, x ∈ S1 ↔ x = v1 ∨ x ∈ U1 := fun x => by rw [hS1]; simp
  have mS1' : ∀ x, x ∈ S1 ↔ x = a2 ∨ x = b2 ∨ x ∈ U2 := fun x => by rw [hS1']; simp
  have mS2 : ∀ x, x ∈ S2 ↔ x = v2 ∨ x ∈ U2 := fun x => by rw [hS2]; simp
  have ha2S : a2 ∈ S := by
    have h := (mS1' a2).2 (Or.inl rfl)
    rcases (mS1 a2).1 h with h | h
    · exact absurd h ha
    · exact (mS a2).2 (Or.inr (Or.inr h))
  have hb2S : b2 ∈ S := by
    have h := (mS1' b2).2 (Or.inr (Or.inl rfl))
    rcases (mS1 b2).1 h with h | h
    · exact absurd h hb
    · exact (mS b2).2 (Or.inr (Or.inr h))
  have hv1U2 : v1 ∈ U2 := by
    rcases (mS1' v1).1 ((mS1 v1).2 (Or.inl rfl)) with h | h | h
    · exact absurd h.symm ha
    · exact absurd h.symm hb
    · exact h
  let U2' : Finset ℕ := S.filter (fun x => x ≠ a2 ∧ x ≠ b2) ∪
    ({a2, b2} : Finset ℕ).filter (fun x => x = a1 ∨ x = b1 ∨ x ∈ S2)
  let U1' : Finset ℕ := (insert v2 U2').filter (fun x => x ≠ a1 ∧ x ≠ b1) ∪
    ({a1, b1} : Finset ℕ).filter (fun x => x ∈ S2)
  have mU2' : ∀ x, x ∈ U2' ↔ (x ∈ S ∧ x ≠ a2 ∧ x ≠ b2) ∨ ((x = a2 ∨ x = b2) ∧ (x = a1 ∨ x = b1 ∨ x ∈ S2)) := by
    intro x; simp [U2']
  have mU1' : ∀ x, x ∈ U1' ↔ ((x = v2 ∨ x ∈ U2') ∧ x ≠ a1 ∧ x ≠ b1) ∨ ((x = a1 ∨ x = b1) ∧ x ∈ S2) := by
    intro x; simp [U1']
  have ha1 : a1 ∈ insert v2 U2' := by
    rw [Finset.mem_insert, mU2']
    by_cases h : a1 = a2 ∨ a1 = b2
    · exact Or.inr (Or.inr ⟨h, Or.inl rfl⟩)
    · push Not at h
      exact Or.inr (Or.inl ⟨(mS a1).2 (Or.inl rfl), h.1, h.2⟩)
  have hb1 : b1 ∈ insert v2 U2' := by
    rw [Finset.mem_insert, mU2']
    by_cases h : b1 = a2 ∨ b1 = b2
    · exact Or.inr (Or.inr ⟨h, Or.inr (Or.inl rfl)⟩)
    · push Not at h
      exact Or.inr (Or.inl ⟨(mS b1).2 (Or.inr (Or.inl rfl)), h.1, h.2⟩)
  refine ⟨insert v2 U2', ⟨U2', ?_, by rw [hv2], hc2⟩, ⟨U1', ?_, ?_, hc1⟩⟩
  · ext x
    rw [Finset.mem_insert, Finset.mem_insert, mU2']
    constructor
    · intro hx
      by_cases h1 : x = a2
      · exact Or.inl h1
      · by_cases h2 : x = b2
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl ⟨hx, h1, h2⟩))
    · rintro (rfl | rfl | ⟨hx, _, _⟩ | ⟨rfl | rfl, _⟩)
      · exact ha2S
      · exact hb2S
      · exact hx
      · exact ha2S
      · exact hb2S
  · ext x
    rw [show x ∈ insert a1 (insert b1 U1') ↔ x = a1 ∨ x = b1 ∨ x ∈ U1' by simp, mU1']
    constructor
    · intro hx
      by_cases h1 : x = a1
      · exact Or.inl h1
      · by_cases h2 : x = b1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl ⟨(Finset.mem_insert.1 hx), h1, h2⟩))
    · rintro (rfl | rfl | ⟨hx, _, _⟩ | ⟨rfl | rfl, _⟩)
      · exact ha1
      · exact hb1
      · exact Finset.mem_insert.2 hx
      · exact ha1
      · exact hb1
  · ext x
    rw [hv1, Finset.mem_insert, mU1']
    constructor
    · intro hx
      by_cases hx1 : x = v1
      · exact Or.inl hx1
      · right
        by_cases hab : x = a1 ∨ x = b1
        · exact Or.inr ⟨hab, hx⟩
        · push Not at hab
          refine Or.inl ⟨?_, hab.1, hab.2⟩
          rcases (mS2 x).1 hx with hx' | hx'
          · exact Or.inl hx'
          · right
            rw [mU2']
            have hxS1 : x ∈ S1 := (mS1' x).2 (Or.inr (Or.inr hx'))
            have hxU1 : x ∈ U1 := ((mS1 x).1 hxS1).resolve_left hx1
            have hxS : x ∈ S := (mS x).2 (Or.inr (Or.inr hxU1))
            by_cases h2 : x = a2 ∨ x = b2
            · exact Or.inr ⟨h2, Or.inr (Or.inr hx)⟩
            · push Not at h2
              exact Or.inl ⟨hxS, h2.1, h2.2⟩
    · rintro (rfl | ⟨⟨rfl | hx, h1, h2⟩ | ⟨_, hx⟩⟩)
      · exact (mS2 _).2 (Or.inr hv1U2)
      · exact (mS2 _).2 (Or.inl rfl)
      · rw [mU2'] at hx
        rcases hx with ⟨hxS, h3, h4⟩ | ⟨_, hx⟩
        · rcases (mS x).1 hxS with rfl | rfl | hxU1
          · exact absurd rfl h1
          · exact absurd rfl h2
          · have hxS1 : x ∈ S1 := (mS1 x).2 (Or.inr hxU1)
            rcases (mS1' x).1 hxS1 with rfl | rfl | hx2
            · exact absurd rfl h3
            · exact absurd rfl h4
            · exact (mS2 x).2 (Or.inr hx2)
        · rcases hx with rfl | rfl | hx
          · exact absurd rfl h1
          · exact absurd rfl h2
          · exact hx
      · exact hx

theorem klt_total {d a b d' a' b' : ℕ} (h : klt d a b d' a' b' = false) (hne : ¬ (d = d' ∧ a = a' ∧ b = b')) :
    klt d' a' b' d a b = true := by
  simp only [klt, Bool.or_eq_false_iff, Bool.and_eq_false_iff, nat_beq_false, nat_blt_false] at h
  simp only [klt, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq]
  omega

theorem fm_min {m T k t : ℕ} {S : Finset ℕ} (h : ∃ d a b, FMv m T k t S d a b) :
    ∃ d a b, FMv m T k t S d a b ∧ ∀ d' a' b', FMv m T k t S d' a' b' → klt d' a' b' d a b = false := by
  classical
  have hA : ∃ a, ∃ d b, FMv m T k t S d a b := by
    obtain ⟨d, a, b, h⟩ := h; exact ⟨a, d, b, h⟩
  have hB : ∃ b, ∃ d, FMv m T k t S d (Nat.find hA) b := by
    obtain ⟨d, b, h⟩ := Nat.find_spec hA; exact ⟨b, d, h⟩
  have hD : ∃ d, FMv m T k t S d (Nat.find hA) (Nat.find hB) := Nat.find_spec hB
  refine ⟨Nat.find hD, Nat.find hA, Nat.find hB, Nat.find_spec hD, ?_⟩
  intro d' a' b' h'
  simp only [klt, Bool.or_eq_false_iff, Bool.and_eq_false_iff, nat_beq_false, nat_blt_false]
  have e1 : Nat.find hA ≤ a' := Nat.find_min' hA ⟨d', b', h'⟩
  refine ⟨by omega, ?_⟩
  by_cases ea : a' = Nat.find hA
  · right
    have h'' : FMv m T k t S d' (Nat.find hA) b' := ea ▸ h'
    have e2 : Nat.find hB ≤ b' := Nat.find_min' hB ⟨d', h''⟩
    refine ⟨by omega, ?_⟩
    by_cases eb : b' = Nat.find hB
    · right
      have h3 : FMv m T k t S d' (Nat.find hA) (Nat.find hB) := eb ▸ h''
      have e3 : Nat.find hD ≤ d' := Nat.find_min' hD h3
      omega
    · left; exact eb
  · left; exact ea

def Inv (m T k t : ℕ) (S : Finset ℕ) (pr : ℕ × ℕ × ℕ × ℕ) : Prop :=
  pr.1 ≠ 0 → pr.1 ∈ S ∧ pr.1 = mvv m pr.2.1 pr.2.2.1 pr.2.2.2 ∧
    ∀ k' d a b, k = k' + 1 → FMv m T k' t S d a b → a ≠ pr.1 → b ≠ pr.1 →
      klt d a b pr.2.1 pr.2.2.1 pr.2.2.2 = false

theorem inv_child {m T k t : ℕ} {S S1 : Finset ℕ} {d1 a1 b1 : ℕ} (hst : St m S S1 d1 a1 b1)
    (hdt : dt d1 ≤ t)
    (hmin : ∀ d' a' b', FMv m T k t S d' a' b' → klt d' a' b' d1 a1 b1 = false) :
    Inv m T k (t - dt d1) S1 (mvv m d1 a1 b1, d1, a1, b1) := by
  intro _
  obtain ⟨U, hS, hS1, hc⟩ := hst
  refine ⟨by rw [hS1]; exact Finset.mem_insert_self _ _, rfl, ?_⟩
  intro k' d a b hk hfm ha hb
  obtain ⟨S2, hst2, hdt2, hF2⟩ := hfm
  by_contra hlt
  simp only [Bool.not_eq_false] at hlt
  obtain ⟨S1', hs1, hs2⟩ := st_swap ⟨U, hS, hS1, hc⟩ hst2 ha hb
  have hfm' : FMv m T k t S d a b := by
    refine ⟨S1', hs1, ?_, ?_⟩
    · simp only [dt] at hdt hdt2 ⊢; split_ifs at hdt hdt2 ⊢ <;> omega
    · subst hk
      refine fm_fr ⟨S2, hs2, ?_, ?_⟩
      · simp only [dt] at hdt hdt2 ⊢; split_ifs at hdt hdt2 ⊢ <;> omega
      · have e : t - dt d - dt d1 = t - dt d1 - dt d := by omega
        rw [e]; exact hF2
  have := hmin d a b hfm'
  rw [this] at hlt
  exact Bool.false_ne_true hlt

def RF (m T : ℕ) (u : Bool) (R : List (ℕ × ℕ)) (B : Finset ℕ) : Prop :=
  ∀ e ∈ R, 1 ≤ e.2 ∧ e.1 &&& m = e.1 ∧ ∀ q < e.2, ¬ Rch e.1 (T &&& e.1) u q (Cl e.1 (Im e.1 B))

def BInv (T : ℕ) (u : Bool) (R : List (ℕ × ℕ)) (nz : List ℕ) (S B : Finset ℕ) : Prop :=
  nz.length = R.length ∧ ∀ e ∈ R.zip nz, ∀ q, Rch e.1.1 (T &&& e.1.1) u q (Cl e.1.1 (Im e.1.1 S)) →
    Rch e.1.1 (T &&& e.1.1) u (q + e.2) (Cl e.1.1 (Im e.1.1 B))

theorem zip_upd (v : ℕ) (l : List ℕ) : ∀ (R : List (ℕ × ℕ)) (nz : List ℕ), nz.length = R.length →
    R.zip (upd R v l nz) = (R.zip nz).map (fun e => (e.1, if trivz e.1.1 v l = true then e.2 else e.2 + 1))
  | [], _, _ => by simp [upd]
  | r :: R, [], h => by simp at h
  | r :: R, n :: nz, h => by
    have ih := zip_upd v l R nz (by simpa using h)
    simp only [upd, List.zip_cons_cons, List.map_cons] at ih ⊢
    rw [ih]

theorem zip_zero : ∀ (R : List (ℕ × ℕ)) (e : (ℕ × ℕ) × ℕ), e ∈ R.zip (R.map fun _ => 0) → e.2 = 0
  | [], e, h => by simp at h
  | r :: R, e, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact zip_zero R e h

theorem binv_root {T : ℕ} {u : Bool} {R : List (ℕ × ℕ)} {S B : Finset ℕ} (h : S ⊆ B) :
    BInv T u R (R.map fun _ => 0) S B := by
  refine ⟨by simp, ?_⟩
  intro e he q hr
  rw [zip_zero R e he, Nat.add_zero]
  refine hr.mono le_rfl ?_
  intro x hx
  rcases mem_ClIm.1 hx with ⟨w, hw, rfl⟩ | h0 | h1
  · exact mem_ClIm.2 (Or.inl ⟨w, h hw, rfl⟩)
  · exact Or.inr (Or.inl h0)
  · exact Or.inr (Or.inr h1)

theorem binv_child {T v : ℕ} {u : Bool} {R : List (ℕ × ℕ)} {nz l : List ℕ} {S S' B : Finset ℕ}
    (hB : BInv T u R nz S B) (hl : l.toFinset = S) (hsub : S' ⊆ insert v S)
    (hstep : ∀ e ∈ R, ∀ q, Rch e.1 (T &&& e.1) u q (insert (v &&& e.1) (Cl e.1 (Im e.1 S))) →
      Rch e.1 (T &&& e.1) u (q + 1) (Cl e.1 (Im e.1 S))) :
    BInv T u R (upd R v l nz) S' B := by
  obtain ⟨hlen, hB⟩ := hB
  refine ⟨len_upd v l R nz hlen, ?_⟩
  intro e he q hr
  rw [zip_upd v l R nz hlen, List.mem_map] at he
  obtain ⟨⟨r, n⟩, hrn, rfl⟩ := he
  have hrR : r ∈ R := (List.of_mem_zip hrn).1
  have hsub' : Cl r.1 (Im r.1 S') ⊆ insert (v &&& r.1) (Cl r.1 (Im r.1 S)) := by
    intro x hx
    rcases mem_ClIm.1 hx with ⟨w, hw, rfl⟩ | h0 | h1
    · rcases Finset.mem_insert.1 (hsub hw) with rfl | hw'
      · exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _ (mem_ClIm.2 (Or.inl ⟨w, hw', rfl⟩))
    · exact Set.mem_insert_of_mem _ (Or.inr (Or.inl h0))
    · exact Set.mem_insert_of_mem _ (Or.inr (Or.inr h1))
  simp only
  split_ifs with htr
  · have hvin : v &&& r.1 ∈ Cl r.1 (Im r.1 S) := by
      simp only [trivz, Bool.or_eq_true, Nat.beq_eq, List.any_eq_true] at htr
      rcases htr with (h0 | h1) | ⟨w, hw, hwe⟩
      · exact Or.inr (Or.inl h0)
      · exact Or.inr (Or.inr h1)
      · exact mem_ClIm.2 (Or.inl ⟨w, by rw [← hl]; exact List.mem_toFinset.2 hw, hwe⟩)
    refine hB _ hrn q (hr.mono le_rfl ?_)
    intro x hx
    rcases hsub' hx with rfl | hx'
    · exact hvin
    · exact hx'
  · have h2 := hB _ hrn (q + 1) (hstep r hrR q (hr.mono le_rfl hsub'))
    simpa [Nat.add_assoc, Nat.add_comm 1] using h2

theorem czc_card {z : ℕ} {l : List ℕ} {S : Finset ℕ} (hl : l.Nodup) (hS : l.toFinset = S) :
    czc z l = (S.filter fun w => cstz z w = true).card := by
  rw [← hS, ← List.toFinset_filter, List.toFinset_card_of_nodup (hl.filter _), czc, List.countP_eq_length_filter]

theorem bok_ok {m T k t : ℕ} {u : Bool} {R : List (ℕ × ℕ)} {nz l : List ℕ} {B : Finset ℕ}
    (hRF : RF m T u R B) (hB : BInv T u R nz l.toFinset B) (hl : l.Nodup) (htu : t = 0 ∨ u = true)
    (hF : Fr m T (k + 1) t l.toFinset) (hmin : ∀ q < k + 1, ¬ Rch m T u q (Cl m l.toFinset)) :
    bok R (k + 1) l nz = true := by
  rw [bok, List.all_eq_true]
  intro e he
  have hrR : e.1 ∈ R := (List.of_mem_zip he).1
  obtain ⟨hL, hz, himp⟩ := hRF e.1 hrR
  have hT0 : T &&& e.1.1 ≠ 0 := by
    intro h; exact himp 0 (by omega) (.fin (by rw [h]; exact Or.inr (Or.inl rfl)))
  have hT1 : T &&& e.1.1 ≠ e.1.1 := by
    intro h; exact himp 0 (by omega) (.fin (by rw [h]; exact Or.inr (Or.inr rfl)))
  obtain ⟨q, hq, hr⟩ := proj hz hT0 hT1 htu hF hmin
  have h2 := hB.2 e he q hr
  have h3 : e.1.2 ≤ q + e.2 := by
    by_contra hlt; exact himp _ (by omega) h2
  rw [czc_card hl rfl]
  simp only [Nat.ble_eq]
  omega

theorem bop_two_mem (d1 d2 : Bool) (x y a b : ℕ)
    (ha : a = bop d1 x y ∨ a = x ∨ a = y)
    (hb : b = bop d1 x y ∨ b = x ∨ b = y) :
    bop d2 a b = x ∨ bop d2 a b = y ∨ bop d2 a b = x &&& y ∨ bop d2 a b = x ||| y := by
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> rw [ha, hb] <;> cases d1 <;> cases d2 <;>
    (first
      | (left; apply Nat.eq_of_testBit_eq; intro i;
          simp only [bop, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or];
          all_goals (cases Nat.testBit x i <;> cases Nat.testBit y i <;> rfl))
      | (right; left; apply Nat.eq_of_testBit_eq; intro i;
          simp only [bop, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or];
          all_goals (cases Nat.testBit x i <;> cases Nat.testBit y i <;> rfl))
      | (right; right; left; apply Nat.eq_of_testBit_eq; intro i;
          simp only [bop, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or];
          all_goals (cases Nat.testBit x i <;> cases Nat.testBit y i <;> rfl))
      | (right; right; right; apply Nat.eq_of_testBit_eq; intro i;
          simp only [bop, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or];
          all_goals (cases Nat.testBit x i <;> cases Nat.testBit y i <;> rfl)))

theorem chk2p_ne {T a b c : ℕ} (h : chk2p T a b c = false) (d1 d2 : Bool) :
    bop d1 a b ≠ T ∧ bop d2 (bop d1 a b) c ≠ T := by
  simp only [chk2p, Bool.or_eq_false_iff, nat_beq_false] at h
  cases d1 <;> cases d2 <;> simp only [bop, Bool.false_eq_true, ite_false, ite_true]
  · exact ⟨h.1.1.1.1.1, h.1.1.1.2⟩
  · exact ⟨h.1.1.1.1.1, h.1.1.2⟩
  · exact ⟨h.1.1.1.1.2, h.1.2⟩
  · exact ⟨h.1.1.1.1.2, h.2⟩

theorem srch2_pair {T p q s a1 b1 r : ℕ} {d1 d2 : Bool}
    (hp : p ≠ T) (hq : q ≠ T) (hcp : chk2p T p q s = false)
    (hab : (a1 = p ∧ b1 = q) ∨ (a1 = q ∧ b1 = p))
    (hr : r = p ∨ r = q ∨ r = s)
    (hT : bop d2 (bop d1 a1 b1) r = T) : False := by
  have hbop1 : bop d1 a1 b1 = bop d1 p q := by
    rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact bop_comm d1 q p
  rw [hbop1] at hT
  rcases hr with hr | hr | hr
  · have hm := bop_two_mem d1 d2 p q (bop d1 p q) r (Or.inl rfl) (Or.inr (Or.inl hr))
    rw [hT] at hm
    rcases hm with hm | hm | hm | hm
    · exact hp hm.symm
    · exact hq hm.symm
    · exact (chk2p_ne hcp false false).1 hm.symm
    · exact (chk2p_ne hcp true false).1 hm.symm
  · have hm := bop_two_mem d1 d2 p q (bop d1 p q) r (Or.inl rfl) (Or.inr (Or.inr hr))
    rw [hT] at hm
    rcases hm with hm | hm | hm | hm
    · exact hp hm.symm
    · exact hq hm.symm
    · exact (chk2p_ne hcp false false).1 hm.symm
    · exact (chk2p_ne hcp true false).1 hm.symm
  · rw [hr] at hT
    exact (chk2p_ne hcp d1 d2).2 hT

theorem srch2_three {T x y z a1 b1 r : ℕ} {d1 d2 : Bool}
    (hs : srch2 T [x, y, z] = true)
    (hnot : ∀ w ∈ ([x, y, z] : List ℕ), w ≠ T)
    (ha1 : a1 ∈ ([x, y, z] : List ℕ)) (hb1 : b1 ∈ ([x, y, z] : List ℕ)) (hab1 : a1 ≠ b1)
    (hr : r ∈ ([x, y, z] : List ℕ)) (hT : bop d2 (bop d1 a1 b1) r = T) : False := by
  simp only [srch2, Bool.not_eq_true', Bool.or_eq_false_iff] at hs
  have hx : x ≠ T := hnot x (by simp)
  have hy : y ≠ T := hnot y (by simp)
  have hz : z ≠ T := hnot z (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha1 hb1 hr
  rcases ha1 with ha | ha | ha <;> rcases hb1 with hb | hb | hb
  · exact hab1 (ha.trans hb.symm)
  · exact srch2_pair hx hy hs.1.1 (Or.inl ⟨ha, hb⟩) hr hT
  · exact srch2_pair hx hz hs.1.2 (Or.inl ⟨ha, hb⟩) (by rcases hr with h | h | h <;> simp [h]) hT
  · exact srch2_pair hx hy hs.1.1 (Or.inr ⟨ha, hb⟩) hr hT
  · exact hab1 (ha.trans hb.symm)
  · exact srch2_pair hy hz hs.2 (Or.inl ⟨ha, hb⟩) (by rcases hr with h | h | h <;> simp [h]) hT
  · exact srch2_pair hx hz hs.1.2 (Or.inr ⟨ha, hb⟩) (by rcases hr with h | h | h <;> simp [h]) hT
  · exact srch2_pair hy hz hs.2 (Or.inr ⟨ha, hb⟩) (by rcases hr with h | h | h <;> simp [h]) hT
  · exact hab1 (ha.trans hb.symm)

theorem srch_sound {m T zers : ℕ} {ones : List ℕ} {u : Bool} {R : List (ℕ × ℕ)} {B : Finset ℕ}
    (hT1 : ∀ p ∈ ones, T.testBit p = true)
    (hT0 : ∀ q, zers.testBit q = true → T.testBit q = false)
    (hm1 : u = true → ∀ p ∈ ones, m.testBit p = true)
    (hm0 : u = true → ∀ q, zers.testBit q = true → m.testBit q = true)
    (hRF : RF m T u R B) :
    ∀ (k t : ℕ) (l : List ℕ) (pr : ℕ × ℕ × ℕ × ℕ) (nz : List ℕ), (t = 0 ∨ u = true) → l.Nodup →
      srch m T ones zers R k t l pr nz = true → Inv m T k t l.toFinset pr → BInv T u R nz l.toFinset B →
      ¬ (Fr m T k t l.toFinset ∧ ∀ q < k, ¬ Rch m T u q (Cl m l.toFinset)) := by
  intro k
  induction k with
  | zero =>
    intro t l pr nz _ hl hs _ _ ⟨hF, _⟩
    have e : srch m T ones zers R 0 t l pr nz = !(Nat.beq t 0 && isT T l) := rfl
    rw [e] at hs
    unfold Fr at hF
    obtain ⟨rfl, hS⟩ := hF
    have hl1 : l = [T] := nodup_single hl hS
    subst hl1
    simp [isT] at hs
  | succ k ih =>
    intro t l pr nz htu hl hs hinv hB ⟨hF, hmin⟩
    by_cases hk0 : k = 0 ∧ t = 0
    · obtain ⟨rfl, rfl⟩ := hk0
      have e1 : srch m T ones zers R 1 0 l pr nz = srch1 T l := by simp [srch]
      rw [e1] at hs
      unfold Fr at hF
      rcases hF with ⟨s, a, U, ht, _, _⟩ | ⟨d, a, b, U, hab, hS, hF0⟩
      · omega
      · unfold Fr at hF0
        obtain ⟨_, hU⟩ := hF0
        have hTU : T ∈ insert (bop d a b) U := by rw [hU]; exact Finset.mem_singleton_self T
        have hbop : bop d a b = T := by
          rcases Finset.mem_insert.1 hTU with h | h
          · exact h.symm
          · exfalso
            refine hmin 0 (by omega) (.fin (Or.inl ?_))
            rw [hS]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
        have hU0 : U = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro x hx
          have hxm : x ∈ insert (bop d a b) U := Finset.mem_insert_of_mem hx
          rw [hU, Finset.mem_singleton] at hxm
          subst hxm
          refine hmin 0 (by omega) (.fin (Or.inl ?_))
          rw [hS]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
        subst hU0
        have hl2 : l.length = 2 := by
          have hc := List.toFinset_card_of_nodup hl
          rw [hS] at hc
          simp [hab] at hc
          exact hc.symm
        rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, _⟩⟩⟩
        · simp at hl2
        · simp at hl2
        · have hxS : x ∈ ([x, y] : List ℕ).toFinset := by simp
          have hyS : y ∈ ([x, y] : List ℕ).toFinset := by simp
          rw [hS] at hxS hyS
          have hxy : x ≠ y := by
            simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hl
            exact hl.1
          have heq : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
            simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hxS hyS
            rcases hxS with rfl | rfl <;> rcases hyS with rfl | rfl
            · exact absurd rfl hxy
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd rfl hxy
          have hbx : bop d x y = T := by
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hbop
            · rw [bop_comm]; exact hbop
          cases d <;> simp only [srch1, bop, Bool.false_eq_true, ite_true, ite_false,
            Bool.not_eq_true', Bool.or_eq_false_iff, nat_beq_false] at hs hbx <;> simp_all
        · simp at hl2
    by_cases hk1 : k = 0 ∧ t = 1
    · obtain ⟨rfl, rfl⟩ := hk1
      have e1 : srch m T ones zers R 1 1 l pr nz = srch1N m T l := by simp [srch]
      rw [e1] at hs
      unfold Fr at hF
      rcases hF with ⟨s, a, U, ht, hS, hF0⟩ | ⟨d, a, b, U, hab, hS, hF0⟩
      · have hs0 : s = 0 := by omega
        subst hs0
        unfold Fr at hF0
        obtain ⟨_, hU⟩ := hF0
        have hTU : T ∈ insert (a ^^^ m) U := by rw [hU]; exact Finset.mem_singleton_self T
        have hneg : a ^^^ m = T := by
          rcases Finset.mem_insert.1 hTU with h | h
          · exact h.symm
          · exfalso
            refine hmin 0 (by omega) (.fin (Or.inl ?_))
            rw [hS]; exact Finset.mem_insert_of_mem h
        have hU0 : U = ∅ := by
          apply Finset.eq_empty_of_forall_notMem
          intro x hx
          have hxm : x ∈ insert (a ^^^ m) U := Finset.mem_insert_of_mem hx
          rw [hU, Finset.mem_singleton] at hxm
          subst hxm
          refine hmin 0 (by omega) (.fin (Or.inl ?_))
          rw [hS]; exact Finset.mem_insert_of_mem hx
        subst hU0
        have hl1 : l.length = 1 := by
          have hc := List.toFinset_card_of_nodup hl
          rw [hS] at hc
          simpa using hc.symm
        rcases l with _ | ⟨x, _ | ⟨y, _⟩⟩
        · simp at hl1
        · have hxS : x ∈ ([x] : List ℕ).toFinset := by simp
          rw [hS] at hxS
          simp only [Finset.mem_insert, Finset.notMem_empty, or_false] at hxS
          subst hxS
          simp [srch1N, nat_beq_false] at hs
          exact hs hneg
        · simp at hl1
      · unfold Fr at hF0; exact absurd hF0.1 (by omega)
    by_cases hk2 : k = 1 ∧ t = 0
    · obtain ⟨rfl, rfl⟩ := hk2
      have hsz := fr_size htu hF hmin
      rw [List.toFinset_card_of_nodup hl] at hsz
      have e2 : srch m T ones zers R 2 0 l pr nz = srch2 T l := rfl
      rw [e2] at hs
      unfold Fr at hF
      rcases hF with ⟨s, a, U, ht, _, _⟩ | ⟨d1, a1, b1, U1, hab1, hlS, hF1⟩
      · omega
      · have hmin1 : ¬Rch m T u 0 (Cl m (insert (bop d1 a1 b1) U1)) :=
          (fresh_two htu (by simpa [← hlS] using hmin) hF1).2 0 Nat.zero_lt_one
        unfold Fr at hF1
        rcases hF1 with ⟨s, a, U, ht, _, _⟩ | ⟨d2, a2, b2, U2, hab2, hU1, hF0⟩
        · omega
        · unfold Fr at hF0
          obtain ⟨_, hU2eq⟩ := hF0
          have hTU2 : T ∈ insert (bop d2 a2 b2) U2 := by rw [hU2eq]; exact Finset.mem_singleton_self T
          have hbop2 : bop d2 a2 b2 = T := by
            rcases Finset.mem_insert.1 hTU2 with h | h
            · exact h.symm
            · exact absurd (.fin (Or.inl (by rw [hU1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)))) hmin1
          have hU2e : U2 = ∅ := by
            apply Finset.eq_empty_of_forall_notMem
            intro x hx
            have hxm : x ∈ insert (bop d2 a2 b2) U2 := Finset.mem_insert_of_mem hx
            rw [hU2eq, Finset.mem_singleton] at hxm
            subst hxm
            exact hmin1 (.fin (Or.inl (by rw [hU1]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))))
          subst hU2e
          have hU1_eq : insert (bop d1 a1 b1) U1 = {a2, b2} := by simpa using hU1
          have ha1l : a1 ∈ l := List.mem_toFinset.1 (by rw [hlS]; exact Finset.mem_insert_self _ _)
          have hb1l : b1 ∈ l := List.mem_toFinset.1 (by rw [hlS]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          have hnot_in_l : ∀ w ∈ l, w ≠ T := fun w hw e =>
            hmin 0 (by omega) (.fin (Or.inl (e ▸ List.mem_toFinset.2 hw)))
          rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, l'⟩⟩⟩⟩
          · simp at ha1l
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha1l hb1l
            exact hab1 (ha1l.trans hb1l.symm)
          · have hxy : x ≠ y := by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hl; exact hl.1
            have ha2m : a2 = bop d1 x y ∨ a2 = x ∨ a2 = y := by
              have hmem : a2 ∈ insert (bop d1 a1 b1) U1 := by rw [hU1_eq]; exact Finset.mem_insert_self _ _
              rcases Finset.mem_insert.1 hmem with rfl | hmem
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha1l hb1l
                rcases ha1l with ha1l | ha1l <;> rcases hb1l with hb1l | hb1l <;> rw [ha1l, hb1l]
                · exact absurd (ha1l.trans hb1l.symm) hab1
                · exact Or.inl rfl
                · exact Or.inl (bop_comm d1 y x)
                · exact absurd (ha1l.trans hb1l.symm) hab1
              · have hu : a2 ∈ ([x, y] : List ℕ).toFinset := by
                  rw [hlS]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem)
                exact Or.inr (by simpa using hu)
            have hb2m : b2 = bop d1 x y ∨ b2 = x ∨ b2 = y := by
              have hmem : b2 ∈ insert (bop d1 a1 b1) U1 := by rw [hU1_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              rcases Finset.mem_insert.1 hmem with rfl | hmem
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha1l hb1l
                rcases ha1l with ha1l | ha1l <;> rcases hb1l with hb1l | hb1l <;> rw [ha1l, hb1l]
                · exact absurd (ha1l.trans hb1l.symm) hab1
                · exact Or.inl rfl
                · exact Or.inl (bop_comm d1 y x)
                · exact absurd (ha1l.trans hb1l.symm) hab1
              · have hu : b2 ∈ ([x, y] : List ℕ).toFinset := by
                  rw [hlS]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem)
                exact Or.inr (by simpa using hu)
            have hTmem := bop_two_mem d1 d2 x y a2 b2 ha2m hb2m
            rw [hbop2] at hTmem
            simp only [srch2, Bool.not_eq_true', Bool.or_eq_false_iff, nat_beq_false] at hs
            rcases hTmem with h | h | h | h
            · exact hnot_in_l x (by simp) h.symm
            · exact hnot_in_l y (by simp) h.symm
            · exact hs.1 h.symm
            · exact hs.2 h.symm
          · have hv_mem : bop d1 a1 b1 ∈ ({a2, b2} : Finset ℕ) := by rw [← hU1_eq]; exact Finset.mem_insert_self _ _
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv_mem
            have hex2 : ∃ r ∈ U1, (bop d1 a1 b1 = a2 ∧ r = b2) ∨ (bop d1 a1 b1 = b2 ∧ r = a2) := by
              rcases hv_mem with h | h
              · have hb2U : b2 ∈ U1 := by
                  have hm : b2 ∈ insert (bop d1 a1 b1) U1 := by rw [hU1_eq]; simp
                  rcases Finset.mem_insert.1 hm with h' | h'
                  · exact absurd (h'.trans h).symm hab2
                  · exact h'
                exact ⟨b2, hb2U, Or.inl ⟨h, rfl⟩⟩
              · have ha2U : a2 ∈ U1 := by
                  have hm : a2 ∈ insert (bop d1 a1 b1) U1 := by rw [hU1_eq]; simp
                  rcases Finset.mem_insert.1 hm with h' | h'
                  · exact absurd (h'.trans h) hab2
                  · exact h'
                exact ⟨a2, ha2U, Or.inr ⟨h, rfl⟩⟩
            obtain ⟨r, hrU, hr_eq⟩ := hex2
            have hT_form : bop d2 (bop d1 a1 b1) r = T := by
              rcases hr_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [h1, h2]; exact hbop2
              · rw [h1, h2, bop_comm]; exact hbop2
            have hrl : r ∈ ([x, y, z] : List ℕ) := List.mem_toFinset.1 (by rw [hlS]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hrU))
            exact srch2_three hs hnot_in_l ha1l hb1l hab1 hrl hT_form
          · simp only [List.length_cons] at hsz; omega
    have e0 : srch m T ones zers R (k + 1) t l pr nz =
        if Nat.beq k 0 && Nat.beq t 0 then srch1 T l
        else if Nat.beq k 0 && Nat.beq t 1 then srch1N m T l
        else if Nat.beq k 1 && Nat.beq t 0 then srch2 T l
        else
          (prn m T ones zers R k t l nz ||
            (kids m R k t l pr nz).all fun e => srch m T ones zers R k e.1 e.2.1 e.2.2.1 e.2.2.2) := by
      show (if Nat.beq k 0 && Nat.beq t 0 then srch1 T l
          else if Nat.beq k 0 && Nat.beq t 1 then srch1N m T l
          else if Nat.beq k 1 && Nat.beq t 0 then srch2 T l
          else prn m T ones zers R k t l nz ||
            chkKids m R (srch m T ones zers R k) k t l pr nz) = _
      rw [chkKids_eq]
    have hkb0 : (Nat.beq k 0 && Nat.beq t 0) = false := and_beq_false _ _ _ _ hk0
    have hkb1 : (Nat.beq k 0 && Nat.beq t 1) = false := and_beq_false _ _ _ _ hk1
    have hkb2 : (Nat.beq k 1 && Nat.beq t 0) = false := and_beq_false _ _ _ _ hk2
    simp only [hkb0, hkb1, hkb2, Bool.false_eq_true, ite_false] at e0
    rw [e0] at hs
    have hsz := fr_size htu hF hmin
    rw [List.toFinset_card_of_nodup hl] at hsz
    have hcv : (if Nat.beq t 0 then !(covM l T zers) else !(sepS ones zers m l)) = false := by
      by_cases ht : t = 0
      · subst ht
        have hc1 : covM l T zers = true := by
          apply covM_ok
          intro p q hp hq
          obtain ⟨w, hw, hp', hq'⟩ := fr_covM hT0 hF p q hp hq
          exact ⟨w, List.mem_toFinset.1 hw, hp', hq'⟩
        simp [hc1]
      · have hu : u = true := htu.resolve_left ht
        have hc2 : sepS ones zers m l = true := by
          apply sepS_ok (hm0 hu)
          intro p hp q hq
          obtain ⟨w, hw, hne⟩ := fr_sepS hT1 hT0 (hm1 hu) (hm0 hu) hF p hp q hq
          exact ⟨w, List.mem_toFinset.1 hw, hne⟩
        simp [Nat.beq_eq, ht, hc2]
    have hbk : bok R (k + 1) l nz = true := bok_ok hRF hB hl htu hF hmin
    have hp : prn m T ones zers R k t l nz = false := by
      have hd : Nat.blt (k + 2) (l.length + t) = false := nat_blt_false.2 (by omega)
      unfold prn
      rw [hd, hcv, hbk]
      rfl
    rw [hp, Bool.false_or, List.all_eq_true] at hs
    obtain ⟨d1, a1, b1, hfm1, hmin1⟩ := fm_min (fr_fm hF)
    obtain ⟨S1, hst1, hdt1, hF1⟩ := hfm1
    have hinv1 := inv_child hst1 hdt1 hmin1
    have hal : alw pr d1 a1 b1 = true := by
      simp only [alw, Bool.or_eq_true, Nat.beq_eq]
      by_cases h0 : pr.1 = 0
      · exact Or.inl (Or.inl (Or.inl h0))
      obtain ⟨hpv, hpe, hno⟩ := hinv h0
      by_cases hra : a1 = pr.1
      · exact Or.inl (Or.inl (Or.inr hra))
      by_cases hrb : b1 = pr.1
      · exact Or.inl (Or.inr hrb)
      right
      have hf := hno k d1 a1 b1 rfl ⟨S1, hst1, hdt1, hF1⟩ hra hrb
      refine klt_total hf ?_
      rintro ⟨rfl, rfl, rfl⟩
      obtain ⟨U, hS, hS1, _⟩ := hst1
      have hFr : Fr m T k (t - dt pr.2.1) (insert (mvv m pr.2.1 pr.2.2.1 pr.2.2.2) U) := hS1 ▸ hF1
      rw [← hpe] at hFr
      have hcl : pr.1 ∈ Cl m l.toFinset := Or.inl hpv
      apply hmin k (by omega)
      refine (hFr.rch ?_).mono le_rfl ?_
      · rcases htu with h | h
        · left; simp only [dt] at hdt1 ⊢; split_ifs at hdt1 ⊢ <;> omega
        · right; exact h
      · intro x hx
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx
        rcases hx with rfl | hx
        · exact hcl
        · exact Or.inl (by rw [hS]; simp [hx])
    obtain ⟨U, hS, hS1, hc⟩ := hst1
    subst hS1
    rcases hc with ⟨rfl, hba⟩ | ⟨hd, hab⟩
    · subst b1
      simp only [dt, ite_true] at hdt1 hF1 hinv1
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      have hu : u = true := htu.resolve_left (Nat.succ_ne_zero s)
      have e2 : insert a1 (insert a1 U) = insert a1 U := Finset.insert_eq_of_mem (Finset.mem_insert_self a1 U)
      rw [e2] at hS
      simp only [Nat.add_sub_cancel] at hF1 hinv1
      have hmv : mvv m 2 a1 a1 = a1 ^^^ m := by simp [mvv]
      rw [hmv] at hF1
      rw [hS] at hmin hB
      have hmem : ∀ x, x ∈ l ↔ x = a1 ∨ x ∈ U := by
        intro x; rw [← List.mem_toFinset, hS, Finset.mem_insert]
      have ha : a1 ∈ l := (hmem a1).2 (Or.inl rfl)
      obtain ⟨hv, hm'⟩ := fresh_neg hu hmin hF1
      have hnw : nw m (a1 ^^^ m) l = true := nw_ok hS hv
      have hvl : a1 ^^^ m ∉ l := fun h => hv (Or.inl (by rw [← hS]; exact List.mem_toFinset.2 h))
      have K := mem_kN (k := k) (t := s) (R := R) (nz := nz) ha hnw hal
      obtain ⟨c, hc1, hc2, hcmem⟩ := pick1
        (R := fun c => c ∈ [(a1 ^^^ m) :: rmv a1 a1 l, (a1 ^^^ m) :: a1 :: rmv a1 a1 l])
        hl hmem hvl (by simp) (by simp)
      have hszc : c.length + s ≤ k + 1 := by
        have h1 := fr_size (Or.inr hu) hF1 hm'
        rwa [← hc2, List.toFinset_card_of_nodup hc1] at h1
      have hc3 := K c hcmem hszc
      have hB' : BInv T u R (upd R (a1 ^^^ m) l nz) c.toFinset B := by
        refine binv_child hB hS ?_ ?_
        · rw [hc2]; intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
        · intro e he q hr
          obtain ⟨_, hz, _⟩ := hRF e he
          refine .neg hu (a1 &&& e.1) (mem_ClIm.2 (Or.inl ⟨a1, Finset.mem_insert_self a1 U, rfl⟩)) ?_
          rw [← and_xm hz]; exact hr
      refine ih s c (a1 ^^^ m, 2, a1, a1) _ (Or.inr hu) hc1 (hs _ hc3) ?_ hB'
        ⟨by rw [hc2]; exact hF1, by rw [hc2]; exact hm'⟩
      rw [hc2, ← hmv]; exact hinv1
    · have hd2 : d1 ≠ 2 := by omega
      simp only [dt, hd2, ite_false, Nat.sub_zero] at hdt1 hF1 hinv1
      have hab' : a1 ≠ b1 := by omega
      have hmv : mvv m d1 a1 b1 = bop (decide (d1 = 1)) a1 b1 := by simp [mvv, hd2]
      rw [hmv] at hF1
      rw [hS] at hmin hB
      have hmem : ∀ x, x ∈ l ↔ x = a1 ∨ x = b1 ∨ x ∈ U := by
        intro x; rw [← List.mem_toFinset, hS, Finset.mem_insert, Finset.mem_insert]
      have ha : a1 ∈ l := (hmem a1).2 (Or.inl rfl)
      have hb : b1 ∈ l := (hmem b1).2 (Or.inr (Or.inl rfl))
      obtain ⟨hv, hm'⟩ := fresh_two htu hmin hF1
      have hnw : nw m (bop (decide (d1 = 1)) a1 b1) l = true := nw_ok hS hv
      have hvl : bop (decide (d1 = 1)) a1 b1 ∉ l :=
        fun h => hv (Or.inl (by rw [← hS]; exact List.mem_toFinset.2 h))
      have hdc : (if decide (d1 = 1) then 1 else 0) = d1 := by
        by_cases h1 : d1 = 1 <;> simp [h1] <;> omega
      have hal' : alw pr (if decide (d1 = 1) then 1 else 0) a1 b1 = true := by rw [hdc]; exact hal
      have K := mem_kB (k := k) (t := t) (R := R) (nz := nz) ha hb hab hnw hal'
      rw [hdc] at K
      obtain ⟨c, hc1, hc2, hcmem⟩ := pick2
        (R := fun c => c ∈ [bop (decide (d1 = 1)) a1 b1 :: rmv a1 b1 l,
          bop (decide (d1 = 1)) a1 b1 :: a1 :: rmv a1 b1 l,
          bop (decide (d1 = 1)) a1 b1 :: b1 :: rmv a1 b1 l,
          bop (decide (d1 = 1)) a1 b1 :: a1 :: b1 :: rmv a1 b1 l])
        hab' hl hmem hvl (by simp) (by simp) (by simp) (by simp)
      have hszc : c.length + t ≤ k + 1 := by
        have h1 := fr_size htu hF1 hm'
        rwa [← hc2, List.toFinset_card_of_nodup hc1] at h1
      have hc3 := K c hcmem hszc
      have hB' : BInv T u R (upd R (bop (decide (d1 = 1)) a1 b1) l nz) c.toFinset B := by
        refine binv_child hB hS ?_ ?_
        · rw [hc2]; intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (by simp [hx])
        · intro e he q hr
          refine .two (decide (d1 = 1)) (a1 &&& e.1) (b1 &&& e.1)
            (mem_ClIm.2 (Or.inl ⟨a1, by simp, rfl⟩)) (mem_ClIm.2 (Or.inl ⟨b1, by simp, rfl⟩)) ?_
          rw [← and_bop]; exact hr
      refine ih t c (bop (decide (d1 = 1)) a1 b1, d1, a1, b1) _ htu hc1 (hs _ hc3) ?_ hB'
        ⟨by rw [hc2]; exact hF1, by rw [hc2]; exact hm'⟩
      rw [hc2, ← hmv]; exact hinv1

theorem imp_of_chk {m T zers L : ℕ} {ones : List ℕ} {u : Bool} {R : List (ℕ × ℕ)} {b : List ℕ}
    (hT1 : ∀ p ∈ ones, T.testBit p = true)
    (hT0 : ∀ q, zers.testBit q = true → T.testBit q = false)
    (hm1 : u = true → ∀ p ∈ ones, m.testBit p = true)
    (hm0 : u = true → ∀ q, zers.testBit q = true → m.testBit q = true)
    (hb : b.Nodup) (h0 : 0 ∈ b) (hmb : m ∈ b) (hRF : RF m T u R b.toFinset)
    (hc : (jobs0 R b L u).all (sJ m T ones zers R) = true) :
    ∀ q < L, ¬ Rch m T u q (Cl m b.toFinset) := by
  intro q hq hr
  haveI := Classical.decPred (fun q => Rch m T u q (Cl m b.toFinset))
  obtain ⟨q0, hq0, hr0, hmin⟩ : ∃ q0 ≤ q, Rch m T u q0 (Cl m b.toFinset) ∧
      ∀ q' < q0, ¬ Rch m T u q' (Cl m b.toFinset) :=
    have hex : ∃ q, Rch m T u q (Cl m b.toFinset) := ⟨q, hr⟩
    ⟨Nat.find hex, Nat.find_min' hex hr, Nat.find_spec hex, fun q' h => Nat.find_min hex h⟩
  obtain ⟨k, hk, t, S0, hS0, hF, htu⟩ := hr0.fr
  have hSb : ∀ x ∈ S0, x ∈ b := by
    intro x hx
    rcases hS0 hx with h1 | rfl | rfl
    · exact List.mem_toFinset.1 h1
    · exact h0
    · exact hmb
  have hsub : Cl m S0 ⊆ Cl m b.toFinset := by
    intro x hx
    rcases hx with hx | hx | hx
    · exact Or.inl (List.mem_toFinset.2 (hSb x hx))
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)
  have hmn : ∀ q' < k, ¬ Rch m T u q' (Cl m S0) :=
    fun q' hq' h' => hmin q' (by omega) (h'.mono le_rfl hsub)
  have hl : b.filter (fun x => decide (x ∈ S0)) ∈ subs b := filter_subs _ b
  have hnd : (b.filter (fun x => decide (x ∈ S0))).Nodup := hb.filter _
  have hlS : (b.filter (fun x => decide (x ∈ S0))).toFinset = S0 := by
    ext x
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hSb x h, h⟩⟩
  rw [List.all_eq_true] at hc
  have ht' : t ∈ (if u then List.range (k + 1) else [0]) := by
    cases u with
    | true => exact List.mem_range.2 (by have := fr_t hF; omega)
    | false =>
      have : t = 0 := htu.resolve_right (by simp)
      simp [this]
  have hJ : (k, t, b.filter (fun x => decide (x ∈ S0)), ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)),
      R.map fun _ => 0) ∈ jobs0 R b L u :=
    List.mem_flatMap.2 ⟨_, hl, List.mem_flatMap.2 ⟨k, List.mem_range.2 (by omega), List.mem_map.2 ⟨t, ht', rfl⟩⟩⟩
  have h3 := hc _ hJ
  have hB : BInv T u R (R.map fun _ => 0) (b.filter (fun x => decide (x ∈ S0))).toFinset b.toFinset := by
    apply binv_root; rw [hlS]; intro x hx; exact List.mem_toFinset.2 (hSb x hx)
  exact srch_sound hT1 hT0 hm1 hm0 hRF k t _ _ _ htu hnd h3 (fun h => absurd rfl h) hB
    ⟨by rw [hlS]; exact hF, by rw [hlS]; exact hmn⟩

theorem bop_m {d : Bool} {b m : ℕ} (hb : b &&& m = b) : bop d m b = b ∨ bop d m b = m := by
  cases d
  · left
    apply Nat.eq_of_testBit_eq; intro i
    have h := congrArg (fun x => x.testBit i) hb
    simp only [bop, Bool.false_eq_true, ite_false, Nat.testBit_and] at h ⊢
    cases hm : m.testBit i <;> cases hb' : b.testBit i <;> simp_all
  · right
    apply Nat.eq_of_testBit_eq; intro i
    have h := congrArg (fun x => x.testBit i) hb
    simp only [bop, ite_true, Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : m.testBit i <;> cases hb' : b.testBit i <;> simp_all

theorem and_xm_self {a m : ℕ} (ha : a &&& m = a) : (a ^^^ m) &&& m = a ^^^ m := by
  apply Nat.eq_of_testBit_eq; intro i
  have h := congrArg (fun x => x.testBit i) ha
  simp only [Nat.testBit_and] at h
  simp only [Nat.testBit_and, Nat.testBit_xor]
  revert h
  cases a.testBit i <;> cases m.testBit i <;> simp

theorem fr_no_const {m T : ℕ} {u : Bool} (hT0 : T ≠ 0) (hTm : T ≠ m) :
    ∀ {k t : ℕ} {S : Finset ℕ}, (t = 0 ∨ u = true) → Fr m T k t S → (∀ w ∈ S, w &&& m = w) →
      (∀ q < k, ¬ Rch m T u q (Cl m S)) → 0 ∉ S ∧ m ∉ S := by
  intro k t S htu hF
  refine Fr.rec' (M := fun k t S => (t = 0 ∨ u = true) → (∀ w ∈ S, w &&& m = w) →
      (∀ q < k, ¬ Rch m T u q (Cl m S)) → 0 ∉ S ∧ m ∉ S) ?_ ?_ ?_ k t S hF htu
  · intro _ _ _
    simp [hT0.symm, hTm.symm]
  · intro k t U a hF' ih htu hwm hmin
    have hu : u = true := htu.resolve_left (Nat.succ_ne_zero t)
    obtain ⟨hv, hm'⟩ := fresh_neg hu hmin hF'
    have hwm' : ∀ w ∈ insert (a ^^^ m) U, w &&& m = w := by
      intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact and_xm_self (hwm a (by simp))
      · exact hwm w (Finset.mem_insert_of_mem hw)
    obtain ⟨h0U, hmU⟩ := ih (Or.inr hu) hwm' hm'
    have ha0 : a ≠ 0 := by
      intro ha; apply hv; rw [ha]; simp [mem_Cl]
    have ham : a ≠ m := by
      intro ha; apply hv; rw [ha]; simp [mem_Cl]
    have h0u : 0 ∉ U := fun h => h0U (Finset.mem_insert_of_mem h)
    have hmu : m ∉ U := fun h => hmU (Finset.mem_insert_of_mem h)
    exact ⟨by simp [ha0.symm, h0u], by simp [ham.symm, hmu]⟩
  · intro k t U d a b _ hF' ih htu hwm hmin
    obtain ⟨hv, hm'⟩ := fresh_two htu hmin hF'
    have hwm' : ∀ w ∈ insert (bop d a b) U, w &&& m = w := by
      intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · rw [and_bop, hwm a (by simp), hwm b (by simp)]
      · exact hwm w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))
    obtain ⟨h0U, hmU⟩ := ih htu hwm' hm'
    have ha0 : a ≠ 0 := by
      intro ha; apply hv; rw [ha]; cases d <;> simp [bop, mem_Cl]
    have hb0 : b ≠ 0 := by
      intro hb; apply hv; rw [hb, bop_comm]; cases d <;> simp [bop, mem_Cl]
    have ham : a ≠ m := by
      intro ha; apply hv; rw [ha]
      rcases bop_m (d := d) (hwm b (by simp)) with h | h <;> simp [h, mem_Cl]
    have hbm' : b ≠ m := by
      intro hb; apply hv; rw [hb, bop_comm]
      rcases bop_m (d := d) (hwm a (by simp)) with h | h <;> simp [h, mem_Cl]
    have h0u : 0 ∉ U := fun h => h0U (Finset.mem_insert_of_mem h)
    have hmu : m ∉ U := fun h => hmU (Finset.mem_insert_of_mem h)
    exact ⟨by simp [ha0.symm, hb0.symm, h0u], by simp [ham.symm, hbm'.symm, hmu]⟩

theorem imp_of_chkR {m T zers L : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} {b : List ℕ}
    (hT1 : ∀ p ∈ ones, T.testBit p = true)
    (hT0 : ∀ q, zers.testBit q = true → T.testBit q = false)
    (hTne0 : T ≠ 0) (hTnem : T ≠ m) (hbm : ∀ w ∈ b, w &&& m = w)
    (hb : b.Nodup) (h0 : 0 ∈ b) (hmb : m ∈ b) (hRF : RF m T false R b.toFinset)
    (hc : (jobs0R ones zers m R b L).all (sJ m T ones zers R) = true) :
    ∀ q < L, ¬ Rch m T false q (Cl m b.toFinset) := by
  intro q hq hr
  haveI := Classical.decPred (fun q => Rch m T false q (Cl m b.toFinset))
  obtain ⟨q0, hq0, hr0, hmin⟩ : ∃ q0 ≤ q, Rch m T false q0 (Cl m b.toFinset) ∧
      ∀ q' < q0, ¬ Rch m T false q' (Cl m b.toFinset) :=
    have hex : ∃ q, Rch m T false q (Cl m b.toFinset) := ⟨q, hr⟩
    ⟨Nat.find hex, Nat.find_min' hex hr, Nat.find_spec hex, fun q' h => Nat.find_min hex h⟩
  obtain ⟨k, hk, t, S0, hS0, hF, htu⟩ := hr0.fr
  have ht0 : t = 0 := htu.resolve_right (by simp)
  subst ht0
  have hSb : ∀ x ∈ S0, x ∈ b := by
    intro x hx
    rcases hS0 hx with h1 | rfl | rfl
    · exact List.mem_toFinset.1 h1
    · exact h0
    · exact hmb
  have hsub : Cl m S0 ⊆ Cl m b.toFinset := by
    intro x hx
    rcases hx with hx | hx | hx
    · exact Or.inl (List.mem_toFinset.2 (hSb x hx))
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)
  have hmn : ∀ q' < k, ¬ Rch m T false q' (Cl m S0) :=
    fun q' hq' h' => hmin q' (by omega) (h'.mono le_rfl hsub)
  have h0m : 0 ∉ S0 ∧ m ∉ S0 :=
    fr_no_const hTne0 hTnem (Or.inl rfl) hF (fun w hw => hbm w (hSb w hw)) hmn
  have hreq : ∀ w ∈ reqOf ones zers m b, w ∈ S0 := by
    intro w hw
    by_contra hwS
    have hcov : covS ones zers m (b.filter fun x => !decide (x = w)) = true := by
      apply covS_ok
      intro p hp q' hq'
      obtain ⟨u, huS, hup, huq⟩ := fr_covS hT1 hT0 hF p hp q' hq'
      refine ⟨u, List.mem_filter.2 ⟨hSb u huS, ?_⟩, hup, huq⟩
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro e; subst e; exact hwS huS
    simp only [reqOf, List.mem_filter, Bool.not_eq_true'] at hw
    rw [hcov] at hw
    exact absurd hw.2 (by decide)
  have ho : (optOf ones zers m b).filter (fun x => decide (x ∈ S0)) ∈ subs (optOf ones zers m b) :=
    filter_subs _ _
  have hnd_req : (reqOf ones zers m b).Nodup := hb.filter _
  have hnd_o : ((optOf ones zers m b).filter (fun x => decide (x ∈ S0))).Nodup := (hb.filter _).filter _
  have hnd : (reqOf ones zers m b ++ (optOf ones zers m b).filter (fun x => decide (x ∈ S0))).Nodup := by
    refine List.nodup_append.2 ⟨hnd_req, hnd_o, ?_⟩
    intro x hx1 y hy2 hxy
    subst hxy
    simp only [reqOf, optOf, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hx1 hy2
    rw [hy2.1.2.2] at hx1
    exact absurd hx1.2 (by decide)
  have hlS : (reqOf ones zers m b ++ (optOf ones zers m b).filter (fun x => decide (x ∈ S0))).toFinset = S0 := by
    ext x
    simp only [List.mem_toFinset, List.mem_append, List.mem_filter, reqOf, optOf,
      Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
    constructor
    · rintro (⟨hx, hcv⟩ | ⟨⟨_, _⟩, hxS⟩)
      · exact hreq x (List.mem_filter.2 ⟨hx, by simp [hcv]⟩)
      · exact hxS
    · intro hxS
      have hx0 : x ≠ 0 := fun e => h0m.1 (e ▸ hxS)
      have hxm : x ≠ m := fun e => h0m.2 (e ▸ hxS)
      by_cases hcv : covS ones zers m (b.filter fun y => !decide (y = x)) = true
      · exact Or.inr ⟨⟨hSb x hxS, ⟨⟨hx0, hxm⟩, hcv⟩⟩, hxS⟩
      · exact Or.inl ⟨hSb x hxS, Bool.eq_false_iff.2 hcv⟩
  rw [List.all_eq_true] at hc
  have hJ : (k, 0, reqOf ones zers m b ++ (optOf ones zers m b).filter (fun x => decide (x ∈ S0)),
      ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), R.map fun _ => 0) ∈ jobs0R ones zers m R b L :=
    List.mem_flatMap.2 ⟨_, ho, List.mem_map.2 ⟨k, List.mem_range.2 (by omega), rfl⟩⟩
  have h3 := hc _ hJ
  have hB : BInv T false R (R.map fun _ => 0)
      (reqOf ones zers m b ++ (optOf ones zers m b).filter (fun x => decide (x ∈ S0))).toFinset b.toFinset := by
    apply binv_root; rw [hlS]; intro x hx; exact List.mem_toFinset.2 (hSb x hx)
  exact srch_sound hT1 hT0 (fun h => by simp at h) (fun h => by simp at h) hRF k 0 _ _ _
    (Or.inl rfl) hnd h3 (fun h => absurd rfl h) hB ⟨by rw [hlS]; exact hF, by rw [hlS]; exact hmn⟩

theorem imp_of_chkN {m T zers L : ℕ} {ones : List ℕ} {R : List (ℕ × ℕ)} {b : List ℕ}
    (hT1 : ∀ p ∈ ones, T.testBit p = true)
    (hT0 : ∀ q, zers.testBit q = true → T.testBit q = false)
    (hm1 : ∀ p ∈ ones, m.testBit p = true)
    (hm0 : ∀ q, zers.testBit q = true → m.testBit q = true)
    (hTne0 : T ≠ 0) (hTnem : T ≠ m) (hbm : ∀ w ∈ b, w &&& m = w)
    (hb : b.Nodup) (h0 : 0 ∈ b) (hmb : m ∈ b) (hRF : RF m T true R b.toFinset)
    (hc : (jobs0N ones zers m R b L).all (sJ m T ones zers R) = true) :
    ∀ q < L, ¬ Rch m T true q (Cl m b.toFinset) := by
  intro q hq hr
  haveI := Classical.decPred (fun q => Rch m T true q (Cl m b.toFinset))
  obtain ⟨q0, hq0, hr0, hmin⟩ : ∃ q0 ≤ q, Rch m T true q0 (Cl m b.toFinset) ∧
      ∀ q' < q0, ¬ Rch m T true q' (Cl m b.toFinset) :=
    have hex : ∃ q, Rch m T true q (Cl m b.toFinset) := ⟨q, hr⟩
    ⟨Nat.find hex, Nat.find_min' hex hr, Nat.find_spec hex, fun q' h => Nat.find_min hex h⟩
  obtain ⟨k, hk, t, S0, hS0, hF, htu⟩ := hr0.fr
  have hSb : ∀ x ∈ S0, x ∈ b := by
    intro x hx
    rcases hS0 hx with h1 | rfl | rfl
    · exact List.mem_toFinset.1 h1
    · exact h0
    · exact hmb
  have hsub : Cl m S0 ⊆ Cl m b.toFinset := by
    intro x hx
    rcases hx with hx | hx | hx
    · exact Or.inl (List.mem_toFinset.2 (hSb x hx))
    · exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr hx)
  have hmn : ∀ q' < k, ¬ Rch m T true q' (Cl m S0) :=
    fun q' hq' h' => hmin q' (by omega) (h'.mono le_rfl hsub)
  have h0m : 0 ∉ S0 ∧ m ∉ S0 :=
    fr_no_const hTne0 hTnem htu hF (fun w hw => hbm w (hSb w hw)) hmn
  let l := (bnc m b).filter fun x => decide (x ∈ S0)
  have hnd : l.Nodup := (hb.filter _).filter _
  have hlS : l.toFinset = S0 := by
    ext x
    simp only [l, bnc, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, decide_eq_true_eq]
    constructor
    · intro h; exact h.2
    · intro hxS
      have hx0 : x ≠ 0 := fun e => h0m.1 (e ▸ hxS)
      have hxm : x ≠ m := fun e => h0m.2 (e ▸ hxS)
      exact ⟨⟨hSb x hxS, ⟨hx0, hxm⟩⟩, hxS⟩
  have hsep : sepS ones zers m l = true := by
    apply sepS_ok hm0
    intro p hp q' hq'
    obtain ⟨w, hwS, hne⟩ := fr_sepS hT1 hT0 hm1 hm0 hF p hp q' hq'
    exact ⟨w, List.mem_toFinset.1 (hlS ▸ hwS), hne⟩
  have hsz : S0.card + t ≤ k + 1 := fr_size htu hF hmn
  have hlen_l : l.length = S0.card := by rw [← List.toFinset_card_of_nodup hnd, hlS]
  have hl_mem : l ∈ (subs (bnc m b)).filter (fun l => Nat.ble l.length L && sepS ones zers m l) := by
    refine List.mem_filter.2 ⟨filter_subs _ _, ?_⟩
    simp only [Bool.and_eq_true, Nat.ble_eq]
    exact ⟨by omega, hsep⟩
  have ht' : t ∈ (List.range (k + 1)).filter (fun t => Nat.ble (l.length + t) (k + 1)) := by
    refine List.mem_filter.2 ⟨List.mem_range.2 (by have := fr_t hF; omega), ?_⟩
    simp only [Nat.ble_eq]
    omega
  rw [List.all_eq_true] at hc
  have hJ : (k, t, l, ((0 : ℕ), (0 : ℕ), (0 : ℕ), (0 : ℕ)), R.map fun _ => 0) ∈ jobs0N ones zers m R b L :=
    List.mem_flatMap.2 ⟨l, hl_mem, List.mem_flatMap.2 ⟨k, List.mem_range.2 (by omega), List.mem_map.2 ⟨t, ht', rfl⟩⟩⟩
  have h3 := hc _ hJ
  have hB : BInv T true R (R.map fun _ => 0) l.toFinset b.toFinset := by
    apply binv_root; rw [hlS]; intro x hx; exact List.mem_toFinset.2 (hSb x hx)
  exact srch_sound hT1 hT0 (fun _ => hm1) (fun _ => hm0) hRF k t l _ _ htu hnd h3
    (fun h => absurd rfl h) hB ⟨by rw [hlS]; exact hF, by rw [hlS]; exact hmn⟩

theorem rf_filter {m T : ℕ} {u : Bool} {R : List (ℕ × ℕ)} {B : Finset ℕ}
    (p : ℕ × ℕ → Bool) (hRF : RF m T u R B) : RF m T u (R.filter p) B :=
  fun e he => hRF e (List.mem_filter.1 he).1

theorem rf_append {m T : ℕ} {u : Bool} {A C : List (ℕ × ℕ)} {B : Finset ℕ}
    (hA : RF m T u A B) (hC : RF m T u C B) : RF m T u (A ++ C) B :=
  fun e he => (List.mem_append.1 he).elim (hA e) (hC e)

theorem rf_sub {m T z : ℕ} {u : Bool} {R : List (ℕ × ℕ)} {B : Finset ℕ}
    (hRF : RF m T u R B) (hb : Finset ℕ) (heq : hb = Im z B) :
    RF z (T &&& z) u (R.filter fun r => decide (r.1 &&& z = r.1)) hb := by
  intro r hr
  simp only [List.mem_filter, decide_eq_true_eq] at hr
  obtain ⟨hL, _, himp⟩ := hRF r hr.1
  have hrz : z &&& r.1 = r.1 := by rw [Nat.land_comm]; exact hr.2
  refine ⟨hL, hr.2, ?_⟩
  have hT : (T &&& z) &&& r.1 = T &&& r.1 := by
    rw [land_assoc, hrz]
  have hIm : Im r.1 hb = Im r.1 B := by
    rw [heq]
    ext x
    simp only [Im, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, hw, by rw [land_assoc, hrz]⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w &&& z, ⟨w, hw, rfl⟩, by rw [land_assoc, hrz]⟩
  rw [hT, hIm]
  exact himp

def nv (m : ℕ) : GateOp → List ℕ → ℕ
  | .and, l => l.foldr (fun x acc => x &&& acc) m
  | .or, l => l.foldr (fun x acc => x ||| acc) 0
  | .not, l => l.headD 0 ^^^ m
  | _, _ => 0

def sim (m : ℕ) (gs : List Gate) (w : List ℕ) : List ℕ :=
  gs.foldl (fun w g => w ++ [nv m g.op (g.inputs.map fun i => w.getD i 0)]) w

def Ok (u : Bool) (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2 ∧
    (g.op = GateOp.not → u = true)

theorem nv_bit {m j : ℕ} (hm : m.testBit j = true) (o : GateOp)
    (ho : o ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) (l : List ℕ) :
    (nv m o l).testBit j = o.eval (l.map fun x => x.testBit j) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ho
  rcases ho with rfl | rfl | rfl
  · induction l with
    | nil => simp [nv, GateOp.eval, hm]
    | cons x l ih =>
      simp only [nv, GateOp.eval, List.foldr_cons, Nat.testBit_and, List.map_cons, List.all_cons,
        id] at ih ⊢
      rw [ih]
  · induction l with
    | nil => simp [nv, GateOp.eval]
    | cons x l ih =>
      simp only [nv, GateOp.eval, List.foldr_cons, Nat.testBit_or, List.map_cons, List.any_cons,
        id] at ih ⊢
      rw [ih]
  · cases l with
    | nil => simp [nv, GateOp.eval, hm]
    | cons x l => simp [nv, GateOp.eval, hm]

theorem getD_bit (w : List ℕ) (i j : ℕ) :
    (w.map fun x => x.testBit j).getD i false = (w.getD i 0).testBit j := by
  induction w generalizing i with
  | nil => simp
  | cons x w ih =>
    cases i with
    | zero => simp only [List.map_cons, List.getD_cons_zero]
    | succ i => simp only [List.map_cons, List.getD_cons_succ]; exact ih i

theorem getD_P {p : ℕ → Prop} {w : List ℕ} (hw : ∀ x ∈ w, p x) (h0 : p 0) (i : ℕ) : p (w.getD i 0) := by
  induction w generalizing i with
  | nil => simpa using h0
  | cons x w ih =>
    cases i with
    | zero => simpa using hw x List.mem_cons_self
    | succ i => simpa using ih (fun y hy => hw y (List.mem_cons_of_mem _ hy)) i

theorem sim_bit {m j : ℕ} {u : Bool} (hm : m.testBit j = true) : ∀ (gs : List Gate) (w : List ℕ),
    (∀ g ∈ gs, Ok u g) →
    (sim m gs w).map (fun x => x.testBit j) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)])
        (w.map fun x => x.testBit j) := by
  intro gs
  induction gs with
  | nil => intro w _; rfl
  | cons g gs ih =>
    intro w hg
    simp only [sim, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' h' => hg g' (List.mem_cons_of_mem _ h'))]
    congr 1
    simp only [List.map_append, List.map_cons, List.map_nil]
    rw [nv_bit hm g.op (hg g List.mem_cons_self).1]
    simp only [List.map_map, Function.comp_def, getD_bit]

theorem nv_lt {m L : ℕ} (hm : m < 2 ^ L) (o : GateOp) (l : List ℕ) (hl : ∀ x ∈ l, x < 2 ^ L) :
    nv m o l < 2 ^ L := by
  cases o with
  | and =>
    induction l with
    | nil => simpa [nv] using hm
    | cons x l ih =>
      simp only [nv, List.foldr_cons] at ih ⊢
      exact Nat.and_lt_two_pow x (ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)))
  | or =>
    induction l with
    | nil => simp [nv]
    | cons x l ih =>
      simp only [nv, List.foldr_cons] at ih ⊢
      exact Nat.or_lt_two_pow (hl x List.mem_cons_self) (ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)))
  | not =>
    simp only [nv]
    refine Nat.xor_lt_two_pow ?_ hm
    cases l with
    | nil => simp
    | cons x l => exact hl x List.mem_cons_self
  | mod _ => simp [nv]
  | maj => simp [nv]

theorem sim_lt {m L : ℕ} (hm : m < 2 ^ L) : ∀ (gs : List Gate) (w : List ℕ), (∀ x ∈ w, x < 2 ^ L) →
    ∀ x ∈ sim m gs w, x < 2 ^ L := by
  intro gs
  induction gs with
  | nil => intro w hw; exact hw
  | cons g gs ih =>
    intro w hw
    refine ih _ ?_
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact hw x hx
    · refine nv_lt hm _ _ ?_
      intro y hy
      simp only [List.mem_map] at hy
      obtain ⟨i, _, rfl⟩ := hy
      exact getD_P hw (Nat.two_pow_pos L) i

theorem sim_rch {m T L : ℕ} {u : Bool} (hm : m = 2 ^ L - 1) : ∀ (gs : List Gate) (w : List ℕ) (S : Set ℕ),
    (∀ g ∈ gs, Ok u g) → (∀ x ∈ w, x ∈ S) → (∀ x ∈ w, x < 2 ^ L) → 0 ∈ S → m ∈ S →
    (∃ i, (sim m gs w).getD i 0 = T) → Rch m T u gs.length S := by
  have hmL : m < 2 ^ L := by rw [hm]; exact Nat.sub_lt (Nat.two_pow_pos L) Nat.one_pos
  have hand : ∀ x, x < 2 ^ L → x &&& m = x := by
    intro x hx; rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
  intro gs
  induction gs with
  | nil =>
    intro w S _ hw _ h0 _ hT
    obtain ⟨i, hi⟩ := hT
    refine .fin ?_
    rw [← hi]
    exact getD_P hw h0 i
  | cons g gs ih =>
    intro w S hg hw hwl h0 hmS hT
    have hg' : ∀ g' ∈ gs, Ok u g' := fun g' h' => hg g' (List.mem_cons_of_mem _ h')
    have hrd : ∀ i, w.getD i 0 ∈ S := getD_P hw h0
    have hrl : ∀ i, w.getD i 0 < 2 ^ L := getD_P hwl (Nat.two_pow_pos L)
    have key : ∀ v, v = nv m g.op (g.inputs.map fun i => w.getD i 0) →
        (v ∈ S → Rch m T u (g :: gs).length S) ∧ Rch m T u gs.length (insert v S) := by
      intro v hv
      have hvl : v < 2 ^ L := by
        rw [hv]; refine nv_lt hmL _ _ ?_
        intro y hy; simp only [List.mem_map] at hy; obtain ⟨i, _, rfl⟩ := hy; exact hrl i
      have hwl' : ∀ x ∈ w ++ [v], x < 2 ^ L := by
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hwl x hx
        · exact hvl
      have hT' : ∃ i, (sim m gs (w ++ [v])).getD i 0 = T := by rw [hv]; exact hT
      constructor
      · intro hvS
        refine (ih (w ++ [v]) S hg' ?_ hwl' h0 hmS hT').mono (by simp) le_rfl
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hw x hx
        · exact hvS
      · refine ih (w ++ [v]) (insert v S) hg' ?_ hwl' (Or.inr h0) (Or.inr hmS) hT'
        intro x hx; simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact Or.inr (hw x hx)
        · exact Or.inl rfl
    obtain ⟨hop, hlen, hnot⟩ := hg g List.mem_cons_self
    obtain ⟨o, ins⟩ := g
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
    simp only at hlen hnot
    have hlen' : (List.length gs) + 1 = (⟨o, ins⟩ :: gs : List Gate).length := rfl
    rcases hop with rfl | rfl | rfl
    · match ins, hlen with
      | [], _ => exact (key m (by simp [nv])).1 hmS
      | [i], _ =>
        have e : nv m .and ([i].map fun i => w.getD i 0) = w.getD i 0 := by
          simp only [nv, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          exact hand _ (hrl i)
        exact (key _ e.symm).1 (hrd i)
      | [i, j], _ =>
        have e : nv m .and ([i, j].map fun i => w.getD i 0) = bop false (w.getD i 0) (w.getD j 0) := by
          simp only [nv, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, bop]
          rw [hand _ (hrl j)]; simp
        rw [← hlen']
        exact .two false _ _ (hrd i) (hrd j) (key _ e.symm).2
      | _ :: _ :: _ :: _, h => simp at h
    · match ins, hlen with
      | [], _ => exact (key 0 (by simp [nv])).1 h0
      | [i], _ =>
        have e : nv m .or ([i].map fun i => w.getD i 0) = w.getD i 0 := by
          simp [nv]
        exact (key _ e.symm).1 (hrd i)
      | [i, j], _ =>
        have e : nv m .or ([i, j].map fun i => w.getD i 0) = bop true (w.getD i 0) (w.getD j 0) := by
          simp [nv, bop]
        rw [← hlen']
        exact .two true _ _ (hrd i) (hrd j) (key _ e.symm).2
      | _ :: _ :: _ :: _, h => simp at h
    · match ins, hlen with
      | [], _ => exact (key m (by simp [nv])).1 hmS
      | i :: r, _ =>
        have e : nv m .not ((i :: r).map fun i => w.getD i 0) = w.getD i 0 ^^^ m := by simp [nv]
        rw [← hlen']
        exact .neg (hnot rfl) _ (hrd i) (key _ e.symm).2

def enc (g : ℕ → Bool) (ps : List ℕ) : ℕ := ps.foldr (fun p acc => 2 * acc + (if g p then 1 else 0)) 0

theorem enc_bit (g : ℕ → Bool) : ∀ (ps : List ℕ) (j : ℕ),
    (enc g ps).testBit j = (decide (j < ps.length) && g (ps.getD j 0))
  | [], j => by simp [enc]
  | p :: ps, 0 => by
    simp only [enc, List.foldr_cons, Nat.testBit_zero, List.length_cons, List.getD_cons_zero]
    cases g p <;> simp
  | p :: ps, j + 1 => by
    have ih := enc_bit g ps j
    simp only [enc, List.foldr_cons] at ih ⊢
    rw [← Nat.testBit_div_two]
    have e : (2 * List.foldr (fun p acc => 2 * acc + if g p = true then 1 else 0) 0 ps +
        if g p = true then 1 else 0) / 2 = List.foldr (fun p acc => 2 * acc + if g p = true then 1 else 0) 0 ps := by
      split <;> omega
    rw [e, ih]
    simp

theorem enc_lt (g : ℕ → Bool) : ∀ ps : List ℕ, enc g ps < 2 ^ ps.length
  | [] => by simp [enc]
  | p :: ps => by
    have ih := enc_lt g ps
    simp only [enc, List.foldr_cons, List.length_cons, Nat.pow_succ] at ih ⊢
    split <;> omega

def natListEq : List ℕ → List ℕ → Bool
  | [], [] => true
  | x :: xs, y :: ys => Nat.beq x y && natListEq xs ys
  | _, _ => false

theorem eq_of_natListEq : ∀ {xs ys : List ℕ}, natListEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [natListEq, Bool.and_eq_true, Nat.beq_eq] at h
    rw [h.1, eq_of_natListEq h.2]
  | [], _ :: _, h => by simp [natListEq] at h
  | _ :: _, [], h => by simp [natListEq] at h

def jobEq (x y : ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) : Bool :=
  Nat.beq x.1 y.1 && Nat.beq x.2.1 y.2.1 && natListEq x.2.2.1 y.2.2.1 &&
  Nat.beq x.2.2.2.1.1 y.2.2.2.1.1 && Nat.beq x.2.2.2.1.2.1 y.2.2.2.1.2.1 &&
  Nat.beq x.2.2.2.1.2.2.1 y.2.2.2.1.2.2.1 && Nat.beq x.2.2.2.1.2.2.2 y.2.2.2.1.2.2.2 &&
  natListEq x.2.2.2.2 y.2.2.2.2

theorem eq_of_jobEq {x y : ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ} (h : jobEq x y = true) : x = y := by
  rcases x with ⟨k1, t1, l1, ⟨p1, p2, p3, p4⟩, nz1⟩
  rcases y with ⟨k2, t2, l2, ⟨q1, q2, q3, q4⟩, nz2⟩
  simp only [jobEq, Bool.and_eq_true, Nat.beq_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hk, ht⟩, hl⟩, hp1⟩, hp2⟩, hp3⟩, hp4⟩, hnz⟩
  rw [hk, ht, eq_of_natListEq hl, hp1, hp2, hp3, hp4, eq_of_natListEq hnz]

def jobsEq : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) →
    List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) → Bool
  | [], [] => true
  | x :: xs, y :: ys => jobEq x y && jobsEq xs ys
  | _, _ => false

theorem eq_of_jobsEq : ∀ {xs ys : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)},
    jobsEq xs ys = true → xs = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [jobsEq, Bool.and_eq_true] at h
    rw [eq_of_jobEq h.1, eq_of_jobsEq h.2]
  | [], _ :: _, h => by simp [jobsEq] at h
  | _ :: _, [], h => by simp [jobsEq] at h

def TAB : ℕ := 11803810
def AF (i : Fin 5) (j : Fin 5) : Bool := Nat.testBit TAB (5 * i.val + j.val)
def mm : ℕ := 2 ^ 25 - 1
def TT : ℕ := TAB
def ones : List ℕ := (List.range 25).filter fun p => TAB.testBit p
def zers : ℕ := mm ^^^ TT
def xs : List ℕ := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]
def base : List ℕ := xs ++ [0, mm]

def RR : List (ℕ × ℕ) := [(16236015,10),(33554400,10),(32472030,9),(32538592,8),(29223963,8),(28340091,7),(372075,7),(7347431,7),(31359904,7),(31388672,7),(99,3),(327690,3),(198,3),(24118007,7),(23254,5)]

def onesZ (z : ℕ) : List ℕ := ones.filter fun p => z.testBit p
def bz (z : ℕ) : List ℕ := (base.map fun w => w &&& z).dedup
def rok (e : ℕ × ℕ) : Bool :=
  decide (1 ≤ e.2) && decide (e.1 &&& mm = e.1) && !decide (TT &&& e.1 ∈ bz e.1) &&
    !decide (TT &&& e.1 = 0) && !decide (TT &&& e.1 = e.1)

def subJ (Rp Rc : List (ℕ × ℕ)) :
    List ((ℕ × ℕ) × List (ℕ × ℕ) × (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)) :=
  Rc.flatMap fun e =>
    let Rf := Rp.filter fun r => decide (r.1 &&& e.1 = r.1)
    ((jobs0N (onesZ e.1) (zers &&& e.1) e.1 Rf (bz e.1) e.2).filter
      fun j => !(skipJ e.1 (TT &&& e.1) (onesZ e.1) (zers &&& e.1) Rf j)).map fun j => (e, Rf, j)

def sR (x : (ℕ × ℕ) × List (ℕ × ℕ) × (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ)) : Bool :=
  sJ x.1.1 (TT &&& x.1.1) (onesZ x.1.1) (zers &&& x.1.1) x.2.1 x.2.2

def J0all : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  jobs0N ones zers mm RR base (11)

def J0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) :=
  J0all.filter fun j => !(skipJ mm TT ones zers RR j)

set_option maxHeartbeats 0 in
theorem xs_eq : xs = List.ofFn (fun i : Fin 5 => enc (fun p => decide (p / 5 = i.val)) (List.range 25)) ++
    List.ofFn (fun i : Fin 5 => enc (fun p => decide (p % 5 = i.val)) (List.range 25)) := by decide +kernel

set_option maxHeartbeats 0 in
theorem tt_lt : TT < 2 ^ 25 := by decide +kernel

set_option maxHeartbeats 0 in
theorem tt_ne0 : TT ≠ 0 := by decide +kernel

set_option maxHeartbeats 0 in
theorem tt_nem : TT ≠ mm := by decide +kernel

set_option maxHeartbeats 0 in
theorem base_and_mm : base.all (fun w => decide (w &&& mm = w)) = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem base_nd : base.Nodup := by decide +kernel

set_option maxHeartbeats 0 in
theorem tb0 : TT ∉ base := by decide +kernel

theorem hT1_root : ∀ p ∈ ones, TT.testBit p = true := by
  intro p hp
  simp only [ones, List.mem_filter] at hp
  exact hp.2

theorem hT0_root : ∀ q, zers.testBit q = true → TT.testBit q = false := by
  intro q hq
  by_cases hqn : q < 25
  · have hmm : mm.testBit q = true := by
      simp only [mm, Nat.testBit_two_pow_sub_one, hqn, decide_true]
    simp only [zers, Nat.testBit_xor, hmm] at hq
    cases hb : TT.testBit q <;> simp_all
  · have hlt : TT < 2 ^ q := lt_of_lt_of_le tt_lt (Nat.pow_le_pow_right (by omega) (by omega))
    exact Nat.testBit_eq_false_of_lt hlt

theorem hm1_root : ∀ p ∈ ones, mm.testBit p = true := by
  intro p hp
  simp only [ones, List.mem_filter, List.mem_range] at hp
  simp only [mm, Nat.testBit_two_pow_sub_one, hp.1, decide_true]

theorem hm0_root : ∀ q, zers.testBit q = true → mm.testBit q = true := by
  intro q hq
  by_cases hqn : q < 25
  · simp only [mm, Nat.testBit_two_pow_sub_one, hqn, decide_true]
  · have hlt : TT < 2 ^ q := lt_of_lt_of_le tt_lt (Nat.pow_le_pow_right (by omega) (by omega))
    have hmm : mm < 2 ^ q := by
      have : mm < 2 ^ 25 := by simp only [mm]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
      exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
    have hz : zers.testBit q = false := by
      simp only [zers, Nat.testBit_xor, Nat.testBit_eq_false_of_lt hmm, Nat.testBit_eq_false_of_lt hlt, Bool.xor_false]
    simp [hz] at hq

theorem bz_eq (z : ℕ) : (bz z).toFinset = Im z base.toFinset := by
  ext x
  simp [bz, Im]

theorem rf_step (Rp Rc : List (ℕ × ℕ))
    (hRF : RF mm TT true Rp base.toFinset)
    (hok : Rc.all rok = true)
    (hchk : (subJ Rp Rc).all sR = true) :
    RF mm TT true Rc base.toFinset := by
  intro e he
  have h1 := List.all_eq_true.1 hok e he
  simp only [rok, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at h1
  rcases h1 with ⟨⟨⟨⟨hL, hz⟩, hTb⟩, hne0⟩, hnem⟩
  refine ⟨hL, hz, ?_⟩
  have hsub : ((jobs0N (onesZ e.1) (zers &&& e.1) e.1
      (Rp.filter fun r => decide (r.1 &&& e.1 = r.1)) (bz e.1) e.2).filter
      fun j => !(skipJ e.1 (TT &&& e.1) (onesZ e.1) (zers &&& e.1)
        (Rp.filter fun r => decide (r.1 &&& e.1 = r.1)) j)).all
      (sJ e.1 (TT &&& e.1) (onesZ e.1) (zers &&& e.1)
        (Rp.filter fun r => decide (r.1 &&& e.1 = r.1))) = true := by
    rw [List.all_eq_true]
    intro j hj
    exact List.all_eq_true.1 hchk (e, Rp.filter fun r => decide (r.1 &&& e.1 = r.1), j)
      (List.mem_flatMap.2 ⟨e, he, List.mem_map.2 ⟨j, hj, rfl⟩⟩)
  have hbm : ∀ w ∈ bz e.1, w &&& e.1 = w := by
    intro w hw
    simp only [bz, List.mem_dedup, List.mem_map] at hw
    rcases hw with ⟨x, _, rfl⟩
    rw [land_assoc, Nat.and_self]
  have h0e : 0 ∈ bz e.1 := List.mem_dedup.2 (List.mem_map.2 ⟨0, by simp only [base, List.mem_append, List.mem_cons, true_or, or_true], by simp⟩)
  have hme : e.1 ∈ bz e.1 := List.mem_dedup.2 (List.mem_map.2
    ⟨mm, by simp only [base, List.mem_append, List.mem_cons, or_true, true_or], by rw [Nat.land_comm]; exact hz⟩)
  have hnd : (bz e.1).Nodup := List.nodup_dedup _
  have hrf_sub : RF e.1 (TT &&& e.1) true (Rp.filter fun r => decide (r.1 &&& e.1 = r.1)) (bz e.1).toFinset :=
    rf_sub hRF (bz e.1).toFinset (bz_eq e.1)
  have hchk_e : (jobs0N (onesZ e.1) (zers &&& e.1) e.1
      (Rp.filter fun r => decide (r.1 &&& e.1 = r.1)) (bz e.1) e.2).all
      (sJ e.1 (TT &&& e.1) (onesZ e.1) (zers &&& e.1)
        (Rp.filter fun r => decide (r.1 &&& e.1 = r.1))) = true :=
    chk_of_liveN (m := e.1) (T := TT &&& e.1) (zers := zers &&& e.1) (L := e.2)
      (ones := onesZ e.1) (R := Rp.filter fun r => decide (r.1 &&& e.1 = r.1)) (b := bz e.1)
      hTb rfl hsub
  rw [← bz_eq e.1]
  exact imp_of_chkN (m := e.1) (T := TT &&& e.1) (zers := zers &&& e.1) (L := e.2)
    (ones := onesZ e.1) (R := Rp.filter fun r => decide (r.1 &&& e.1 = r.1)) (b := bz e.1)
    (fun p hp => by
      simp only [onesZ, List.mem_filter] at hp
      simp only [Nat.testBit_and, hT1_root p hp.1, hp.2, Bool.and_self])
    (fun q hq => by
      simp only [Nat.testBit_and, Bool.and_eq_true] at hq ⊢
      simp [hT0_root q hq.1])
    (fun p hp => (List.mem_filter.1 hp).2)
    (fun q hq => by simp only [Nat.testBit_and, Bool.and_eq_true] at hq; exact hq.2)
    hne0 hnem hbm hnd h0e hme hrf_sub hchk_e

theorem rf_entry (Rp : List (ℕ × ℕ)) (z L d : ℕ)
    (hRF : RF mm TT true Rp base.toFinset)
    (hok : rok (z, L) = true)
    (hchk : (exN z (TT &&& z) (onesZ z) (zers &&& z) (Rp.filter fun r => decide (r.1 &&& z = r.1)) d
      ((jobs0N (onesZ z) (zers &&& z) z (Rp.filter fun r => decide (r.1 &&& z = r.1)) (bz z) L).filter
        fun j => !(skipJ z (TT &&& z) (onesZ z) (zers &&& z) (Rp.filter fun r => decide (r.1 &&& z = r.1)) j))).all
      (sJ z (TT &&& z) (onesZ z) (zers &&& z) (Rp.filter fun r => decide (r.1 &&& z = r.1))) = true) :
    RF mm TT true [(z, L)] base.toFinset := by
  refine rf_step Rp [(z, L)] hRF (by simp [hok]) ?_
  have h1 := exN_ok d _ hchk
  simpa [subJ, sR] using h1

theorem rf_entry_sel (Rp : List (ℕ × ℕ)) (keep : List ℕ) (z L d : ℕ)
    (hRF : RF mm TT true Rp base.toFinset)
    (hok : rok (z, L) = true)
    (hchk : (exN z (TT &&& z) (onesZ z) (zers &&& z)
      ((Rp.filter fun r => decide (r.1 ∈ keep)).filter fun r => decide (r.1 &&& z = r.1)) d
      ((jobs0N (onesZ z) (zers &&& z) z
        ((Rp.filter fun r => decide (r.1 ∈ keep)).filter fun r => decide (r.1 &&& z = r.1)) (bz z) L).filter
        fun j => !(skipJ z (TT &&& z) (onesZ z) (zers &&& z)
          ((Rp.filter fun r => decide (r.1 ∈ keep)).filter fun r => decide (r.1 &&& z = r.1)) j))).all
      (sJ z (TT &&& z) (onesZ z) (zers &&& z)
        ((Rp.filter fun r => decide (r.1 ∈ keep)).filter fun r => decide (r.1 &&& z = r.1))) = true) :
    RF mm TT true [(z, L)] base.toFinset := by
  refine rf_entry (Rp.filter fun r => decide (r.1 ∈ keep)) z L d ?_ hok hchk
  exact rf_filter (fun r => decide (r.1 ∈ keep)) hRF

theorem rf_entry_lit (Rp : List (ℕ × ℕ)) (keep : List ℕ) (z L d T_lit zers_lit : ℕ)
    (ones_lit : List ℕ) (R_lit : List (ℕ × ℕ)) (bz_lit : List ℕ)
    (hRF : RF mm TT true Rp base.toFinset)
    (hok : rok (z, L) = true)
    (hT : TT &&& z = T_lit) (hz : zers &&& z = zers_lit)
    (ho : onesZ z = ones_lit)
    (hR : ((Rp.filter fun r => decide (r.1 ∈ keep)).filter fun r => decide (r.1 &&& z = r.1)) = R_lit)
    (hbz : bz z = bz_lit)
    (hchk : (exN z T_lit ones_lit zers_lit R_lit d
      ((jobs0N ones_lit zers_lit z R_lit bz_lit L).filter
        fun j => !(skipJ z T_lit ones_lit zers_lit R_lit j))).all
      (sJ z T_lit ones_lit zers_lit R_lit) = true) :
    RF mm TT true [(z, L)] base.toFinset := by
  refine rf_entry_sel Rp keep z L d hRF hok ?_
  rw [hT, hz, ho, hR, hbz]
  exact hchk

theorem chk_rlit (d_r m_lit z_lit : ℕ) (o_lit : List ℕ) (R_lit : List (ℕ × ℕ)) (b_lit : List ℕ)
    (hm : mm = m_lit) (hz : zers = z_lit) (ho : ones = o_lit) (hR : RR = R_lit) (hb : base = b_lit)
    (h : (exN m_lit TT o_lit z_lit R_lit d_r
      ((jobs0N o_lit z_lit m_lit R_lit b_lit (11)).filter
        fun j => !(skipJ m_lit TT o_lit z_lit R_lit j))).all
      (sJ m_lit TT o_lit z_lit R_lit) = true) :
    J0.all (sJ mm TT ones zers RR) = true := by
  have h1 := exN_ok d_r _ h
  unfold J0 J0all
  rw [hm, hz, ho, hR, hb]
  exact h1


def rootJob (k t : ℕ) (l : List ℕ) (n : ℕ) : ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ :=
  (k, t, l, (0,0,0,0), List.replicate n 0)



theorem check_first {α : Type} (l : List α) (f : α → Bool) (n : ℕ)
    (ha : (l.take n).all f = true) (hb : (l.drop n).all f = true) : l.all f = true := by
  rw [← List.take_append_drop n l, List.all_append, ha, hb]; rfl

theorem check_next {α : Type} (l : List α) (f : α → Bool) (s n : ℕ)
    (ha : ((l.drop s).take n).all f = true) (hb : (l.drop (s + n)).all f = true) :
    (l.drop s).all f = true := by
  have hc : ((l.drop s).drop n).all f = true := by rwa [List.drop_drop]
  rw [← List.take_append_drop n (l.drop s), List.all_append, ha, hc]; rfl

def positives0 : List ℕ := [1,5]

def bounds0 : List (ℕ × ℕ) := []

def inputs0 : List ℕ := [3,96,33,66,0,99]

def frontierJobs0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives0 65 99 bounds0 inputs0 3).filter fun j => !(skipJ 99 34 positives0 65 bounds0 j)

set_option maxHeartbeats 0 in
noncomputable def check0Data : {_u : Unit // frontierJobs0.all (sJ 99 34 positives0 65 bounds0) = true} := ⟨(), by decide +kernel⟩
theorem check0 : frontierJobs0.all (sJ 99 34 positives0 65 bounds0) = true := check0Data.2

set_option maxHeartbeats 0 in
theorem rf0 : RF mm TT true [(99,3)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 99 3 0 34 65 positives0 bounds0 inputs0

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check0

def positives1 : List ℕ := [1,7]

def bounds1 : List (ℕ × ℕ) := []

def inputs1 : List ℕ := [6,192,66,132,0,198]

def frontierJobs1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives1 68 198 bounds1 inputs1 3).filter fun j => !(skipJ 198 130 positives1 68 bounds1 j)

set_option maxHeartbeats 0 in
noncomputable def check1Data : {_u : Unit // frontierJobs1.all (sJ 198 130 positives1 68 bounds1) = true} := ⟨check0Data.1, by decide +kernel⟩
theorem check1 : frontierJobs1.all (sJ 198 130 positives1 68 bounds1) = true := check1Data.2

set_option maxHeartbeats 0 in
theorem rf1 : RF mm TT true [(198,3)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 198 3 0 130 68 positives1 bounds1 inputs1

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check1

def positives2 : List ℕ := [1,18]

def bounds2 : List (ℕ × ℕ) := []

def inputs2 : List ℕ := [10,327680,65538,262152,0,327690]

def frontierJobs2 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives2 65544 327690 bounds2 inputs2 3).filter fun j => !(skipJ 327690 262146 positives2 65544 bounds2 j)

set_option maxHeartbeats 0 in
noncomputable def check2Data : {_u : Unit // frontierJobs2.all (sJ 327690 262146 positives2 65544 bounds2) = true} := ⟨check1Data.1, by decide +kernel⟩
theorem check2 : frontierJobs2.all (sJ 327690 262146 positives2 65544 bounds2) = true := check2Data.2

set_option maxHeartbeats 0 in
theorem rf2 : RF mm TT true [(327690,3)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 327690 3 0 262146 65544 positives2 bounds2 inputs2

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check2

def positives3 : List ℕ := [5,18]

def bounds3 : List (ℕ × ℕ) := []

def inputs3 : List ℕ := [288,294912,32800,262400,0,295200]

def frontierJobs3 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives3 33024 295200 bounds3 inputs3 3).filter fun j => !(skipJ 295200 262176 positives3 33024 bounds3 j)

set_option maxHeartbeats 0 in
noncomputable def check3Data : {_u : Unit // frontierJobs3.all (sJ 295200 262176 positives3 33024 bounds3) = true} := ⟨check2Data.1, by decide +kernel⟩
theorem check3 : frontierJobs3.all (sJ 295200 262176 positives3 33024 bounds3) = true := check3Data.2

set_option maxHeartbeats 0 in
theorem rf3 : RF mm TT true [(295200,3)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 295200 3 0 262176 33024 positives3 bounds3 inputs3

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check3

def positives4 : List ℕ := [7,18]

def bounds4 : List (ℕ × ℕ) := []

def inputs4 : List ℕ := [384,393216,131200,262400,0,393600]

def frontierJobs4 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives4 131328 393600 bounds4 inputs4 3).filter fun j => !(skipJ 393600 262272 positives4 131328 bounds4 j)

set_option maxHeartbeats 0 in
noncomputable def check4Data : {_u : Unit // frontierJobs4.all (sJ 393600 262272 positives4 131328 bounds4) = true} := ⟨check3Data.1, by decide +kernel⟩
theorem check4 : frontierJobs4.all (sJ 393600 262272 positives4 131328 bounds4) = true := check4Data.2

set_option maxHeartbeats 0 in
theorem rf4 : RF mm TT true [(393600,3)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 393600 3 0 262272 131328 positives4 bounds4 inputs4

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check4

def positives5 : List ℕ := [10,18]

def bounds5 : List (ℕ × ℕ) := []

def inputs5 : List ℕ := [9216,294912,33792,270336,0,304128]

def frontierJobs5 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives5 40960 304128 bounds5 inputs5 3).filter fun j => !(skipJ 304128 263168 positives5 40960 bounds5 j)

set_option maxHeartbeats 0 in
noncomputable def check5Data : {_u : Unit // frontierJobs5.all (sJ 304128 263168 positives5 40960 bounds5) = true} := ⟨check4Data.1, by decide +kernel⟩
theorem check5 : frontierJobs5.all (sJ 304128 263168 positives5 40960 bounds5) = true := check5Data.2

set_option maxHeartbeats 0 in
theorem rf5 : RF mm TT true [(304128,3)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 304128 3 0 263168 40960 positives5 bounds5 inputs5

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check5

def positives6 : List ℕ := [11,18]

def bounds6 : List (ℕ × ℕ) := []

def inputs6 : List ℕ := [10240,327680,67584,270336,0,337920]

def frontierJobs6 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives6 73728 337920 bounds6 inputs6 3).filter fun j => !(skipJ 337920 264192 positives6 73728 bounds6 j)

set_option maxHeartbeats 0 in
noncomputable def check6Data : {_u : Unit // frontierJobs6.all (sJ 337920 264192 positives6 73728 bounds6) = true} := ⟨check5Data.1, by decide +kernel⟩
theorem check6 : frontierJobs6.all (sJ 337920 264192 positives6 73728 bounds6) = true := check6Data.2

set_option maxHeartbeats 0 in
theorem rf6 : RF mm TT true [(337920,3)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 337920 3 0 264192 73728 positives6 bounds6 inputs6

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check6

def positives7 : List ℕ := [12,18]

def bounds7 : List (ℕ × ℕ) := []

def inputs7 : List ℕ := [12288,393216,135168,270336,0,405504]

def frontierJobs7 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives7 139264 405504 bounds7 inputs7 3).filter fun j => !(skipJ 405504 266240 positives7 139264 bounds7 j)

set_option maxHeartbeats 0 in
noncomputable def check7Data : {_u : Unit // frontierJobs7.all (sJ 405504 266240 positives7 139264 bounds7) = true} := ⟨check6Data.1, by decide +kernel⟩
theorem check7 : frontierJobs7.all (sJ 405504 266240 positives7 139264 bounds7) = true := check7Data.2

set_option maxHeartbeats 0 in
theorem rf7 : RF mm TT true [(405504,3)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 405504 3 0 266240 139264 positives7 bounds7 inputs7

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check7

def positives8 : List ℕ := [7,21]

def bounds8 : List (ℕ × ℕ) := []

def inputs8 : List ℕ := [192,6291456,2097216,4194432,0,6291648]

def frontierJobs8 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives8 4194368 6291648 bounds8 inputs8 3).filter fun j => !(skipJ 6291648 2097280 positives8 4194368 bounds8 j)

set_option maxHeartbeats 0 in
noncomputable def check8Data : {_u : Unit // frontierJobs8.all (sJ 6291648 2097280 positives8 4194368 bounds8) = true} := ⟨check7Data.1, by decide +kernel⟩
theorem check8 : frontierJobs8.all (sJ 6291648 2097280 positives8 4194368 bounds8) = true := check8Data.2

set_option maxHeartbeats 0 in
theorem rf8 : RF mm TT true [(6291648,3)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 6291648 3 0 2097280 4194368 positives8 bounds8 inputs8

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check8

def positives9 : List ℕ := [7,23]

def bounds9 : List (ℕ × ℕ) := []

def inputs9 : List ℕ := [384,12582912,4194432,8388864,0,12583296]

def frontierJobs9 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives9 4194560 12583296 bounds9 inputs9 3).filter fun j => !(skipJ 12583296 8388736 positives9 4194560 bounds9 j)

set_option maxHeartbeats 0 in
noncomputable def check9Data : {_u : Unit // frontierJobs9.all (sJ 12583296 8388736 positives9 4194560 bounds9) = true} := ⟨check8Data.1, by decide +kernel⟩
theorem check9 : frontierJobs9.all (sJ 12583296 8388736 positives9 4194560 bounds9) = true := check9Data.2

set_option maxHeartbeats 0 in
theorem rf9 : RF mm TT true [(12583296,3)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 12583296 3 0 8388736 4194560 positives9 bounds9 inputs9

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check9

def positives10 : List ℕ := [12,23]

def bounds10 : List (ℕ × ℕ) := []

def inputs10 : List ℕ := [12288,12582912,4198400,8396800,0,12595200]

def frontierJobs10 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives10 4202496 12595200 bounds10 inputs10 3).filter fun j => !(skipJ 12595200 8392704 positives10 4202496 bounds10 j)

set_option maxHeartbeats 0 in
noncomputable def check10Data : {_u : Unit // frontierJobs10.all (sJ 12595200 8392704 positives10 4202496 bounds10) = true} := ⟨check9Data.1, by decide +kernel⟩
theorem check10 : frontierJobs10.all (sJ 12595200 8392704 positives10 4202496 bounds10) = true := check10Data.2

set_option maxHeartbeats 0 in
theorem rf10 : RF mm TT true [(12595200,3)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 12595200 3 0 8392704 4202496 positives10 bounds10 inputs10

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check10

def positives11 : List ℕ := [1,5,10,11]

def bounds11 : List (ℕ × ℕ) := []

def inputs11 : List ℕ := [3,96,3072,1057,2114,0,3171]

def frontierJobs11 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives11 65 3171 bounds11 inputs11 4).filter fun j => !(skipJ 3171 3106 positives11 65 bounds11 j)

set_option maxHeartbeats 0 in
noncomputable def check11Data : {_u : Unit // frontierJobs11.all (sJ 3171 3106 positives11 65 bounds11) = true} := ⟨check10Data.1, by decide +kernel⟩
theorem check11 : frontierJobs11.all (sJ 3171 3106 positives11 65 bounds11) = true := check11Data.2

set_option maxHeartbeats 0 in
theorem rf11 : RF mm TT true [(3171,4)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 3171 4 0 3106 65 positives11 bounds11 inputs11

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check11

def positives12 : List ℕ := [1,7,11,12]

def bounds12 : List (ℕ × ℕ) := []

def inputs12 : List ℕ := [6,192,6144,2114,4228,0,6342]

def frontierJobs12 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives12 68 6342 bounds12 inputs12 4).filter fun j => !(skipJ 6342 6274 positives12 68 bounds12 j)

set_option maxHeartbeats 0 in
noncomputable def check12Data : {_u : Unit // frontierJobs12.all (sJ 6342 6274 positives12 68 bounds12) = true} := ⟨check11Data.1, by decide +kernel⟩
theorem check12 : frontierJobs12.all (sJ 6342 6274 positives12 68 bounds12) = true := check12Data.2

set_option maxHeartbeats 0 in
theorem rf12 : RF mm TT true [(6342,4)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 6342 4 0 6274 68 positives12 bounds12 inputs12

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check12

def positives13 : List ℕ := [5,7,20,21]

def bounds13 : List (ℕ × ℕ) := []

def inputs13 : List ℕ := [224,7340032,1048608,2097216,4194432,0,7340256]

def frontierJobs13 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives13 4194368 7340256 bounds13 inputs13 4).filter fun j => !(skipJ 7340256 3145888 positives13 4194368 bounds13 j)

set_option maxHeartbeats 0 in
noncomputable def check13Data : {_u : Unit // frontierJobs13.all (sJ 7340256 3145888 positives13 4194368 bounds13) = true} := ⟨check12Data.1, by decide +kernel⟩
theorem check13 : frontierJobs13.all (sJ 7340256 3145888 positives13 4194368 bounds13) = true := check13Data.2

set_option maxHeartbeats 0 in
theorem rf13 : RF mm TT true [(7340256,4)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 7340256 4 0 3145888 4194368 positives13 bounds13 inputs13

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check13

def positives14 : List ℕ := [5,7,20,23]

def bounds14 : List (ℕ × ℕ) := []

def inputs14 : List ℕ := [416,13631488,1048608,4194432,8388864,0,13631904]

def frontierJobs14 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives14 4194560 13631904 bounds14 inputs14 4).filter fun j => !(skipJ 13631904 9437344 positives14 4194560 bounds14 j)

set_option maxHeartbeats 0 in
noncomputable def check14Data : {_u : Unit // frontierJobs14.all (sJ 13631904 9437344 positives14 4194560 bounds14) = true} := ⟨check13Data.1, by decide +kernel⟩
theorem check14 : frontierJobs14.all (sJ 13631904 9437344 positives14 4194560 bounds14) = true := check14Data.2

set_option maxHeartbeats 0 in
theorem rf14 : RF mm TT true [(13631904,4)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 13631904 4 0 9437344 4194560 positives14 bounds14 inputs14

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check14

def positives15 : List ℕ := [1,5,20,21]

def bounds15 : List (ℕ × ℕ) := []

def inputs15 : List ℕ := [3,96,3145728,1048609,2097218,0,3145827]

def frontierJobs15 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives15 65 3145827 bounds15 inputs15 4).filter fun j => !(skipJ 3145827 3145762 positives15 65 bounds15 j)

set_option maxHeartbeats 0 in
noncomputable def check15Data : {_u : Unit // frontierJobs15.all (sJ 3145827 3145762 positives15 65 bounds15) = true} := ⟨check14Data.1, by decide +kernel⟩
theorem check15 : frontierJobs15.all (sJ 3145827 3145762 positives15 65 bounds15) = true := check15Data.2

set_option maxHeartbeats 0 in
theorem rf15 : RF mm TT true [(3145827,4)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 3145827 4 0 3145762 65 positives15 bounds15 inputs15

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check15

def positives16 : List ℕ := [10,12,20,23]

def bounds16 : List (ℕ × ℕ) := []

def inputs16 : List ℕ := [13312,13631488,1049600,4198400,8396800,0,13644800]

def frontierJobs16 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives16 4202496 13644800 bounds16 inputs16 4).filter fun j => !(skipJ 13644800 9442304 positives16 4202496 bounds16 j)

set_option maxHeartbeats 0 in
noncomputable def check16Data : {_u : Unit // frontierJobs16.all (sJ 13644800 9442304 positives16 4202496 bounds16) = true} := ⟨check15Data.1, by decide +kernel⟩
theorem check16 : frontierJobs16.all (sJ 13644800 9442304 positives16 4202496 bounds16) = true := check16Data.2

set_option maxHeartbeats 0 in
theorem rf16 : RF mm TT true [(13644800,4)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 13644800 4 0 9442304 4202496 positives16 bounds16 inputs16

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check16

def positives17 : List ℕ := [7,11,12,21]

def bounds17 : List (ℕ × ℕ) := []

def inputs17 : List ℕ := [192,6144,6291456,2099264,4198528,0,6297792]

def frontierJobs17 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives17 4194368 6297792 bounds17 inputs17 4).filter fun j => !(skipJ 6297792 2103424 positives17 4194368 bounds17 j)

set_option maxHeartbeats 0 in
noncomputable def check17Data : {_u : Unit // frontierJobs17.all (sJ 6297792 2103424 positives17 4194368 bounds17) = true} := ⟨check16Data.1, by decide +kernel⟩
theorem check17 : frontierJobs17.all (sJ 6297792 2103424 positives17 4194368 bounds17) = true := check17Data.2

set_option maxHeartbeats 0 in
theorem rf17 : RF mm TT true [(6297792,4)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 6297792 4 0 2103424 4194368 positives17 bounds17 inputs17

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check17

def positives18 : List ℕ := [7,12,23]

def bounds18 : List (ℕ × ℕ) := []

def inputs18 : List ℕ := [384,12288,12582912,4198528,8397056,0,12595584]

def frontierJobs18 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives18 4202752 12595584 bounds18 inputs18 4).filter fun j => !(skipJ 12595584 8392832 positives18 4202752 bounds18 j)

set_option maxHeartbeats 0 in
noncomputable def check18Data : {_u : Unit // frontierJobs18.all (sJ 12595584 8392832 positives18 4202752 bounds18) = true} := ⟨check17Data.1, by decide +kernel⟩
theorem check18 : frontierJobs18.all (sJ 12595584 8392832 positives18 4202752 bounds18) = true := check18Data.2

set_option maxHeartbeats 0 in
theorem rf18 : RF mm TT true [(12595584,4)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 12595584 4 0 8392832 4202752 positives18 bounds18 inputs18

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check18

def positives19 : List ℕ := [1,18,21,23]

def bounds19 : List (ℕ × ℕ) := []

def inputs19 : List ℕ := [10,327680,10485760,2162690,8650760,0,10813450]

def frontierJobs19 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives19 65544 10813450 bounds19 inputs19 4).filter fun j => !(skipJ 10813450 10747906 positives19 65544 bounds19 j)

set_option maxHeartbeats 0 in
noncomputable def check19Data : {_u : Unit // frontierJobs19.all (sJ 10813450 10747906 positives19 65544 bounds19) = true} := ⟨check18Data.1, by decide +kernel⟩
theorem check19 : frontierJobs19.all (sJ 10813450 10747906 positives19 65544 bounds19) = true := check19Data.2

set_option maxHeartbeats 0 in
theorem rf19 : RF mm TT true [(10813450,4)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 10813450 4 0 10747906 65544 positives19 bounds19 inputs19

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check19

def positives20 : List ℕ := [5,18,20,23]

def bounds20 : List (ℕ × ℕ) := []

def inputs20 : List ℕ := [288,294912,9437184,1081376,8651008,0,9732384]

def frontierJobs20 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives20 33024 9732384 bounds20 inputs20 4).filter fun j => !(skipJ 9732384 9699360 positives20 33024 bounds20 j)

set_option maxHeartbeats 0 in
noncomputable def check20Data : {_u : Unit // frontierJobs20.all (sJ 9732384 9699360 positives20 33024 bounds20) = true} := ⟨check19Data.1, by decide +kernel⟩
theorem check20 : frontierJobs20.all (sJ 9732384 9699360 positives20 33024 bounds20) = true := check20Data.2

set_option maxHeartbeats 0 in
theorem rf20 : RF mm TT true [(9732384,4)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 9732384 4 0 9699360 33024 positives20 bounds20 inputs20

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check20

def positives21 : List ℕ := [10,18,20,23]

def bounds21 : List (ℕ × ℕ) := []

def inputs21 : List ℕ := [9216,294912,9437184,1082368,8658944,0,9741312]

def frontierJobs21 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives21 40960 9741312 bounds21 inputs21 4).filter fun j => !(skipJ 9741312 9700352 positives21 40960 bounds21 j)

set_option maxHeartbeats 0 in
noncomputable def check21Data : {_u : Unit // frontierJobs21.all (sJ 9741312 9700352 positives21 40960 bounds21) = true} := ⟨check20Data.1, by decide +kernel⟩
theorem check21 : frontierJobs21.all (sJ 9741312 9700352 positives21 40960 bounds21) = true := check21Data.2

set_option maxHeartbeats 0 in
theorem rf21 : RF mm TT true [(9741312,4)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 9741312 4 0 9700352 40960 positives21 bounds21 inputs21

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check21

def positives22 : List ℕ := [11,18,21,23]

def bounds22 : List (ℕ × ℕ) := []

def inputs22 : List ℕ := [10240,327680,10485760,2164736,8658944,0,10823680]

def frontierJobs22 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives22 73728 10823680 bounds22 inputs22 4).filter fun j => !(skipJ 10823680 10749952 positives22 73728 bounds22 j)

set_option maxHeartbeats 0 in
noncomputable def check22Data : {_u : Unit // frontierJobs22.all (sJ 10823680 10749952 positives22 73728 bounds22) = true} := ⟨check21Data.1, by decide +kernel⟩
theorem check22 : frontierJobs22.all (sJ 10823680 10749952 positives22 73728 bounds22) = true := check22Data.2

set_option maxHeartbeats 0 in
theorem rf22 : RF mm TT true [(10823680,4)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 10823680 4 0 10749952 73728 positives22 bounds22 inputs22

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check22

def positives23 : List ℕ := [12,18,23]

def bounds23 : List (ℕ × ℕ) := []

def inputs23 : List ℕ := [12288,393216,12582912,4329472,8658944,0,12988416]

def frontierJobs23 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives23 4333568 12988416 bounds23 inputs23 4).filter fun j => !(skipJ 12988416 8654848 positives23 4333568 bounds23 j)

set_option maxHeartbeats 0 in
noncomputable def check23Data : {_u : Unit // frontierJobs23.all (sJ 12988416 8654848 positives23 4333568 bounds23) = true} := ⟨check22Data.1, by decide +kernel⟩
theorem check23 : frontierJobs23.all (sJ 12988416 8654848 positives23 4333568 bounds23) = true := check23Data.2

set_option maxHeartbeats 0 in
theorem rf23 : RF mm TT true [(12988416,4)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 12988416 4 0 8654848 4333568 positives23 bounds23 inputs23

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check23

def positives24 : List ℕ := [1,5,10,11]

def bounds24 : List (ℕ × ℕ) := [(3171,4)]

def inputs24 : List ℕ := [11,352,11264,1057,2114,8456,0,11627]

def frontierJobs24 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives24 8521 11627 bounds24 inputs24 5).filter fun j => !(skipJ 11627 3106 positives24 8521 bounds24 j)

set_option maxHeartbeats 0 in
noncomputable def check24Data : {_u : Unit // frontierJobs24.all (sJ 11627 3106 positives24 8521 bounds24) = true} := ⟨check23Data.1, by decide +kernel⟩
theorem check24 : frontierJobs24.all (sJ 11627 3106 positives24 8521 bounds24) = true := check24Data.2

set_option maxHeartbeats 0 in
theorem rf24 : RF mm TT true [(11627,5)] base.toFinset :=
  rf_entry_lit ([(3171,4)] : List (ℕ × ℕ)) [3171] 11627 5 0 3106 8521 positives24 bounds24 inputs24

    rf11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check24

def positives25 : List ℕ := [1,7,11,12]

def bounds25 : List (ℕ × ℕ) := [(6342,4)]

def inputs25 : List ℕ := [22,704,22528,2114,4228,16912,0,23254]

def frontierJobs25 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives25 16980 23254 bounds25 inputs25 5).filter fun j => !(skipJ 23254 6274 positives25 16980 bounds25 j)

set_option maxHeartbeats 0 in
noncomputable def check25Data : {_u : Unit // frontierJobs25.all (sJ 23254 6274 positives25 16980 bounds25) = true} := ⟨check24Data.1, by decide +kernel⟩
theorem check25 : frontierJobs25.all (sJ 23254 6274 positives25 16980 bounds25) = true := check25Data.2

set_option maxHeartbeats 0 in
theorem rf25 : RF mm TT true [(23254,5)] base.toFinset :=
  rf_entry_lit ([(6342,4)] : List (ℕ × ℕ)) [6342] 23254 5 0 6274 16980 positives25 bounds25 inputs25

    rf12 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check25

def positives26 : List ℕ := [1,10,11,18]

def bounds26 : List (ℕ × ℕ) := [(327690,3),(304128,3),(337920,3)]

def inputs26 : List ℕ := [11,11264,360448,33793,67586,270344,0,371723]

def frontierJobs26 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives26 106505 371723 bounds26 inputs26 6).filter fun j => !(skipJ 371723 265218 positives26 106505 bounds26 j)

set_option maxHeartbeats 0 in
noncomputable def check26Data : {_u : Unit // frontierJobs26.all (sJ 371723 265218 positives26 106505 bounds26) = true} := ⟨check25Data.1, by decide +kernel⟩
theorem check26 : frontierJobs26.all (sJ 371723 265218 positives26 106505 bounds26) = true := check26Data.2

set_option maxHeartbeats 0 in
theorem rf26 : RF mm TT true [(371723,6)] base.toFinset :=
  rf_entry_lit ([(327690,3),(304128,3),(337920,3)] : List (ℕ × ℕ)) [327690,304128,337920] 371723 6 0 265218 106505 positives26 bounds26 inputs26

    (rf_append rf2 (rf_append rf5 rf6)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check26

def positives27 : List ℕ := [5,10,11,18]

def bounds27 : List (ℕ × ℕ) := [(295200,3),(304128,3),(337920,3)]

def inputs27 : List ℕ := [352,11264,360448,33824,67648,270592,0,372064]

def frontierJobs27 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives27 106816 372064 bounds27 inputs27 6).filter fun j => !(skipJ 372064 265248 positives27 106816 bounds27 j)

set_option maxHeartbeats 0 in
noncomputable def check27Data : {_u : Unit // frontierJobs27.all (sJ 372064 265248 positives27 106816 bounds27) = true} := ⟨check26Data.1, by decide +kernel⟩
theorem check27 : frontierJobs27.all (sJ 372064 265248 positives27 106816 bounds27) = true := check27Data.2

set_option maxHeartbeats 0 in
theorem rf27 : RF mm TT true [(372064,6)] base.toFinset :=
  rf_entry_lit ([(295200,3),(304128,3),(337920,3)] : List (ℕ × ℕ)) [295200,304128,337920] 372064 6 0 265248 106816 positives27 bounds27 inputs27

    (rf_append rf3 (rf_append rf5 rf6)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check27

def positives28 : List ℕ := [7,11,12,18]

def bounds28 : List (ℕ × ℕ) := [(393600,3),(337920,3),(405504,3)]

def inputs28 : List ℕ := [448,14336,458752,67648,135296,270592,0,473536]

def frontierJobs28 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives28 205120 473536 bounds28 inputs28 6).filter fun j => !(skipJ 473536 268416 positives28 205120 bounds28 j)

set_option maxHeartbeats 0 in
noncomputable def check28Data : {_u : Unit // frontierJobs28.all (sJ 473536 268416 positives28 205120 bounds28) = true} := ⟨check27Data.1, by decide +kernel⟩
theorem check28 : frontierJobs28.all (sJ 473536 268416 positives28 205120 bounds28) = true := check28Data.2

set_option maxHeartbeats 0 in
theorem rf28 : RF mm TT true [(473536,6)] base.toFinset :=
  rf_entry_lit ([(393600,3),(337920,3),(405504,3)] : List (ℕ × ℕ)) [393600,337920,405504] 473536 6 0 268416 205120 positives28 bounds28 inputs28

    (rf_append rf4 (rf_append rf6 rf7)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check28

def positives29 : List ℕ := [1,5,7,20,21]

def bounds29 : List (ℕ × ℕ) := [(99,3),(198,3),(6291648,3),(7340256,4)]

def inputs29 : List ℕ := [7,224,7340032,1048609,2097218,4194436,0,7340263]

def frontierJobs29 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives29 4194373 7340263 bounds29 inputs29 6).filter fun j => !(skipJ 7340263 3145890 positives29 4194373 bounds29 j)

set_option maxHeartbeats 0 in
noncomputable def check29Data : {_u : Unit // frontierJobs29.all (sJ 7340263 3145890 positives29 4194373 bounds29) = true} := ⟨check28Data.1, by decide +kernel⟩
theorem check29 : frontierJobs29.all (sJ 7340263 3145890 positives29 4194373 bounds29) = true := check29Data.2

set_option maxHeartbeats 0 in
theorem rf29 : RF mm TT true [(7340263,6)] base.toFinset :=
  rf_entry_lit ([(99,3),(198,3),(6291648,3),(7340256,4)] : List (ℕ × ℕ)) [99,198,6291648,7340256] 7340263 6 0 3145890 4194373 positives29 bounds29 inputs29

    (rf_append rf0 (rf_append rf1 (rf_append rf8 rf13))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check29

def positives30 : List ℕ := [1,7,21,23]

def bounds30 : List (ℕ × ℕ) := [(198,3),(6291648,3),(12583296,3)]

def inputs30 : List ℕ := [14,448,14680064,2097218,4194436,8388872,0,14680526]

def frontierJobs30 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives30 4194636 14680526 bounds30 inputs30 6).filter fun j => !(skipJ 14680526 10485890 positives30 4194636 bounds30 j)

set_option maxHeartbeats 0 in
noncomputable def check30Data : {_u : Unit // frontierJobs30.all (sJ 14680526 10485890 positives30 4194636 bounds30) = true} := ⟨check29Data.1, by decide +kernel⟩
theorem check30 : frontierJobs30.all (sJ 14680526 10485890 positives30 4194636 bounds30) = true := check30Data.2

set_option maxHeartbeats 0 in
theorem rf30 : RF mm TT true [(14680526,6)] base.toFinset :=
  rf_entry_lit ([(198,3),(6291648,3),(12583296,3)] : List (ℕ × ℕ)) [198,6291648,12583296] 14680526 6 0 10485890 4194636 positives30 bounds30 inputs30

    (rf_append rf1 (rf_append rf8 rf9)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check30

def positives31 : List ℕ := [1,5,20,21]

def bounds31 : List (ℕ × ℕ) := [(3145827,4)]

def inputs31 : List ℕ := [19,608,19922944,1048609,2097218,16777744,0,19923571]

def frontierJobs31 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives31 16777809 19923571 bounds31 inputs31 5).filter fun j => !(skipJ 19923571 3145762 positives31 16777809 bounds31 j)

set_option maxHeartbeats 0 in
noncomputable def check31Data : {_u : Unit // frontierJobs31.all (sJ 19923571 3145762 positives31 16777809 bounds31) = true} := ⟨check30Data.1, by decide +kernel⟩
theorem check31 : frontierJobs31.all (sJ 19923571 3145762 positives31 16777809 bounds31) = true := check31Data.2

set_option maxHeartbeats 0 in
theorem rf31 : RF mm TT true [(19923571,5)] base.toFinset :=
  rf_entry_lit ([(3145827,4)] : List (ℕ × ℕ)) [3145827] 19923571 5 0 3145762 16777809 positives31 bounds31 inputs31

    rf15 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check31

def positives32 : List ℕ := [5,7,20]

def bounds32 : List (ℕ × ℕ) := []

def inputs32 : List ℕ := [21,672,22020096,1048609,4194436,16777744,0,22020789]

def frontierJobs32 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives32 20972053 22020789 bounds32 inputs32 4).filter fun j => !(skipJ 22020789 1048736 positives32 20972053 bounds32 j)

set_option maxHeartbeats 0 in
noncomputable def check32Data : {_u : Unit // frontierJobs32.all (sJ 22020789 1048736 positives32 20972053 bounds32) = true} := ⟨check31Data.1, by decide +kernel⟩
theorem check32 : frontierJobs32.all (sJ 22020789 1048736 positives32 20972053 bounds32) = true := check32Data.2

set_option maxHeartbeats 0 in
theorem rf32 : RF mm TT true [(22020789,4)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 22020789 4 0 1048736 20972053 positives32 bounds32 inputs32

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check32

def positives33 : List ℕ := [10,12,20,23]

def bounds33 : List (ℕ × ℕ) := [(13644800,4)]

def inputs33 : List ℕ := [13,13312,13631488,1049601,4198404,8396808,0,13644813]

def frontierJobs33 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives33 4202509 13644813 bounds33 inputs33 5).filter fun j => !(skipJ 13644813 9442304 positives33 4202509 bounds33 j)

set_option maxHeartbeats 0 in
noncomputable def check33Data : {_u : Unit // frontierJobs33.all (sJ 13644813 9442304 positives33 4202509 bounds33) = true} := ⟨check32Data.1, by decide +kernel⟩
theorem check33 : frontierJobs33.all (sJ 13644813 9442304 positives33 4202509 bounds33) = true := check33Data.2

set_option maxHeartbeats 0 in
theorem rf33 : RF mm TT true [(13644813,5)] base.toFinset :=
  rf_entry_lit ([(13644800,4)] : List (ℕ × ℕ)) [13644800] 13644813 5 0 9442304 4202509 positives33 bounds33 inputs33

    rf16 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check33

def positives34 : List ℕ := [10,20,23]

def bounds34 : List (ℕ × ℕ) := []

def inputs34 : List ℕ := [25,25600,26214400,1049601,8396808,16793616,0,26240025]

def frontierJobs34 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives34 16801817 26240025 bounds34 inputs34 4).filter fun j => !(skipJ 26240025 9438208 positives34 16801817 bounds34 j)

set_option maxHeartbeats 0 in
noncomputable def check34Data : {_u : Unit // frontierJobs34.all (sJ 26240025 9438208 positives34 16801817 bounds34) = true} := ⟨check33Data.1, by decide +kernel⟩
theorem check34 : frontierJobs34.all (sJ 26240025 9438208 positives34 16801817 bounds34) = true := check34Data.2

set_option maxHeartbeats 0 in
theorem rf34 : RF mm TT true [(26240025,4)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 26240025 4 0 9438208 16801817 positives34 bounds34 inputs34

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check34

def positives35 : List ℕ := [7,11,12,21,23]

def bounds35 : List (ℕ × ℕ) := [(6291648,3),(12583296,3),(12595200,3),(6297792,4),(12595584,4)]

def inputs35 : List ℕ := [448,14336,14680064,2099264,4198528,8397056,0,14694848]

def frontierJobs35 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives35 4202816 14694848 bounds35 inputs35 6).filter fun j => !(skipJ 14694848 10492032 positives35 4202816 bounds35 j)

set_option maxHeartbeats 0 in
noncomputable def check35Data : {_u : Unit // frontierJobs35.all (sJ 14694848 10492032 positives35 4202816 bounds35) = true} := ⟨check34Data.1, by decide +kernel⟩
theorem check35 : frontierJobs35.all (sJ 14694848 10492032 positives35 4202816 bounds35) = true := check35Data.2

set_option maxHeartbeats 0 in
theorem rf35 : RF mm TT true [(14694848,6)] base.toFinset :=
  rf_entry_lit ([(6291648,3),(12583296,3),(12595200,3),(6297792,4),(12595584,4)] : List (ℕ × ℕ)) [6291648,12583296,12595200,6297792,12595584] 14694848 6 0 10492032 4202816 positives35 bounds35 inputs35

    (rf_append rf8 (rf_append rf9 (rf_append rf10 (rf_append rf17 rf18)))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check35

def positives36 : List ℕ := [7,11,12,21]

def bounds36 : List (ℕ × ℕ) := [(6297792,4)]

def inputs36 : List ℕ := [704,22528,23068672,2099264,4198528,16794112,0,23091904]

def frontierJobs36 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives36 20988480 23091904 bounds36 inputs36 5).filter fun j => !(skipJ 23091904 2103424 positives36 20988480 bounds36 j)

set_option maxHeartbeats 0 in
noncomputable def check36Data : {_u : Unit // frontierJobs36.all (sJ 23091904 2103424 positives36 20988480 bounds36) = true} := ⟨check35Data.1, by decide +kernel⟩
theorem check36 : frontierJobs36.all (sJ 23091904 2103424 positives36 20988480 bounds36) = true := check36Data.2

set_option maxHeartbeats 0 in
theorem rf36 : RF mm TT true [(23091904,5)] base.toFinset :=
  rf_entry_lit ([(6297792,4)] : List (ℕ × ℕ)) [6297792] 23091904 5 0 2103424 20988480 positives36 bounds36 inputs36

    rf17 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check36

def positives37 : List ℕ := [11,21,23]

def bounds37 : List (ℕ × ℕ) := []

def inputs37 : List ℕ := [832,26624,27262976,2099264,8397056,16794112,0,27290432]

def frontierJobs37 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives37 16802624 27290432 bounds37 inputs37 4).filter fun j => !(skipJ 27290432 10487808 positives37 16802624 bounds37 j)

set_option maxHeartbeats 0 in
noncomputable def check37Data : {_u : Unit // frontierJobs37.all (sJ 27290432 10487808 positives37 16802624 bounds37) = true} := ⟨check36Data.1, by decide +kernel⟩
theorem check37 : frontierJobs37.all (sJ 27290432 10487808 positives37 16802624 bounds37) = true := check37Data.2

set_option maxHeartbeats 0 in
theorem rf37 : RF mm TT true [(27290432,4)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 27290432 4 0 10487808 16802624 positives37 bounds37 inputs37

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check37

def positives38 : List ℕ := [1,7,11,12,21]

def bounds38 : List (ℕ × ℕ) := [(198,3),(6297792,4)]

def inputs38 : List ℕ := [6,192,6144,6291456,2099266,4198532,0,6297798]

def frontierJobs38 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives38 4194372 6297798 bounds38 inputs38 5).filter fun j => !(skipJ 6297798 2103426 positives38 4194372 bounds38 j)

set_option maxHeartbeats 0 in
noncomputable def check38Data : {_u : Unit // frontierJobs38.all (sJ 6297798 2103426 positives38 4194372 bounds38) = true} := ⟨check37Data.1, by decide +kernel⟩
theorem check38 : frontierJobs38.all (sJ 6297798 2103426 positives38 4194372 bounds38) = true := check38Data.2

set_option maxHeartbeats 0 in
theorem rf38 : RF mm TT true [(6297798,5)] base.toFinset :=
  rf_entry_lit ([(198,3),(6297792,4)] : List (ℕ × ℕ)) [198,6297792] 6297798 5 0 2103426 4194372 positives38 bounds38 inputs38

    (rf_append rf1 rf17) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check38

def positives39 : List ℕ := [18,20,23]

def bounds39 : List (ℕ × ℕ) := []

def inputs39 : List ℕ := [13,425984,13631488,1081345,4325380,8650760,0,14057485]

def frontierJobs39 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives39 4358157 14057485 bounds39 inputs39 4).filter fun j => !(skipJ 14057485 9699328 positives39 4358157 bounds39 j)

set_option maxHeartbeats 0 in
noncomputable def check39Data : {_u : Unit // frontierJobs39.all (sJ 14057485 9699328 positives39 4358157 bounds39) = true} := ⟨check38Data.1, by decide +kernel⟩
theorem check39 : frontierJobs39.all (sJ 14057485 9699328 positives39 4358157 bounds39) = true := check39Data.2

set_option maxHeartbeats 0 in
theorem rf39 : RF mm TT true [(14057485,4)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 14057485 4 0 9699328 4358157 positives39 bounds39 inputs39

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check39

def positives40 : List ℕ := [1,20,21]

def bounds40 : List (ℕ × ℕ) := []

def inputs40 : List ℕ := [19,622592,19922944,1081345,2162690,17301520,0,20545555]

def frontierJobs40 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives40 17399825 20545555 bounds40 inputs40 4).filter fun j => !(skipJ 20545555 3145730 positives40 17399825 bounds40 j)

set_option maxHeartbeats 0 in
noncomputable def check40Data : {_u : Unit // frontierJobs40.all (sJ 20545555 3145730 positives40 17399825 bounds40) = true} := ⟨check39Data.1, by decide +kernel⟩
theorem check40 : frontierJobs40.all (sJ 20545555 3145730 positives40 17399825 bounds40) = true := check40Data.2

set_option maxHeartbeats 0 in
theorem rf40 : RF mm TT true [(20545555,4)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 20545555 4 0 3145730 17399825 positives40 bounds40 inputs40

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check40

def positives41 : List ℕ := [1,18,21,23]

def bounds41 : List (ℕ × ℕ) := [(10813450,4)]

def inputs41 : List ℕ := [26,851968,27262976,2162690,8650760,17301520,0,28114970]

def frontierJobs41 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives41 17367064 28114970 bounds41 inputs41 5).filter fun j => !(skipJ 28114970 10747906 positives41 17367064 bounds41 j)

set_option maxHeartbeats 0 in
noncomputable def check41Data : {_u : Unit // frontierJobs41.all (sJ 28114970 10747906 positives41 17367064 bounds41) = true} := ⟨check40Data.1, by decide +kernel⟩
theorem check41 : frontierJobs41.all (sJ 28114970 10747906 positives41 17367064 bounds41) = true := check41Data.2

set_option maxHeartbeats 0 in
theorem rf41 : RF mm TT true [(28114970,5)] base.toFinset :=
  rf_entry_lit ([(10813450,4)] : List (ℕ × ℕ)) [10813450] 28114970 5 0 10747906 17367064 positives41 bounds41 inputs41

    rf19 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check41

def positives42 : List ℕ := [5,7,18,20,23]

def bounds42 : List (ℕ × ℕ) := [(295200,3),(393600,3),(12583296,3),(13631904,4)]

def inputs42 : List ℕ := [416,425984,13631488,1081376,4325504,8651008,0,14057888]

def frontierJobs42 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives42 4358400 14057888 bounds42 inputs42 6).filter fun j => !(skipJ 14057888 9699488 positives42 4358400 bounds42 j)

set_option maxHeartbeats 0 in
noncomputable def check42Data : {_u : Unit // frontierJobs42.all (sJ 14057888 9699488 positives42 4358400 bounds42) = true} := ⟨check41Data.1, by decide +kernel⟩
theorem check42 : frontierJobs42.all (sJ 14057888 9699488 positives42 4358400 bounds42) = true := check42Data.2

set_option maxHeartbeats 0 in
theorem rf42 : RF mm TT true [(14057888,6)] base.toFinset :=
  rf_entry_lit ([(295200,3),(393600,3),(12583296,3),(13631904,4)] : List (ℕ × ℕ)) [295200,393600,12583296,13631904] 14057888 6 0 9699488 4358400 positives42 bounds42 inputs42

    (rf_append rf3 (rf_append rf4 (rf_append rf9 rf14))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check42

def positives43 : List ℕ := [7,18,21,23]

def bounds43 : List (ℕ × ℕ) := [(393600,3),(6291648,3),(12583296,3)]

def inputs43 : List ℕ := [448,458752,14680064,2162752,4325504,8651008,0,15139264]

def frontierJobs43 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives43 4391232 15139264 bounds43 inputs43 6).filter fun j => !(skipJ 15139264 10748032 positives43 4391232 bounds43 j)

set_option maxHeartbeats 0 in
noncomputable def check43Data : {_u : Unit // frontierJobs43.all (sJ 15139264 10748032 positives43 4391232 bounds43) = true} := ⟨check42Data.1, by decide +kernel⟩
theorem check43 : frontierJobs43.all (sJ 15139264 10748032 positives43 4391232 bounds43) = true := check43Data.2

set_option maxHeartbeats 0 in
theorem rf43 : RF mm TT true [(15139264,6)] base.toFinset :=
  rf_entry_lit ([(393600,3),(6291648,3),(12583296,3)] : List (ℕ × ℕ)) [393600,6291648,12583296] 15139264 6 0 10748032 4391232 positives43 bounds43 inputs43

    (rf_append rf4 (rf_append rf8 rf9)) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check43

def positives44 : List ℕ := [5,20,21]

def bounds44 : List (ℕ × ℕ) := []

def inputs44 : List ℕ := [608,622592,19922944,1081376,2162752,17302016,0,20546144]

def frontierJobs44 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives44 17400384 20546144 bounds44 inputs44 4).filter fun j => !(skipJ 20546144 3145760 positives44 17400384 bounds44 j)

set_option maxHeartbeats 0 in
noncomputable def check44Data : {_u : Unit // frontierJobs44.all (sJ 20546144 3145760 positives44 17400384 bounds44) = true} := ⟨check43Data.1, by decide +kernel⟩
theorem check44 : frontierJobs44.all (sJ 20546144 3145760 positives44 17400384 bounds44) = true := check44Data.2

set_option maxHeartbeats 0 in
theorem rf44 : RF mm TT true [(20546144,4)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 20546144 4 0 3145760 17400384 positives44 bounds44 inputs44

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check44

def positives45 : List ℕ := [5,7,20]

def bounds45 : List (ℕ × ℕ) := []

def inputs45 : List ℕ := [672,688128,22020096,1081376,4325504,17302016,0,22708896]

def frontierJobs45 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives45 21660160 22708896 bounds45 inputs45 4).filter fun j => !(skipJ 22708896 1048736 positives45 21660160 bounds45 j)

set_option maxHeartbeats 0 in
noncomputable def check45Data : {_u : Unit // frontierJobs45.all (sJ 22708896 1048736 positives45 21660160 bounds45) = true} := ⟨check44Data.1, by decide +kernel⟩
theorem check45 : frontierJobs45.all (sJ 22708896 1048736 positives45 21660160 bounds45) = true := check45Data.2

set_option maxHeartbeats 0 in
theorem rf45 : RF mm TT true [(22708896,4)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 22708896 4 0 1048736 21660160 positives45 bounds45 inputs45

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check45

def positives46 : List ℕ := [5,18,20,23]

def bounds46 : List (ℕ × ℕ) := [(9732384,4)]

def inputs46 : List ℕ := [800,819200,26214400,1081376,8651008,17302016,0,27034400]

def frontierJobs46 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives46 17335040 27034400 bounds46 inputs46 5).filter fun j => !(skipJ 27034400 9699360 positives46 17335040 bounds46 j)

set_option maxHeartbeats 0 in
noncomputable def check46Data : {_u : Unit // frontierJobs46.all (sJ 27034400 9699360 positives46 17335040 bounds46) = true} := ⟨check45Data.1, by decide +kernel⟩
theorem check46 : frontierJobs46.all (sJ 27034400 9699360 positives46 17335040 bounds46) = true := check46Data.2

set_option maxHeartbeats 0 in
theorem rf46 : RF mm TT true [(27034400,5)] base.toFinset :=
  rf_entry_lit ([(9732384,4)] : List (ℕ × ℕ)) [9732384] 27034400 5 0 9699360 17335040 positives46 bounds46 inputs46

    rf20 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check46

def positives47 : List ℕ := [10,12,18,20,23]

def bounds47 : List (ℕ × ℕ) := [(304128,3),(405504,3),(12595200,3),(13644800,4)]

def inputs47 : List ℕ := [13312,425984,13631488,1082368,4329472,8658944,0,14070784]

def frontierJobs47 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives47 4366336 14070784 bounds47 inputs47 6).filter fun j => !(skipJ 14070784 9704448 positives47 4366336 bounds47 j)

set_option maxHeartbeats 0 in
noncomputable def check47Data : {_u : Unit // frontierJobs47.all (sJ 14070784 9704448 positives47 4366336 bounds47) = true} := ⟨check46Data.1, by decide +kernel⟩
theorem check47 : frontierJobs47.all (sJ 14070784 9704448 positives47 4366336 bounds47) = true := check47Data.2

set_option maxHeartbeats 0 in
theorem rf47 : RF mm TT true [(14070784,6)] base.toFinset :=
  rf_entry_lit ([(304128,3),(405504,3),(12595200,3),(13644800,4)] : List (ℕ × ℕ)) [304128,405504,12595200,13644800] 14070784 6 0 9704448 4366336 positives47 bounds47 inputs47

    (rf_append rf5 (rf_append rf7 (rf_append rf10 rf16))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check47

def positives48 : List ℕ := [11,12,18,21,23]

def bounds48 : List (ℕ × ℕ) := [(337920,3),(405504,3),(12595200,3),(10823680,4)]

def inputs48 : List ℕ := [14336,458752,14680064,2164736,4329472,8658944,0,15153152]

def frontierJobs48 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives48 4399104 15153152 bounds48 inputs48 6).filter fun j => !(skipJ 15153152 10754048 positives48 4399104 bounds48 j)

set_option maxHeartbeats 0 in
noncomputable def check48Data : {_u : Unit // frontierJobs48.all (sJ 15153152 10754048 positives48 4399104 bounds48) = true} := ⟨check47Data.1, by decide +kernel⟩
theorem check48 : frontierJobs48.all (sJ 15153152 10754048 positives48 4399104 bounds48) = true := check48Data.2

set_option maxHeartbeats 0 in
theorem rf48 : RF mm TT true [(15153152,6)] base.toFinset :=
  rf_entry_lit ([(337920,3),(405504,3),(12595200,3),(10823680,4)] : List (ℕ × ℕ)) [337920,405504,12595200,10823680] 15153152 6 0 10754048 4399104 positives48 bounds48 inputs48

    (rf_append rf6 (rf_append rf7 (rf_append rf10 rf22))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check48

def positives49 : List ℕ := [10,12,20]

def bounds49 : List (ℕ × ℕ) := []

def inputs49 : List ℕ := [21504,688128,22020096,1082368,4329472,17317888,0,22729728]

def frontierJobs49 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives49 21676032 22729728 bounds49 inputs49 4).filter fun j => !(skipJ 22729728 1053696 positives49 21676032 bounds49 j)

set_option maxHeartbeats 0 in
noncomputable def check49Data : {_u : Unit // frontierJobs49.all (sJ 22729728 1053696 positives49 21676032 bounds49) = true} := ⟨check48Data.1, by decide +kernel⟩
theorem check49 : frontierJobs49.all (sJ 22729728 1053696 positives49 21676032 bounds49) = true := check49Data.2

set_option maxHeartbeats 0 in
theorem rf49 : RF mm TT true [(22729728,4)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 22729728 4 0 1053696 21676032 positives49 bounds49 inputs49

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check49

def positives50 : List ℕ := [11,12,21]

def bounds50 : List (ℕ × ℕ) := []

def inputs50 : List ℕ := [22528,720896,23068672,2164736,4329472,17317888,0,23812096]

def frontierJobs50 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives50 21708800 23812096 bounds50 inputs50 4).filter fun j => !(skipJ 23812096 2103296 positives50 21708800 bounds50 j)

set_option maxHeartbeats 0 in
noncomputable def check50Data : {_u : Unit // frontierJobs50.all (sJ 23812096 2103296 positives50 21708800 bounds50) = true} := ⟨check49Data.1, by decide +kernel⟩
theorem check50 : frontierJobs50.all (sJ 23812096 2103296 positives50 21708800 bounds50) = true := check50Data.2

set_option maxHeartbeats 0 in
theorem rf50 : RF mm TT true [(23812096,4)] base.toFinset :=
  rf_entry_lit ([] : List (ℕ × ℕ)) [] 23812096 4 0 2103296 21708800 positives50 bounds50 inputs50

    (fun _ he => by simp at he) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check50

def positives51 : List ℕ := [10,18,20,23]

def bounds51 : List (ℕ × ℕ) := [(9741312,4)]

def inputs51 : List ℕ := [25600,819200,26214400,1082368,8658944,17317888,0,27059200]

def frontierJobs51 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives51 17358848 27059200 bounds51 inputs51 5).filter fun j => !(skipJ 27059200 9700352 positives51 17358848 bounds51 j)

set_option maxHeartbeats 0 in
noncomputable def check51Data : {_u : Unit // frontierJobs51.all (sJ 27059200 9700352 positives51 17358848 bounds51) = true} := ⟨check50Data.1, by decide +kernel⟩
theorem check51 : frontierJobs51.all (sJ 27059200 9700352 positives51 17358848 bounds51) = true := check51Data.2

set_option maxHeartbeats 0 in
theorem rf51 : RF mm TT true [(27059200,5)] base.toFinset :=
  rf_entry_lit ([(9741312,4)] : List (ℕ × ℕ)) [9741312] 27059200 5 0 9700352 17358848 positives51 bounds51 inputs51

    rf21 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check51

def positives52 : List ℕ := [11,18,21,23]

def bounds52 : List (ℕ × ℕ) := [(10823680,4)]

def inputs52 : List ℕ := [26624,851968,27262976,2164736,8658944,17317888,0,28141568]

def frontierJobs52 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives52 17391616 28141568 bounds52 inputs52 5).filter fun j => !(skipJ 28141568 10749952 positives52 17391616 bounds52 j)

set_option maxHeartbeats 0 in
noncomputable def check52Data : {_u : Unit // frontierJobs52.all (sJ 28141568 10749952 positives52 17391616 bounds52) = true} := ⟨check51Data.1, by decide +kernel⟩
theorem check52 : frontierJobs52.all (sJ 28141568 10749952 positives52 17391616 bounds52) = true := check52Data.2

set_option maxHeartbeats 0 in
theorem rf52 : RF mm TT true [(28141568,5)] base.toFinset :=
  rf_entry_lit ([(10823680,4)] : List (ℕ × ℕ)) [10823680] 28141568 5 0 10749952 17391616 positives52 bounds52 inputs52

    rf22 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check52

def positives53 : List ℕ := [7,12,18,23]

def bounds53 : List (ℕ × ℕ) := [(12988416,4),(12595584,4)]

def inputs53 : List ℕ := [384,12288,393216,12582912,4329600,8659200,0,12988800]

def frontierJobs53 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives53 4333824 12988800 bounds53 inputs53 5).filter fun j => !(skipJ 12988800 8654976 positives53 4333824 bounds53 j)

set_option maxHeartbeats 0 in
noncomputable def check53Data : {_u : Unit // frontierJobs53.all (sJ 12988800 8654976 positives53 4333824 bounds53) = true} := ⟨check52Data.1, by decide +kernel⟩
theorem check53 : frontierJobs53.all (sJ 12988800 8654976 positives53 4333824 bounds53) = true := check53Data.2

set_option maxHeartbeats 0 in
theorem rf53 : RF mm TT true [(12988800,5)] base.toFinset :=
  rf_entry_lit ([(12988416,4),(12595584,4)] : List (ℕ × ℕ)) [12988416,12595584] 12988800 5 0 8654976 4333824 positives53 bounds53 inputs53

    (rf_append rf23 rf18) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check53

def positives54 : List ℕ := [1,10,11,18]

def bounds54 : List (ℕ × ℕ) := [(371723,6)]

def inputs54 : List ℕ := [27,27648,884736,33793,67586,270344,540688,0,912411]

def frontierJobs54 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives54 647193 912411 bounds54 inputs54 6).filter fun j => !(skipJ 912411 265218 positives54 647193 bounds54 j)

set_option maxHeartbeats 0 in
noncomputable def check54Data : {_u : Unit // frontierJobs54.all (sJ 912411 265218 positives54 647193 bounds54) = true} := ⟨check53Data.1, by decide +kernel⟩
theorem check54 : frontierJobs54.all (sJ 912411 265218 positives54 647193 bounds54) = true := check54Data.2

set_option maxHeartbeats 0 in
theorem rf54 : RF mm TT true [(912411,6)] base.toFinset :=
  rf_entry_lit ([(371723,6)] : List (ℕ × ℕ)) [371723] 912411 6 0 265218 647193 positives54 bounds54 inputs54

    rf26 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check54

def positives55 : List ℕ := [5,10,11,18]

def bounds55 : List (ℕ × ℕ) := [(372064,6)]

def inputs55 : List ℕ := [864,27648,884736,33824,67648,270592,541184,0,913248]

def frontierJobs55 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives55 648000 913248 bounds55 inputs55 6).filter fun j => !(skipJ 913248 265248 positives55 648000 bounds55 j)

set_option maxHeartbeats 0 in
noncomputable def check55Data : {_u : Unit // frontierJobs55.all (sJ 913248 265248 positives55 648000 bounds55) = true} := ⟨check54Data.1, by decide +kernel⟩
theorem check55 : frontierJobs55.all (sJ 913248 265248 positives55 648000 bounds55) = true := check55Data.2

set_option maxHeartbeats 0 in
theorem rf55 : RF mm TT true [(913248,6)] base.toFinset :=
  rf_entry_lit ([(372064,6)] : List (ℕ × ℕ)) [372064] 913248 6 0 265248 648000 positives55 bounds55 inputs55

    rf27 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check55

def positives56 : List ℕ := [1,5,10,11,18]

def bounds56 : List (ℕ × ℕ) := [(372064,6),(371723,6)]

def inputs56 : List ℕ := [11,352,11264,360448,33825,67650,270600,0,372075]

def frontierJobs56 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives56 106825 372075 bounds56 inputs56 7).filter fun j => !(skipJ 372075 265250 positives56 106825 bounds56 j)

set_option maxHeartbeats 0 in
noncomputable def check56Data : {_u : Unit // frontierJobs56.all (sJ 372075 265250 positives56 106825 bounds56) = true} := ⟨check55Data.1, by decide +kernel⟩
theorem check56 : frontierJobs56.all (sJ 372075 265250 positives56 106825 bounds56) = true := check56Data.2

set_option maxHeartbeats 0 in
theorem rf56 : RF mm TT true [(372075,7)] base.toFinset :=
  rf_entry_lit ([(372064,6),(371723,6)] : List (ℕ × ℕ)) [372064,371723] 372075 7 0 265250 106825 positives56 bounds56 inputs56

    (rf_append rf27 rf26) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check56

def positives57 : List ℕ := [1,5,7,20,21]

def bounds57 : List (ℕ × ℕ) := [(7340263,6),(19923571,5),(22020789,4),(3145827,4),(198,3),(6291648,3)]

def inputs57 : List ℕ := [23,736,24117248,1048609,2097218,4194436,16777744,0,24118007]

def frontierJobs57 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives57 20972117 24118007 bounds57 inputs57 7).filter fun j => !(skipJ 24118007 3145890 positives57 20972117 bounds57 j)

set_option maxHeartbeats 0 in
noncomputable def check57Data : {_u : Unit // frontierJobs57.all (sJ 24118007 3145890 positives57 20972117 bounds57) = true} := ⟨check56Data.1, by decide +kernel⟩
theorem check57 : frontierJobs57.all (sJ 24118007 3145890 positives57 20972117 bounds57) = true := check57Data.2

set_option maxHeartbeats 0 in
theorem rf57 : RF mm TT true [(24118007,7)] base.toFinset :=
  rf_entry_lit ([(7340263,6),(19923571,5),(22020789,4),(3145827,4),(198,3),(6291648,3)] : List (ℕ × ℕ)) [7340263,19923571,22020789,3145827,198,6291648] 24118007 7 0 3145890 20972117 positives57 bounds57 inputs57

    (rf_append rf29 (rf_append rf31 (rf_append rf32 (rf_append rf15 (rf_append rf1 rf8))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check57

def positives58 : List ℕ := [5,7,10,11,12,20,21,23]

def bounds58 : List (ℕ × ℕ) := [(14694848,6),(13631904,4),(13644800,4),(6291648,3),(12595200,3),(7340256,4)]

def inputs58 : List ℕ := [480,15360,15728640,1049632,2099264,4198528,8397056,0,15744480]

def frontierJobs58 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives58 4202816 15744480 bounds58 inputs58 7).filter fun j => !(skipJ 15744480 11541664 positives58 4202816 bounds58 j)

set_option maxHeartbeats 0 in
noncomputable def check58Data : {_u : Unit // frontierJobs58.all (sJ 15744480 11541664 positives58 4202816 bounds58) = true} := ⟨check57Data.1, by decide +kernel⟩
theorem check58 : frontierJobs58.all (sJ 15744480 11541664 positives58 4202816 bounds58) = true := check58Data.2

set_option maxHeartbeats 0 in
theorem rf58 : RF mm TT true [(15744480,7)] base.toFinset :=
  rf_entry_lit ([(14694848,6),(13631904,4),(13644800,4),(6291648,3),(12595200,3),(7340256,4)] : List (ℕ × ℕ)) [14694848,13631904,13644800,6291648,12595200,7340256] 15744480 7 0 11541664 4202816 positives58 bounds58 inputs58

    (rf_append rf35 (rf_append rf14 (rf_append rf16 (rf_append rf8 (rf_append rf10 rf13))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check58

def positives59 : List ℕ := [7,11,12,21,23]

def bounds59 : List (ℕ × ℕ) := [(14694848,6),(23091904,5),(27290432,4),(6297792,4),(12583296,3),(12595200,3),(12595584,4)]

def inputs59 : List ℕ := [960,30720,31457280,2099264,4198528,8397056,16794112,0,31488960]

def frontierJobs59 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives59 20996928 31488960 bounds59 inputs59 7).filter fun j => !(skipJ 31488960 10492032 positives59 20996928 bounds59 j)

set_option maxHeartbeats 0 in
noncomputable def check59Data : {_u : Unit // frontierJobs59.all (sJ 31488960 10492032 positives59 20996928 bounds59) = true} := ⟨check58Data.1, by decide +kernel⟩
theorem check59 : frontierJobs59.all (sJ 31488960 10492032 positives59 20996928 bounds59) = true := check59Data.2

set_option maxHeartbeats 0 in
theorem rf59 : RF mm TT true [(31488960,7)] base.toFinset :=
  rf_entry_lit ([(14694848,6),(23091904,5),(27290432,4),(6297792,4),(12583296,3),(12595200,3),(12595584,4)] : List (ℕ × ℕ)) [14694848,23091904,27290432,6297792,12583296,12595200,12595584] 31488960 7 0 10492032 20996928 positives59 bounds59 inputs59

    (rf_append rf35 (rf_append rf36 (rf_append rf37 (rf_append rf17 (rf_append rf9 (rf_append rf10 rf18)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check59

def positives60 : List ℕ := [1,5,7,10,11,12,20,21]

def bounds60 : List (ℕ × ℕ) := [(7340263,6),(3171,4),(6342,4),(99,3),(6291648,3),(6297792,4)]

def inputs60 : List ℕ := [7,224,7168,7340032,1049633,2099266,4198532,0,7347431]

def frontierJobs60 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives60 4194373 7347431 bounds60 inputs60 7).filter fun j => !(skipJ 7347431 3153058 positives60 4194373 bounds60 j)

set_option maxHeartbeats 0 in
noncomputable def check60Data : {_u : Unit // frontierJobs60.all (sJ 7347431 3153058 positives60 4194373 bounds60) = true} := ⟨check59Data.1, by decide +kernel⟩
theorem check60 : frontierJobs60.all (sJ 7347431 3153058 positives60 4194373 bounds60) = true := check60Data.2

set_option maxHeartbeats 0 in
theorem rf60 : RF mm TT true [(7347431,7)] base.toFinset :=
  rf_entry_lit ([(7340263,6),(3171,4),(6342,4),(99,3),(6291648,3),(6297792,4)] : List (ℕ × ℕ)) [7340263,3171,6342,99,6291648,6297792] 7347431 7 0 3153058 4194373 positives60 bounds60 inputs60

    (rf_append rf29 (rf_append rf11 (rf_append rf12 (rf_append rf0 (rf_append rf8 rf17))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check60

def positives61 : List ℕ := [5,7,18,20,23]

def bounds61 : List (ℕ × ℕ) := [(14057888,6),(27034400,5),(22708896,4),(9732384,4),(393600,3),(12583296,3)]

def inputs61 : List ℕ := [928,950272,30408704,1081376,4325504,8651008,17302016,0,31359904]

def frontierJobs61 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives61 21660416 31359904 bounds61 inputs61 7).filter fun j => !(skipJ 31359904 9699488 positives61 21660416 bounds61 j)

set_option maxHeartbeats 0 in
noncomputable def check61Data : {_u : Unit // frontierJobs61.all (sJ 31359904 9699488 positives61 21660416 bounds61) = true} := ⟨check60Data.1, by decide +kernel⟩
theorem check61 : frontierJobs61.all (sJ 31359904 9699488 positives61 21660416 bounds61) = true := check61Data.2

set_option maxHeartbeats 0 in
theorem rf61 : RF mm TT true [(31359904,7)] base.toFinset :=
  rf_entry_lit ([(14057888,6),(27034400,5),(22708896,4),(9732384,4),(393600,3),(12583296,3)] : List (ℕ × ℕ)) [14057888,27034400,22708896,9732384,393600,12583296] 31359904 7 0 9699488 21660416 positives61 bounds61 inputs61

    (rf_append rf42 (rf_append rf46 (rf_append rf45 (rf_append rf20 (rf_append rf4 rf9))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check61

def positives62 : List ℕ := [10,12,18,20,23]

def bounds62 : List (ℕ × ℕ) := [(14070784,6),(27059200,5),(22729728,4),(9741312,4),(405504,3),(12595200,3)]

def inputs62 : List ℕ := [29696,950272,30408704,1082368,4329472,8658944,17317888,0,31388672]

def frontierJobs62 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives62 21684224 31388672 bounds62 inputs62 7).filter fun j => !(skipJ 31388672 9704448 positives62 21684224 bounds62 j)

set_option maxHeartbeats 0 in
noncomputable def check62Data : {_u : Unit // frontierJobs62.all (sJ 31388672 9704448 positives62 21684224 bounds62) = true} := ⟨check61Data.1, by decide +kernel⟩
theorem check62 : frontierJobs62.all (sJ 31388672 9704448 positives62 21684224 bounds62) = true := check62Data.2

set_option maxHeartbeats 0 in
theorem rf62 : RF mm TT true [(31388672,7)] base.toFinset :=
  rf_entry_lit ([(14070784,6),(27059200,5),(22729728,4),(9741312,4),(405504,3),(12595200,3)] : List (ℕ × ℕ)) [14070784,27059200,22729728,9741312,405504,12595200] 31388672 7 0 9704448 21684224 positives62 bounds62 inputs62

    (rf_append rf47 (rf_append rf51 (rf_append rf49 (rf_append rf21 (rf_append rf7 rf10))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check62

def positives63 : List ℕ := [11,12,18,21,23]

def bounds63 : List (ℕ × ℕ) := [(15153152,6),(28141568,5),(23812096,4),(10823680,4),(405504,3),(12595200,3)]

def inputs63 : List ℕ := [30720,983040,31457280,2164736,4329472,8658944,17317888,0,32471040]

def frontierJobs63 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives63 21716992 32471040 bounds63 inputs63 7).filter fun j => !(skipJ 32471040 10754048 positives63 21716992 bounds63 j)

set_option maxHeartbeats 0 in
noncomputable def check63Data : {_u : Unit // frontierJobs63.all (sJ 32471040 10754048 positives63 21716992 bounds63) = true} := ⟨check62Data.1, by decide +kernel⟩
theorem check63 : frontierJobs63.all (sJ 32471040 10754048 positives63 21716992 bounds63) = true := check63Data.2

set_option maxHeartbeats 0 in
theorem rf63 : RF mm TT true [(32471040,7)] base.toFinset :=
  rf_entry_lit ([(15153152,6),(28141568,5),(23812096,4),(10823680,4),(405504,3),(12595200,3)] : List (ℕ × ℕ)) [15153152,28141568,23812096,10823680,405504,12595200] 32471040 7 0 10754048 21716992 positives63 bounds63 inputs63

    (rf_append rf48 (rf_append rf52 (rf_append rf50 (rf_append rf22 (rf_append rf7 rf10))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check63

def positives64 : List ℕ := [1,10,11,18,20,21,23]

def bounds64 : List (ℕ × ℕ) := [(371723,6),(9741312,4),(327690,3),(304128,3),(337920,3),(10813450,4),(10823680,4)]

def inputs64 : List ℕ := [11,11264,360448,11534336,1082369,2164738,8658952,0,11906059]

def frontierJobs64 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives64 106505 11906059 bounds64 inputs64 7).filter fun j => !(skipJ 11906059 11799554 positives64 106505 bounds64 j)

set_option maxHeartbeats 0 in
noncomputable def check64Data : {_u : Unit // frontierJobs64.all (sJ 11906059 11799554 positives64 106505 bounds64) = true} := ⟨check63Data.1, by decide +kernel⟩
theorem check64 : frontierJobs64.all (sJ 11906059 11799554 positives64 106505 bounds64) = true := check64Data.2

set_option maxHeartbeats 0 in
theorem rf64 : RF mm TT true [(11906059,7)] base.toFinset :=
  rf_entry_lit ([(371723,6),(9741312,4),(327690,3),(304128,3),(337920,3),(10813450,4),(10823680,4)] : List (ℕ × ℕ)) [371723,9741312,327690,304128,337920,10813450,10823680] 11906059 7 0 11799554 106505 positives64 bounds64 inputs64

    (rf_append rf26 (rf_append rf21 (rf_append rf2 (rf_append rf5 (rf_append rf6 (rf_append rf19 rf22)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check64

def positives65 : List ℕ := [10,12,18,20,23]

def bounds65 : List (ℕ × ℕ) := [(14070784,6),(13644813,5),(14057485,4),(13644800,4),(304128,3),(405504,3)]

def inputs65 : List ℕ := [13,13312,425984,13631488,1082369,4329476,8658952,0,14070797]

def frontierJobs65 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives65 4366349 14070797 bounds65 inputs65 7).filter fun j => !(skipJ 14070797 9704448 positives65 4366349 bounds65 j)

set_option maxHeartbeats 0 in
noncomputable def check65Data : {_u : Unit // frontierJobs65.all (sJ 14070797 9704448 positives65 4366349 bounds65) = true} := ⟨check64Data.1, by decide +kernel⟩
theorem check65 : frontierJobs65.all (sJ 14070797 9704448 positives65 4366349 bounds65) = true := check65Data.2

set_option maxHeartbeats 0 in
theorem rf65 : RF mm TT true [(14070797,7)] base.toFinset :=
  rf_entry_lit ([(14070784,6),(13644813,5),(14057485,4),(13644800,4),(304128,3),(405504,3)] : List (ℕ × ℕ)) [14070784,13644813,14057485,13644800,304128,405504] 14070797 7 0 9704448 4366349 positives65 bounds65 inputs65

    (rf_append rf47 (rf_append rf33 (rf_append rf39 (rf_append rf16 (rf_append rf5 rf7))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check65

def positives66 : List ℕ := [5,10,11,18,20,21,23]

def bounds66 : List (ℕ × ℕ) := [(372064,6),(10823680,4),(295200,3),(304128,3),(337920,3),(9732384,4),(9741312,4)]

def inputs66 : List ℕ := [352,11264,360448,11534336,1082400,2164800,8659200,0,11906400]

def frontierJobs66 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives66 106816 11906400 bounds66 inputs66 7).filter fun j => !(skipJ 11906400 11799584 positives66 106816 bounds66 j)

set_option maxHeartbeats 0 in
noncomputable def check66Data : {_u : Unit // frontierJobs66.all (sJ 11906400 11799584 positives66 106816 bounds66) = true} := ⟨check65Data.1, by decide +kernel⟩
theorem check66 : frontierJobs66.all (sJ 11906400 11799584 positives66 106816 bounds66) = true := check66Data.2

set_option maxHeartbeats 0 in
theorem rf66 : RF mm TT true [(11906400,7)] base.toFinset :=
  rf_entry_lit ([(372064,6),(10823680,4),(295200,3),(304128,3),(337920,3),(9732384,4),(9741312,4)] : List (ℕ × ℕ)) [372064,10823680,295200,304128,337920,9732384,9741312] 11906400 7 0 11799584 106816 positives66 bounds66 inputs66

    (rf_append rf27 (rf_append rf22 (rf_append rf3 (rf_append rf5 (rf_append rf6 (rf_append rf20 rf21)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check66

def positives67 : List ℕ := [7,11,12,18,21,23]

def bounds67 : List (ℕ × ℕ) := [(15153152,6),(15139264,6),(14694848,6),(473536,6),(10823680,4),(6297792,4),(405504,3),(6291648,3),(12583296,3),(12595200,3)]

def inputs67 : List ℕ := [448,14336,458752,14680064,2164800,4329600,8659200,0,15153600]

def frontierJobs67 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives67 4399424 15153600 bounds67 inputs67 8).filter fun j => !(skipJ 15153600 10754176 positives67 4399424 bounds67 j)

def group67_0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 7 1 [448,14336,458752,2164800,4329600] 10, rootJob 7 2 [448,14336,458752,2164800,4329600] 10, rootJob 7 3 [448,14336,458752,2164800,4329600] 10, rootJob 7 1 [448,14336,14680064,2164800,4329600] 10, rootJob 7 2 [448,14336,14680064,2164800,4329600] 10, rootJob 7 3 [448,14336,14680064,2164800,4329600] 10, rootJob 7 1 [448,458752,14680064,2164800,4329600] 10, rootJob 7 2 [448,458752,14680064,2164800,4329600] 10, rootJob 7 3 [448,458752,14680064,2164800,4329600] 10, rootJob 7 1 [14336,458752,14680064,2164800,4329600] 10, rootJob 7 2 [14336,458752,14680064,2164800,4329600] 10, rootJob 7 3 [14336,458752,14680064,2164800,4329600] 10]

set_option maxHeartbeats 0 in
noncomputable def checkedgroup67_0Data : {_u : Unit // group67_0.all (sJ 15153600 10754176 positives67 4399424 bounds67) = true} := ⟨check66Data.1, by decide +kernel⟩
theorem checkedgroup67_0 : group67_0.all (sJ 15153600 10754176 positives67 4399424 bounds67) = true := checkedgroup67_0Data.2

def group67_1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 7 1 [448,14336,458752,14680064,2164800,4329600] 10, rootJob 7 2 [448,14336,458752,14680064,2164800,4329600] 10, rootJob 7 1 [448,14336,458752,2164800,8659200] 10, rootJob 7 2 [448,14336,458752,2164800,8659200] 10, rootJob 7 3 [448,14336,458752,2164800,8659200] 10, rootJob 7 1 [448,14336,14680064,2164800,8659200] 10, rootJob 7 2 [448,14336,14680064,2164800,8659200] 10, rootJob 7 3 [448,14336,14680064,2164800,8659200] 10, rootJob 7 1 [448,458752,14680064,2164800,8659200] 10, rootJob 7 2 [448,458752,14680064,2164800,8659200] 10, rootJob 7 3 [448,458752,14680064,2164800,8659200] 10]

set_option maxHeartbeats 0 in
noncomputable def checkedgroup67_1Data : {_u : Unit // group67_1.all (sJ 15153600 10754176 positives67 4399424 bounds67) = true} := ⟨checkedgroup67_0Data.1, by decide +kernel⟩
theorem checkedgroup67_1 : group67_1.all (sJ 15153600 10754176 positives67 4399424 bounds67) = true := checkedgroup67_1Data.2

def group67_2 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 7 1 [14336,458752,14680064,2164800,8659200] 10, rootJob 7 2 [14336,458752,14680064,2164800,8659200] 10, rootJob 7 3 [14336,458752,14680064,2164800,8659200] 10, rootJob 7 1 [448,14336,458752,14680064,2164800,8659200] 10, rootJob 7 2 [448,14336,458752,14680064,2164800,8659200] 10, rootJob 7 1 [448,14336,458752,4329600,8659200] 10, rootJob 7 2 [448,14336,458752,4329600,8659200] 10, rootJob 7 3 [448,14336,458752,4329600,8659200] 10, rootJob 7 1 [448,14336,14680064,4329600,8659200] 10]

set_option maxHeartbeats 0 in
noncomputable def checkedgroup67_2Data : {_u : Unit // group67_2.all (sJ 15153600 10754176 positives67 4399424 bounds67) = true} := ⟨checkedgroup67_1Data.1, by decide +kernel⟩
theorem checkedgroup67_2 : group67_2.all (sJ 15153600 10754176 positives67 4399424 bounds67) = true := checkedgroup67_2Data.2

def group67_3 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 7 2 [448,14336,14680064,4329600,8659200] 10, rootJob 7 3 [448,14336,14680064,4329600,8659200] 10, rootJob 7 1 [448,458752,14680064,4329600,8659200] 10, rootJob 7 2 [448,458752,14680064,4329600,8659200] 10, rootJob 7 3 [448,458752,14680064,4329600,8659200] 10, rootJob 7 1 [14336,458752,14680064,4329600,8659200] 10, rootJob 7 2 [14336,458752,14680064,4329600,8659200] 10, rootJob 7 3 [14336,458752,14680064,4329600,8659200] 10]

set_option maxHeartbeats 0 in
noncomputable def checkedgroup67_3Data : {_u : Unit // group67_3.all (sJ 15153600 10754176 positives67 4399424 bounds67) = true} := ⟨checkedgroup67_2Data.1, by decide +kernel⟩
theorem checkedgroup67_3 : group67_3.all (sJ 15153600 10754176 positives67 4399424 bounds67) = true := checkedgroup67_3Data.2

def group67_4 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 7 1 [448,14336,458752,14680064,4329600,8659200] 10, rootJob 7 2 [448,14336,458752,14680064,4329600,8659200] 10, rootJob 7 1 [448,14336,458752,2164800,4329600,8659200] 10, rootJob 7 2 [448,14336,458752,2164800,4329600,8659200] 10, rootJob 7 1 [448,14336,14680064,2164800,4329600,8659200] 10, rootJob 7 2 [448,14336,14680064,2164800,4329600,8659200] 10]

set_option maxHeartbeats 0 in
noncomputable def checkedgroup67_4Data : {_u : Unit // group67_4.all (sJ 15153600 10754176 positives67 4399424 bounds67) = true} := ⟨checkedgroup67_3Data.1, by decide +kernel⟩
theorem checkedgroup67_4 : group67_4.all (sJ 15153600 10754176 positives67 4399424 bounds67) = true := checkedgroup67_4Data.2

def group67_5 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 7 1 [448,458752,14680064,2164800,4329600,8659200] 10, rootJob 7 2 [448,458752,14680064,2164800,4329600,8659200] 10, rootJob 7 1 [14336,458752,14680064,2164800,4329600,8659200] 10, rootJob 7 2 [14336,458752,14680064,2164800,4329600,8659200] 10, rootJob 7 0 [448,14336,458752,14680064,2164800,4329600,8659200] 10]

set_option maxHeartbeats 0 in
noncomputable def checkedgroup67_5Data : {_u : Unit // group67_5.all (sJ 15153600 10754176 positives67 4399424 bounds67) = true} := ⟨checkedgroup67_4Data.1, by decide +kernel⟩
theorem checkedgroup67_5 : group67_5.all (sJ 15153600 10754176 positives67 4399424 bounds67) = true := checkedgroup67_5Data.2

def group67_6 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 7 1 [448,14336,458752,14680064,2164800,4329600,8659200] 10]

set_option maxHeartbeats 0 in
noncomputable def checkedgroup67_6Data : {_u : Unit // group67_6.all (sJ 15153600 10754176 positives67 4399424 bounds67) = true} := ⟨checkedgroup67_5Data.1, by decide +kernel⟩
theorem checkedgroup67_6 : group67_6.all (sJ 15153600 10754176 positives67 4399424 bounds67) = true := checkedgroup67_6Data.2

set_option maxHeartbeats 0 in
theorem jobs_eq67 : frontierJobs67 = group67_0 ++ (group67_1 ++ (group67_2 ++ (group67_3 ++ (group67_4 ++ (group67_5 ++ (group67_6)))))) := eq_of_jobsEq (by decide +kernel)

theorem check67 : frontierJobs67.all (sJ 15153600 10754176 positives67 4399424 bounds67) = true := by
  rw [jobs_eq67]

  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨checkedgroup67_0, checkedgroup67_1, checkedgroup67_2, checkedgroup67_3, checkedgroup67_4, checkedgroup67_5, checkedgroup67_6⟩

set_option maxHeartbeats 0 in
theorem rf67 : RF mm TT true [(15153600,8)] base.toFinset :=
  rf_entry_lit ([(15153152,6),(15139264,6),(14694848,6),(473536,6),(10823680,4),(6297792,4),(405504,3),(6291648,3),(12583296,3),(12595200,3)] : List (ℕ × ℕ)) [15153152,15139264,14694848,473536,10823680,6297792,405504,6291648,12583296,12595200] 15153600 8 0 10754176 4399424 positives67 bounds67 inputs67

    (rf_append rf48 (rf_append rf43 (rf_append rf35 (rf_append rf28 (rf_append rf22 (rf_append rf17 (rf_append rf7 (rf_append rf8 (rf_append rf9 rf10))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check67

def positives68 : List ℕ := [5,7,10,11,12,20,21,23]

def bounds68 : List (ℕ × ℕ) := [(15744480,7),(31488960,7)]

def inputs68 : List ℕ := [992,31744,32505856,1049632,2099264,4198528,8397056,16794112,0,32538592]

def frontierJobs68 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives68 20996928 32538592 bounds68 inputs68 8).filter fun j => !(skipJ 32538592 11541664 positives68 20996928 bounds68 j)

set_option maxHeartbeats 0 in
noncomputable def check68Data : {_u : Unit // frontierJobs68.all (sJ 32538592 11541664 positives68 20996928 bounds68) = true} := ⟨checkedgroup67_6Data.1, by decide +kernel⟩
theorem check68 : frontierJobs68.all (sJ 32538592 11541664 positives68 20996928 bounds68) = true := check68Data.2

set_option maxHeartbeats 0 in
theorem rf68 : RF mm TT true [(32538592,8)] base.toFinset :=
  rf_entry_lit ([(15744480,7),(31488960,7)] : List (ℕ × ℕ)) [15744480,31488960] 32538592 8 0 11541664 20996928 positives68 bounds68 inputs68

    (rf_append rf58 rf59) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check68

def positives69 : List ℕ := [1,5,10,11,20,21,23]

def bounds69 : List (ℕ × ℕ) := [(11627,5),(19923571,5)]

def inputs69 : List ℕ := [27,864,27648,28311552,1049633,2099266,8397064,16794128,0,28340091]

def frontierJobs69 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives69 16802649 28340091 bounds69 inputs69 7).filter fun j => !(skipJ 28340091 11537442 positives69 16802649 bounds69 j)

set_option maxHeartbeats 0 in
noncomputable def check69Data : {_u : Unit // frontierJobs69.all (sJ 28340091 11537442 positives69 16802649 bounds69) = true} := ⟨check68Data.1, by decide +kernel⟩
theorem check69 : frontierJobs69.all (sJ 28340091 11537442 positives69 16802649 bounds69) = true := check69Data.2

set_option maxHeartbeats 0 in
theorem rf69 : RF mm TT true [(28340091,7)] base.toFinset :=
  rf_entry_lit ([(11627,5),(19923571,5)] : List (ℕ × ℕ)) [11627,19923571] 28340091 7 0 11537442 16802649 positives69 bounds69 inputs69

    (rf_append rf24 rf31) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check69

def positives70 : List ℕ := [1,10,11,18,20,21,23]

def bounds70 : List (ℕ × ℕ) := [(11906059,7),(912411,6),(28114970,5),(27059200,5),(26240025,4),(20545555,4),(9741312,4),(327690,3),(337920,3),(28141568,5)]

def inputs70 : List ℕ := [27,27648,884736,28311552,1082369,2164738,8658952,17317904,0,29223963]

def frontierJobs70 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives70 17424409 29223963 bounds70 inputs70 8).filter fun j => !(skipJ 29223963 11799554 positives70 17424409 bounds70 j)

def group70_0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 7 1 [27,27648,884736,1082369,2164738,8658952] 10, rootJob 7 2 [27,27648,884736,1082369,2164738,8658952] 10, rootJob 7 1 [27,27648,28311552,1082369,2164738,8658952] 10, rootJob 7 2 [27,27648,28311552,1082369,2164738,8658952] 10, rootJob 7 1 [27,884736,28311552,1082369,2164738,8658952] 10, rootJob 7 2 [27,884736,28311552,1082369,2164738,8658952] 10, rootJob 7 1 [27648,884736,28311552,1082369,2164738,8658952] 10, rootJob 7 2 [27648,884736,28311552,1082369,2164738,8658952] 10]

set_option maxHeartbeats 0 in
noncomputable def checkedgroup70_0Data : {_u : Unit // group70_0.all (sJ 29223963 11799554 positives70 17424409 bounds70) = true} := ⟨check69Data.1, by decide +kernel⟩
theorem checkedgroup70_0 : group70_0.all (sJ 29223963 11799554 positives70 17424409 bounds70) = true := checkedgroup70_0Data.2

def group70_1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 7 0 [27,27648,884736,28311552,1082369,2164738,8658952] 10, rootJob 7 1 [27,27648,884736,28311552,1082369,2164738,8658952] 10]

set_option maxHeartbeats 0 in
noncomputable def checkedgroup70_1Data : {_u : Unit // group70_1.all (sJ 29223963 11799554 positives70 17424409 bounds70) = true} := ⟨checkedgroup70_0Data.1, by decide +kernel⟩
theorem checkedgroup70_1 : group70_1.all (sJ 29223963 11799554 positives70 17424409 bounds70) = true := checkedgroup70_1Data.2

set_option maxHeartbeats 0 in
theorem jobs_eq70 : frontierJobs70 = group70_0 ++ (group70_1) := eq_of_jobsEq (by decide +kernel)

theorem check70 : frontierJobs70.all (sJ 29223963 11799554 positives70 17424409 bounds70) = true := by
  rw [jobs_eq70]

  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨checkedgroup70_0, checkedgroup70_1⟩

set_option maxHeartbeats 0 in
theorem rf70 : RF mm TT true [(29223963,8)] base.toFinset :=
  rf_entry_lit ([(11906059,7),(912411,6),(28114970,5),(27059200,5),(26240025,4),(20545555,4),(9741312,4),(327690,3),(337920,3),(28141568,5)] : List (ℕ × ℕ)) [11906059,912411,28114970,27059200,26240025,20545555,9741312,327690,337920,28141568] 29223963 8 0 11799554 17424409 positives70 bounds70 inputs70

    (rf_append rf64 (rf_append rf54 (rf_append rf41 (rf_append rf51 (rf_append rf34 (rf_append rf40 (rf_append rf21 (rf_append rf2 (rf_append rf6 rf52))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check70

def positives71 : List ℕ := [5,7,10,11,12,18,20,21,23]

def bounds71 : List (ℕ × ℕ) := [(15153600,8),(15744480,7),(14057888,6),(14070784,6),(372064,6),(10823680,4),(6297792,4),(7340256,4),(13644800,4),(12595584,4),(295200,3),(11906400,7),(304128,3)]

def inputs71 : List ℕ := [480,15360,491520,15728640,1082400,2164800,4329600,8659200,0,16236000]

def frontierJobs71 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives71 4432192 16236000 bounds71 inputs71 9).filter fun j => !(skipJ 16236000 11803808 positives71 4432192 bounds71 j)

def group71_0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 8 1 [480,15360,491520,2164800,4329600,8659200] 13, rootJob 8 2 [480,15360,491520,2164800,4329600,8659200] 13, rootJob 8 3 [480,15360,491520,2164800,4329600,8659200] 13, rootJob 8 1 [480,15360,15728640,2164800,4329600,8659200] 13, rootJob 8 2 [480,15360,15728640,2164800,4329600,8659200] 13, rootJob 8 3 [480,15360,15728640,2164800,4329600,8659200] 13]

set_option maxHeartbeats 0 in
noncomputable def checkedgroup71_0Data : {_u : Unit // group71_0.all (sJ 16236000 11803808 positives71 4432192 bounds71) = true} := ⟨checkedgroup70_1Data.1, by decide +kernel⟩
theorem checkedgroup71_0 : group71_0.all (sJ 16236000 11803808 positives71 4432192 bounds71) = true := checkedgroup71_0Data.2

def group71_1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 8 1 [480,491520,15728640,2164800,4329600,8659200] 13, rootJob 8 2 [480,491520,15728640,2164800,4329600,8659200] 13, rootJob 8 3 [480,491520,15728640,2164800,4329600,8659200] 13]

set_option maxHeartbeats 0 in
noncomputable def checkedgroup71_1Data : {_u : Unit // group71_1.all (sJ 16236000 11803808 positives71 4432192 bounds71) = true} := ⟨checkedgroup71_0Data.1, by decide +kernel⟩
theorem checkedgroup71_1 : group71_1.all (sJ 16236000 11803808 positives71 4432192 bounds71) = true := checkedgroup71_1Data.2

def group71_2 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 8 1 [15360,491520,15728640,2164800,4329600,8659200] 13, rootJob 8 2 [15360,491520,15728640,2164800,4329600,8659200] 13, rootJob 8 3 [15360,491520,15728640,2164800,4329600,8659200] 13]

set_option maxHeartbeats 0 in
noncomputable def checkedgroup71_2Data : {_u : Unit // group71_2.all (sJ 16236000 11803808 positives71 4432192 bounds71) = true} := ⟨checkedgroup71_1Data.1, by decide +kernel⟩
theorem checkedgroup71_2 : group71_2.all (sJ 16236000 11803808 positives71 4432192 bounds71) = true := checkedgroup71_2Data.2

def group71_3 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 8 1 [480,15360,491520,15728640,2164800,4329600,8659200] 13]

def packgroup71_3_0 : List ℕ := [22251480533729664,43733281428546048,72176921654796781,15182043944362757,25474094224764395,97388025312163296,14805101218665221,79737299963910155,14813740310004011,306882968818464,683670878801953296,93970855962870341,346269371118354632,15408699291942915,387827336367051744,530221772705559792,43133481125632994,4057836766139142,43133134679857726,18410512644532710,65906669339560717,25398949479174148,4208147333527296,375126127949961790,18410480627043077,58317010827909131,389552778980131021,678150039112861160,39977042782003781,367949388944324072,58318635181502115,43732682042029833,375126127949975808,18485697824593922,80186556472584389,386168875781068803,43191050773313088,43962091486590534,43515116314988649,29460761444136965,36676940612424192,22025263275054336,534210323679609325,68532059433720382,43133134213131312,29087328514867782,43732678814590656,46900523204532192,346271743276139816,14810585328161856,381986018132163,15033694926911286,382338898780713986,382339698268428096,48770531742183173,43738929754841669,7894968712354277,380445431362564,58317010828361045,678147690839906312,309255198179909,25248659984926037,678114880318826832,683671616886003269,360697529149546085,159499470468098,1014454436973173,58542503843912254,36953294073937924,8232335148520704,22247525640831464,18485625036082378,367912664815417398,644992764429888,452483180983346,22094170550130726,58165997520006149,43511206693098437,7519603477202216,36147021576733540,22246800845728038,58166715049334982,455549241054149,527069941395850514,93935680062778669,46900529148883970,453624449264931,382338116022942773,43732678225220450,382339216519059264,678111496271106344,22247554129386053,263006919033124,43738923470487891,455548728831625,14881074080707634,22285897545339750,43889824792903881,3757307376734857,43438389998948501,57714688732345733,228239130010373,21873457491232083,389559000400349957,346277239678096322,65307105203650859,229389484944680,534020847929524657,384408569567806,58089263479797558,266137909512485,43133150981744976,58544910049296390,61393308391637864,43664390504396067,36449916226366760,25699557090300003,58318635181506048,22281200998594569,230954789044419,353483283384631729,29542502053269508,36577517292776809,36521978608807686,389555493195359525,36676940448329571,158917244706048,29235644683425845,534095992674685824,265359222430270,382051463022097,382338132249397496,50725098145995840,678110942134812675,39902276928532037,36521978608807689,382338132240116739,346273308792544320,50689829246828747,94049914379379176,346273301657162213,383580534519553,43733281303758001,61769027630943273,37049165557310213,36577880136318147,80029955998660614,22246783864510469,678112515125112294,158973851861573,58350679947786289,227824053018629,36297327209856912,28931551945021736,43659906213787657,25699553108085699,455548733282186,15106899196551985,527423014668879936,382995183898460651,382051539026029,36633848251705688,403982143933711204,353481701355473859,27130459481708556,229376655388515,382035153715538,22021374032216503,346269786492653569,36262038471395620,18410479948025858,63200716514178816,382019183364296,65191982781164885,375124187790250659,905696117900256,36820971357779478,72440348864984842,58166715049758722,58018815271222277,21871475708073986,22321994094662595,36677723370232416,7443349999428864,154244057213956,353483315793838133,192559522231490,346269371118354675,3832797981533187,455555015793214,266920584219893,14805521147087091,191775831022368,58369507115729384,231729731961026,235675839412275,152679475529237,39901886146409523,50878473870606627,32612845780012131,43191050687567047,156584947001382,25474110576427349,43941715493631552,156584984150307,226241977301045,36522304334153235,43191050773321536,79361855408166726,303805918992192,18410480457210430,382339216516382496,156584985924576,43133134674281717,339717395625990,25474094226543509,25474098130878432,43133134673609280,58019222278914054,58089334229434946,58019206017028608,36299242824800258,58391448070883331,93932916123230213,43191030214259714,389553136766605064,403982144018621090,375162501978142755,58166721332287500,36712906323001549,22026058815551241,534093647755374242,346271743211545150,65532906149041927,21871100931637736,32988585742415497,77534219819520,683669679744025204,367912665072083717,22171659748264707,77626914171130656,15182826702152549,389560189739462125,43191026054240258,154656326053736,226233907706929,36597897919955191,10820893115640295,14810585283523593,36675374757152544,65156791458356041,36449924634473477,79620557408796770,36487472632576227,36678506127607392,36823356578585856,43191050773321536,3614384099284806,29311131890816019,382340399233241379,389964451954683652,22246416726885120,533980942996931049,389554335870474814,21944639440410505,382338091807212265,112717719825700,14845005558503998,36678506128049760,7368180875371488,353482484115042340,678107003909078019,32838275772233285,25624400371154215,43732678651729802,353489899493579326,346272510089171616,751883787459649,43133517395435664,65156783727569288,3832423591827264,453282331115526,43515103787090982,43663795324748259,367911058533664232,43133158888874976,389554718589527238,43133126524747780,389556639215171334,48771363248055360,14540509216290824,36223731418047456,389554351672292354,58013327820211688,32838300063526755,36577505321506091,29235270353827590,22471842778629416,492354736469478,58317010828784694,57978087157241864,808605703223139,382051539026064,36636979198814645,382340456734065506,382337276360224708,43191034040752140,389552011812302888,4062129707829314,381994388619793,72372253019387960,381998032061282,72372253019387957,3832423591827264,7594332895420806,43438385925688896,378471549496421,526996427807490387,15106508155579496,25248672465864672,36878075989088454,22396315226730058,40127344724902090,414079300343820,72483371757693409,36678506192161731,14657221413020640,72744802408461313,57978087156758016,58166715045787491,29311132400407493,683593768499954984,21870302074307141,43732678284537124,376547693718820,380037107515733,265355192402453,43515104174585862,40127336189015618,22246041660802656,29462033213227209,79099816827176,472449560]

def tracegroup71_3 : List ℕ := decR (unp9 (packgroup71_3_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup71_3Data : {_u : Unit // chkJobsTN 16236000 11803808 positives71 4432192 bounds71 true group71_3 tracegroup71_3 = true} := ⟨checkedgroup71_2Data.1, by decide +kernel⟩
theorem witnessgroup71_3 : chkJobsTN 16236000 11803808 positives71 4432192 bounds71 true group71_3 tracegroup71_3 = true := witnessgroup71_3Data.2

theorem checkedgroup71_3 : group71_3.all (sJ 16236000 11803808 positives71 4432192 bounds71) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup71_3

def group71_4 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 8 2 [480,15360,491520,15728640,2164800,4329600,8659200] 13]

set_option maxHeartbeats 0 in
noncomputable def checkedgroup71_4Data : {_u : Unit // group71_4.all (sJ 16236000 11803808 positives71 4432192 bounds71) = true} := ⟨witnessgroup71_3Data.1, by decide +kernel⟩
theorem checkedgroup71_4 : group71_4.all (sJ 16236000 11803808 positives71 4432192 bounds71) = true := checkedgroup71_4Data.2

set_option maxHeartbeats 0 in
theorem jobs_eq71 : frontierJobs71 = group71_0 ++ (group71_1 ++ (group71_2 ++ (group71_3 ++ (group71_4)))) := eq_of_jobsEq (by decide +kernel)

theorem check71 : frontierJobs71.all (sJ 16236000 11803808 positives71 4432192 bounds71) = true := by
  rw [jobs_eq71]

  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨checkedgroup71_0, checkedgroup71_1, checkedgroup71_2, checkedgroup71_3, checkedgroup71_4⟩

set_option maxHeartbeats 0 in
theorem rf71 : RF mm TT true [(16236000,9)] base.toFinset :=
  rf_entry_lit ([(15153600,8),(15744480,7),(14057888,6),(14070784,6),(372064,6),(10823680,4),(6297792,4),(7340256,4),(13644800,4),(12595584,4),(295200,3),(11906400,7),(304128,3)] : List (ℕ × ℕ)) [15153600,15744480,14057888,14070784,372064,10823680,6297792,7340256,13644800,12595584,295200,11906400,304128] 16236000 9 0 11803808 4432192 positives71 bounds71 inputs71

    (rf_append rf67 (rf_append rf58 (rf_append rf42 (rf_append rf47 (rf_append rf27 (rf_append rf22 (rf_append rf17 (rf_append rf13 (rf_append rf16 (rf_append rf18 (rf_append rf3 (rf_append rf66 rf5)))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check71

def positives72 : List ℕ := [5,10,11,18,20,21,23]

def bounds72 : List (ℕ × ℕ) := [(11906400,7),(913248,6),(27034400,5),(28141568,5),(27290432,4),(20546144,4),(10823680,4),(295200,3),(304128,3),(27059200,5)]

def inputs72 : List ℕ := [864,27648,884736,28311552,1082400,2164800,8659200,17318400,0,29224800]

def frontierJobs72 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives72 17425216 29224800 bounds72 inputs72 8).filter fun j => !(skipJ 29224800 11799584 positives72 17425216 bounds72 j)

def group72_0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 7 1 [864,27648,884736,1082400,2164800,8659200] 10, rootJob 7 2 [864,27648,884736,1082400,2164800,8659200] 10, rootJob 7 1 [864,27648,28311552,1082400,2164800,8659200] 10, rootJob 7 2 [864,27648,28311552,1082400,2164800,8659200] 10, rootJob 7 1 [864,884736,28311552,1082400,2164800,8659200] 10, rootJob 7 2 [864,884736,28311552,1082400,2164800,8659200] 10, rootJob 7 1 [27648,884736,28311552,1082400,2164800,8659200] 10, rootJob 7 2 [27648,884736,28311552,1082400,2164800,8659200] 10]

set_option maxHeartbeats 0 in
noncomputable def checkedgroup72_0Data : {_u : Unit // group72_0.all (sJ 29224800 11799584 positives72 17425216 bounds72) = true} := ⟨checkedgroup71_4Data.1, by decide +kernel⟩
theorem checkedgroup72_0 : group72_0.all (sJ 29224800 11799584 positives72 17425216 bounds72) = true := checkedgroup72_0Data.2

def group72_1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 7 0 [864,27648,884736,28311552,1082400,2164800,8659200] 10, rootJob 7 1 [864,27648,884736,28311552,1082400,2164800,8659200] 10]

set_option maxHeartbeats 0 in
noncomputable def checkedgroup72_1Data : {_u : Unit // group72_1.all (sJ 29224800 11799584 positives72 17425216 bounds72) = true} := ⟨checkedgroup72_0Data.1, by decide +kernel⟩
theorem checkedgroup72_1 : group72_1.all (sJ 29224800 11799584 positives72 17425216 bounds72) = true := checkedgroup72_1Data.2

set_option maxHeartbeats 0 in
theorem jobs_eq72 : frontierJobs72 = group72_0 ++ (group72_1) := eq_of_jobsEq (by decide +kernel)

theorem check72 : frontierJobs72.all (sJ 29224800 11799584 positives72 17425216 bounds72) = true := by
  rw [jobs_eq72]

  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨checkedgroup72_0, checkedgroup72_1⟩

set_option maxHeartbeats 0 in
theorem rf72 : RF mm TT true [(29224800,8)] base.toFinset :=
  rf_entry_lit ([(11906400,7),(913248,6),(27034400,5),(28141568,5),(27290432,4),(20546144,4),(10823680,4),(295200,3),(304128,3),(27059200,5)] : List (ℕ × ℕ)) [11906400,913248,27034400,28141568,27290432,20546144,10823680,295200,304128,27059200] 29224800 8 0 11799584 17425216 positives72 bounds72 inputs72

    (rf_append rf66 (rf_append rf55 (rf_append rf46 (rf_append rf52 (rf_append rf37 (rf_append rf44 (rf_append rf22 (rf_append rf3 (rf_append rf5 rf51))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check72

def positives73 : List ℕ := [5,7,10,11,12,18,20,21,23]

def bounds73 : List (ℕ × ℕ) := [(16236000,9),(29224800,8),(15153600,8),(31359904,7),(31388672,7),(31488960,7),(372064,6),(23091904,5),(12988800,5),(337920,3),(295200,3),(6291648,3)]

def inputs73 : List ℕ := [992,31744,1015808,32505856,1082400,2164800,4329600,8659200,17318400,0,33554400]

def frontierJobs73 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives73 21750592 33554400 bounds73 inputs73 10).filter fun j => !(skipJ 33554400 11803808 positives73 21750592 bounds73 j)

def group73_0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 9 1 [992,31744,1015808,1082400,2164800,4329600,8659200] 12, rootJob 9 2 [992,31744,1015808,1082400,2164800,4329600,8659200] 12, rootJob 9 3 [992,31744,1015808,1082400,2164800,4329600,8659200] 12]

set_option maxHeartbeats 0 in
noncomputable def checkedgroup73_0Data : {_u : Unit // group73_0.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true} := ⟨checkedgroup72_1Data.1, by decide +kernel⟩
theorem checkedgroup73_0 : group73_0.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := checkedgroup73_0Data.2

def group73_1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 9 1 [992,31744,32505856,1082400,2164800,4329600,8659200] 12]

set_option maxHeartbeats 0 in
noncomputable def checkedgroup73_1Data : {_u : Unit // group73_1.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true} := ⟨checkedgroup73_0Data.1, by decide +kernel⟩
theorem checkedgroup73_1 : group73_1.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := checkedgroup73_1Data.2

def group73_2 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 9 2 [992,31744,32505856,1082400,2164800,4329600,8659200] 12, rootJob 9 3 [992,31744,32505856,1082400,2164800,4329600,8659200] 12]

set_option maxHeartbeats 0 in
noncomputable def checkedgroup73_2Data : {_u : Unit // group73_2.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true} := ⟨checkedgroup73_1Data.1, by decide +kernel⟩
theorem checkedgroup73_2 : group73_2.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := checkedgroup73_2Data.2

def group73_3 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 9 1 [992,1015808,32505856,1082400,2164800,4329600,8659200] 12]

set_option maxHeartbeats 0 in
noncomputable def checkedgroup73_3Data : {_u : Unit // group73_3.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true} := ⟨checkedgroup73_2Data.1, by decide +kernel⟩
theorem checkedgroup73_3 : group73_3.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := checkedgroup73_3Data.2

def group73_4 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 9 2 [992,1015808,32505856,1082400,2164800,4329600,8659200] 12, rootJob 9 3 [992,1015808,32505856,1082400,2164800,4329600,8659200] 12]

set_option maxHeartbeats 0 in
noncomputable def checkedgroup73_4Data : {_u : Unit // group73_4.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true} := ⟨checkedgroup73_3Data.1, by decide +kernel⟩
theorem checkedgroup73_4 : group73_4.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := checkedgroup73_4Data.2

def group73_5 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 9 1 [31744,1015808,32505856,1082400,2164800,4329600,8659200] 12]

def group73_5Children : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := exN 33554400 11803808 positives73 21750592 bounds73 1 group73_5

def group73_5Part0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (group73_5Children.take 29)

def packgroup73_5Part0_0 : List ℕ := [526955708183021956,683670878898527806,43133110217736978,678107876776280454,51155692643746375,151341547489137030,43133191749697846,308441071171590,460245276483358,14884905823230718,21945446922147722,43882967565333312,108657740930070530,389813379526103435,29118594026520579,367911849863905344,353520851295970468,346269346570469572,61693903871318026,21797489133255456,51211929197740969,72928761400000706,188644806955402,57618038611003633,43133110217761638,43133216380748166,29160917052740559,242825973231651,72444282188977726,86416493114013700,29159327075973126,43133484780066819,382374836155376655,375311225915675424,713875359029856,375129275288593297,29987434622951232,612948101853220,136971704026792752,29311131888212358,43882967387418432,3982704601945920,367950608094164021,44415232442598440,22257701489443589,47529835963122059,683670071627219239,304527270723655,678109369016243091,14617219223164325,678144563538320256,3832814331889061,353490290957372120,304525655323301,51629122032206451,569848701229059,678148126886910200,25248659986715045,530318407882633,57560934456557810,995657889789334,14841087950150206,29311131891755808,3682113366804676,382374049750235185,346276986447205152,43732677970539173,47040669672800450,911187658192903,678147690966811352,188644799020613,367913430581437492,25248664482025728,25699561126429010,18337283515829282,64927027162962816,375128909134419552,108657740079489031,367915070157816871,1131857706222632,407660274118131216,153470093746183,25629487703083633,25398953471066115,14695495086587911,340536585130379,367910287574105523,29159326710623236,58349897279162311,158142177018539,76272318562821174,565934568975367,526841450348019703,14583634366325769,43817631397968480,18335338935110697,18335339192116226,68607179214676999,403984067536429927,22475373945771840,79993933010786112,36525949555005696,407660277512836131,21869503145828359,29159741894238723,1581996478899]

def tracegroup73_5Part0 : List ℕ := decR (unp9 (packgroup73_5Part0_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup73_5Part0Data : {_u : Unit // chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_5Part0 tracegroup73_5Part0 = true} := ⟨checkedgroup73_4Data.1, by decide +kernel⟩
theorem witnessgroup73_5Part0 : chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_5Part0 tracegroup73_5Part0 = true := witnessgroup73_5Part0Data.2

theorem certgroup73_5Part0 : group73_5Part0.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup73_5Part0

def group73_5Part1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group73_5Children.drop 29).take 9)

def packgroup73_5Part1_0 : List ℕ := [29159325968343650]

def tracegroup73_5Part1 : List ℕ := decR (unp9 (packgroup73_5Part1_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup73_5Part1Data : {_u : Unit // chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_5Part1 tracegroup73_5Part1 = true} := ⟨witnessgroup73_5Part0Data.1, by decide +kernel⟩
theorem witnessgroup73_5Part1 : chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_5Part1 tracegroup73_5Part1 = true := witnessgroup73_5Part1Data.2

theorem certgroup73_5Part1 : group73_5Part1.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup73_5Part1

def group73_5Part2 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group73_5Children.drop 38).take 1)

def packgroup73_5Part2_0 : List ℕ := [612948115150729,43821178158150964,375124562430889253,389555501899383366,678110901487817574,678108602457982373,156649232831045,679238055707499262,683633257596888485,136913771963899301,375124562430889256,267731702148391,29118590713691478,32988577245397056,367911873777402295,151871701750564,43490855154042097,22101932655728448,116021925449422656,58125246468765703,342848213582501,136913746995496177,1131851461773320,29311131888213118,679238055708438336,36676544391872933,32537709014685699,47192866675227847,683670071335698435,350512678039175239,346276513820142720,87477900099568704,346269737567190912,353482480112025603,21869495431750658,360697240196923395,375128942000117764,18109900713056064,353482475706275424,389553911370565836,22773538871968524,25248663802511424,58655172597060096,151977824949120,530487103173525745,396767444402903806,678150039373829952,152654252536229,400939498874437875,43133265303110378,678123489976194927,15571384406573477,27129692198541120,16097397651108672,124287847540531008,57560893815306243,43191132133589672,367914222306460335,389553177539594016,25323878462801090,396766274261078023,902136508572674,87102555341599921,400897263250418700,678150140942427319,15332317130752421,58843019054462978,51629128235611008,3907544130602496,25248659986751038,346271743216834441,346272880826322488,353490291382049911,3607006001292289,43732682126992560,1659432082323458,57618438228989232,58166715049721878,227831947007232,903693910671696,360696379640371774,683785552314295298,527069941390570567,43133143768676354,14991377449282854,39676476274316352,22177689091891207,18335375839200387,958898761653312,87102547187872944,14582826379892544,400371277616382636,678150140942427318,263790394408517,4132998076282033,3607005992049214,43732682126992560,58166715559753730,50952819305083776,353482883424682178,527182675414318082,50725102475870892,50760278171731008,353486422436811648,360957796367192071,389553161523167523,375311225870567619,51028763281293506,25323878462132832,678112123853721607,378804732069723557,51629128231551655,79582593101286050,29308074540466471,678107786620797124,360957796366778789,346269786784137507,29007467218234755,396767436422851588,14579683367625892,353482479943934978,679238055707507714,531920694870437,14955428685337492,54329686219109954,25699528812782594,1622974759303]

def tracegroup73_5Part2 : List ℕ := decR (unp9 (packgroup73_5Part2_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup73_5Part2Data : {_u : Unit // chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_5Part2 tracegroup73_5Part2 = true} := ⟨witnessgroup73_5Part1Data.1, by decide +kernel⟩
theorem witnessgroup73_5Part2 : chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_5Part2 tracegroup73_5Part2 = true := witnessgroup73_5Part2Data.2

theorem certgroup73_5Part2 : group73_5Part2.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup73_5Part2

def group73_5Part3 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group73_5Children.drop 39).take 7)

def packgroup73_5Part3_0 : List ℕ := [375128942257951588,22022166010712984,58350679647879563,537803418678528,454056937528894,375124562430889301,382341606109545030,59137946790986502,534358281980786695,59137351441653310,61393279600596003,44415232487322632,108657740515129350,367911906263212420,263006875275266,32913790929866070,367912264771943428,526803037457269536,678112621058083015,51102411691983269,32913428503933824,346269770222764236,57578162619912486,683670080248528918,527105185869313445,108657744150970380,18109900786453155,346269375403205388,14620354073247747,32688381181137504,43133541859275840,940092318646479,57618433987592018,683676908570207254,21907046337197477,152295318683136,941661952699633,14589871195134000,4132994127593667,3907592459394622,14654808243478078,389553573074066016,87698600945147095,51629128235569160,61393276205876736,51629128193138696,29987434660925952,3907544130589348,25248659986751038,50954009704519561,57560974880150016,57618854069059606,43732682297229334,346304570923155747,58014925771310210,21793591810921344,389553903217271810,375128892564112514,14883340355371784,25323800736752642,22245601355988480,14580869697732096,57902163638215682,87098299095573506,564368974239552,43191070812602164,3832773519035055,25323837431750206,353482492389949739,21872723731218630,22245601355988480,303318691315200,368249185263569238,397107899457643296,375163304945928396,51023304232815362,564368974239552,43191070812602164,29987434617588399,79619774647468708,389553120459500548,5137362949252]

def tracegroup73_5Part3 : List ℕ := decR (unp9 (packgroup73_5Part3_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup73_5Part3Data : {_u : Unit // chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_5Part3 tracegroup73_5Part3 = true} := ⟨witnessgroup73_5Part2Data.1, by decide +kernel⟩
theorem witnessgroup73_5Part3 : chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_5Part3 tracegroup73_5Part3 = true := witnessgroup73_5Part3Data.2

theorem certgroup73_5Part3 : group73_5Part3.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup73_5Part3

def group73_5Part4 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group73_5Children.drop 46).take 14)

def packgroup73_5Part4_0 : List ℕ := [678108601447787401,160563021779525,63208523028290302,160282181829455431,43732679002896387,678109417172628288,678118907581600338,533983339550362183,229364855774782,14884905825148894,678107835506018569,312491416514791,346269371077712638,346272506264453187,29164789096317315,50840901586986144,21645234242560608,607868506077696,22097375217543893,367911898741997956,29386342692146211,79585366225305603,70412993882985130,151912857982464,65231206443188208,14584155815117003,527146753569353383,75745930600471113,76121695699191178,152295315563522,43490855154042097,57560909952890883,108658344473966608,160282181829455431,43732679002896387,305340597965764,389552761869486142,353492683821868036,382342388356846176,59137351183243106,29311131888212160,527746244126256960,234069211994792,1143592826104798,136913763979156030,353482508817727878,306087343451812,51110218630757809,382342788363686496,29684597389074240,43740506010157731,678108601615887242,14964078340510277,529178160059330,21793600577746993,389553112306630659,396767815315923456,386319580689826948,225454712749301,54480008080162704,65231186311844832,346273382788301099,44710163322642440,678109384706162982,534359063289416939,3982729053478462,25248659986733854,389587949611679232,343631054537092,353482858752068791,108657739990570850,95206830304453639,382377964047538179,382342392861922272,457179994478473,44415232484255518,59137355513144069,346304570550783267,32688381141361728,375160936375042848,18560786261566466,3982737548630953,21950901925651198,22130152948952647,343314819]

def tracegroup73_5Part4 : List ℕ := decR (unp9 (packgroup73_5Part4_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup73_5Part4Data : {_u : Unit // chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_5Part4 tracegroup73_5Part4 = true} := ⟨witnessgroup73_5Part3Data.1, by decide +kernel⟩
theorem witnessgroup73_5Part4 : chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_5Part4 tracegroup73_5Part4 = true := witnessgroup73_5Part4Data.2

theorem certgroup73_5Part4 : group73_5Part4.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup73_5Part4

def group73_5Part5 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group73_5Children.drop 60).take 1)

def packgroup73_5Part5_0 : List ℕ := [317864742100873,159305300503875798,156600310459876,55994627238470398,678109392881196864,36387457823952308,678108660553286596,79588528842886373,44859849528275811,57560935786297346,15709932533606806,109784911306060608,58310758975140672,22020600679151618,36375641291709504,528761051781123,43133484824690936,534359830424599407,57561300823219774,18485644823543830,346269737567186604,353482480112025603,382377967526274050,902136508637191,396767424453738673,310408733846743,22179490723639729,90774954230054976,530638966300428536,343634831678206,3832419509674807,227016663801406,368248402545574133,227840872200196,43732727141188944,18529051025438208,7674556913423424,353484082361405952,18635996326385472,159305479903052454,23301123995473924,1282140953884039,159305300502534718,155157100822182,95582554128195550,160530406853572,51791152849708606,14658729848985408,526766288784026688,346276432116772524,353523162842137251,54480333547099968,51436580960328960,43137830542667340,346272880826271942,86905683946990711,403987655769052992,22102348493100300,43133517396753412,29386684362129606,911179497411168,57618454790854904,403984496109994006,230155511519040,3757271026876464,18410487846525502,678146161583891040,188644799020613,51456210483871399,389555876677146432,50760278169883302,43732681872137472,18110340837762055,403984492330845024,43133158969399398,61393324706150406,346269375453192199,151884058886211,79991584731169104,43133175661658888,382341231000999752,86726102350861109,389552028541304836,14584417464076034,65228039237320712,22470244645478603,51028763281293506,229381252452960,54705433780520118,25699528811013122,353486439515731975,22321149669080928,108658339797335723,382374049407040711,353482517231161348,58393025898955778,65228043059453960,65192765880489792,61393325470562306,43190687976653479,683670478803960495,57560934245180837,340500152991766,234134527684851,152295354925394,15257156075016241,25248692516660137,9760612]

def tracegroup73_5Part5 : List ℕ := decR (unp9 (packgroup73_5Part5_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup73_5Part5Data : {_u : Unit // chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_5Part5 tracegroup73_5Part5 = true} := ⟨witnessgroup73_5Part4Data.1, by decide +kernel⟩
theorem witnessgroup73_5Part5 : chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_5Part5 tracegroup73_5Part5 = true := witnessgroup73_5Part5Data.2

theorem certgroup73_5Part5 : group73_5Part5.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup73_5Part5

def group73_5Part6 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group73_5Children.drop 61).take 70)

def packgroup73_5Part6_0 : List ℕ := [46967049376469382,382828880948484290,21869494955366214,29118618827440419,57713906142642243,389556700885205000,79810020929213480,400822174833343883,79991584726773515,47266096148711428,15030955381673002,396767465051576928,527217556459402276,346273276459042851,14661910059947048,29158600328184008,353824561661645188,353483242360326340,607873219855057,29086619521730359,382341589251822244,21947803570392099,79585382442580999,47266096148720644,21797514525063178,678113306948764585,54217718475025829,681073049489568,15106882890931774,51028763281293512,70416177904549159,65268693375455911,108658343798959974,29086529668171975,158928794086176,14770639789719793,50499235748726978,353482516676837575,306087343451814,51110218630757809,65383008632935008,530822556208927779,29007495422844478,309218289707904,727]

def tracegroup73_5Part6 : List ℕ := decR (unp9 (packgroup73_5Part6_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup73_5Part6Data : {_u : Unit // chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_5Part6 tracegroup73_5Part6 = true} := ⟨witnessgroup73_5Part5Data.1, by decide +kernel⟩
theorem witnessgroup73_5Part6 : chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_5Part6 tracegroup73_5Part6 = true := witnessgroup73_5Part6Data.2

theorem certgroup73_5Part6 : group73_5Part6.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup73_5Part6

def group73_5Part7 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (group73_5Children.drop 131)

def packgroup73_5Part7_0 : List ℕ := [51211928645687906,65269545522242313,389555974769541990,354093841805700963,43190687976717992,51110218696200879,537811009434409636,36532137555470110,25248660027310856,304150366127147,14587890053972403,266141810317920,39676606904494512,903718333393926,21872634134142526,3757262795767296,190997062502646,22476914690457844,304150366130880,14587890012859443,491572107809376,70412642672938325,22322760376044200,28043]

def tracegroup73_5Part7 : List ℕ := decR (unp9 (packgroup73_5Part7_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup73_5Part7Data : {_u : Unit // chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_5Part7 tracegroup73_5Part7 = true} := ⟨witnessgroup73_5Part6Data.1, by decide +kernel⟩
theorem witnessgroup73_5Part7 : chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_5Part7 tracegroup73_5Part7 = true := witnessgroup73_5Part7Data.2

theorem certgroup73_5Part7 : group73_5Part7.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup73_5Part7

theorem group73_5Tail6 : (group73_5Children.drop 61).all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := check_next group73_5Children (sJ 33554400 11803808 positives73 21750592 bounds73) 61 70 certgroup73_5Part6 certgroup73_5Part7

theorem group73_5Tail5 : (group73_5Children.drop 60).all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := check_next group73_5Children (sJ 33554400 11803808 positives73 21750592 bounds73) 60 1 certgroup73_5Part5 group73_5Tail6

theorem group73_5Tail4 : (group73_5Children.drop 46).all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := check_next group73_5Children (sJ 33554400 11803808 positives73 21750592 bounds73) 46 14 certgroup73_5Part4 group73_5Tail5

theorem group73_5Tail3 : (group73_5Children.drop 39).all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := check_next group73_5Children (sJ 33554400 11803808 positives73 21750592 bounds73) 39 7 certgroup73_5Part3 group73_5Tail4

theorem group73_5Tail2 : (group73_5Children.drop 38).all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := check_next group73_5Children (sJ 33554400 11803808 positives73 21750592 bounds73) 38 1 certgroup73_5Part2 group73_5Tail3

theorem group73_5Tail1 : (group73_5Children.drop 29).all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := check_next group73_5Children (sJ 33554400 11803808 positives73 21750592 bounds73) 29 9 certgroup73_5Part1 group73_5Tail2

theorem group73_5Tail0 : group73_5Children.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := check_first group73_5Children (sJ 33554400 11803808 positives73 21750592 bounds73) 29 certgroup73_5Part0 group73_5Tail1

theorem checkedgroup73_5 : group73_5.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := exN_ok 1 group73_5 group73_5Tail0

def group73_6 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 9 2 [31744,1015808,32505856,1082400,2164800,4329600,8659200] 12]

def packgroup73_6_0 : List ℕ := [32763159351853440,18260207269908938,548636558369002080,32462556028739134,382374053397158688,367911906262309993,86416554005554178,263006874833286,303804300312624,18260573295772083,530296884835771394,136913796682970120,3983063016444966,683820727491621939,86416492940662181,14880245966466726,678144563793123936,54705792251715655,190210487100672,29159332042015345,51363787563879459,263006914609443,18109900709959730,51107110320444288,404018085482551880,382341572943077383,346306136098996515,340499981901888,353482479857230899,58544619991289858,367946258171563783,32462560271864064,29196083141655555,43192607624193026,90248903998342287,43133477174379128,86907249459883695,47491546915685762,29158633237713408,47535739053576396,534321430362851334,346269762068152902,683672794422193156,389556243379815845,303735083544384,25624416511365363,829380803641347,343631013451824,152254588944823,43191025804035313,265358967625935,51629128315601328,14583951803847264,367911849188044608,32913424434521095,46890351256951392,159305422657794435,346276571065418116,375129304119415596,230979795227960,353482508312101200,51023304232819586,29194517890160448,564368980451136,4057845175074868,396767815361888644,3832562198054018,22109760266306360,18109901041261056,371666318850003552,353482912391823795,87506841881642112,375128945650082592,51402171792753385,43191030213799587,90248903998342287,90436708371999800,29009028755183424,90399588232316233,58013343708567360,303773348787072,353482516555196113,534091295322897607,43133113866829827,3907596363153414,353482508311714366,3607009048323074,21945428101103856,18035130860126211,404015738480474124,14582956834639880,346305353257156806,958899186344640,43733282147795280,346269363555635712,61468502584246275,86718653919466368,375128945055940615,87131118488519401,353520814864257991,3607404546101952,530521985115740734,54179396132889607,188644799407106,346269754169229649,151871621239875,50499235579318513,51629128313832103,367914225824239200,564368964484608,353482492389949780,54185242015614150,14992160122147491,264600670989607,389553532220971344,32691512172515523,14581611687781536,18109904948683778,537803419549344,346271752172962513,54179424579391875,32913428164139904,43590281427657312,29158633237713408,607844045721804,3982724803123832,108658359884317014,375129258984714628,86416916598282824,155002562150696,3607347429789745,86759308279186034,310387931947465,604305663630910,29162241433609012,353482516554818216,360732362163093795,353482480112025603,530296505770204032,50803353887506183,360732362123731970,29198435148546051,15372580616704800,46965488106267650,346269395683109952,3607347429780484,263006874842837,303804300312630,18260573299311031,533980206737777666,32462556026969662,353482891407659808,51155969366661123,678107786669945864,346305353645593170,61693909426082784,58017275148829447,266921047724544,679238062159851120,526954892640032839,159305300186831614,227848764064132,389587945322447184,155002861214208,43739119832335249,94680821482841094,43435621426397479,678111740627641346,153457303552421,52156700783346001,353485643927588448,58425824438240258,108657744575275590,607403745350020,455632139040822,28899878960693041,382341271471423876,303742980631396,158555833726316787,43191037857918246,50957552493610856,158555450840831808,714658037188806,404016519877761790,14615658036117507,159305300651114694,158555874532885062,155002562150694,43751528957666353,400939498880635488,44223467864122370,342065712365955,21945459224418193,911570371182727,342501633349880,50725869077966258,58275534861591554,27205138362461863,3757270303609344,353482508311714366,455614463808096,187865946906673,21870285578468982,29386390997832192,43133118203418506,50957552493610856,155002525194048,455745093305233,14582956834676785,57561276399059142,344417589320278,22102340340040950,90249233505048458,302977248657698,87022412871284786,46890714014637312,54705439725945223,403987655774375520,583545936245766,353519249007219409,63235092202408135,58016491294045152,25850192784906048,153078118055424,58349897361654096,58014942079450176,58166800659063366,43435323772937280,684937790609472,43435295323398718,158973597057798,389553935835332209,389552031934747778,602740493062057,353482549676633712,51028763281293506,530672237662984800,43739780292256424,4208167115357956,58319768661885169,583228279319808,528394468958935,43890081757477782,58248969672794502,47535771667640928,382341190268584132,14956993183274982,51104307350343264,346309295370956071,25248651874468227,389556704020341504,527143627555061764,603531444290595,15295870522294704,396767799007156227,58396110093877452,65383012107362498,396767436248992043,32687981988254884,607868543140128,56024323836641719,155793863020128,68607234337721041,50724347833286665,14991377741218185,65383012702282754,22206056379089641,152254546089991,18109901130596593,530296522502340192,58017282376311464,403984043074732038,58425824435526240,55989931629993992,50803353887510688,51139915418304576,606245913502088,51136784328859198,50066688]

def tracegroup73_6 : List ℕ := decR (unp9 (packgroup73_6_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup73_6Data : {_u : Unit // chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_6 tracegroup73_6 = true} := ⟨witnessgroup73_5Part7Data.1, by decide +kernel⟩
theorem witnessgroup73_6 : chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_6 tracegroup73_6 = true := witnessgroup73_6Data.2

theorem checkedgroup73_6 : group73_6.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup73_6

def group73_7 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 9 3 [31744,1015808,32505856,1082400,2164800,4329600,8659200] 12]

set_option maxHeartbeats 0 in
noncomputable def checkedgroup73_7Data : {_u : Unit // group73_7.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true} := ⟨witnessgroup73_6Data.1, by decide +kernel⟩
theorem checkedgroup73_7 : group73_7.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := checkedgroup73_7Data.2

def group73_8 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 9 0 [992,31744,1015808,32505856,1082400,2164800,4329600,8659200] 12]

def group73_8Children : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := exN 33554400 11803808 positives73 21750592 bounds73 1 group73_8

def group73_8Part0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (group73_8Children.take 40)

def packgroup73_8Part0_0 : List ℕ := [108657772777987198,57564970671781445,43732702428982774,28858747148725541,37728909600104256,36221375245694978,37055737893039936,304525915305988,93630388900470814,678108587013126550,93630372337226986,58611338118384013,43133118205243204,44426967566792271,37728909159469440,36223731833831623,678344211365391850,50734617197572613,678110143009830915,57560894066619476,14635240067414224,155810085451781,151341547150366942,678713607988411695,136913780007927559,58022075912233446,43289702299413312,34353828625139910,29007545271386788,79202589677457802,678108683485643053,678110949544063412,59137417853339058,58310759382065950,678110955921284930,29847320978568786,678112492059113480,455565720178290,678111716568712990,15332692548098124,678108659449135404,237346668704261,167681225447998,15636353301403870,29842624430917897,1143592826057188,678119665878311710,51639298532850450,43889278210255680,79584647668863941,230188552796162,678107794481824318,136913779605364231,678108602136803912,151341546811420229,151341548439288111,22247525593073974,678110713428419134,154342575683143,14741783285586142,36373972253220672,15183210361724736,43135564484247845,22170172965323056,48777592693708608,678112507602155526,22783714684343538,116848517845156616,30143203422179785,79202589677457898,678108683485643053,678110949544063412,59137417853339058,1292316809667358,22321146022208070,22785280195517099,58168280563248094,58310824693138087,43962833386498846,57560917593591081,29842624426540518,22172528288268487,678111740899881792,678111741311957767,72516263636535383,136913780123744260,58310758961777960,109634621717421890,158561859155328680,308447357460296,22257701447935102,29160141847068875,14808276927203522,429143522]

def tracegroup73_8Part0 : List ℕ := decR (unp9 (packgroup73_8Part0_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup73_8Part0Data : {_u : Unit // chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_8Part0 tracegroup73_8Part0 = true} := ⟨checkedgroup73_7Data.1, by decide +kernel⟩
theorem witnessgroup73_8Part0 : chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_8Part0 tracegroup73_8Part0 = true := witnessgroup73_8Part0Data.2

theorem certgroup73_8Part0 : group73_8Part0.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup73_8Part0

def group73_8Part1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group73_8Children.drop 40).take 1)

def packgroup73_8Part1_0 : List ℕ := [44935173734990592,21947012169800446,86416493618424203,79202597327714694,30518927158598031,94229948497730782,29315828436692260,14738611482151300,136918549871788610,57715986953208390,29306631705920164,15182460040089992,23311293430183596,22785280195665886,29085762702118183,678109351857877824,678109516524786258,57560958706325013,679238061988202886,678111717443550444,678109442377468999,72448172199679212,23311293430183111,29312697404825566,29987440818004030,36237054176198024,57560911325116419,57560934071485638,153486356520774,151341547150366462,29312697404685615,14884905823239367,678111496273779454,230180220426821,29323843381437406,153453656659776,678112482789957598,1659430735757383,22545071741178246,303759296059200,29166435680404030,30525972329198400,151871663775552,14582842683909694,678110900976644928,123085531999330388,159305300444142334,43587133855451808,29838710637592516,14956985445581191,43749099320012070,43144875428235652,987047647073103,678117994364281822,57560999636829605,151341548432209942,678108733682024751,678109384706163269,317978874778197,21869494667008126,22097236109128512,109784911219218240,43133110233643016,678109516524749197,34346025508443371,29323656013713796,109784911219218240,86416493126400008,151341547067062278,678108601948373302,678107892574127540,34346025508480436,242760743424388,29315828435899966,109784911219218240,151341547081218056,678108601948373302,678109384706164148,310852517402709,43144875362803774,29999182188257103,57560943345481730,152671320898966,43190350649959390,50809639651070799,29842630644473664,79583017444660032,151341546978672580,57560911325116726,108658336928938374,22019156683850404,160357326672098112,678574278971209736,43587191862938695,94380237913560099,151341546905275204,678108578866477366,227831947030085,242825975997406,678109360079591998,303891271225927,29166435680404222,30525972320360256,22097236098336966,109784911293536830,43732677984777027,14670617552907651,86419698029494658,678411658994946445,14733132177643605,57562491938734274,93642145957103814,57565638429834925,29311180822978374,94380237907366947,151341538753336132,43734366040311375,21871873293953856,43133110820222982,308439698946061,43137936541147198,43296746681466255,22095720618080260,678108593462898059,678108692913418868,43133175195431348,29321307740344614,30075103491943486,109784911296227719,57560909708030787,50498870122690950,51028045375610688,14579703686504256,51251938987530820,533984090974304258,108657846919831102,93687677150626468,43587191862264205,229364943262755,242825976061918,678114839639008222,43882967549242949,117073951933077316,678108610112754340,43882967551898708,19108]

def tracegroup73_8Part1 : List ℕ := decR (unp9 (packgroup73_8Part1_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup73_8Part1Data : {_u : Unit // chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_8Part1 tracegroup73_8Part1 = true} := ⟨witnessgroup73_8Part0Data.1, by decide +kernel⟩
theorem witnessgroup73_8Part1 : chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_8Part1 tracegroup73_8Part1 = true := witnessgroup73_8Part1Data.2

theorem certgroup73_8Part1 : group73_8Part1.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup73_8Part1

def group73_8Part2 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group73_8Children.drop 41).take 1)

def packgroup73_8Part2_0 : List ℕ := [5]

def tracegroup73_8Part2 : List ℕ := decR (unp9 (packgroup73_8Part2_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup73_8Part2Data : {_u : Unit // chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_8Part2 tracegroup73_8Part2 = true} := ⟨witnessgroup73_8Part1Data.1, by decide +kernel⟩
theorem witnessgroup73_8Part2 : chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_8Part2 tracegroup73_8Part2 = true := witnessgroup73_8Part2Data.2

theorem certgroup73_8Part2 : group73_8Part2.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup73_8Part2

def group73_8Part3 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group73_8Children.drop 42).take 1)

def packgroup73_8Part3_0 : List ℕ := [58331094187881216,93630388818097632,29684590500446806,678109401183486154,63199913879900747,93636813373756224,79202614141292950,43133134862039631,109784911732292175,159681024181444614,678108585483500936,79590200356926548,151341571521184803,678109516524749206,533988052923029013,159681024181426942,29165612673226560,526774109749327875,36676964054006978,678108585476433031,58310758966138292,508034783361026,457179307057726,230179548027454,317970726462430,151341538743540286,679769548247550550,87171072986659607,58611371760433156,58611371756009476,160357360305125380,57562508246188236,57562581459861704,43285080649826502,58310759399813952,87102214762346503,683670071595405700,79202663321058730,678112563995347791,610536047820197,58611460590739006,679249798360676356,159681024272519253,58015056825559294,43135482946978092,43135499254432038,43135482946978088,151343994452115750,151881359505430,156616619729662,155051104131838,535463406169150,52160614530786046,151341546895553196,678563324773503574,79208891314976170,679238055708401487,108657740509822373,678107819360591422,43883563720588724,43133265727783589,678108585483500943,159681024272537684,58015056825559294,151344051528204588,43135499254432054,43135482946978088,151343994452115750,86870484476540950,58611370911971332,58611371757778948,160357359456663556,678337949303073990,678336383787495173,678343550913506885,302976694814804,86416492770074590,86416493287422342,158555451185805704,678107869493115270,678107835667925767,683668530698472007,678713607988458055,108657741274233607,153454167172318,37205250400265182,108657741274232839,151341546895553188,22470751956566321,86876754692585483,109784911299711940,50498934244143939,159681024184098624,683668514063712391,1663344001889863,21945495834861118,109784911310484288,29311131895263267,29610293995045260,29760632328093994,678110934690183176,678108733002586188,44183546624546021,14738611482151300,59137401213204486,678112515925751814,58618415891406260,36525639806659392,23305031368741637,36676882688403851,151341548439287811,455548735982895,30525971978854366,15337438022670144,610608505116554,36451536186876670,93630388740249408,229365192822070,14635239724359646,58310759383770247,57560893826807816,15332783672328493,22249091112247104,43137831220347529,22247607636394566,30525189740393280,678107802890262336,678112564833149012,50876998257550103,15182550573318533,94229948501139264,678419356113211972,29459979188897003,88237138647905088,43882984962570242,678107835167219520,160282182074519156,58310759390838919,50876998259270503,15182550573318540,29085812145561408,86428250115102602,679238056980559885,136924004037483755,151353434516263686,58619263389013839,94681412634894144,93630388818097642,29462986898574646,22777452968020800,22097236355831616,455548986316608,151341547234370110,160282183452014895,678261255347128515,15030580985266759,51404486992238400,51104674272522924,36831199953438985,23305031368815269,678108659194331339,108658343368122452,43133192344378942,455630106875727,688215220200190,109784911210454590,678108626252145125,151341539080606469,29987440829494095,527146733015213191,29987434620270344,72448173566539780,86884720199101922,527222008222655624,36451529810565886,79595614431646183,678417024147278788,678349030218035626,678336383787496532,22245259363025477,1669606326235968,310005042076222,678116477774611198,44934994022143211,678108569354901316,43133134673636933,22785280195535144,29085762702221278,678109351857877824,86416566998373611,29323656013750669,43882967386628158,15035195322408770,94756084288284872,607485104825479,22322760374320613,29838710637555083,44426967564249310,610608505116553,36449954363844382,79585365719734080,124212702874945828,835228315367427,72448963620821566,151343994452115754,87102212884181393,14635280156571655,159681023932825061,72448172382763014,43191026738509826,58310759475772815,43133126443875175,79595614431646095,160282181824138180,835228315367427,158555451518540350,160282181828635024,1156]

def tracegroup73_8Part3 : List ℕ := decR (unp9 (packgroup73_8Part3_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup73_8Part3Data : {_u : Unit // chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_8Part3 tracegroup73_8Part3 = true} := ⟨witnessgroup73_8Part2Data.1, by decide +kernel⟩
theorem witnessgroup73_8Part3 : chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_8Part3 tracegroup73_8Part3 = true := witnessgroup73_8Part3Data.2

theorem certgroup73_8Part3 : group73_8Part3.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup73_8Part3

def group73_8Part4 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group73_8Children.drop 43).take 37)

def packgroup73_8Part4_0 : List ℕ := [93633536078908229,21869504381270422,29233679984298819,14731534737193348,14581319207307458,3576196]

def tracegroup73_8Part4 : List ℕ := decR (unp9 (packgroup73_8Part4_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup73_8Part4Data : {_u : Unit // chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_8Part4 tracegroup73_8Part4 = true} := ⟨witnessgroup73_8Part3Data.1, by decide +kernel⟩
theorem witnessgroup73_8Part4 : chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_8Part4 tracegroup73_8Part4 = true := witnessgroup73_8Part4Data.2

theorem certgroup73_8Part4 : group73_8Part4.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup73_8Part4

def group73_8Part5 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group73_8Children.drop 80).take 1)

def packgroup73_8Part5_0 : List ℕ := [59513255234962176,22022157002546398,36676882688403851,58168297297981248,36075936538386240,72448172116522661,456397400291330,678112621063448350,36675391234039220,79584591191765863,231761365715908,22785280195665886,678110949544135979,317978874779732,15337389599246398,57560926353315722,36449964360465894,72448172965804037,526774109749327875,57560934584024258,29999175985346312,678107819360452812,678110958441852679,678108618255883013,678109516439870900,160282181738355269,59513075435446470,50876949335189758,29462986898565509,29466118281811776,29466118273019712,88237138647905088,43882984962570242,58310775779604482,450886256769026,530767373508574,36521935465587454,44188324626300389,108657862633286019,542712573060030526,678110998466536414,230229655945637,22097236098458590,16097397643007808,43882967391049536,151341546809650537,108657741705984015,58614592895779207,678107819360452806,158555434360588917,29393386513385681,151341571706286912,678108601948373302,50809761945382469,155052564756484,87861414556588798,86421254209449792,109785035123786120,605920780230718,358570334234878,160357326656184382,57560899333211719,15256773446612454,43732677972270912,43732677970483011,58160469550159683,109784911297959747,23311293447140163,57562491938734274,57562508246188230,50498976524599496,57560934415030956,36449711871575720,160282181829455431,43144875428235654,44415232482428943,22249091112247104,43732677978583872,43732678395082755,306938728453252,43133110024035454,151341547236931590,605920273938447,29466117931477246,44934994020446016,678112515914342208,86421221589188375,86473667208610950,154326098313702,230196449223646,15035195575444030,683603683273700160,36526593196294565,379678813311943,233295373311550,605920782000094,57618085408286974,29684565026289126,151344051528204586,43135482946978102,43135499254432038,151343994452115752,86870484476540950,58611371757778948,58611370911971332,160357359456663556,678336383787494598,678337949303074373,678343550913507077,302976694814804,86416492770074590,86416493287422344,158555451185805702,678107869493115270,678107819360471623,683668547005926151,678110959160212901,678713607988458055,36524318730191623,109784911208584227,678110959146947430,36449171606025803,21870342603233088,109784911306060608,29311131895263267,233295289233804,86880806412919774,678111733071608834,50876924598845191,533986439073445446,43882967721877054,36449166077946533,22396355837908800,109784911310484288,29311131895263267,29610293995045260,36974528117932330,59137401217628166,36670687146620934,58091588484544519,158150625417701,151341546898170622,151341548439288118,43732678647315759,29008402092196227,30525972334516032,754635939452736,57618817380440830,50884825161277254,36526599410733888,79583025677082432,151341546893737924,57560911325116726,57618036337195398,159681024181445094,317970721041794,527601259764478,36676182143804158,230954833262594,57560910035330014,57560893726915974,48771339211487432,43889213477541696,160282231779833859,29160908127535494,57863072139393026,93636813373756224,15182419440457750,43732677972270912,30066493156144709,116998807169213566,43882967565342532,15035195318814916,124212702787412734,50965530745559042,51104674952755207,14583562259871751,14961665521235522,678109392791820096,29083414774616647,158567248782166922,109784912328610870,911147658393612,109784911301647582,43133110219487235,158555436075399176,21924328839119057,678118116670074147,312409879245908,93630422023218142,678107819190583606,19926844264434439,14579787071029442,109784911389133632,57560895010584584,43133111591712774,678108618255827238,678109458514380212,41572372039411124,43732677975782885,79202605477902338,58614592895779215,43732677984703296,151341547236931587,57560895017662479,678107910240534728,678119690339371783,527224928710442410,109784911380325342,50728225546156040,156616617904418,679249797071793214,109034060667993524,21945577876292261,43882967381169984,57560894593873922,43883016806006984,173000535960527042,303748942058312,543413118378046,683673275320179934,1143592829587013,23305031371562974,19914989592969419,678109930675052352,86723366096011893,22096511706544131,678109401183486155,229470846171557,21871866914888254,22247525853222720,160282207318652931,14579672939182083,15035195494047552,526031005464578,531542139329278,531558446801662,526766264571600094,539499329261956,41561405276627710,57560893734841925,23311293430201830,57618817550309575,683746821950671686,678115721426043463,22560750843310855,160282181833159488,43732678395082755,310005228681220,21869494666943614,22097236109128512,109784911213043520,43133110405281800,29315828435890566,29159332002404160,57560909967046660,678112590394884296,678118793429422871,242825973231173,1143592826020414,58854759143842558,36449163453357888,678109384706162988,156616617933319,22261615238718430,58160469564453696,43732679002896387,305373212873860,79208891314921534,37213077979864911,93630422294673410,29461421383843318,109785035123785923,79207325804666761,683609097335012847,36449964294977095,21943889805413670,30525189491782464,528284781819076416,159681024181510174,317970721041794,679769548247736382,43883564308052759,158150625417701,22029201232469566,23311293701944128,58160494435940355,151343994452115747,21944664064327990,160357359444277252,86419640953405828,678411658994946440,678108569000843349,227848254484229,242825975997406,151341546894613054,44183546538707254,158555450842656580,57560911326001542,58310758957271430,57618817383997250,57560934499098438,36082891667349320,152671320880710,14816887265581822,109034059303056192,48775358142536256,22249091112201510,86875189177006091,57560934242562793,43133151490670984,93630413286411078,36676882691020817,29011376770182725,124212728539330563,79583792989943811,678109368151037760,678109475756152437,230212673410581,29094495346402270,30150248581177152,57567203945413634,50514597028888232,79582251157014722,36526593192755140,43883016806688967,159681024181510174,43882967635992457,14961665944148453,151344051528204580,22170172965323062,303734998480907,317978878335742,50955999806769214,306084644075523,16905591550]

def tracegroup73_8Part5 : List ℕ := decR (unp9 (packgroup73_8Part5_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup73_8Part5Data : {_u : Unit // chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_8Part5 tracegroup73_8Part5 = true} := ⟨witnessgroup73_8Part4Data.1, by decide +kernel⟩
theorem witnessgroup73_8Part5 : chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_8Part5 tracegroup73_8Part5 = true := witnessgroup73_8Part5Data.2

theorem certgroup73_8Part5 : group73_8Part5.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup73_8Part5

def group73_8Part6 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group73_8Children.drop 81).take 1)

def packgroup73_8Part6_0 : List ℕ := [4]

def tracegroup73_8Part6 : List ℕ := decR (unp9 (packgroup73_8Part6_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup73_8Part6Data : {_u : Unit // chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_8Part6 tracegroup73_8Part6 = true} := ⟨witnessgroup73_8Part5Data.1, by decide +kernel⟩
theorem witnessgroup73_8Part6 : chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_8Part6 tracegroup73_8Part6 = true := witnessgroup73_8Part6Data.2

theorem certgroup73_8Part6 : group73_8Part6.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup73_8Part6

def group73_8Part7 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group73_8Children.drop 82).take 1)

def packgroup73_8Part7_0 : List ℕ := [59513255234962176,58331094187973854,460302694945152,158150625437470,36529724226577150,58331094187825920,678110958384537408,678112621058120466,678110958441853364,231745058298629,14883340309504990,678112515928617792,307036573213463,460245276574270,87785487052776574,57560894579718146,151341539084974088,907339092683153,29466117933227134,58168394895946560,59513075437363008,43133110219487235,43133150981062950,151341646178746664,678107819360452822,678107835667907335,87104552897564277,58310759302373184,605921051621378,22261615238654206,43732677984777024,58160469974759427,43732679002896387,313168175862916,306938728471678,22097236098375742,22247525598418752,455548739613504,29466117931605982,29466117933281088,57560894155265856,57560942730608838,906556334893256,15035195324179198,109784911304291136,678568903619697796,58168451618888466,50879256853312320,59137351710593856,36451497710580583,57560893983526188,242825973230984,43133175871480798,158555452382853126,72893668734075286,529976624376012,51104674273500382,43882967549289289,29013733784826341,526774109749327875,36676964054006978,136913796427659271,29999175985410248,57560942730608844,43889212966782248,43889212966183486,151346342725484840,14733116547858838,678112483143840576,59374511015051340,29686872618786624,158150712103588,36525027678069502,86419722405740934,306874358544392,15346928440592350,607403914370880,151341539079758590,52166876592144593,159681024184098624,14635280156571655,58310759383733286,44188340767396997,109033586797013379,679241970773932044,683598130572221195,79202688280364468,29168074575876495,43133127892088840,57560893387177263,306981533712584,160357450400605150,173000535960528002,59513075449647944,50801062778622824,57560894067585508,43137121846100360,43135482946978095,43135499254432038,231721451698184,678123595977368542,58310758957282388,15035195324178242,50498976524599496,678111749456855724,527146733015204940,29164055975755970,79587722480302087,29323843376017538,87702515240129474,57572707718209344,151398729317155400,153486434304879,93630421345510366,29461421383861750,151353434516245251,678111724834640751,527146733015214156,36526593194496776,21943913763106949,678112564511241024,59374511015051340,43883563114782528,36375570206760768,43133102403849516,151341547831474671,43133111591713078,58160469974759720,678343550913507075,29158559854168148,86419640953405836,306874358544392,14896059953635390,58160494435940355,678108618009925440,43133266407289268,14670617552916774,58611370911971332,678109400852705088,159863837921877,678112531368911614,43883570758699783,58310824693138092,58318570063292638,65383016530121088,678107867777668131,50884825220537780,59137351706170176,57560909783102311,14656446808077800,678108692913389860,43732678654357940,233343708992644,86880806412919774,532340357004290,51104674272615646,57560934242470153,22257701447971304,57618818228054411,618484482506214,29162495649227518,79587722223820608,160282181823253444,835228315367427,158555451518540350,160282181828635024,1156]

def tracegroup73_8Part7 : List ℕ := decR (unp9 (packgroup73_8Part7_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup73_8Part7Data : {_u : Unit // chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_8Part7 tracegroup73_8Part7 = true} := ⟨witnessgroup73_8Part6Data.1, by decide +kernel⟩
theorem witnessgroup73_8Part7 : chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_8Part7 tracegroup73_8Part7 = true := witnessgroup73_8Part7Data.2

theorem certgroup73_8Part7 : group73_8Part7.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup73_8Part7

def group73_8Part8 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group73_8Children.drop 83).take 17)

def packgroup73_8Part8_0 : List ℕ := [22020542662800196,23311293701944128,43133142587765568,14670617552916774,158558730160767371,529276592259478,19915005396179710,23311293430183108,29312697404825566,605919589376062,678115654759204422,23305031369607755,44183546633456448,242825973231651,305324290614238,158555451518632702,159681024180530032,94605672238460736,151341548439287811,86875189177006095,109634622918801412,678713607996484416,136913788878207751,58310759472242710,79595614431646853,36222915785260996,57560911325116419,58310759302281222,907249382480521,159681024008903806,86416501864937475,23311293430238502,29311131898966848,678109433474654016,93630413192317461,79202589173987350,678108733682024749,29610211098822068,136913862837731724,109634622916147215,14635240586754055,155810085451778,151341547150366942,29312697404685615,58310824693138087,36535203531977575,678112500042971144,29321307743875506,41556627877331720,44183546368930468,678108659619004613,79583082153294058,151341548014614531,136913763641112591,527519311197438352,14588362755210628,94605672238460736,151341548014614531,308439698946063,109634622563314750,678722218332171072,678111701147597586,43791450452085511,136913796171279168,57948496680001933,136913796086344512,41559791015633105,380517960757924,37054954701823198,94755961649147712,242825973231651,678110949544174558,313257866860628,87786269810548510,29288465041176578,160282181824138375,36976711769377924,678108659619004612,529183091627444,230228465229022,23311293430257694,455548739613504,158555451348819934,159814915522966,529183082862814,151341546893876446,527601259819414,234843987761374,109634622563296222,1292316817664832,109634688382281502,58166733237663751,23305031368815078,51104674268080523,678108552775658790,305456701889972,678107802720393790,43133134337466452,678108602125302344,79202589083809349,116998807169194381,43882967565342532,678417056762185924,15721673900397803,14958682524942912,678107827276240704,43882967551907434,57567203945414308,50514686719884968,310013792962754,678107827689561310,678107835667925767,59513075351397810,79803903593818366,72456863389619333,29083415285053442,37252]

def tracegroup73_8Part8 : List ℕ := decR (unp9 (packgroup73_8Part8_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup73_8Part8Data : {_u : Unit // chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_8Part8 tracegroup73_8Part8 = true} := ⟨witnessgroup73_8Part7Data.1, by decide +kernel⟩
theorem witnessgroup73_8Part8 : chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_8Part8 tracegroup73_8Part8 = true := witnessgroup73_8Part8Data.2

theorem certgroup73_8Part8 : group73_8Part8.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup73_8Part8

def group73_8Part9 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group73_8Children.drop 100).take 62)

def packgroup73_8Part9_0 : List ℕ := [109785035123786112,22020575094579262,43882967381169984,58310760248948738,44709560031763081,79202744676975337,86728951398962127,94605672238460736,151341547067062275,86416478177015823,136913870991458513,678111766547281935,57565638429790295,679092462757693638,109785507372841554,109784911389225792,43133126712735752,678108569422915983,314065085811463,29243097022307902,29991348757859136,43732702686394371,151343994452115747,14580610512519478,22247525853222720,526031005464578,155818400275198,86416476888914686,23311293430201745,58310824693138087,14953986233008807,86950407810908354,14962441491265540,15035195494047552,678111741310380864,528286347690228503,678109433554327678,58310758965245004,14429373574386054,14439704018383680,23311293430183108,29312697404825566,605919589376062,678115654759204422,23305031369607755,44183546633456448,242825973231651,305324290614238,158555451518632702,159681024180530032,94605672238460736,151341548439287811,86875189177006095,109634622918801412,678713607996484416,136913788878207751,58310759472242710,79595614431646853,22019009408991172,160357326672098112,907812100233865,109784911215763006,93630437484834624,678110224964714806,160282181829455435,43732679002896387,310006065641476,159681024241590334,151341539253165888,79202589173987343,678108733682024749,29610211098822068,136913781300461964,109634622916147215,57560927630800903,683598097970703176,58854759143852468,22321194958826304,678107794568435520,154326098360741,21954097252409374,23311293701944128,160282207318652931,228590250670083,29087328220324414,30525972320231232,160357359456663556,94680850455705604,531559059830788,160131959335952158,36676882691923849,29684704143016332,678561818712164938,21871885001546514,160282207318653219,151343903239427907,678337949304834358,158558581870194437,43883001708853638,86419698029512900,150305974733197,14816887265581822,30143203767309120,29005922869917698,678345116429086178,50734617197572724,309222202005312,314065089489982,43791466680043582,136913796171279168,57948496680001933,43289702376385344,86416558425296742,22929307627926726,44183546633456448,238912184283171,305324290614238,34350576480831262,86416599698178724,678108659449135398,678118116670075508,904966198235717,678118883120522014,51639298532850450,43889278205832000,50725925757260645,151343994452115750,678411544842768689,51103190118078069,678713608668690439,65383008799262322,172561443]

def tracegroup73_8Part9 : List ℕ := decR (unp9 (packgroup73_8Part9_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup73_8Part9Data : {_u : Unit // chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_8Part9 tracegroup73_8Part9 = true} := ⟨witnessgroup73_8Part8Data.1, by decide +kernel⟩
theorem witnessgroup73_8Part9 : chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_8Part9 tracegroup73_8Part9 = true := witnessgroup73_8Part9Data.2

theorem certgroup73_8Part9 : group73_8Part9.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup73_8Part9

def group73_8Part10 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (group73_8Children.drop 162)

def packgroup73_8Part10_0 : List ℕ := [14957768203370688,19914981112894272,23311293430183108,22785280195665886,29685331392509959,30525972320231232,678114089252886336,29288497649099335,377339194442887,37054954701823198,678108642469392192,678118116670075988,86879917653922373,50801577151739908,22101932661986112,160282181831297856,43732679002896387,117073951924065220,1217172068969280,109634687447999230,58318588248864775,678109433552510784,50953700207031372,306084644075523,57560934497311486,172983267138281288,29761250401188886,59137351540724544,58310775696495651,58853193803439938,678726132807482023,93630389410826327,29684590500446806,65907523786]

def tracegroup73_8Part10 : List ℕ := decR (unp9 (packgroup73_8Part10_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup73_8Part10Data : {_u : Unit // chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_8Part10 tracegroup73_8Part10 = true} := ⟨witnessgroup73_8Part9Data.1, by decide +kernel⟩
theorem witnessgroup73_8Part10 : chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_8Part10 tracegroup73_8Part10 = true := witnessgroup73_8Part10Data.2

theorem certgroup73_8Part10 : group73_8Part10.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup73_8Part10

theorem group73_8Tail9 : (group73_8Children.drop 100).all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := check_next group73_8Children (sJ 33554400 11803808 positives73 21750592 bounds73) 100 62 certgroup73_8Part9 certgroup73_8Part10

theorem group73_8Tail8 : (group73_8Children.drop 83).all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := check_next group73_8Children (sJ 33554400 11803808 positives73 21750592 bounds73) 83 17 certgroup73_8Part8 group73_8Tail9

theorem group73_8Tail7 : (group73_8Children.drop 82).all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := check_next group73_8Children (sJ 33554400 11803808 positives73 21750592 bounds73) 82 1 certgroup73_8Part7 group73_8Tail8

theorem group73_8Tail6 : (group73_8Children.drop 81).all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := check_next group73_8Children (sJ 33554400 11803808 positives73 21750592 bounds73) 81 1 certgroup73_8Part6 group73_8Tail7

theorem group73_8Tail5 : (group73_8Children.drop 80).all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := check_next group73_8Children (sJ 33554400 11803808 positives73 21750592 bounds73) 80 1 certgroup73_8Part5 group73_8Tail6

theorem group73_8Tail4 : (group73_8Children.drop 43).all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := check_next group73_8Children (sJ 33554400 11803808 positives73 21750592 bounds73) 43 37 certgroup73_8Part4 group73_8Tail5

theorem group73_8Tail3 : (group73_8Children.drop 42).all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := check_next group73_8Children (sJ 33554400 11803808 positives73 21750592 bounds73) 42 1 certgroup73_8Part3 group73_8Tail4

theorem group73_8Tail2 : (group73_8Children.drop 41).all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := check_next group73_8Children (sJ 33554400 11803808 positives73 21750592 bounds73) 41 1 certgroup73_8Part2 group73_8Tail3

theorem group73_8Tail1 : (group73_8Children.drop 40).all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := check_next group73_8Children (sJ 33554400 11803808 positives73 21750592 bounds73) 40 1 certgroup73_8Part1 group73_8Tail2

theorem group73_8Tail0 : group73_8Children.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := check_first group73_8Children (sJ 33554400 11803808 positives73 21750592 bounds73) 40 certgroup73_8Part0 group73_8Tail1

theorem checkedgroup73_8 : group73_8.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := exN_ok 1 group73_8 group73_8Tail0

def group73_9 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 9 1 [992,31744,1015808,32505856,1082400,2164800,4329600,8659200] 12]

def group73_9Children : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := exN 33554400 11803808 positives73 21750592 bounds73 1 group73_9

def group73_9Part0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (group73_9Children.take 20)

def packgroup73_9Part0_0 : List ℕ := [353936067701419493,29288497485385733,22149721980408196,389552329549320485,29165678482490406,15188730379960708,87506842604921858,34344737431885056,36825720992207332,263006874833284,14587131754709328,911529610467936,15386690681524280,79202963730567365,25699528470860943,29719751836073472,87327626996257924,494707085402124,3606976432991573,32687998262581296,86755394277108876,3907983505605216,18260218733424632,530776095073152,683670128664444344,36975978131338002,234073117191460,396767436674089008,353482476554982340,43791410027160578,346270520324985130,403983693148428290,310005552550572,15331493603396791,29164087977583200,50954499944266756,25248659986654464,389587945322447147,353482557275603138,153437694315362,51442842538747057,346269436179185955,29760487856455683,79581084663656842,3607339276910595,396767497665614262,159703058368716,36374021141041585,346304570583417123,86910380491120704,903702023719884,382377967525934257,32462555857908579,50956802860276224,90699744245355459,353519249014278346,33063750869630988,86760090995429833,227864400040902,389587945322447184,353519249014278347,18635959035196428,489223791987913,389552746237001329,82960192965132291,76271952665751940,47491542449316876,346269737567191008,29760484761211392,159699075384480,54705808564872241,29085322828120320,388]

def tracegroup73_9Part0 : List ℕ := decR (unp9 (packgroup73_9Part0_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup73_9Part0Data : {_u : Unit // chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_9Part0 tracegroup73_9Part0 = true} := ⟨witnessgroup73_8Part10Data.1, by decide +kernel⟩
theorem witnessgroup73_9Part0 : chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_9Part0 tracegroup73_9Part0 = true := witnessgroup73_9Part0Data.2

theorem certgroup73_9Part0 : group73_9Part0.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup73_9Part0

def group73_9Part1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group73_9Children.drop 20).take 12)

def packgroup73_9Part1_0 : List ℕ := [193386104525280,72143287531850257,72482589254730336,227016663755718,57976522068280561,353482883213681672,36409978931484675,36073033979503296,190210487980519,678109930927221265,43587117719655850,346269371501011970,83411061452015619,353521597320364226,3983095647359808,18034764874066995,360697166728063584,83411061452015619,353521597323018434,54330068526879552,152674630664448,683595317709785524,403984495939757482,86907249586373093,382341581099883650,18034768522690564,227848764068448,389553112306649138,18335742461434944,1135765250776970,86983177309212721,305715842343938,50797903028991600,353482907676217732,263006874843077,14587131754709334,36371640422619744,4057845259590240,43942073579119390,3983103828394662,63208629027136565,382377967525887558,266921047725024,43438760315809392,61769048609844192,36525109908886472,191775959286156,32838299638871573,136914138201305292,266924483177768,152295360233808,58168286847857713,86983960066974728,151341962395373570,22020150763515567,153078118056000,58354593908392272,86944846644587402,70412626367612932,65383008289680680,15333050967948773,158990076150156,57863087333957526,80033926691244096,58354593908500322,65228030399325097,190993081218918,36600253856041201,375463863681173088,51113290807895042,15183552383816165,25699532289371429,63208629026790912,382377967525887558,25699532714086368,61393325482063926,65228030906655751,50499297239658342,190993113907687,51639297884356945,188649383726688,40277650744304649,58310759555417475,382342862841648192,37213078021374632,267703719690636,65228030829905142,14732745555079014,379678471382210]

def tracegroup73_9Part1 : List ℕ := decR (unp9 (packgroup73_9Part1_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup73_9Part1Data : {_u : Unit // chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_9Part1 tracegroup73_9Part1 = true} := ⟨witnessgroup73_9Part0Data.1, by decide +kernel⟩
theorem witnessgroup73_9Part1 : chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_9Part1 tracegroup73_9Part1 = true := witnessgroup73_9Part1Data.2

theorem certgroup73_9Part1 : group73_9Part1.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup73_9Part1

def group73_9Part2 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group73_9Children.drop 32).take 1)

def packgroup73_9Part2_0 : List ℕ := [469644579919753,79202597833941982,151341572626016847,22019841269637711,43133209331171627,86416494484469766,87786269810583950,533983339550362082,678117268682496766,94380237910095269,36304340193589251,605089278572548,526954892640515377,44184150089801758,455630616621888,86416493024804638,50953292178306246,43791413592683526,342848209158727,58846931611877616,109784911556236230,29312747517818886,403984467237187392,32612853509959488,14616440793506592,32913420010412640,360699551164095456,4057836851506183,44184150089801758,457114255192896,29233704777284350,678150039365922624,346269786489548363,32462971358625795,367912232156980228,21871915835046916,4057844919860736,340499982293040,152254592483763,43883570794954993,151918300891968,108657740333765620,346270536632508096,43883571134694340,108657740171059008,29233770935943750,18110300067901248,3682129844142144,50873031299488178,403983693150639936,79202614727633381,29468531261215119,346269753874640456,304150366127139,18109966144537011,353482858752528386,229373067784230,389552329549385330,108657740426775360,360697957894389320,14616437060348932,32462551778351712,36224530116991968,79202657960939522,50954523891794607,346269786489553152,29193735461898243,32688002244321888,25398953298128170,367911853514735627,14616437060348932,25323800736324192,29196083225240064,346271743555200002,529927581012966,40052208006209086,79620557154877731,32838287795753472,533980543000749216,1131851462695678,229368501697968,14584155815117238,61393317316835333,342848210043076,456160553828593,32918536392229488,14920929160653312,469644579919680,79202614141395934,678109458514379150,408224625923968331,109784911549612035,751484169916807,613730860111923,21793624770936439,389553943985906690,151871701750948,50499276347925744,51629122033091143,32537696271404544,29347938151524960,151855527875522,526769443760625886,57560910553626631,229366385326095,108808030337460190,21793640926371648,407585161393329984,530672229553029172,396776058560586718,396767839776224452,108657740418785161,22019376163004928,108657743980700736,58854759147528073,101969857780365324,304518525106180,18680131433135230,51640863398208096,43733273234964771,530672600461349568,678116469617224898,151341571521184325,174935408669079576,3606997158808712,58843017822929136,109784915112927840,346276986609992068,22097236106750979,389587949102499843,310379774718732,346530004833042865,29118594366314499,367918078758322564,457114252815363,87177749011227703,338151631039492,4133376978518449,367916961321861886,32913420010859523,397107899456745418,21872725005238470,389818076112649728,29008661233171968,3832463679630340,32988610894510135,21793599720548938,367916600599372802,18109967135422467,32913428588812896,14581611687781536,57618821370995714,57618140955476646,108657741019428870,109033463903035200,101969857780372422,43882968485246982,678108642468425668,678109384706164148,43882967554561355,375133637355540963,353482862955430612,136970925338811268,32462653868016294,389552745812714503,29193735461935107,233299107685344,18564283277089110,537803354078880,534016933288575697,1131851462695678,21871055871212976,346275637295611968,72482588951150980,399536658435]

def tracegroup73_9Part2 : List ℕ := decR (unp9 (packgroup73_9Part2_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup73_9Part2Data : {_u : Unit // chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_9Part2 tracegroup73_9Part2 = true} := ⟨witnessgroup73_9Part1Data.1, by decide +kernel⟩
theorem witnessgroup73_9Part2 : chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_9Part2 tracegroup73_9Part2 = true := witnessgroup73_9Part2Data.2

theorem certgroup73_9Part2 : group73_9Part2.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup73_9Part2

def group73_9Part3 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group73_9Children.drop 33).take 9)

def packgroup73_9Part3_0 : List ℕ := [58321783903802213,683670462457619712,108657744235537834,47040661572231556,456160558256640,342848209158768,58846931611877616,58014999154856832,360697954430564364,14587914474012676,32913419925477984,3757645084077962,903742794547248,43133509244428318,109784912062353807,263006914609443,152295360233808,534021629835313393,346305357205789438,109033468144409088,29167952270413832,227906604565640,263006914609494,367911914501357622,151341970549957636,25248663802506543,304150366131264,15372580616700339,683668880633226242,3682215881146951,29798024817457201,86909597692526788,414861929353920,46890372111925491,456160558257120,342848209158768,58843017822929136,3757266608136972,27164826677027806,43133142876885792,15187100276920719,342848124223683,18110275603090614,346277271503873088,18485645077965312,58321783903795212,109784915282797824,346304570583417123,353482480112080899,57618821878405728,18109937222074374,58619288168502336,151341929779617800,3606976942599471,86870850927133008,396804190002766852,187865946418762,87171072385923126,678149256269261764,25249026646012340,526918543024329792,32988610209309706,21793599720548938,25474151959091808,190993113907976,3832412847538513,87171072385923127,14654849273027524,25323862463470176,14731600309475136,32913428588813184,353519249005528224,108657740335535042,188645313987456,86909597692526836,3555538569604]

def tracegroup73_9Part3 : List ℕ := decR (unp9 (packgroup73_9Part3_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup73_9Part3Data : {_u : Unit // chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_9Part3 tracegroup73_9Part3 = true} := ⟨witnessgroup73_9Part2Data.1, by decide +kernel⟩
theorem witnessgroup73_9Part3 : chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_9Part3 tracegroup73_9Part3 = true := witnessgroup73_9Part3Data.2

theorem certgroup73_9Part3 : group73_9Part3.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup73_9Part3

def group73_9Part4 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group73_9Children.drop 42).take 22)

def packgroup73_9Part4_0 : List ℕ := [43641136247602656,264572390412676,303804300312626,14586308230939059,678144563793124224,3983103827511372,360697178794706261,44115103815155716,339717224107303,18185045456839731,1663344039007104,41558633185959986,46965488020918756,346269371584675306,83411077759469571,353521597322133698,54705792265933632,36224530116992256,14958900899500034,25398953807736107,353484058324898496,678114447666785284,403984100190193740,264572390863878,303804300312626,14586308230939059,678144563793124224,403984100191078476,29160100784729379,14769090455114163,37252]

def tracegroup73_9Part4 : List ℕ := decR (unp9 (packgroup73_9Part4_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup73_9Part4Data : {_u : Unit // chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_9Part4 tracegroup73_9Part4 = true} := ⟨witnessgroup73_9Part3Data.1, by decide +kernel⟩
theorem witnessgroup73_9Part4 : chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_9Part4 tracegroup73_9Part4 = true := witnessgroup73_9Part4Data.2

theorem certgroup73_9Part4 : group73_9Part4.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup73_9Part4

def group73_9Part5 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group73_9Children.drop 64).take 1)

def packgroup73_9Part5_0 : List ℕ := [87186683553647497,534288592677058568,93630421522392862,234069382794742,678110949544174558,678109417163626580,93630372421349973,911196400085192,678108650538149086,15332692464932276,367913060481762052,678110967300674405,43814138199220811,50953431087125472,346270569247752198,43896322841352194,678150039365922624,367912207695386036,18034755963033604,86474421260278368,32688413759324168,58843017785793600,4208171627427846,263006874936286,389592641869185360,188644840538306,54104268024539383,678148473378673248,58171411596977573,227906604569856,263006914609494,353484122921680950,151341970549976068,25248663802506543,304150366131264,15372580616700339,683668880633226242,47416458682368583,18110283760447296,43743673520783424,28860720054299328,529993537173511,389553161228578229,304150366127139,18109966148075959,79202621785363394,29046576659457039,55984802171295747,537844122685634,389553120459077425,48771689137431556,47341219834478598,389551971333833142,173040474017562822,468194986894472,29015299387054654,39676456111656968,303768391071750,4136532466019762,375311225870567857,456404869748738,54179421531420726,46965504073554816,29156228398541187,29315828451824448,86416558002542400,93630422882138118,15033629804138902,678107835667906758,371666375927858805,353482912391823795,87506841881642112,375128945650082592,678108210064405637,610618343115178,36977575660297438,407885756688470316,403981295729246648,86416859516866951,18560789656289288,21870676645092960,389552810912907563,396766233491102784,346269371254797120,563586123486051,29213743772768304,43133143004264451,678115615532857352,678112646791496261,678107818856192076,346280484006808327,958899186344640,43732678771999056,90624957245042882,43133184112250888,678143777089389318,396766233491098181,25699532462309379,353482475698133046,51023304742427522,537844123100167,263789591003857,457120528700022,57560926423154882,36526593197786312,14888036865954624,905065476194596,605952204218590,43133109876432094,353519709604338054,109785510844586932,1135771543931712,375163289233477681,396767839776215237,109033464157839241,21944255876384352,109033467719754816,93630422028607369,22547436667877398,18680155894296964,51640863395563008,43733273234964771,530672600461349376,831337525177538,678125161490209342,678112516246930860,3757286654431308,58846931611877618,109784915112937344,360704778189668740,22097236106750979,90624957281207427,367911915181756424,25401664415480836,29158901850669120,25774746347824132,906498580529952,39977072133046515,32688001989505164,155434885743027,25248659986752478,25249075868270930,367911849100843012,353523982666867492,18337283515828420,109033464157839242,93630454643413897,87178073294942696,22472259716580486,1143592826047780,86875189684918846,564767909646723,18114197546230705,532430112582720,375128105391628318,389553161228578178,32988577286063139,389818076079039648,51023304746394628,564368974285632,43883570794954996,50911350683351047,25699528470846336,304101411061824,389552802850308529,451588]

def tracegroup73_9Part5 : List ℕ := decR (unp9 (packgroup73_9Part5_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup73_9Part5Data : {_u : Unit // chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_9Part5 tracegroup73_9Part5 = true} := ⟨witnessgroup73_9Part4Data.1, by decide +kernel⟩
theorem witnessgroup73_9Part5 : chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_9Part5 tracegroup73_9Part5 = true := witnessgroup73_9Part5Data.2

theorem certgroup73_9Part5 : group73_9Part5.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup73_9Part5

def group73_9Part6 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group73_9Children.drop 65).take 16)

def packgroup73_9Part6_0 : List ℕ := [61618759718425444,455980878618632,48771729950737010,389553128616757254,79203004496068612,25849859202220815,303834110169600,14587914474040370,534171136575804096,490010623157374,79202662254969267,33063754992059151,227906604569088,389553128655225168,18335734307707968,353485655374257312,4057837105900224,607844045824030,22785280235274488,25399332449556483,310005081838656,151341970549976115,264576379677999,367911853514735670,151957527372576,457120529141812,58353031868194846,267703344585600,28860720522375606,267703421580679,303804300312630,14586308234478007,36222916383350666,136914130047965187,18410524451988495,18109900871387881,3682129844141952,43942073579119390,3983103828394662,109634625702687797,382377963624192841,54480374357267424,230131047661536,14733458500590198,488441372208192,136971720544813832,360698018797837064,29686521324008452,32838312212799168,382378745953829952,22096861027375106,51640863357510336,32538124644581764,3832406603541506,29093696343909174,367911914629202500,32462572423256066,72823167793023946,36750918570836162,14620350174741897,389555126868663360,353484432421797890,564368974359360,68607179214677048,29535873621295880,136913755659024393,530822556338062095,29761674228736990,408036001506698112,343314726]

def tracegroup73_9Part6 : List ℕ := decR (unp9 (packgroup73_9Part6_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup73_9Part6Data : {_u : Unit // chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_9Part6 tracegroup73_9Part6 = true} := ⟨witnessgroup73_9Part5Data.1, by decide +kernel⟩
theorem witnessgroup73_9Part6 : chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_9Part6 tracegroup73_9Part6 = true := witnessgroup73_9Part6Data.2

theorem certgroup73_9Part6 : group73_9Part6.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup73_9Part6

def group73_9Part7 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group73_9Children.drop 81).take 6)

def packgroup73_9Part7_0 : List ℕ := [303742648921993,86416509925843006,43133110132838797,1294665078528200,44709559946846974,400939498838384448,44223467864122370,86983959938236803,87510755638324228,72180859906645248,136971720544817952,310013747823558,417210118668627,21793599720548784,39676464130448352,404016519536087424,18560786020448267,29384764541692512,189427685921568,341283086190003,678144559549944536,396767815354811147,79586922987316226,18486048265814019,21870701101310978,389592641869185323,80217805717260491,678146161753761024,526877399533060532,192562493184574,678108585537470070,44186858392191749,155002778063239,43740570348317758,29475511026821952,44222685170490432,346268580250171395,360698018798726208,40052204261979276,43732681957089792,43133484824690882,25699532969309190,263006790359094,136971720544813832,40052541964742415,44153018857488780,86759308280955463,389552032104616997,602740493062057,15261462009474678,50499284501224608,188644840538791,50962995154059603,188649383726688,47491546534142985,58310759553648099,382342789458105408,1143599073067688,25549247894722611,14733528397798464,194]

def tracegroup73_9Part7 : List ℕ := decR (unp9 (packgroup73_9Part7_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup73_9Part7Data : {_u : Unit // chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_9Part7 tracegroup73_9Part7 = true} := ⟨witnessgroup73_9Part6Data.1, by decide +kernel⟩
theorem witnessgroup73_9Part7 : chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_9Part7 tracegroup73_9Part7 = true := witnessgroup73_9Part7Data.2

theorem certgroup73_9Part7 : group73_9Part7.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup73_9Part7

def group73_9Part8 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group73_9Children.drop 87).take 41)

def packgroup73_9Part8_0 : List ℕ := [526766263982235529,151341546978644167,678110965851599256,58310759300586247,43732677966907586,1142027313076804,151399103712861982,32913424428798159,43941797958063264,3983128292234208,14958566486111285,353484465037194436,54179762717666112,676739039685600,29536231833281425,32913424688855049,360696755007258819,21872725005243268,346271743276089408,21794141679709248,45103270297982784,43738972559198411,16095832135510848,32462576324504640,303834110169792,22102364801222064,3606972616267584,360698018834940534,4132998246151308,382377964315097139,29118594366314499,61769048609816064,227849037435848,32612854188930096,18410513075708064,29721313624279104,21873832140079975,15259105332467720,29614894907181120,32537708805390732,678108602504873088,40052204176951879,90173722898497932,4136540619764748,61844543297225139,303792935424968,25474103146902577,18410512396221504,51256582361630784,51139915367131968,3682216731170784,389553144922092054,43738956639747076,58354593908392565,86947219372944266,382340040043253764,360698311906882562,58369490343078720,58327186684064832,339717231130182,360698010685636853,389553935836189067,191780244965580,3607388199318582,389590294212514230,367916563394685704,382339240978526698,72893927791457282,191775915068067,14587922627785783,382342804961330089,22249091114865509,683668913248609344,607860353212999,389553144920322293,21869528254987396,389853695884400931,389556699946500291,21873507593841416,32838307962459269,36297327524830368,79730959085356425,527143627555080196,603531445175331,72895183842705942,80112724183941410,86719416294777603,396767839775772674,58396110093877452,65232731275075778,58321530031574886,21873463266194496,14656430755418981,86909597605822668,357617434661130628,4009156]

def tracegroup73_9Part8 : List ℕ := decR (unp9 (packgroup73_9Part8_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup73_9Part8Data : {_u : Unit // chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_9Part8 tracegroup73_9Part8 = true} := ⟨witnessgroup73_9Part7Data.1, by decide +kernel⟩
theorem witnessgroup73_9Part8 : chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_9Part8 tracegroup73_9Part8 = true := witnessgroup73_9Part8Data.2

theorem certgroup73_9Part8 : group73_9Part8.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup73_9Part8

def group73_9Part9 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (group73_9Children.drop 128)

def packgroup73_9Part9_0 : List ℕ := [534436156992946464,29761266879481630,18485636924238624,65232726946966441,808634151890790,72443116382921905,360697561768406020,382341255460835330,75821070925463616,4057844919893283,77626489539447030,18109950134823946,32913428164139904,70412993883040330,396802623744535402,389558274130318181,58315072116130658,65232726946966441,159703483051878,14620350298521844,14958566485641410,375463863681173088,51113290807941122,25699528471726466,396767433063928896,527756419975265284,3983103787752008,25624420581602357,397103202951594048,51136784335973184,43962882316669536,194148780540201,18335338935110311,36222916383350666,346309267135463715,76271955804721547,54179762717666112,3682129844142048,403984043074429726,58319768656576753,681073008331008,109634650588127998,109785511020704744,25699557090301061,58444631346553920,389552794825790309,516388]

def tracegroup73_9Part9 : List ℕ := decR (unp9 (packgroup73_9Part9_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup73_9Part9Data : {_u : Unit // chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_9Part9 tracegroup73_9Part9 = true} := ⟨witnessgroup73_9Part8Data.1, by decide +kernel⟩
theorem witnessgroup73_9Part9 : chkJobsTN 33554400 11803808 positives73 21750592 bounds73 true group73_9Part9 tracegroup73_9Part9 = true := witnessgroup73_9Part9Data.2

theorem certgroup73_9Part9 : group73_9Part9.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup73_9Part9

theorem group73_9Tail8 : (group73_9Children.drop 87).all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := check_next group73_9Children (sJ 33554400 11803808 positives73 21750592 bounds73) 87 41 certgroup73_9Part8 certgroup73_9Part9

theorem group73_9Tail7 : (group73_9Children.drop 81).all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := check_next group73_9Children (sJ 33554400 11803808 positives73 21750592 bounds73) 81 6 certgroup73_9Part7 group73_9Tail8

theorem group73_9Tail6 : (group73_9Children.drop 65).all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := check_next group73_9Children (sJ 33554400 11803808 positives73 21750592 bounds73) 65 16 certgroup73_9Part6 group73_9Tail7

theorem group73_9Tail5 : (group73_9Children.drop 64).all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := check_next group73_9Children (sJ 33554400 11803808 positives73 21750592 bounds73) 64 1 certgroup73_9Part5 group73_9Tail6

theorem group73_9Tail4 : (group73_9Children.drop 42).all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := check_next group73_9Children (sJ 33554400 11803808 positives73 21750592 bounds73) 42 22 certgroup73_9Part4 group73_9Tail5

theorem group73_9Tail3 : (group73_9Children.drop 33).all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := check_next group73_9Children (sJ 33554400 11803808 positives73 21750592 bounds73) 33 9 certgroup73_9Part3 group73_9Tail4

theorem group73_9Tail2 : (group73_9Children.drop 32).all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := check_next group73_9Children (sJ 33554400 11803808 positives73 21750592 bounds73) 32 1 certgroup73_9Part2 group73_9Tail3

theorem group73_9Tail1 : (group73_9Children.drop 20).all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := check_next group73_9Children (sJ 33554400 11803808 positives73 21750592 bounds73) 20 12 certgroup73_9Part1 group73_9Tail2

theorem group73_9Tail0 : group73_9Children.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := check_first group73_9Children (sJ 33554400 11803808 positives73 21750592 bounds73) 20 certgroup73_9Part0 group73_9Tail1

theorem checkedgroup73_9 : group73_9.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := exN_ok 1 group73_9 group73_9Tail0

def group73_10 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 9 2 [992,31744,1015808,32505856,1082400,2164800,4329600,8659200] 12]

set_option maxHeartbeats 0 in
noncomputable def checkedgroup73_10Data : {_u : Unit // group73_10.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true} := ⟨witnessgroup73_9Part9Data.1, by decide +kernel⟩
theorem checkedgroup73_10 : group73_10.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := checkedgroup73_10Data.2

set_option maxHeartbeats 0 in
theorem jobs_eq73 : frontierJobs73 = group73_0 ++ (group73_1 ++ (group73_2 ++ (group73_3 ++ (group73_4 ++ (group73_5 ++ (group73_6 ++ (group73_7 ++ (group73_8 ++ (group73_9 ++ (group73_10)))))))))) := eq_of_jobsEq (by decide +kernel)

theorem check73 : frontierJobs73.all (sJ 33554400 11803808 positives73 21750592 bounds73) = true := by
  rw [jobs_eq73]

  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨checkedgroup73_0, checkedgroup73_1, checkedgroup73_2, checkedgroup73_3, checkedgroup73_4, checkedgroup73_5, checkedgroup73_6, checkedgroup73_7, checkedgroup73_8, checkedgroup73_9, checkedgroup73_10⟩

set_option maxHeartbeats 0 in
theorem rf73 : RF mm TT true [(33554400,10)] base.toFinset :=
  rf_entry_lit ([(16236000,9),(29224800,8),(15153600,8),(31359904,7),(31388672,7),(31488960,7),(372064,6),(23091904,5),(12988800,5),(337920,3),(295200,3),(6291648,3)] : List (ℕ × ℕ)) [16236000,29224800,15153600,31359904,31388672,31488960,372064,23091904,12988800,337920,295200,6291648] 33554400 10 0 11803808 21750592 positives73 bounds73 inputs73

    (rf_append rf71 (rf_append rf72 (rf_append rf67 (rf_append rf61 (rf_append rf62 (rf_append rf59 (rf_append rf27 (rf_append rf36 (rf_append rf53 (rf_append rf6 (rf_append rf3 rf8))))))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check73

def positives74 : List ℕ := [1,5,7,10,11,12,18,20,21,23]

def bounds74 : List (ℕ × ℕ) := [(16236000,9),(14070797,7),(14057888,6),(7340263,6),(14680526,6),(371723,6),(99,3),(198,3),(327690,3)]

def inputs74 : List ℕ := [15,480,15360,491520,15728640,1082401,2164802,4329604,8659208,0,16236015]

def frontierJobs74 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives74 4432205 16236015 bounds74 inputs74 10).filter fun j => !(skipJ 16236015 11803810 positives74 4432205 bounds74 j)

def group74_0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 9 1 [480,15360,491520,15728640,1082401,2164802,4329604] 9, rootJob 9 2 [480,15360,491520,15728640,1082401,2164802,4329604] 9, rootJob 9 3 [480,15360,491520,15728640,1082401,2164802,4329604] 9, rootJob 9 1 [480,15360,491520,15728640,1082401,2164802,8659208] 9, rootJob 9 2 [480,15360,491520,15728640,1082401,2164802,8659208] 9, rootJob 9 3 [480,15360,491520,15728640,1082401,2164802,8659208] 9]

set_option maxHeartbeats 0 in
noncomputable def checkedgroup74_0Data : {_u : Unit // group74_0.all (sJ 16236015 11803810 positives74 4432205 bounds74) = true} := ⟨checkedgroup73_10Data.1, by decide +kernel⟩
theorem checkedgroup74_0 : group74_0.all (sJ 16236015 11803810 positives74 4432205 bounds74) = true := checkedgroup74_0Data.2

def group74_1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 9 1 [480,15360,491520,15728640,1082401,4329604,8659208] 9, rootJob 9 2 [480,15360,491520,15728640,1082401,4329604,8659208] 9, rootJob 9 3 [480,15360,491520,15728640,1082401,4329604,8659208] 9, rootJob 9 1 [480,15360,491520,15728640,2164802,4329604,8659208] 9]

set_option maxHeartbeats 0 in
noncomputable def checkedgroup74_1Data : {_u : Unit // group74_1.all (sJ 16236015 11803810 positives74 4432205 bounds74) = true} := ⟨checkedgroup74_0Data.1, by decide +kernel⟩
theorem checkedgroup74_1 : group74_1.all (sJ 16236015 11803810 positives74 4432205 bounds74) = true := checkedgroup74_1Data.2

def group74_2 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 9 2 [480,15360,491520,15728640,2164802,4329604,8659208] 9, rootJob 9 3 [480,15360,491520,15728640,2164802,4329604,8659208] 9, rootJob 9 1 [480,15360,491520,15728640,1082401,2164802,4329604,8659208] 9]

set_option maxHeartbeats 0 in
noncomputable def checkedgroup74_2Data : {_u : Unit // group74_2.all (sJ 16236015 11803810 positives74 4432205 bounds74) = true} := ⟨checkedgroup74_1Data.1, by decide +kernel⟩
theorem checkedgroup74_2 : group74_2.all (sJ 16236015 11803810 positives74 4432205 bounds74) = true := checkedgroup74_2Data.2

def group74_3 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 9 2 [480,15360,491520,15728640,1082401,2164802,4329604,8659208] 9]

set_option maxHeartbeats 0 in
noncomputable def checkedgroup74_3Data : {_u : Unit // group74_3.all (sJ 16236015 11803810 positives74 4432205 bounds74) = true} := ⟨checkedgroup74_2Data.1, by decide +kernel⟩
theorem checkedgroup74_3 : group74_3.all (sJ 16236015 11803810 positives74 4432205 bounds74) = true := checkedgroup74_3Data.2

set_option maxHeartbeats 0 in
theorem jobs_eq74 : frontierJobs74 = group74_0 ++ (group74_1 ++ (group74_2 ++ (group74_3))) := eq_of_jobsEq (by decide +kernel)

theorem check74 : frontierJobs74.all (sJ 16236015 11803810 positives74 4432205 bounds74) = true := by
  rw [jobs_eq74]

  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨checkedgroup74_0, checkedgroup74_1, checkedgroup74_2, checkedgroup74_3⟩

set_option maxHeartbeats 0 in
theorem rf74 : RF mm TT true [(16236015,10)] base.toFinset :=
  rf_entry_lit ([(16236000,9),(14070797,7),(14057888,6),(7340263,6),(14680526,6),(371723,6),(99,3),(198,3),(327690,3)] : List (ℕ × ℕ)) [16236000,14070797,14057888,7340263,14680526,371723,99,198,327690] 16236015 10 0 11803810 4432205 positives74 bounds74 inputs74

    (rf_append rf71 (rf_append rf65 (rf_append rf42 (rf_append rf29 (rf_append rf30 (rf_append rf26 (rf_append rf0 (rf_append rf1 rf2)))))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check74

def positives75 : List ℕ := [1,7,11,12,18,21,23]

def bounds75 : List (ℕ × ℕ) := [(32471040,7),(14680526,6),(23254,5),(6297798,5),(31488960,7),(327690,3),(28114970,5)]

def inputs75 : List ℕ := [30,960,30720,983040,31457280,2164802,4329604,8659208,17318416,0,32472030]

def frontierJobs75 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives75 21717852 32472030 bounds75 inputs75 9).filter fun j => !(skipJ 32472030 10754178 positives75 21717852 bounds75 j)

set_option maxHeartbeats 0 in
noncomputable def check75Data : {_u : Unit // frontierJobs75.all (sJ 32472030 10754178 positives75 21717852 bounds75) = true} := ⟨checkedgroup74_3Data.1, by decide +kernel⟩
theorem check75 : frontierJobs75.all (sJ 32472030 10754178 positives75 21717852 bounds75) = true := check75Data.2

set_option maxHeartbeats 0 in
theorem rf75 : RF mm TT true [(32472030,9)] base.toFinset :=
  rf_entry_lit ([(32471040,7),(14680526,6),(23254,5),(6297798,5),(31488960,7),(327690,3),(28114970,5)] : List (ℕ × ℕ)) [32471040,14680526,23254,6297798,31488960,327690,28114970] 32472030 9 0 10754178 21717852 positives75 bounds75 inputs75

    (rf_append rf63 (rf_append rf30 (rf_append rf25 (rf_append rf38 (rf_append rf59 (rf_append rf2 rf41)))))) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check75

def positives76 : List ℕ := [1,5,7,10,11,12,18,20,21,23]

def bounds76 : List (ℕ × ℕ) := [(16236015,10),(33554400,10),(32472030,9),(32538592,8),(29223963,8),(28340091,7),(372075,7),(7347431,7),(31359904,7),(31388672,7),(99,3),(327690,3),(198,3),(24118007,7),(23254,5)]

def inputs76 : List ℕ := [31,992,31744,1015808,32505856,1082401,2164802,4329604,8659208,17318416,0,33554431]

def frontierJobs76 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (jobs0N positives76 21750621 33554431 bounds76 inputs76 11).filter fun j => !(skipJ 33554431 11803810 positives76 21750621 bounds76 j)

def group76_0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 10 1 [992,31744,1015808,32505856,1082401,2164802,4329604,8659208] 15]

def group76_0Children : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := exN 33554431 11803810 positives76 21750621 bounds76 1 group76_0

def group76_0Part0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (group76_0Children.take 12)

def packgroup76_0Part0_0 : List ℕ := [101408661891109349,50885]

def tracegroup76_0Part0 : List ℕ := decR (unp9 (packgroup76_0Part0_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup76_0Part0Data : {_u : Unit // chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part0 tracegroup76_0Part0 = true} := ⟨check75Data.1, by decide +kernel⟩
theorem witnessgroup76_0Part0 : chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part0 tracegroup76_0Part0 = true := witnessgroup76_0Part0Data.2

theorem certgroup76_0Part0 : group76_0Part0.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup76_0Part0

def group76_0Part1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group76_0Children.drop 12).take 1)

def packgroup76_0Part1_0 : List ℕ := [534139884157814665,87770614660946110,22826025139894661,112341431529981226,14277617553604997,29240830619616294,80066729556854592,909173219258880,360698745080738352,360733972311885797,105289215066963269,346277982222126432,36525060185900558,1094703079966186,87770614660946110,79355650419256709,46965500803548107,868861494310853,29459962208305342,90174088794342445,270052422157643,83037694140067153,64926611329089120,407585202623743204,407622685527392308,1096762656947532,101332692860471673,25323804740750400,396773278607573331,14277616534389219,407585202623742816,407622685527392308,40056472062933133,102050889046673088,105277910689317902,236511336399225,64936412108910963,87253273584663945,87587466272834409,346274434119288489,36377185070285673,713875876688749,36457742950577424,234134568272163,360698748211805233,389561449659697157,29689348714665998,396767799007626539,403983676923208708,54104292582443237,51701135712708864,360733927849427429,534248630026077518,32612862087420094,529218761578176,346274149078610840,51701135713099783,234134573580579,1063384654381393,25699895180624601,353483641510826019,39826757576397984,54780636539589312,527745596318075232,537436612399886,367920541406085310,58468991349999950,22021424102946820,25323805750551555,396773278607573294,1134216205369827,87280625612238384,360698745203642880,386727363525029,102178878662117906,353483315626323552,37239702194295471,537436612399886,148724585349310,346276468466234505,37052301340381488,39751613554526213,101230991455224338,43432702562142720,36749814166390086,529210691394240,51411547764883833,835202865070371,43772598960537649,58576896866797344,51701135752397476,346276481804476811,25323809229835776,353483641806225710,29531902027337379,346276468466234509,37127446088192304,353483356425781539,832100153458275,87243068345988439,407622685527392268,379744171057159,39831037819582994,527301769345058496,72518694631815183,353483364579508515,353484836623720035,1134216205370691,346276468466265648,39826757543782704,39827124494991855,1063886574976334,22826024973961590,29685364809892137,102160067750899872,367911091664602944,346274042900448686,403984104263517321,39751612795967192,39826773884731922,570749422271822,104601603372089721,65305531485481488,393307643295959045,381302249011214,268486179813747,338934725885963,339717313410673,367917354054236214,346304571393909131,54780611790495751,263817998139744,1054774285139281,68532116349616318,408186331983691788,54791944538094727,32462573018320224,353483267638597646,832100153458275,678117191476884823,346276468466205697,87549571869249840,360699111436124645,1063099699495589,537436612888953]

def tracegroup76_0Part1 : List ℕ := decR (unp9 (packgroup76_0Part1_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup76_0Part1Data : {_u : Unit // chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part1 tracegroup76_0Part1 = true} := ⟨witnessgroup76_0Part0Data.1, by decide +kernel⟩
theorem witnessgroup76_0Part1 : chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part1 tracegroup76_0Part1 = true := witnessgroup76_0Part1Data.2

theorem certgroup76_0Part1 : group76_0Part1.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup76_0Part1

def group76_0Part2 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group76_0Children.drop 13).take 29)

def packgroup76_0Part2_0 : List ℕ := [21871435192003877,346680338875168229,36449157714785765,485]

def tracegroup76_0Part2 : List ℕ := decR (unp9 (packgroup76_0Part2_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup76_0Part2Data : {_u : Unit // chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part2 tracegroup76_0Part2 = true} := ⟨witnessgroup76_0Part1Data.1, by decide +kernel⟩
theorem witnessgroup76_0Part2 : chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part2 tracegroup76_0Part2 = true := witnessgroup76_0Part2Data.2

theorem certgroup76_0Part2 : group76_0Part2.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup76_0Part2

def group76_0Part3 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group76_0Children.drop 42).take 1)

def packgroup76_0Part3_0 : List ℕ := [613698258880393,58249719880718738,36981008551758148,683603153445063360,678109401866485249,415475377236524545,115571057226172297,353483316551679367,367919762289768588,396806656100535374,58915031498136590,65538760353288866,1134331550159815,227065334907070,228190207685809,263789678592343,108209986104362065,86951968911724032,530725984515565,306078680236222,683672472347885758,43432099525953025,18034772698220352,97913631888958467,678117986811823597,14277519074591233,396766690821735088,25398969775470823,347431742782654346,3619080684486240,678117358373582833,14277581679413761,14277681634149027,378911848052738,1293882323494462,109266709076232382,14277950541823401,14277624736906576,111815776128024576,414862057760256,400897258242343441,54104308157252023,108813117253455360,32988572912070240,3682484026951562,36454261489099824,346278800432107008,14277535378458432,148724964754176,411198322251202952,39826761355146731,14335091861673120,102050522596037574,58915031536047072,360735497143857408,683679072803503119,36521896652285012,382340431930381253,108896662108574304,115571061289004640,148725257676110,346304570969230848,14277950542135311,613698244743952,604289181746649,346279163277754416,58915032852510725,58915032852510724,108746990409587040,29384785861982217,43432102965852300,68532083388758023,65265562766721072,403984524779427168,39826761355146732,86607876881835168,58915031534277120,115571057254471008,346270953492653198,396768589921290245,14335034787878400,115571060694770694,396776808703370016,360699151740323712,977273150441477,69058430936037651,32462608684598976,678109401866483720,36449227316995585,361109651589416640,531549620222981,29384785861982263,534393440180913984,688085296791742,87471674905116862,347356597947366631,46890372067677125,346755443067095088,151341571182141120,230205534418944,677884449061438,44938108406983870,109784911474022208,14277502252155272,683670944041979904,66128927288510017,151341636750999846,717006137112591,22097272872517822,115571060694462624,22094105068118598,415285664813664,115571057128821655,375135121333836576,683629344531579177,346279538174524993,346279538174497442,68532140631878313,51701135707293504,87506841840500740,115571057733614595,115571056964419774,683636852798668990,14277579544527361,90248866927940272,227840104249356,4133010220729687,396802627735071793,43432718957052486,115571056872452928,14277683247907401,22094105072947200,396802627735108611,306890499704640,416431221037246,678109401866483767,43432103560422913,99269408458819392,3607057970357760,346269371158149168,396774843867468384,14277535380227904,346304571440726786,263010694680581,25326527821342033,79355593389179040,353486414416675588,353488329904707744,79354409189925893,50878864958460195,865731092153387,338152725854258,80217805122846910,4133006145068736,115571056964419774,64926611326927880,97387699204177924,43771819676788224,4208150892833472,14576515906554046,68532075500110856,65265562766721072,90399180706878816,58655955439784448,375126919451657472,678143780695683124,21790416190907905,346306139878703616,115571061288912576,346272502700778638,452423937688233,3607339287140542,115571060864630834,396776808703370016,387143628259200,25323804734478526,396767016545255761,382345087494395043,65569275931327975,683674359940408329,36633064815332353,32462661682004743,68607546144343872,227894719956480,14277538775974078,413297059184656,97387705405735442,678108578148192485,115571056999663105,21876123337385472,3607054492405248,115571056964419774,678115205969642504,58915031495419393,379731295997280,58847543562535442,54104243149631337,32462661682004645,837159470253888,678109426327664688,4133006145065473,676318867928407,367918082452538256,105202713234604900,39826757539262604,32688064226281152,414862658832393,379030153191653719,14277893505418368,102198406281265936,36597939333600012,360699110972080133,3607339284548453,14277909781168318,25774690299384976,530221398436091040,367921225544030398,375165634110732292,526994478644281353,340500999223309,346278067021430974,407735446636902147,94166960709800448,1203865185277632,97763447529603507,39826790405849102,115571060694406848,411198452710834568,379678988058638,39831037819914770,115571057217324938,306511082569918,386244134375473342,51701141946894343,101300632577132352,396768281137348905,14277559671509870,14277535295717392,115571660596199440,14277551174517614,353483262359802544,396767065172144268,678115214116217859,90774916508556289,112344194708287980,1203865184604672,97763447529603507,50501641609101326,29384785861982215,534393440180913984,14277543283703998,232593561686704,50949694513558705,29383553302677312,534361737895888704,14277579544608958,346270187380193286,227881424093474,263789678592343,51484328269775953,396766714994607360,1063103562382567,534672661498229,50804242210308286,1184395268888928,14277584225654974,21948602500269904,25323805750569987,396773278607573331,1134216205369827,346275685708475952,382340432533833656,417254917323173,104676748460034578,367911115361142102,79691914279001775,43432099157523460,115571187245187755,678112153153109384,346275685708416001,678111766026209161,36489037722662401,54443153018290669,80411974068819840,678113322959812619,94160316101015041,86948352059148293,417254917322221,104756091774336533,683671221982201155,386319190117866049,364490386096766983,14277560099751744,411197572633872208,79355650419257049,353518470407716811,353486022400862694,50804242210161323,836801375215968,353483340290851536,230942340841251,64926611326854481,530221431050994916,73120552304302270,564372443722757,25849850673512638,43432698357813131,37056585612461385,43432102881312778,58622427013645161,22028467993316644,25474098303820803,396773278607573287,346274042900447715,678111765129069609,72859095663097345,40052192460421155,14335067403182784,14277576240986982,25248708994905232,414862064760299,360698745164314322,381248313804773,22732069238213138,683348781958467,58616450174288784,36450707483921664,87525672785856192,715441649656608,719354712195602,115571057220846485,79586193649499532,360699135432938981,346270985517828101,58657524563423241,685770234583296,50732196943823381,527029254755647973,911537796023436,268486390776722,43432147810216855,40360165781502825,679310069422413312,414799411567658497,396767009324925840,984038744803491,349874076435038398,57946886488849645,94461660682638341,353491469100140352,382014339549696,50949694432512530,94165836679315113,403983742413588288,37050316165693449,50876957147333353,90324045305395213,418775721837036,51511725733015442,679310069429487913,1062312438400513,36756064211458320,346274451225576293,115571187245188329,97387708470036488,115571057050166509,105322816570540222,104601563113439241,105127943721026889,403983725845184448,54104292583291017,115571057732274432,396766645762195304,353483332603886595,50949694513498272,1203865184683977,40202468786765712,94316892283746025,65565358589232960,683669671547452419,29572197923921473,3619080649096704,33032044425475729,3606996986058912,263790697809361,713875875776407,534542163984028565,58692760724625598,65641286803493376,14277893470987118,115571060694761488,346274116554295304,610588022648841,360698745075397688,382343970141407237,760115401249641,40277642253189310,39751616862140645,68532051541022400,611015880868992,87252519456423992,36455003472983049,69058068253558464,346271710601889674,101678284361175663,68532055621779465,1203866533804037,36483243901908528,43432099823274144,115571057729647200,413300274882144,50949694432512529,87254068494321707,51408531223807205,583196430584064,54630289163704510,90248900557584397,980907752522220,58022031831138576,68689735706097129]

def packgroup76_0Part3_1 : List ℕ := [679310069429491200,65912588690597377,58915032852510725,50949688274818752,396768590384431589,94349710781807621,353486503634339047,14335467196778503,364377274065617478,65377486052426258,1203865219990378,43432698612576144,115571057729661799,396767024407107072,346274475686757225,610588022648841,941658132363320,50732546325645360,50949694432539657,382340473297127232,87770614694515200,307713806697124,86574185681975184,4208172176871936,3607049816561854,87252519498449426,50732530021711881,452418206356425,350287243199502526,68721836963719680,717866353641801,14290042346801040,350587825116069904,14334721460812803,37056585612460710,51030728158745856,14277600704776519,829397114303632,360701182182113470,21872650007942553,346271710661181600,456013531943520,457204745798161,29573372859384723,534542164023804296,58542471229003966,47266095848329728,457205129860704,1203865215566739,613698245148720,25323804984784946,346272518668527465,835293235544747,65760713130019921,684990526473507,834069201971088,360701182182113470,25323805240594521,387131106558289,25323804734478526,51361435727767401,65152918698205344,80070643389224448,115571057050552325,101866158171242686,360698744993619456,682688097437381,14290042346377106,396768276212024368,353483315623573547,396807349252161123,39831037819500003,68682373482497930,686552741693333,14290042346736528,346278063666806800,65461251966005485,14277600704757415,346278364213949584,115571187245187843,39866261922252288,65455788092263584,65610835817463753,678115642608520704,25398982643025409,80182242645654531,40205236810245123,678116438282567328,39826777662620161,51255836810495882,536263244601312,346279538174571032,25774673259332265,25323805417472160,36456568988162208,396775668583859534,679310069424233486,683634040358217217,29468556579798529,54254549718328323,237204742892842,83037694139661655,64926611321127072,408186328501370895,14335467365413351,14290042346340390,360700343157178384,346274434125416329,228631015766025,396766698682725553,55986873650210979,14290042346413541,36752105108865712,50765756711865024,361109651551369447,346278788370229550,113807907011833359,65907553762345321,678110134509306735,109270769795925324,158854431953700746,50498819738781504,93929370116824896,151341564308797445,93630396712531985,14277950541777326,1167093103952656,353484868643979454,39826757544984591,400897258703341152,346275612324828631,29691177113193995,396767017564472744,14282214833886255,357201345596276742,379728202447883,80217019568702544,601174120089408,83194253858447762,148724148142575,82959916720490504,39831029665773611,360703403914250400,353492700687140263,3607043790191619,360698745032442961,379670955984295,58915031540466576,382862496978624,115571057770267536,36454228872431624,530747391074158176,349873994897676478,400897356167144501,160282778104333743,411198452710835055,39901902286178112,678118361464617999,32537717207728129,109378660040443304,613698258880320,112052185293861266,382019180709696,678143777903350320,21790416105973249,940096182302208,1136955701985751,43432099230438288,396776409383043853,68532409550260032,115571057046695904,530942668171002046,86873665195524286,368999067181842924,14277559671502862,902132429535072,678115699259932848,415400232488713729,346278014630313996,86980046020228236,40202485099038725,720924595826700,65491000746910905,65830786639627465,4208172170679648,346270190521079998,343630967837184,360699110971685047,39826757544164357,51211150304528064,14282214833405959,350437535591261190,353493433978472256,382343917944181399,43432099230438249,14277893505417705,32462930596193286,396767799047361024,353484424280033088,382340798341203456,418775847035909,639513625540621,3682202803126462,361108868831576976,835260149060504,69133226092019902,86953489671997322,234078053244589,678149256306329043,36489037722662401,36483558291505645,36521896651048429,14277950545278629,360698802188157616,94166548935533573,37056984983299776,94494521180837376,115571187245187844,68682374037669896,39751612789700845,51023329203631634,115571057225776135,51062821191991486,50878604200859328,51408433898560997,101380498331535365,37159196021618979,346755439287945098,43432714540016646,44487239912321856,79202588663494670,21790411521184718,43133136036083721,678112590394884591,678116396233748551,69058023406239745,678112279282766789,21650281410190849,1143592835779392,14277580139004094,396766698684834832,613698245148687,22094105111397746,68532114090889824,678150039149052486,90173815771963585,43432698612593763,1203866533804043,396766698684489936,43744423154167971,68607285379011264,43432698704588745,115571187245187755,530371687899419136,68532087464018110,353483275275159360,25774673814126732,14277560094546199,22397456329197616,679310069429510304,683636857038251521,21948605883548161,383427641655673440,227840104249358,43432147810207063,3720847352615424,43777748030787985,678110916995541600,102198406233544724,1669606058068800,14277580139004094,22094105107858192,105127901723077635,530221389643584288,57863005030858764,77517650465376,346278404987348016,14277951097307628,415514449229137744,43432103063577614,29459945558292487,346277566289020201,14277609229124269,349873970528470854,400897339774755888,57863005194074125,94795100564461248,4133071289963533,99273648061541815,58548044471261773,14277901659144483,97763394362729488,396774843867463971,715441313433408,86604713235340563,58915031534277120,10820868314043648,43777295966900736,1095078615810636,530221398436086960,58542471229003966,47416385343951360,3682223270466144,353483271239861136,25777445230149219,50879289879461376,65760713131433568,68532051714785284,43432098887854993,80184966670347563,361559737826385408,346279538188633920,382343917264704144,43432099230438249,50879289202634027,353489895426485291,353484424280033088,83035036966049280,14277592757994002,83675242896574288,678108643151864841,93818609024320513,51511725771056640,47040661573166592,14277608641659410,98103034463864642,603613370400782,1034471507125261,22400257213219006,44271028340785640,461093782044678,346305354404640818,360699535898440713,613698245222405,382011413595026,535797717668400,14290042346386608,14277604819600144,346276489402516035,396768594207379974,713876126091145,22397126097125566,87478270936663200,69208761199362723,14277958699959648,39827107729732614,65265562830952608,90850077563720837,367913397966594056,90699755623464972,25323808635288867,528464024207520,14335034787856272,43735792439347014,115571057722048527,3613235275814496,678145753982878320,357652211324075521,527332182358758912,29536598574028990,43432102795986432,3607339287182016,338935483643953,263789633028145,58014118302066579,14277551174517413,864165543055398,338935483643953,353483690433527857,14335104685980675,37056585612460710,14277901659149568,683674417017926800,86952682878649921,383657826760711,115571060779696181,80181823405096332,353483690433555459,43432099148299299,21905505367649575,263006920835232,396769841598496235,354194769238991915,79805271384970185,115571057303172387,346305748499841214,751525363275313,36297286191765694,32537806429815559,684204583555680,527028472505697648,353489895426485291,79805271388538688,529951742291716,3682129419583678,40052195598579216,36482868830099136,679310069420585257,686588699346433,37055362395166610,227831607264480,3682202803126462,413297091478416,94167141022992914,115571056875040619,65912515137257662,94644810813593280,982402052263981,14290042346377296,360701928888533776,65761923953692905,58915032852510725,80067512324888256,379728163454990,65538057353988626,678111724575527209,97425166897430017,346275715055027053,679310069427718379,384746007925249]

def packgroup76_0Part3_2 : List ℕ := [36905129970306962,678108593590272299,86604713235366913,911521452409344,403984556921143486,87628270962605241,86980046020181292,87525672790689797,911521452409344,360704313213272254,385218924034226,36974012654040439,720924595826700,958956432336057,4283325032482227,65837876599923890,534096778956507648,346270190521079998,343630967837184,65830786639627447,90774921648739680,414862097449445,90399180707555863,944789121077760,65831104253740467,21876971322328416,353483641514295456,353486397733714947,40202888536876035,92056637548431365,87507625109695500,105127531319969472,39826757539262604,3982770562549440,39826815247909778,4132990262232768,14335034787856272,679310069423228742,414799412163085825,678114032634004368,3607339278321217,3682129419583678,713875877545968,43432702393025904,338155527043680,4132997906743344,36750494363867326,1203865215570432,380028950249905,534242367790350866,346278825063143614,452417738347008,413296460716222,338935483643952,268486179766321,22246072319508817,80113001792007459,43432102880976384,1203865178425152,353483633397694897,84878341223842083,757767043869987,353493433964353726,39676545073603588,360699135433279493,360698748721357827,346274450423608325,36488283499298318,115571187245188393,68682373998773856,36673092350117197,14277551174517984,68532409548039184,382014339549888,50949694474095122,403983742413588288,94686410785358697,529243471263751,404015737378195448,29615769482388494,338935442080043,37127058617972791,29769860395368684,382340497078444039,94233069252928517,3682484068516330,37127091069278398,50807373241320108,80182242645180672,79581035740769283,396802623872729387,360699135432938981,37050316165693449,50876957147333353,90324045305395205,269269148565996,37046752093864471,678116975924643853,97801673394273793,346278063328396141,346271018810896621,678116457556563657,414949364001848833,346278063328396141,379678728509677,43432702524426770,1203866533804039,530411175630835728,22328982519201982,383427641655673440,43432695178887662,115571187245187755,530371687899419136,713875881148606,90248866934151358,25774673223988908,353483299355001175,108884755715563107,54749211487031808,25777445230247045,115571057722048527,65912555990827198,94795100564018880,14277560264811267,382343929374192784,51023325214752782,538553511069504,14335051095314162,101301423310845616,381301950873897,79805277672866162,1203866533804039,683630909327089200,713875911083521,90248866928842942,25774673223988908,353483299355001175,94456964135886435,101900253702390445,37051897354813735]

def tracegroup76_0Part3 : List ℕ := decR (unp9 (packgroup76_0Part3_0 ++ (packgroup76_0Part3_1 ++ (packgroup76_0Part3_2))))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup76_0Part3Data : {_u : Unit // chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part3 tracegroup76_0Part3 = true} := ⟨witnessgroup76_0Part2Data.1, by decide +kernel⟩
theorem witnessgroup76_0Part3 : chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part3 tracegroup76_0Part3 = true := witnessgroup76_0Part3Data.2

theorem certgroup76_0Part3 : group76_0Part3.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup76_0Part3

def group76_0Part4 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group76_0Children.drop 43).take 27)

def packgroup76_0Part4_0 : List ℕ := [102057942753065285,29390255820851573,79805271397156814,108473791995824071,25774742524898307,148725172233221,68532136428701097,36454706246762507,382753687201335264,105052472793220800,22179125212546383,51664362656985577,304619757540388,51328575439240657,148725258937347,683629344151584777,36448375091531329,87479852794085869,683632474881131527,14277592721802817,94160674179303270,101901875735374853,367912640870125920,360700314066667493,54791944538094917,346277982177889632,36525060185900558,360697982147592682,36604151610017142,25774673259382368,340500242010144,342065587664497,58020755182747734,90474337517277412,270052082419019,79881631039466835,64926611329089120,530221431050994916,73120552304302270,29237193893311493,379405889802861603,101675556537421831,29611051534337856,36752875590062784,1061477837766144,412288704885732057,346271026460820487,227897905841476,79881631039466835,1054774279798944,834028432883902,22400212713596976,360736276090992107,567181408482446,65687542090617748,79615861112439273,104752210600351205,36981453691681927,40052195858248709,411203133975988231,22699312136917358,102048941495872803,12829546]

def tracegroup76_0Part4 : List ℕ := decR (unp9 (packgroup76_0Part4_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup76_0Part4Data : {_u : Unit // chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part4 tracegroup76_0Part4 = true} := ⟨witnessgroup76_0Part3Data.1, by decide +kernel⟩
theorem witnessgroup76_0Part4 : chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part4 tracegroup76_0Part4 = true := witnessgroup76_0Part4Data.2

theorem certgroup76_0Part4 : group76_0Part4.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup76_0Part4

def group76_0Part5 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group76_0Children.drop 70).take 1)

def packgroup76_0Part5_0 : List ℕ := [51248795892139872,94160372750632325,51408518995473413,527294687062575456,87509973220273164,22552932612980741,526999554506143207,90324045008143500,94165877283997548,87249339847950350,105127543980066821,65830811019411756,14282214833932142,36783354490537830,21790412381277033,101900583203788990,86980046020181292,101975435612778341,93784624553092608,87553139469797184,101677134388526309,104601566417928197,526994478944649552,97387708423690093,94795099969462573,94461660682638341,51480442850901221,101409407527620288,683599281649091246,37127042401730113,346274434115777389,583196430579747,385957095561406,51592348981002770,87104129018826432,51511725793575943,346278062956005673,97387651350163693,36756067606190317,92059467693687653,86946494034788365,1062244120966441,385223513233680,65453522492142096,94768094232106477,36756068370611432,65338358658651648,346274117347443566,65458121401074542,87253273584664521,87587466272834409,25774677631724841,534208325557322795,37053487798769854,54254623309332777,51177528475928640,396767024405370541,360737059645883054,534095992254432590,68795017398540478,400897254841860100,108660860791456183,32988572996904096,68907807813589056,43432103220748489,381321867276397,14335500227135664,306947563370502,58398501851137490,21790412381277033,101605884154693440,51586869839266279,102160067873739264,105090712915903502,43432694752445289,37050315572571175,535505406202848,92059402466525721,101906103278781216,36454694093586919,86985525330888384,678558628233005385,371516034025783873,36783354490537872,21790412381277033,39676468219730110,385161678075372,87019167184552471,94163030612629646,36482819907696969,43432099823274144,51484369982501472,101409407527620288,683599281649091246,51028837395693121,39676468640044526,43432099378247909,385961337880037,360704243908280689,1034487808930478,346277284433428752,680258059408621,346277277816543120,97913704671434892,87472791624122604,411203125743991017,22701150042376429,50949688267261536,51028763541406181,353484914095591584,360739407324709550,105289215066963269,380469376936419,684204203103127,1063433536128533,65683611994215318,1063433536128493,105091495716520658,382343954635948905,14277559671509865,360698352675122406,535505371721093,535822179518361,101450122229036213,87019173421941228,22322336044350240,87472791624172704,68532043395253923,43432147810216853,385943547577190208,101678007391027632,101953497243598857,452417951545356,346278838318258366,50732142711326261,263051462883657,412281659471478103,14277559671509865,360698377136330982,87253302638509737,51404601896681477,353484922450089312,21872650007941829,353485606451019936,396768235314259104,367913447831181316,3832486191756297,902609933875253,418775852833399,68907767040526512,79805271388538762,32838304268648840,457205129861184,14277601129154451,58538631504771075,346271343854137926,346304570893516805,102051280211862533,84845493891399744,83485872870654724,29691234180468395,678676239097536,65759131310165904,22476992277483721,80188504715501955,384428437190795,80183450168341008,22320429046236491,102049315381772448,346271030707525646,14277617473094980,527293459504623270,80222498197291019,68907807383602856,92059402468295147,86794622631244811,39676468302061728,39826757542884396,90324077589218796,36900392654906507,36903206120726688,36453903691679051,80070643353002089,83485856525617157,79737281700822059,83636219409680064,4135757860685099,36456189920326999,68907807725930378,527300945399891861,86980046027306316,101975443337310349,536254582187520,51179158570227984,1062244116551335,411197637776154960,105127547207583749,51255836810495881,54104292582447072,396766641944609760,104676724328905731,396767057022425102,40364095882333347,385957776817824,65606893234514450,94464091474330282,227856336150535,353489594032226647,267703802856782,4283311948104055,412288704885750290]

def tracegroup76_0Part5 : List ℕ := decR (unp9 (packgroup76_0Part5_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup76_0Part5Data : {_u : Unit // chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part5 tracegroup76_0Part5 = true} := ⟨witnessgroup76_0Part4Data.1, by decide +kernel⟩
theorem witnessgroup76_0Part5 : chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part5 tracegroup76_0Part5 = true := witnessgroup76_0Part5Data.2

theorem certgroup76_0Part5 : group76_0Part5.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup76_0Part5

def group76_0Part6 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group76_0Children.drop 71).take 13)

def packgroup76_0Part6_0 : List ℕ := [36456593873974761,7152531]

def tracegroup76_0Part6 : List ℕ := decR (unp9 (packgroup76_0Part6_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup76_0Part6Data : {_u : Unit // chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part6 tracegroup76_0Part6 = true} := ⟨witnessgroup76_0Part5Data.1, by decide +kernel⟩
theorem witnessgroup76_0Part6 : chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part6 tracegroup76_0Part6 = true := witnessgroup76_0Part6Data.2

theorem certgroup76_0Part6 : group76_0Part6.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup76_0Part6

def group76_0Part7 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group76_0Children.drop 84).take 1)

def packgroup76_0Part7_0 : List ℕ := [37166241266345280,32462645643560832,396775342436549006,533907237805070,25774673223123318,353483299355001135,678110147166441795,51662405512184833,36455477410166016,73202000992487306,232520439591943,527001899648892247,104751836726769127,22172022084004615,36599512572035232,14335451823195840,22705092449926566,3606981833019552,29691177113190731,396766707724616744,14282214833886255,396772972843697190,1132765103067223,80220932766306384,79740412651791365,36904723223933960,40202481786587141,396776068082864651,32988573081898756,83485908755648617,29574938848426469,58580811032593253,683441403250656,382342829767558035,414862057738277,678558628188684727,1138549913156161,22705871058317527,104977279124025504,678118345612296687,3607062730195969,21791015536657836,58692760724682060,3606992995359853,105127600128547006,346278854492946919,94233062968215433,102089620523779400,101374304968558560,353483360981775368,530725919049317,86604323049013438,65836624329589536,101900990718461834,350136956600008716,396768227080421381,101900990715909125,37050343851406572,36606549412726272,360698745079383552,102056006060652677,683629343809721856,354646420562295361,104977328075951616,380029374038553,452417706492439,382347060411553585,530833502160074981,87479535692372158,94160674179744775,36449915372640101,360700387620093415,3757282321021068,987465267237936,527300981909684498,36455477445919980,381310073256972,346274149505937936,97763383242953961,379678732932589,418775846713874,51554903280123559,51590783761943232,101380498323563525,37159196021618979,386093828919084938,43432698612595022,396766690531671371,43744423154167971,57943687012738944,102052137033978776,22321962200826538,51323969906081952,22322336042577227,104977279122219168,414906559019385,25774673221343422,1056739159000969,396770216670006097,37126617810726103,104977279159332000,14277902084702745,58018790298157734,987448964214628,678116490171449616,979254967450177,94801027134482257,987099457582088,32988992789054797,44271028345209699,21873474515535174,417211018011661,1015237960069392,44270477582083351,382376398528364558,912793684071369,43735116363946174,678143777054059488,43777295924530753,101933850878706156,14335034787878400,1058378734024710,104826976789912177,21911347432977422,25774673227513440,58020355942908247,83485872871539369,527299383184626539,21875822705738796,80188150612341508,346271002375127532,14335500486381701,58014118984107840,104610490677071529,83335615957311168,80186882580283929,83485856530925582,79737281955570731,307623979450667,94795100563935792,44270823697049088,47491522495008774,94166655358280941,3982786890375469,22321986626744215,44271028345209704,461093816993094,25248680534726932,97988796330596939,101598154421105672,535822178849280,678333193989600437,43432099750785601,36982570454877606,397032754660296192,87623521584612489,906449723145221,232524333795315,22552862282266807,531569999740231,452418206356368,93818218921187518,104607776245083469,104977328045852352,396767008560513561,530725984105635,105202688819484862,40352787680463552,678110160001236480,101258330690387521,346269794944057635,51362218489089027,92059434961215648,86794622631244811,39676468302061728,39826757542884396,90324077589218796,36900392654906507,65758789280080032,22472992279775114,83335615954616163,346274434578383385,79580748408178187,836809960163339,14277608087050320,865731059445030,360699094669612565,360701946520520741,80181819817529389,346275714682658496,51175946937850091,382342829559201805,94644810813552683,80220932766250859,36904775278787621,109092212099942405,51175946940172136,80333756175680555,1060727272054272,36900392654934098,396766706839986336,101670859925646819,535822178849280,678333193989600437,39676468644459073,396767009324925840,87628281244043427,57946886488849637,101900990715909125,25248750525297900,36978359054893544,50732196910253568,92056328170832357,87507624946894860,101975435612778345,36978326239274496,87661828061185728,102056002411576323,683629343809721856,382347550134024769,713919949752686,40205236810237296,94796666079637349,57946886488849637,101976135463719941,1062247590913728,405034512180093264,51408515348121481,25248712724892000,678112279207622123,537013211379265,403982485710779570,3607355586198531,97537989805278061,94796666079637351,57946886488849637,90173804455315693,101907050128488684,22629136333723116,94686687414007016,346274149501431948,37056968676727017,36680919928014157,36456206312715749,360705862853019530,39831037819587566,79805277596335109,51590783764593991,25777445230145381,101258330693894304,346278812664379403,87474427121439024,1129968248979758,94796666079630384,57946886488849637,535505283339320,36673376596448789,51588435494698656,39826757715784711,101529213719243239,65306383805906894,396767065472925987,837579457982115,403983750646038718,396766674990379736,436240035]

def tracegroup76_0Part7 : List ℕ := decR (unp9 (packgroup76_0Part7_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup76_0Part7Data : {_u : Unit // chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part7 tracegroup76_0Part7 = true} := ⟨witnessgroup76_0Part6Data.1, by decide +kernel⟩
theorem witnessgroup76_0Part7 : chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part7 tracegroup76_0Part7 = true := witnessgroup76_0Part7Data.2

theorem certgroup76_0Part7 : group76_0Part7.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup76_0Part7

def group76_0Part8 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group76_0Children.drop 85).take 13)

def packgroup76_0Part8_0 : List ℕ := [108219844263869774,108476923026991975,25774738787810307,148725172233221,403983769960711593,14335467364538072,233303358865446,360705863369309527,108589758629875790,360698826015938405,231032201721509,360700384059030871,50884854373546670,105052472793220800,21878138534953647,291]

def tracegroup76_0Part8 : List ℕ := decR (unp9 (packgroup76_0Part8_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup76_0Part8Data : {_u : Unit // chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part8 tracegroup76_0Part8 = true} := ⟨witnessgroup76_0Part7Data.1, by decide +kernel⟩
theorem witnessgroup76_0Part8 : chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part8 tracegroup76_0Part8 = true := witnessgroup76_0Part8Data.2

theorem certgroup76_0Part8 : group76_0Part8.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup76_0Part8

def group76_0Part9 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group76_0Children.drop 98).take 1)

def packgroup76_0Part9_0 : List ℕ := [400897255311230857,1135785629750743,230946845986896,678558628228600279,309642453421633,346278780482232434,353894973003732011,1060730837904395,112266286282313817,80188447641210347,39826806504063461,3615652763008043,22170897253565867,32988634978854048,32988667024056000,389593425098576743,101830159467832325,396771391231272288,83185310149318669,1061044540047845,678558628188684729,312773484617281,29994944201133170,353894973010030656,14277628734483470,683629344490034016,29466966083568193,68532055443648192,346279204047850464,14335504385450112,94233062973635715,346271352015725960,7519187465846793,68532051370687500,65529429007409353,678115712512345994,367920435913676353,8195490196144133,367911874591865868,101906062508768259,29235344232777038,39751597255076448,1092065600499217,64926611322919102,683629343809721856,354646420562295361,346680294492851712,452423903671305,101953810737027262,678110916929238348,413296543863361,678147690877452816,346305353936634433,353484473192202244,382340806494926213,411198004100270784,678116380569403877,686520073028161,4283311948103955,412288704291207698,36904739098252184,51178286009046528,79661351228683502,353484473192229891,3982713511228805,36489820487529842,36521896651048429,353485255952250533,87131901209619461,4283308726848192,396769857990939696,346274149879186669,87506059941136617,29767944449996269,92059459200221671,86946494034788365,58017331727820960,39676468643970051,58021995574675596,94767780555999461,346270953586000910,90850058246358144,43432123349035884,346305479426815308,713919949751862,14277551175190416,14277601128610950,32462922442466310,379670616244615,380028953788947,87019167184552471,94163030612629646,87252490147802121,527300133327517348,87509973220273164,43432123349035881,346305479426815308,36482819907700275,43432099823274144,36708993094202700,527523272763900397,87479110768702957,94162664714453005,102126424959268716,396766694472155527,43432698612585655,231032371654765,65529429007409335,94233062965561226,87628584894245096,36454995319209989,360698745079383552,87252490741921925,396768280543691244,40202481284611205,36607682011954848,51589218076411488,51034650065272039,101409403117276512,1096762656947525]

def tracegroup76_0Part9 : List ℕ := decR (unp9 (packgroup76_0Part9_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup76_0Part9Data : {_u : Unit // chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part9 tracegroup76_0Part9 = true} := ⟨witnessgroup76_0Part8Data.1, by decide +kernel⟩
theorem witnessgroup76_0Part9 : chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part9 tracegroup76_0Part9 = true := witnessgroup76_0Part9Data.2

theorem certgroup76_0Part9 : group76_0Part9.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup76_0Part9

def group76_0Part10 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group76_0Children.drop 99).take 15)

def packgroup76_0Part10_0 : List ℕ := [104604693719510318,33043167600]

def tracegroup76_0Part10 : List ℕ := decR (unp9 (packgroup76_0Part10_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup76_0Part10Data : {_u : Unit // chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part10 tracegroup76_0Part10 = true} := ⟨witnessgroup76_0Part9Data.1, by decide +kernel⟩
theorem witnessgroup76_0Part10 : chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part10 tracegroup76_0Part10 = true := witnessgroup76_0Part10Data.2

theorem certgroup76_0Part10 : group76_0Part10.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup76_0Part10

def group76_0Part11 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group76_0Children.drop 114).take 1)

def packgroup76_0Part11_0 : List ℕ := [530747395071362953,22397122454575294,93818218964517024,22400253523722630,1063446273719528,51328575504194934,397032754626672485,54566453218573549,65306354849451072,101831403497353157,393307647243259968,36484385508211022,43432099955182368,14334672535317799,571029966636870,44378069665698007,47341228412943365,367920043891458542,678111732639798062,1034056338195457,310864917889296,14282214768498960,29875965025840422,346278062956423776,94799797110790381,389553952186074336,29311255360226596,302952415127616,51515639220142609,979255608022080,367915836568338871,68532063512427757,678110916994154503,43772598704508481,68532055358612640,346311272656047072,683674400751944832,43432099750785313,32913448974029579,678143777425588716,29349504344789569,527328268235735532,29459950058548236,101898642507978720,8046840280430604,346271010102411846,396773670627919680,346271360160707142,412286356612381836,346269794944057635,51362218569600003,346270202931323040,14277518287194153,80184990790905894,80218584185937408,68907811207790597,79805271388538761,80184990790905123,29270445170099242,51368480593773611,80311822486544448,58014118988629056,36974437589597196,86980046025531552,80189271164996457,80222498618904867,36905129970316331,65761121756431872,309283689379883,68757518569246802,22477330244866091,148724247264864,346277177882837385,346270236088468141,29837618040823021,346278062955981888,389561437941029101,37103950455866605,389561437941001065,43744531284301828,389553610196293636,94610017923121157,403982131529226247,97763391394486276,68532450317227779,678558628182491815,1131916854362689,57944502292534320,393307646781359437,382343913527575022,43432099230438249,101907340727943561,43432099230431244,75896293478713152,678112074933092367,32462654253761089,25474094227441344,29083390402549536,14277551174517416,338152308379686,570631372803602,1063384659689817,397032754668208857,683636071270515374,94762239673826881,346271319391592453,29913162828141513,73120552304312461,21946587840082949,396767032557309987,25924996100786784,346311615711478091,90624624002925696,43432123349035884,108664018018874700,346271009928620544,14334720863196677,101907334996604934,108999022726526988,227815567041024,25774673599955283,14277600741884064,683634822948753990,40127369747116609,385565290260969,90399235669438992,346270203357262855,14279866560567273,43735792444767366,385235108904975,69060819969589776,36982223965698060,367918127466371232,396766690569585514,21876613018288620,908031908521831,80296077769805911,36905129970316331,526882878842859563,47416433808070846,3832484654528646,534546077688042389,58542471228976318,87473615151421547,90248886966335630,51408475001994243,105289190605782350]

def tracegroup76_0Part11 : List ℕ := decR (unp9 (packgroup76_0Part11_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup76_0Part11Data : {_u : Unit // chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part11 tracegroup76_0Part11 = true} := ⟨witnessgroup76_0Part10Data.1, by decide +kernel⟩
theorem witnessgroup76_0Part11 : chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part11 tracegroup76_0Part11 = true := witnessgroup76_0Part11Data.2

theorem certgroup76_0Part11 : group76_0Part11.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup76_0Part11

def group76_0Part12 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group76_0Children.drop 115).take 42)

def packgroup76_0Part12_0 : List ℕ := [105055603005109742,21869527473765134,25251432296279331,83485872871539744,149328128278283,36601778971957438,717789700081152,21869560088672266,65683636288257795,80236632078420480,678145342516495402,58020404736098881,83034987696811299,3607412664075275,3982716904191510,69208374651228242,22675751645584896,80337212385482211,83110149100740096,22094105076007405,346276040403539427,360739407324709547,69217387838181413,36297373674532715,346275715057681261,94766545017770219,94008518421940235,686519954578944,80338737134196629,526997251893069131,21875822709277740,346270977875524620,90549511886915717,80222498614472747,87402050351530472,80222498537029646,83485856615507813,29690888067321995,36905129976425768,36900075599119968,87450524815362053,382084591454219,36905129970306578,360698794000921451,360703498671241349,79767715748623404,83485856529183749,684954776964587,80188447641210771,99273323192436197,382343628110884139,51334132374016233,360698793747881664,384411959867429,80218585002545239,1060726964945957,353710270869803097,68539054991700291,443047]

def tracegroup76_0Part12 : List ℕ := decR (unp9 (packgroup76_0Part12_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup76_0Part12Data : {_u : Unit // chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part12 tracegroup76_0Part12 = true} := ⟨witnessgroup76_0Part11Data.1, by decide +kernel⟩
theorem witnessgroup76_0Part12 : chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part12 tracegroup76_0Part12 = true := witnessgroup76_0Part12Data.2

theorem certgroup76_0Part12 : group76_0Part12.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup76_0Part12

def group76_0Part13 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group76_0Children.drop 157).take 8)

def packgroup76_0Part13_0 : List ℕ := [380436428703625,72146434874425872,92089889211893568,43432099579165838,346270969809321989,72443882831016965,25248712724924361,353489120817923978,32988580980761088,14277551174521440,101907340727944038,678110916929191308,39676471689655873,39751600554690336,104752210600700933,683671294140908558,32462654253761089,14277551174521536,87628768339858278,904917095351438,43432102796074994,36633064987772736,367911482012794464,21873417289509891,346275690729274659,678110916929587204,54780611789141569,54780636538705248,228222860531040,21869565822665043,36521896653094659,40052191818941771,54780611823604704,380037109290336,1063392811647509,347356597570339545,99270171090238467,1062280205781221,360700375477147920,43432099823270125,25248753918232805,4283311948103912,412288704291207698,346270969288643480,51409298108646249,3607022135863685,22471493112087896,3682129929085728,51409298108602558,382340497078379523,40352787680463552,382340473297127306,29536598574434308,25323821386169005,367911124183563267,4283308731271776,234134528071728,37050319390620723,535505406202848,94160372784169881,36449915372640101,40052195598579175,360700387620061440,535464637564039,527150989441995321,101978899754997229,536254582187520,94796665994696978,986871149641737,99275646156485808,68532084495693132,94384258668823885,92059459200221676,86946494034788365,1062244120966441,385223513233680,346278055481782800,99268659128993005,87586683139953325,36455477445919980,39751597084326924,58239553309923469,87553098698996739,382343628116248236,58698333966957801,346646742593275213]

def tracegroup76_0Part13 : List ℕ := decR (unp9 (packgroup76_0Part13_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup76_0Part13Data : {_u : Unit // chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part13 tracegroup76_0Part13 = true} := ⟨witnessgroup76_0Part12Data.1, by decide +kernel⟩
theorem witnessgroup76_0Part13 : chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part13 tracegroup76_0Part13 = true := witnessgroup76_0Part13Data.2

theorem certgroup76_0Part13 : group76_0Part13.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup76_0Part13

def group76_0Part14 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group76_0Children.drop 165).take 1)

def packgroup76_0Part14_0 : List ℕ := [90850058246358144,43432123349035884,68536315175843148,43432099568506368,65679682418160972,683669362932450154,346304571178844737,43432103390515876,87628284217608000,415644815877123,452423985020981,678115634030190578,87628218131350081,396766645337503886,21873016760675331,40202501486575392,68532442155906053,397032754660379136,94165877283997157,97387708427550729,14277608087003437,65905956578655366,346273288512736224,86980046026393733,382342058342468457,678333193989572748,39676468644459073,396767009324925840,87628281244043427,57946886488849637,101900990715909125,25248750525297900,527523272763900392,87628281250231789,57946886488849637,36981000406905997,65535720329577805,87629832868332005,87661828403085321,29392677820355523,90742762549329408,8195490260794372,90699735676271628,683674025980916751,94392028192112929,385232049046945,367918120206434832,534511734909272748,111815433832983742,36982276499128369,40202481314612736,61393308051899616,385941389784396,36455974788870672,94688677950077964,36755281206821376,379739539399683,101900640279933458,87623521585293795,906449723145221,232524333795315,382342058342462647,68915169945143436,678110916931798922,104643366507731521,346680294460619916,385194890640387,25774673226172945,396773670627919753,367918526834750022,68907767040530400,79805271385884554,87059104642705448,353485198874457420,21873417289104684,36979916894125068,90549511832084640,396766690362658283,527142779651193987,58546817345940779,101825137829708844,360698744993619456,80260951567906949,79767715751281344,65159148400819205,36337965893434371,92056328170832357,87507624946894860,101975435612778345,36978326239274496,87661828061185728,87252487092845571,86981611537577102,87507625626028901,65905956663586665,94795100564018688,86981611541972739,105127543983633413,905748910866732]

def tracegroup76_0Part14 : List ℕ := decR (unp9 (packgroup76_0Part14_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup76_0Part14Data : {_u : Unit // chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part14 tracegroup76_0Part14 = true} := ⟨witnessgroup76_0Part13Data.1, by decide +kernel⟩
theorem witnessgroup76_0Part14 : chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part14 tracegroup76_0Part14 = true := witnessgroup76_0Part14Data.2

theorem certgroup76_0Part14 : group76_0Part14.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup76_0Part14

def group76_0Part15 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (group76_0Children.drop 166)

def packgroup76_0Part15_0 : List ℕ := [526994071383980366,361109651551377598,387115731616229,36604151610689911,397032754620525033,25323870300945411,346278812664379406,101902218701115696,105052419114965006,108476951902056775,382343628116169216,57946886488849641,93824586850960045,346278388676908519,105277849784571651,50501303324117006,382340448195379687,51328575504627374,25774673223989093,353489561417318743,94764571977647427,1063083567734791,101531953209417074,101976959463358759,105277849366431751,101606699611884007,11424611073704]

def tracegroup76_0Part15 : List ℕ := decR (unp9 (packgroup76_0Part15_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup76_0Part15Data : {_u : Unit // chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part15 tracegroup76_0Part15 = true} := ⟨witnessgroup76_0Part14Data.1, by decide +kernel⟩
theorem witnessgroup76_0Part15 : chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_0Part15 tracegroup76_0Part15 = true := witnessgroup76_0Part15Data.2

theorem certgroup76_0Part15 : group76_0Part15.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup76_0Part15

theorem group76_0Tail14 : (group76_0Children.drop 165).all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := check_next group76_0Children (sJ 33554431 11803810 positives76 21750621 bounds76) 165 1 certgroup76_0Part14 certgroup76_0Part15

theorem group76_0Tail13 : (group76_0Children.drop 157).all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := check_next group76_0Children (sJ 33554431 11803810 positives76 21750621 bounds76) 157 8 certgroup76_0Part13 group76_0Tail14

theorem group76_0Tail12 : (group76_0Children.drop 115).all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := check_next group76_0Children (sJ 33554431 11803810 positives76 21750621 bounds76) 115 42 certgroup76_0Part12 group76_0Tail13

theorem group76_0Tail11 : (group76_0Children.drop 114).all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := check_next group76_0Children (sJ 33554431 11803810 positives76 21750621 bounds76) 114 1 certgroup76_0Part11 group76_0Tail12

theorem group76_0Tail10 : (group76_0Children.drop 99).all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := check_next group76_0Children (sJ 33554431 11803810 positives76 21750621 bounds76) 99 15 certgroup76_0Part10 group76_0Tail11

theorem group76_0Tail9 : (group76_0Children.drop 98).all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := check_next group76_0Children (sJ 33554431 11803810 positives76 21750621 bounds76) 98 1 certgroup76_0Part9 group76_0Tail10

theorem group76_0Tail8 : (group76_0Children.drop 85).all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := check_next group76_0Children (sJ 33554431 11803810 positives76 21750621 bounds76) 85 13 certgroup76_0Part8 group76_0Tail9

theorem group76_0Tail7 : (group76_0Children.drop 84).all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := check_next group76_0Children (sJ 33554431 11803810 positives76 21750621 bounds76) 84 1 certgroup76_0Part7 group76_0Tail8

theorem group76_0Tail6 : (group76_0Children.drop 71).all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := check_next group76_0Children (sJ 33554431 11803810 positives76 21750621 bounds76) 71 13 certgroup76_0Part6 group76_0Tail7

theorem group76_0Tail5 : (group76_0Children.drop 70).all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := check_next group76_0Children (sJ 33554431 11803810 positives76 21750621 bounds76) 70 1 certgroup76_0Part5 group76_0Tail6

theorem group76_0Tail4 : (group76_0Children.drop 43).all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := check_next group76_0Children (sJ 33554431 11803810 positives76 21750621 bounds76) 43 27 certgroup76_0Part4 group76_0Tail5

theorem group76_0Tail3 : (group76_0Children.drop 42).all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := check_next group76_0Children (sJ 33554431 11803810 positives76 21750621 bounds76) 42 1 certgroup76_0Part3 group76_0Tail4

theorem group76_0Tail2 : (group76_0Children.drop 13).all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := check_next group76_0Children (sJ 33554431 11803810 positives76 21750621 bounds76) 13 29 certgroup76_0Part2 group76_0Tail3

theorem group76_0Tail1 : (group76_0Children.drop 12).all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := check_next group76_0Children (sJ 33554431 11803810 positives76 21750621 bounds76) 12 1 certgroup76_0Part1 group76_0Tail2

theorem group76_0Tail0 : group76_0Children.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := check_first group76_0Children (sJ 33554431 11803810 positives76 21750621 bounds76) 12 certgroup76_0Part0 group76_0Tail1

theorem checkedgroup76_0 : group76_0.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := exN_ok 1 group76_0 group76_0Tail0

def group76_1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 10 2 [992,31744,1015808,32505856,1082401,2164802,4329604,8659208] 15]

def group76_1Children : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := exN 33554431 11803810 positives76 21750621 bounds76 1 group76_1

def group76_1Part0 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (group76_1Children.take 10)

def packgroup76_1Part0_0 : List ℕ := [361751130476827109,5]

def tracegroup76_1Part0 : List ℕ := decR (unp9 (packgroup76_1Part0_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup76_1Part0Data : {_u : Unit // chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_1Part0 tracegroup76_1Part0 = true} := ⟨witnessgroup76_0Part15Data.1, by decide +kernel⟩
theorem witnessgroup76_1Part0 : chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_1Part0 tracegroup76_1Part0 = true := witnessgroup76_1Part0Data.2

theorem certgroup76_1Part0 : group76_1Part0.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup76_1Part0

def group76_1Part1 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group76_1Children.drop 10).take 1)

def packgroup76_1Part1_0 : List ℕ := [36978660278351402,84991955562662592,101975427118329509,68607179643439980,29240799069929964,22395611629864910,353484473191861641,83110148582207593,50725157101370597,87657914272637957,65833934422413804,379670578302827,910755039117842,3607339324245081,360698745080660016,411203137029202949,48923536005596174,449303910036965,44268916828106117,36825304988943374,36449212412658057,527527182178815271,3682117534823916,21870294442704049,83034974953963680,80038623838459488,360697994340185963,83636203096029323,3607339285357920,105277907035275312,228222860531040,353523946358145361,36753683668209577,414862057719844,871210449340466,346304574363451449,360699110971685005,411203483404798656,39676545327988512,529210749464544,353483283775737753,1138191149086857,29464635152582547,353483341013718217,36457351745978976,263789673283875,87251742176478289,29464634723799081,414862057682412,87506060143952402,360698745196122624,113696759402366981,32537701030781966,529210733396363,385231242219417,87300254849874097,58396169849915049,379695673737892,87507624809300498,37090195743969792,360699102818371589,36449171774521358,411197572625127461,44264978063087424,104751819986208782,36449716540603784,90249241656113294,25323809144859943,87300287379832416,360705039670822569,58396173322467173,87546820376494756,25849854400315404,353483641511175171,65458218837556235,69208370156750891,414862057719847,3607046803096082,360698745203196624,527302061688784901,3682117532240751,37206161658788017,353483641510752197,65759298538945547,36829577967004524,83110498769995781,346279179590572046,379736519348736,1063392808993298,65162833243473270,32988577842127875,353484832212112992,231012626006508,65758757005778835,39751612794179244,54780611823604416,403984034956842336,360699102817958029,411198004100270784,36449171774521358,22021381978896389,411200720392772838,32612862087889927,229389230790336,381302088459313,25323809144859987,65834443286355552,382810102042471,80112969641558450,980477521855499,102056417235910704,389587949866520928,864947655770403,65458218837500983,379711854775977,835610292191762,54104609853113049,39826757543782656,54780636539589312,5472]

def tracegroup76_1Part1 : List ℕ := decR (unp9 (packgroup76_1Part1_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup76_1Part1Data : {_u : Unit // chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_1Part1 tracegroup76_1Part1 = true} := ⟨witnessgroup76_1Part0Data.1, by decide +kernel⟩
theorem witnessgroup76_1Part1 : chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_1Part1 tracegroup76_1Part1 = true := witnessgroup76_1Part1Data.2

theorem certgroup76_1Part1 : group76_1Part1.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup76_1Part1

def group76_1Part2 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group76_1Children.drop 11).take 21)

def packgroup76_1Part2_0 : List ℕ := [36449141406428451,36484381813948944,46565]

def tracegroup76_1Part2 : List ℕ := decR (unp9 (packgroup76_1Part2_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup76_1Part2Data : {_u : Unit // chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_1Part2 tracegroup76_1Part2 = true} := ⟨witnessgroup76_1Part1Data.1, by decide +kernel⟩
theorem witnessgroup76_1Part2 : chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_1Part2 tracegroup76_1Part2 = true := witnessgroup76_1Part2Data.2

theorem certgroup76_1Part2 : group76_1Part2.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup76_1Part2

def group76_1Part3 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group76_1Children.drop 32).take 1)

def packgroup76_1Part3_0 : List ℕ := [102059107794634635,104601607449357326,36447609398409264,102047000143528421,346278372374283272,36449157514807104,58808278991320032,101681917803957120,367911164182860288,29498227771839264,101301456696442249,36447681589350912,102091185444815333,541310674746346272,346269394938129711,346269394938139407,14576516884169487,375126886281905486,386723553361935,346310050059584018,396767016289571424,102104157304700932,14277579544912910,61693882798648336,346305354245542756,37273344125903726,56027455036785125,54630289929959715,65984524785535397,29464177340860224,411198363276429120,39826757533058880,346304574957602496,346304574363488261,414862097449445,36450511231649143,29461829070200640,606245910847296,44340122727659577,39827107762868736,3757352744868000,367911164182856592,102103742182593312,29463904191449102,58090844884322112,101531554101647712,227844264361255,263789673283927,713875933642807,360732362642620606,678149256392151552,678109401312657409,678150822122763265,346304574363045889,56020413570306053,54630288995678894,353483641510752677,70453684454538243,346267014049912320,36445218825868041,148724757365768,534243150545486309,678113640451768510,713875489062913,36484344994332862,3607396353063941,3607339319820816,39826761355146768,36634630714786539,1109229110885669,101683384050742322,346306922891214336,360733928635114272,32688039884506944,375126536056946702,112341427109807808,104977328078098944,80112936909949034,101900990781325541,36332486761919815,529213742429669,50807056416566649,94165395192475694,102051280276974251,36447633104183628,21948602530333157,353483641511193603,65758789675072523,36071028165345323,382340431765915397,346279146970318853,36455476851380736,104751823463696352,233287621148256,396767489546356179,367917410536714345,87019173464528363,36605276669639342,411197572663935461,80037840740356009,29460695701174279,414862058161159,54104609846034965,360698745164318592,346278356058829829,51327817741530149,29461829067528000,72519484695413767,84876779487458309,367917321025373669,51558739182840491,36300494419181582,21911739405115877,25474098130878624,65458210683428448,83335566944684075,36071028163616352,980477521367813,22547762132631600,353483657818629123,65458210683829259,58090804014809770,379711896257188,346306136273289746,37055798949514752,360699135433279493,104601603372475395,40052228043655008,683824641281939136,68607546136446529,65640503196352809,683704488423850862,14277893506302529,36332486798082926,346274434153710533,94467719501134851,65912519219300234,346270940239357440,360698768807953741,65959476539177257,94795882632500173,378463403261961,36752072279981328,683704488763589477,346274083938162241,360701092589617165,43432702786289678,1055985103882574,72518621248272432,713875881461768,113847089705092464,68532084584138019,386756507617248,353492684160068496,346274157661407087,3606948402758885,101380481855078448,4680251237381,101374305138451920,346274491192206341,263793452433412,68532084200079799,346270989331515360,353518466587350153,360699102855955113,687335529779712,452424022622736,346277972659322929,346274870335723008,353485255950484992,32988935679392041,713875873085288,36456267807118320,611725221052429,1063034169552146,380028915302448,530371696132473022,51554850288823591,396768581767149989,43964447828767781,606245908174656,346271719431518258,346274120787347040,308055967285257,43432719209202192,3607005779661312,47040667295514961,43133134935508800,25249026649079808,68607546172638630,537435313803446601,678143780780562622,346274434153710913,396767008135840227,3607063241508746,14277543319831440,36653041195988272,50728298831576933,84876775713571107,83486206202951428,21874614892913675,382343913068838921,79732606308009866,360701145322182144,56025889095647531,36597898728687273,50882203987504431,65152918737031680,537585571108836864,680258486753470,609027305768016,360698745026250098,537585599914977125,36454220720068798,360703791216672777,396767016250260485,56137448094451872,36451089685399209,65959162779092643,43432706171816169,1014454871484000,346278066596656464,3606996986063619,39676501588359218,3606988960826693,418775720952338,390640755453835634,14335484510735520,109115776627146054,65565358409659875,25774673224439815,530747447640621216,678111765857290281,389555926023287809,65758795050268619,65751670472114023,233306836762085,65458161363502615,526029372353387,25398966300227090,54104344976476320,84992665446435072,94609626970669062,3606996986063531,87092811465358032,51211146062214447,94800578931574464,14335548895565669,36450797378273958,529968219725967,396767024405333810,22827594128865511,230114488006659,112530826055167536,101672425441336611,367918082494562798,230114525185452,101222450636858832,360698809708528128,530221467530475845,678118345157597374,111815776164741125,37125525635527689,386723553062496,109339970313554449,25362534719172096,79390426451038368,108813117253455360,14337028962418272,43133126826886176,83110160385884160,864951434584032,1133041905055831,346278046214050800,58549590580105728,14335520098328256,346278833216945184,360701459245109675,39751612795404302,94214741542360224,353480942454622560,97763427147133440,396776409383043848,14335874618582031,1165530425851206,360701092760953201,686558179067918,353518466762566846,148724667104269,29840402704048613,534241585877484008,1063115706194110,1090002453195216,36608032446558579,102047000143528421,1089603005580296,379679657343027,353483711623398197,536996566587182,70416230740117207,678113363987781120,605112541820929,148724842305938,414906559018471,51179126547972631,50498819785654953,379682543439456,902132429535122,101898642508333104,3607339316282220,61693879782999216,90173812162172160,414862095679973,683779633307467831,346305357120863809,353488798910301792,3682141733878272,346270953830529072,353488766380365312,396768227500316160,37046752099623941,68532055443965965,94233069255172608,68532116431058414,360702242005575456,39831029665773037,396769805416319136,101559692781766538,36457045976817319,360699110973858823,347356597947366631,449303400444965,58167126808096510,14277543328323264,346271744575762086,396768594206495238,22021418835312746,452423990393867,450917239818288,379678596564338,1170223159293840,36454204408244208,43432702699264035,43133200032600576,379678564823712,233306836762512,14282214833969431,346306188801080656,678146243376056882,100998496042713601,104601896689435406,36447681589351200,360699172928815877,22178700413425646,21872658764676103,25774738510413984,61318513746302784,455659056373440,43777299066577968,43432706766325344,360699885613745486,36457742950935566,583554098792456,54630289928107735,43510358198652841,47416429721862150,4133006060083974,83110156737675454,346277769332429866,14577123012821005,97387618145550347,346267046665175051,83185329764381184,396774843867463971,97462853168744330,58727969834144256,346271021776636608,353744683374481920,263011291905027,396802624171843979,548969955599057289,3757327678789822,29083456224912432,864165543902696,346305353555301361,346275649441253184,713879181536265,537961294508167253,36449158444701886,610184166653963,346274638932050834,101445425682269865,364490386096766985,684987384314885,72518636969164990,65758757165448195,51182183762953063,396766698680895168,36445218825848640,678114150867044360,3644520616590337,46890714024787981,14335882774087686,346271804619357410,360701092589644813,346270977197752334,683704492033683504,3607022310175009,90173799295008816,36450499213468131,3607339279610892,403984479292518142,939309860008421,346278404981164080,346272554677239084,360732362465691531,72853616058536448,43432099272917641,46890323141788233,108661694843589216]

def packgroup76_1Part3_1 : List ℕ := [14335825735586304,115571060694770694,367916121523225061,382343913103786467,101577737618832387,36602598751534375,25326527820918447,79355593389179040,36752492240143013,50727417523951104,360698777472176640,534434966761246665,678143780780562622,866513642075137,713879181158928,22675751645479829,94795882632500163,3607041917666789,39676520781924624,99274928629077696,97462787001772323,346276024096011757,346276015942362624,537435342940400939,36449158444701886,610159707270153,534692454026380178,36449158444701886,72523683362221065,346278356062341128,109092215407556075,50875367948928872,37056936059946890,346304571265549157,683704488935228269,36449210415025729,864165579228005,396807320588452370,65458511550858723,36445218825848640,65985035200137224,360698744644060992,65451091546326725,148724750734848,360700705020838078,383051917910361842,80034725426936837,65751670472132265,21874990389037063,25323809144864928,65456555121115296,50498819745021799,379682543439552,51182257583343122,533147747530761,396766642029475346,396767016250260483,346276395125047785,87628193670855168,104601590874685449,61693879148757504,22552935665896704,39826761185277415,683704492033684681,685798170145057,346278347911249968,39826761355211235,51211150304510112,346272526307925504,414079133603424,353485606451964818,65304830264283648,72518623964564256,717789700035168,534862352730194256,36455488699816126,378463403289609,25248753663428881,93818222442381800,14335538403411173,680258403984390,97462778976535827,36673376596789257,43432706171819520,367915771299641677,360701092589617165,36681204174686217,56137448558887397,50726659971387072,534358256842870464,364301868014622910,115571060911540231,346278373595579719,3814419906952718,115571060864676917,36447942353366030,364491165413818373,105127547470350341,22021418665415786,43432702699640843,678145342771302912,36447966812371973,72553820129869829,268486225330467,80034710049507409,65755608893798407,54104341589231623,397032754628446464,43432703199461391,367915771306796640,65940299389550605,40283875427093184,530725984534176,1063866281786066,54254565424641360,44168718814594752,80338370635832832,346304570797511623,109115653633672519,533449438148067,268486179416594,65759295354274135,36071028163612519,94541110774319141,396766715033420461,1255]

def tracegroup76_1Part3 : List ℕ := decR (unp9 (packgroup76_1Part3_0 ++ (packgroup76_1Part3_1)))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup76_1Part3Data : {_u : Unit // chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_1Part3 tracegroup76_1Part3 = true} := ⟨witnessgroup76_1Part2Data.1, by decide +kernel⟩
theorem witnessgroup76_1Part3 : chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_1Part3 tracegroup76_1Part3 = true := witnessgroup76_1Part3Data.2

theorem certgroup76_1Part3 : group76_1Part3.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup76_1Part3

def group76_1Part4 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group76_1Children.drop 33).take 21)

def packgroup76_1Part4_0 : List ℕ := [104988289792703813,94165061816928362,527798787923968142,36935992759385483,21874248574711117,4133055152291616,80036291703857041,40052191784482663,90624680990544864,346304574363152448,382340822802380941,389561771574102720,32687990611031907,84876775798505867,101975430590973219,65759298538466988,36749753486872423,83110523231185925,3607412664075276,379736522883792,1063392811647507,541455481590350553,43664667902752230,1056829954250307,382340472662754009,22321945656723460,381302087592971,25474098640481617,65759298538544928,383592859832167,80033128262074805,980477521855500,102056384621002800,389587949866520928,866513173119267,65458210683774007,379711853835946,910755042656789,54104609853113049,40052191787214720,54780636539589600,101231350007791968,12829646]

def tracegroup76_1Part4 : List ℕ := decR (unp9 (packgroup76_1Part4_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup76_1Part4Data : {_u : Unit // chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_1Part4 tracegroup76_1Part4 = true} := ⟨witnessgroup76_1Part3Data.1, by decide +kernel⟩
theorem witnessgroup76_1Part4 : chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_1Part4 tracegroup76_1Part4 = true := witnessgroup76_1Part4Data.2

theorem certgroup76_1Part4 : group76_1Part4.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup76_1Part4

def group76_1Part5 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group76_1Children.drop 54).take 1)

def packgroup76_1Part5_0 : List ℕ := [68907779012773728,346271343893841097,360698744646808718,68682707196169061,1062244120966441,396768589920903504,43432719175203843,414079133599401,101677962464134514,534741088084180997,232553051412670,346270985553642001,39676468043640974,1062244120966441,346274434115739984,94467719501134851,51480442850901221,530221398862533120,94166619410939917,346272583897792526,68532083816191488,86946497081497801,1062244120966441,87479053686448464,58725621614786211,346271303130514765,396801841621893998,65984207039150115,87628765038921696,346270936430933007,396768296818456044,108660860835822441,37128665163345504,912794627884909,387864651820222,37125525642163728,360705789978232320,1019151873737390,386723554717008,1094296591927351,263006999544729,65639720358937015,958956007639008,90173738749031475,65644416986186213,68607546135496588,65343056001565159,386756538536448,14335525205591952,414082947678246,39676468219758098,346271360161038341,537379578741221,346310053667663760,68532083816187652,86946497081497801,37008788727818400,25249100039379181,65458144886183520,396768223605759463,48923609388747456,454831967978981,101456482818152638,68682336785451072,92059793044291593,86946442175550240,36527824448815694,396768281269203078,307681153302533,3606996986082192,389561730795667346,678111308483872613,101447807170397761,32462657437105742,68532084584142528,79805277679123657,39751600300277767,44344847471014761,22096494274610318,346271303093466438,105127530725422755,530296530146869255,50728258062923239,367911482012790446,54630623044473961,22357128377696747,527332182358229859,58014119025673260,396768281019300876,101829833745186821,102084927330222144,65508657005597760,51561079730962279,3607043831267619,382343546405551927,382345191250523141,382434267000107,39826757542884432,36680437721347177,1060682245129920,65538057353574480,83485859833235424,411203112568031246,36483562491853827,22021382744295147,68907807725093191,101953493845854505,50732207941138668,51480442850901221,25774693514528256,104752186147146912,525326]

def tracegroup76_1Part5 : List ℕ := decR (unp9 (packgroup76_1Part5_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup76_1Part5Data : {_u : Unit // chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_1Part5 tracegroup76_1Part5 = true} := ⟨witnessgroup76_1Part4Data.1, by decide +kernel⟩
theorem witnessgroup76_1Part5 : chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_1Part5 tracegroup76_1Part5 = true := witnessgroup76_1Part5Data.2

theorem certgroup76_1Part5 : group76_1Part5.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup76_1Part5

def group76_1Part6 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group76_1Children.drop 55).take 9)

def packgroup76_1Part6_0 : List ℕ := [58427431700936165]

def tracegroup76_1Part6 : List ℕ := decR (unp9 (packgroup76_1Part6_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup76_1Part6Data : {_u : Unit // chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_1Part6 tracegroup76_1Part6 = true} := ⟨witnessgroup76_1Part5Data.1, by decide +kernel⟩
theorem witnessgroup76_1Part6 : chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_1Part6 tracegroup76_1Part6 = true := witnessgroup76_1Part6Data.2

theorem certgroup76_1Part6 : group76_1Part6.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup76_1Part6

def group76_1Part7 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group76_1Children.drop 64).take 1)

def packgroup76_1Part7_0 : List ℕ := [420459586856256,1055548891920916,51624560569744755,21874606740597518,83034975463571616,65606918469834912,389555934180610087,65758795050268517,51182266246070119,527033168338503648,65610049160623591,36827262851678891,111965719678189248,37055856365342208,79618209688496165,51259791368992813,94800578930690016,537094578804581,396767024405343026,22827594128865511,109301950172659011,101672425441336611,109121230317552974,21791015502239712,111890652827923788,37050380887670789,37008788724183470,109303515432466661,353492684160062976,387583759744335,360698817869264400,39826758301923567,1063890615435758,33032044425153361,346278797553996288,32988573081898756,36790399807801228,417210628277291,83485908755648592,58575332198873573,609862171019232,39826757542874645,94214741542360224,642645261044064,1058354908103189,265356128454098,111890574760551799,57938149778347945,58355377128015080,94461293941836013,39676553227008772,353483707973862158,536996566586981,70416230740117207,102053727270065664,680682517660425,39826757539233982,65456555121082862,51366915035791207,382862751764160,367918082452224913,51328575506438112,65339924205113856,413300189934924,104601534392743440,360698745111183847,533449446571013,3607005482374224,65339924206880113,40052265966899808,360699151740323328,3757311878676536,346277277816929330,36606116500780525,94385325668516352,36449223584707592,418775854597824,360700387620093607,101977301621339143,48923537224238403,104977278443649509,22172413288569369,105016351775644998,367919701967158277,102051305825403939,346279187736806890,94610001618820202,533956160093675,101982047088264725,39751617214706696,50728298658174866,227840195465376,79621340547705175,346271343856266251,3682492187793995,105127547287689847,583554090857480,54630289928107735,43510358198652841,43777295881962534,80222498062369352,58020429500744457,3607339286327140,97387683025441776,82959895351102758,346271343856266251,396774843836525867,1062308790633229,25323808550731824,25249084022882606,3682150490346528,80311809441043351,908031908519904,418775852879959,50727417523947600,80033486057736203,835260409221411,40052241252681072,396768589928898048,70419329196983051,148724750734848,37163399280216390,101828268568908960,4132986359695402,94614340164241067,22321978253476522,104977278698458272,65451091480888857,346278062562656260,39977055309795840,94761872933120256,367918082452224771,51328575506438112,65339141278339584,490006950655308,36982224654068926,36982565924198694,36450499128491520,44001167963905356,385231497081413,1057531296743959,43432714325524368,25474187907219463,47040667260175968,44346409509537600,1131892739601422,40052265968665968,527001536286457344,65494127618916679,25323804734561767,25249084022882606,61844526987200544,22509766703859561,82959843079914627,84842741758179372,360698769574134828,22094111528008709,360698777473942567,79959564616339301,346274434116154379,835227289765349,360699094669612562,22675804347517225,836813092655139,346277231606689872,346275714717942539,1060682075284523,84842741758179408,65152935485163279,836813092655143,39826761355230288,733485121049760,608318151884688,678113363986450805,101409403115437057,346274099810194373,383427642421823145,414906643953518,51182257582671223,65793141100837929,396767065172143973,40205236810245123,80034709709160096,36754824169359367,65758757229577920,83335583259234151,268486179407337,101713895764623703,68908149593215488,22325092935616396,101903367866992224,263007424217580,36982273545483799,346270977228277069,36597939334004741,360704286635231237,36982273545524928,360698768807953741,346278404979440645,50949694636425897,39751596825947150,40052265932441280,40202468616918528,94195508097150821,407735443072696334,360733928157319680,101975744267082025,986870808608256,101907050128488720,36673376596448748,681807525963264,1062247590864144,39826757537539344,22021383169576430,51027255399647239,360699136661718350,29740218285344453,36938341033159694,40052208521116327,25774677631724841,65458210683428448,533955738996395,403984034927724053,1170252028211340,94195508097143856,50501641609101326,40052211906052423,367918911056070336,102052104342231075,227856371909290,527479340319277399,80185015680354345,94461293940960489,396766715627963053,1255]

def tracegroup76_1Part7 : List ℕ := decR (unp9 (packgroup76_1Part7_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup76_1Part7Data : {_u : Unit // chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_1Part7 tracegroup76_1Part7 = true} := ⟨witnessgroup76_1Part6Data.1, by decide +kernel⟩
theorem witnessgroup76_1Part7 : chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_1Part7 tracegroup76_1Part7 = true := witnessgroup76_1Part7Data.2

theorem certgroup76_1Part7 : group76_1Part7.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup76_1Part7

def group76_1Part8 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group76_1Children.drop 65).take 10)

def packgroup76_1Part8_0 : List ℕ := [51624560573283662,396767065172144073,65759298538945547,36829610577479527,51179126889588581,94650289435948901,36652678857690816,382842885013349,51366914734916114,101860275759745728,54104345316233280,44168715003226368,389560639307443685,233303358865061,565152325753111,387506306074134,94349710482702866,360737059645883054,21909391175910734,3]

def tracegroup76_1Part8 : List ℕ := decR (unp9 (packgroup76_1Part8_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup76_1Part8Data : {_u : Unit // chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_1Part8 tracegroup76_1Part8 = true} := ⟨witnessgroup76_1Part7Data.1, by decide +kernel⟩
theorem witnessgroup76_1Part8 : chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_1Part8 tracegroup76_1Part8 = true := witnessgroup76_1Part8Data.2

theorem certgroup76_1Part8 : group76_1Part8.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup76_1Part8

def group76_1Part9 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group76_1Children.drop 75).take 12)

def packgroup76_1Part9_0 : List ℕ := [108436244083044842,1138244744595264,111890652307575696,94160714951835653,105277849992365381,101896669422006336,683674075369932204,1136679494529313,39676504304564689,36297384965527781,1136679546705408,21791015502235541,111890652827923788,37050380887670789,90173738399211758,90699752569918949,37164557534083301,360706576298850629,102133111197728069,400897255319309664,346278829012550071,548599710958424836,36452712280522942,835296754245120,343631654389113,50835423172507730,101830159469601797,1060682160186720,83110539538217040,41673242348356622,1014454525068301,61994482860369173,25398962046513504,104676679055615136,678113355892502304,343631780978977,58695982385505074,3607070884365320,353484070343277936,263834305589622,396766641835258227,527146000628088679,36756814275035145,36595508321545545,51179109644712965,353485255952287401,565151728905221,411203133975988281,346272554677262702,353518466675853195,65605718941894661,68532054849414154,104752226907736032,977273150505991,530221418183900210,905692677932268,92059752271740343,396773702739836941,40202465223049453,65905923199320576,420342133778208,548977004538605616,353518466677659838,101904179762202629,68532054849404940,32462979513730560,367918674404180455,79805277846296544,39826761270607879,39676818233752713,346271360160646656,94725434943748393,113703502961484288,68907857080135971,1129535693670729,385232016422353,94761555366786576,37050389041066275,263006963403936,37008788770161079,385565292398597,396768224236438034,418776018287621,537078481846801,102050889052816082,29910076908438542,3946871130633]

def tracegroup76_1Part9 : List ℕ := decR (unp9 (packgroup76_1Part9_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup76_1Part9Data : {_u : Unit // chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_1Part9 tracegroup76_1Part9 = true} := ⟨witnessgroup76_1Part8Data.1, by decide +kernel⟩
theorem witnessgroup76_1Part9 : chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_1Part9 tracegroup76_1Part9 = true := witnessgroup76_1Part9Data.2

theorem certgroup76_1Part9 : group76_1Part9.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup76_1Part9

def group76_1Part10 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group76_1Children.drop 87).take 21)

def packgroup76_1Part10_0 : List ℕ := [379686879508106,101456417337071806,36565083368847950,79582243094199456,36524725999935648,346279187736816105,36449995258922318,50915264302569507,97913631712527847,32913460864089421,361108868800228032,36451281729235973,51554850329494179,79636241140706599,367917687000793248,389556684152691275,36558702956155488,104676679055615136,36451130454628128,65759294983639200,396772928211437376,396768247975240708,58545676582852612,1034056338610184,14335817543368752,828990568268834,864165066965424,25699618418495571,94194724527047907,4057931650056206,389561449489809456,263011291905027,65494131183526283,22094111527944196,65343055746761767,79885161857683401,346271319391518731,92094585593656329,87171063217920011,40202481870282912,83335616097080832,80222498618904867,80217018761380332,79767715705160171,4057931478445065,51211146462198097,36756789212657673,65307921132852384,389561425622757317,36751335309869088,985940514957801,105091495716520658,50498819745971045,308089810650446,32462922444673584,389553960295623168,94384261599198437,346272554677671950,360732362465691531,65605718941885443,14277555253212010,43512764054133606,346279179586592078,382343913065318404,4250375405485059,548974656265236528,360732362467498174,101904179762193411,14277555253212012,36524360264252547,36974738346301733,530747382325925376,4057866503894502,22547379414915990,346271360160706950,29573376384289641,51328575506437632,65339141278339584,490006950655308,36982224654068926,36982565924198694,36450499128491520,44001167963905356,385231497081413,527142779689107991,90699809135422763,396768281019282443,396767065172217893,412286356612381356,1063426572730862,36602598751534375,21869494608560463,297778519]

def tracegroup76_1Part10 : List ℕ := decR (unp9 (packgroup76_1Part10_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup76_1Part10Data : {_u : Unit // chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_1Part10 tracegroup76_1Part10 = true} := ⟨witnessgroup76_1Part9Data.1, by decide +kernel⟩
theorem witnessgroup76_1Part10 : chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_1Part10 tracegroup76_1Part10 = true := witnessgroup76_1Part10Data.2

theorem certgroup76_1Part10 : group76_1Part10.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup76_1Part10

def group76_1Part11 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := ((group76_1Children.drop 108).take 19)

def packgroup76_1Part11_0 : List ℕ := [65457785903875104,65606869115917449,65605718939240453,346270969459437610,526994421573547017,83335599814339885,83110498771410432,22675801269961735,346276040403539427,21876139679220395,382343628111298573,530897758380048395,904110692992044,80311809441052471,61844225550589920,346278055310475269,385207522445472,22246070575796407,80217801519170691,80263796688617957,414862060405440,527029254721254487,382087892930699,79771629577273874,36454204415683593,22479051440398441,868079164733091,39826761355165776,360705842463426528,36338429645987520,51211146397612369,678113364078904809,149327784999937,382826442130279,40059627555686930,65758757165075616,227864486754151,389561421594526039,105130298918836231,51023329386301454,39826757879056041,65758757229578208,227864486754151,360705055677382999,535072028497927,102050889052816082,51211223870800910,22325092507374672,40127413729936992,382343913064950633,526994478644281353,346278388676908525,104752186140940035,360704969470116871,1093513408166185,360733927987519824,97387700245512201,36982273545548261,57974174167597933,346277277816864773,87628281250231789,382014339546341,396801842014837008,231729526828899,86946497081497783,21876616712978592,51408511265959687,97387711816616165,37617983945960]

def tracegroup76_1Part11 : List ℕ := decR (unp9 (packgroup76_1Part11_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup76_1Part11Data : {_u : Unit // chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_1Part11 tracegroup76_1Part11 = true} := ⟨witnessgroup76_1Part10Data.1, by decide +kernel⟩
theorem witnessgroup76_1Part11 : chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_1Part11 tracegroup76_1Part11 = true := witnessgroup76_1Part11Data.2

theorem certgroup76_1Part11 : group76_1Part11.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup76_1Part11

def group76_1Part12 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := (group76_1Children.drop 127)

def packgroup76_1Part12_0 : List ℕ := [683824714708747392,353483316129669697,101904179762202629,713875911082476,87600813760217424,1089599619217550,68532054849036624,548939859770770633,232553051412670,87628242893341201,396767008101777413,94165877283997157,530221382004326414,87628281250231789,94688672842120421,58650476866979328,346274141778984965,101898652106424480,534515623982237100,101908418944232638,94160674179331404,36973589773171013,51592349112875333,396767847930347524,683824327784082444,36604502094643777,90174088759887552,396768227075602574,905692700491781,94193942495699383,360698745112068396,86946442303454213,36527824448815694,396768281269203078,346270206828948492,360732362377188489,48776031079788203,101898642442480320,1131892739224902,346271010745726320,21876914243976195,22246072280613024,385207506470019,22476935201394871,22525478247744672,382345185769981059,379731295992869,836051578832402,268486390776338,527029254716341303,99273664408781964,25248750525297996,268486390776296,39826757713638775,99273664377926857,104601563444884812,414862060322304,37164557400441365,22021388263241189,36606508640077831,361109651551368679,105127547470377989,389559007877272682,65306322700666187,396767065172144069,65458210683773963,1060719284598443,563586930377430,389556292269571256,3607074875390979,346278388676908525,102090809655973635,36600971963632320,44168719069398720,389560639307443685,21874990728380069,530296579663364256,65306355613812777,389556259653750731,1063087679537389,94349710483587794,39871334172525230,412288761452176718]

def tracegroup76_1Part12 : List ℕ := decR (unp9 (packgroup76_1Part12_0))

set_option maxHeartbeats 0 in
noncomputable def witnessgroup76_1Part12Data : {_u : Unit // chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_1Part12 tracegroup76_1Part12 = true} := ⟨witnessgroup76_1Part11Data.1, by decide +kernel⟩
theorem witnessgroup76_1Part12 : chkJobsTN 33554431 11803810 positives76 21750621 bounds76 true group76_1Part12 tracegroup76_1Part12 = true := witnessgroup76_1Part12Data.2

theorem certgroup76_1Part12 : group76_1Part12.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := all_sJ_of_chkJobsTN _ _ (all_len_of_decide (by decide +kernel)) witnessgroup76_1Part12

theorem group76_1Tail11 : (group76_1Children.drop 108).all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := check_next group76_1Children (sJ 33554431 11803810 positives76 21750621 bounds76) 108 19 certgroup76_1Part11 certgroup76_1Part12

theorem group76_1Tail10 : (group76_1Children.drop 87).all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := check_next group76_1Children (sJ 33554431 11803810 positives76 21750621 bounds76) 87 21 certgroup76_1Part10 group76_1Tail11

theorem group76_1Tail9 : (group76_1Children.drop 75).all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := check_next group76_1Children (sJ 33554431 11803810 positives76 21750621 bounds76) 75 12 certgroup76_1Part9 group76_1Tail10

theorem group76_1Tail8 : (group76_1Children.drop 65).all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := check_next group76_1Children (sJ 33554431 11803810 positives76 21750621 bounds76) 65 10 certgroup76_1Part8 group76_1Tail9

theorem group76_1Tail7 : (group76_1Children.drop 64).all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := check_next group76_1Children (sJ 33554431 11803810 positives76 21750621 bounds76) 64 1 certgroup76_1Part7 group76_1Tail8

theorem group76_1Tail6 : (group76_1Children.drop 55).all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := check_next group76_1Children (sJ 33554431 11803810 positives76 21750621 bounds76) 55 9 certgroup76_1Part6 group76_1Tail7

theorem group76_1Tail5 : (group76_1Children.drop 54).all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := check_next group76_1Children (sJ 33554431 11803810 positives76 21750621 bounds76) 54 1 certgroup76_1Part5 group76_1Tail6

theorem group76_1Tail4 : (group76_1Children.drop 33).all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := check_next group76_1Children (sJ 33554431 11803810 positives76 21750621 bounds76) 33 21 certgroup76_1Part4 group76_1Tail5

theorem group76_1Tail3 : (group76_1Children.drop 32).all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := check_next group76_1Children (sJ 33554431 11803810 positives76 21750621 bounds76) 32 1 certgroup76_1Part3 group76_1Tail4

theorem group76_1Tail2 : (group76_1Children.drop 11).all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := check_next group76_1Children (sJ 33554431 11803810 positives76 21750621 bounds76) 11 21 certgroup76_1Part2 group76_1Tail3

theorem group76_1Tail1 : (group76_1Children.drop 10).all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := check_next group76_1Children (sJ 33554431 11803810 positives76 21750621 bounds76) 10 1 certgroup76_1Part1 group76_1Tail2

theorem group76_1Tail0 : group76_1Children.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := check_first group76_1Children (sJ 33554431 11803810 positives76 21750621 bounds76) 10 certgroup76_1Part0 group76_1Tail1

theorem checkedgroup76_1 : group76_1.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := exN_ok 1 group76_1 group76_1Tail0

def group76_2 : List (ℕ × ℕ × List ℕ × (ℕ × ℕ × ℕ × ℕ) × List ℕ) := [rootJob 10 3 [992,31744,1015808,32505856,1082401,2164802,4329604,8659208] 15]

set_option maxHeartbeats 0 in
noncomputable def checkedgroup76_2Data : {_u : Unit // group76_2.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true} := ⟨witnessgroup76_1Part12Data.1, by decide +kernel⟩
theorem checkedgroup76_2 : group76_2.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := checkedgroup76_2Data.2

set_option maxHeartbeats 0 in
theorem jobs_eq76 : frontierJobs76 = group76_0 ++ (group76_1 ++ (group76_2)) := eq_of_jobsEq (by decide +kernel)

theorem check76 : frontierJobs76.all (sJ 33554431 11803810 positives76 21750621 bounds76) = true := by
  rw [jobs_eq76]

  simp only [List.all_append, Bool.and_eq_true]
  exact ⟨checkedgroup76_0, checkedgroup76_1, checkedgroup76_2⟩

theorem rf : RF mm TT true RR base.toFinset := (rf_append rf74 (rf_append rf73 (rf_append rf75 (rf_append rf68 (rf_append rf70 (rf_append rf69 (rf_append rf56 (rf_append rf60 (rf_append rf61 (rf_append rf62 (rf_append rf0 (rf_append rf2 (rf_append rf1 (rf_append rf57 rf25))))))))))))))

set_option maxHeartbeats 0 in
theorem chk : J0.all (sJ mm TT ones zers RR) = true :=
  chk_rlit 0 33554431 21750621 positives76 bounds76 inputs76 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) check76

theorem range_getD (n j : ℕ) (h : j < n) : (List.range n).getD j 0 = j := by
  rw [List.getD_eq_getElem _ _ (by simp [h]), List.getElem_range]

theorem bits_xs (j : ℕ) (hj : j < 25) :
    xs.map (fun x => x.testBit j) = PEqualNP.Represents.oneEach
      (⟨j / 5, by omega⟩ : Fin 5) (⟨j % 5, by omega⟩ : Fin 5) := by
  rw [xs_eq]
  simp only [PEqualNP.Represents.oneEach, List.map_append, List.map_ofFn, Function.comp_def,
    enc_bit, List.length_range, hj, decide_true, Bool.true_and, range_getD _ _ hj]
  congr 1
  · congr 1; funext i; apply decide_eq_decide.2; rw [Fin.ext_iff]; exact eq_comm
  · congr 1; funext i; apply decide_eq_decide.2; rw [Fin.ext_iff]; exact eq_comm

theorem bridge (C : Circuit) (hC : FanInTwo C) (hR : PEqualNP.Represents.Represents AF C) :
    Rch mm TT true C.size (Cl mm xs.toFinset) := by
  have hwl : ∀ x ∈ xs, x < 2 ^ 25 := by
    intro x hx
    rw [xs_eq] at hx
    simp only [List.mem_append, List.mem_ofFn] at hx
    rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have := enc_lt (fun p => decide (p / 5 = i.val)) (List.range 25)
      rwa [List.length_range] at this
    · have := enc_lt (fun p => decide (p % 5 = i.val)) (List.range 25)
      rwa [List.length_range] at this
  have hok : ∀ g ∈ C.gates, Ok true g := by
    intro g hg
    obtain ⟨ho, hl⟩ := hC g hg
    exact ⟨ho, hl, fun _ => rfl⟩
  refine sim_rch (m := mm) (L := 25) rfl C.gates xs _ hok ?_ hwl (Or.inr (Or.inl rfl))
    (Or.inr (Or.inr rfl)) ⟨C.output, ?_⟩
  · intro x hx; exact Or.inl (List.mem_toFinset.2 hx)
  · apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 25
    · have hmj : mm.testBit j = true := by
        simp only [mm, Nat.testBit_two_pow_sub_one, hj, decide_true]
      rw [← getD_bit, sim_bit hmj C.gates xs hok, bits_xs j hj]
      have h1 := hR (⟨j / 5, by omega⟩ : Fin 5) (⟨j % 5, by omega⟩ : Fin 5)
      simp only [Circuit.eval, Circuit.wires] at h1
      rw [h1]
      simp only [AF, TT]
      rw [Nat.div_add_mod]
    · have hlt : (sim mm C.gates xs).getD C.output 0 < 2 ^ 25 :=
        getD_P (sim_lt (by simp only [mm]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos) C.gates xs hwl)
          (Nat.two_pow_pos _) _
      have hlt2 : (sim mm C.gates xs).getD C.output 0 < 2 ^ j :=
        lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.testBit_eq_false_of_lt hlt2]
      have hlt3 : TT < 2 ^ j := lt_of_lt_of_le tt_lt (Nat.pow_le_pow_right (by omega) (by omega))
      exact (Nat.testBit_eq_false_of_lt hlt3).symm

theorem lowR : ∀ q < 10 + 1, ¬ Rch mm TT true q (Cl mm xs.toFinset) := by
  intro q hq hr
  refine imp_of_chkN hT1_root hT0_root hm1_root hm0_root tt_ne0 tt_nem
    (fun w hw => of_decide_eq_true (List.all_eq_true.1 base_and_mm w hw))
    base_nd (by simp only [base, List.mem_append, List.mem_cons, true_or, or_true])
    (by simp only [base, List.mem_append, List.mem_cons, true_or, or_true])
    rf (chk_of_liveN tb0 (by dsimp only [J0, J0all]) chk) q hq (hr.mono le_rfl ?_)
  intro x hx
  rcases hx with hx | hx | hx
  · exact Or.inl (List.mem_toFinset.2 (List.mem_append_left _ (List.mem_toFinset.1 hx)))
  · exact Or.inr (Or.inl hx)
  · exact Or.inr (Or.inr hx)

end Inf

theorem inf_main : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803810 (5 * i.val + j.val)) C) := by
  rintro ⟨C, hM, _, hs, hR⟩
  exact PEqualNP.Outside.V_meta_123735__k11.Inf.lowR C.size (by omega) (PEqualNP.Outside.V_meta_123735__k11.Inf.bridge C hM hR)

end PEqualNP.Outside.V_meta_123735__k11

theorem PEqualNP.Outside.V_meta_123735__k11 : ((∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803810 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11803810 (5 * i.val + j.val)) C →
  11 ≤ C.size)) :=
  ⟨PEqualNP.Outside.V_meta_123735__k11.sup_main, fun C h1 h2 h3 => by
    by_contra h
    exact PEqualNP.Outside.V_meta_123735__k11.inf_main ⟨C, h1, h2, by omega, h3⟩⟩
