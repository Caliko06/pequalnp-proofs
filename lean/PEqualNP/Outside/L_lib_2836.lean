import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.Jensen
import PEqualNP.Defs.DeMorganFormula
import PEqualNP.Defs.BranchingProgram

namespace PEqualNP.Outside.L_lib_2836

open Classical

open PEqualNP.MetaComplexity

lemma sum_tau {M : ℕ} (g w : Fin M → Bool) :
    (∑ i, (if g i = w i then (1:ℝ) else -1)) =
      2 * ((Finset.univ.filter (fun i => g i = w i)).card : ℝ) - M := by
  rw [Finset.sum_ite]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg]
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin M))) (fun i => g i = w i)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  have h3 : ((Finset.univ.filter (fun i => g i = w i)).card : ℝ) +
      ((Finset.univ.filter (fun i => ¬ g i = w i)).card : ℝ) = M := by exact_mod_cast h
  linarith

lemma sum_single {α β : Type} [Fintype α] (G : Finset β) (h : α → β) (hh : ∀ a, h a ∈ G)
    (F : β → α → ℝ) (hF : ∀ b a, 0 ≤ F b a) :
    ∑ a, F (h a) a ≤ ∑ a, ∑ b ∈ G, F b a := by
  apply Finset.sum_le_sum; intro a _
  exact Finset.single_le_sum (f := fun b => F b a) (fun b _ => hF b a) (hh a)

lemma jensen_step (M : ℕ) (f : (Fin M → Bool) → ℝ) (B : ℝ) (hB : 0 < B)
    (h : ∑ w, Real.exp (f w) ≤ 2 ^ M * B) : (∑ w, f w) / 2 ^ M ≤ Real.log B := by
  have hcard : (Fintype.card (Fin M → Bool) : ℝ) = 2 ^ M := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hpos : (0:ℝ) < 2 ^ M := by positivity
  have hj := (convexOn_exp).map_sum_le (t := (Finset.univ : Finset (Fin M → Bool)))
    (w := fun _ => (1 / 2 ^ M : ℝ)) (p := f)
    (fun _ _ => by positivity)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]; field_simp)
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul] at hj
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hj
  rw [Real.le_log_iff_exp_le hB, div_eq_inv_mul, ← one_div]
  calc Real.exp (1 / 2 ^ M * ∑ w, f w) ≤ 1 / 2 ^ M * ∑ w, Real.exp (f w) := hj
    _ ≤ 1 / 2 ^ M * (2 ^ M * B) := by
        apply mul_le_mul_of_nonneg_left h; positivity
    _ = B := by field_simp

lemma sum_exp_eq {M : ℕ} (g : Fin M → Bool) (t : ℝ) :
    (∑ w : Fin M → Bool, Real.exp (t * (∑ i, (if g i = w i then (1:ℝ) else -1)))) =
      (Real.exp t + Real.exp (-t)) ^ M := by
  have e1 : ∀ w : Fin M → Bool, Real.exp (t * (∑ i, (if g i = w i then (1:ℝ) else -1))) =
      ∏ i, Real.exp (t * (if g i = w i then (1:ℝ) else -1)) := by
    intro w; rw [Finset.mul_sum, Real.exp_sum]
  simp only [e1]
  have e2 := (Finset.prod_univ_sum (fun _ : Fin M => (Finset.univ : Finset Bool))
    (fun i b => Real.exp (t * (if g i = b then (1:ℝ) else -1)))).symm
  rw [Fintype.piFinset_univ] at e2
  rw [e2]
  have e3 : ∀ i : Fin M, (∑ b ∈ (Finset.univ : Finset Bool),
      Real.exp (t * (if g i = b then (1:ℝ) else -1))) = Real.exp t + Real.exp (-t) := by
    intro i
    rw [Fintype.sum_bool]
    cases g i <;> simp <;> ring
  simp only [e3, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma core (M c : ℕ) (G : Finset (Fin M → Bool))
    (hG : Real.log G.card ≤ 4 / 5 * (1 + c))
    (h : (Fin M → Bool) → Fin M → Bool) (hh : ∀ w, h w ∈ G) :
    5 * (∑ w : Fin M → Bool, (Finset.univ.filter (fun i => h w i = w i)).card) ≤
      2 ^ M * (3 * M + 5 + 5 * c) := by
  have hcard : (Fintype.card (Fin M → Bool) : ℝ) = 2 ^ M := by
    simp [Fintype.card_bool, Fintype.card_fin]
  have hpos : (0:ℝ) < 2 ^ M := by positivity
  have hGpos : (0:ℝ) < G.card := by
    have : 0 < G.card := Finset.card_pos.mpr ⟨h (fun _ => true), hh _⟩
    exact_mod_cast this
  have hsum : (∑ w : Fin M → Bool, Real.exp (2/5 * (∑ i, (if h w i = w i then (1:ℝ) else -1)))) ≤
      2 ^ M * (G.card * Real.exp ((2/5:ℝ) ^ 2 / 2) ^ M) := by
    calc (∑ w : Fin M → Bool, Real.exp (2/5 * (∑ i, (if h w i = w i then (1:ℝ) else -1))))
        ≤ ∑ w : Fin M → Bool, ∑ g ∈ G,
            Real.exp (2/5 * (∑ i, (if g i = w i then (1:ℝ) else -1))) := by
          exact sum_single G h hh
            (fun g w => Real.exp (2/5 * (∑ i, (if g i = w i then (1:ℝ) else -1))))
            (fun _ _ => (Real.exp_pos _).le)
      _ = ∑ g ∈ G, ∑ w : Fin M → Bool,
            Real.exp (2/5 * (∑ i, (if g i = w i then (1:ℝ) else -1))) := Finset.sum_comm
      _ = ∑ g ∈ G, (Real.exp (2/5) + Real.exp (-(2/5))) ^ M := by
          apply Finset.sum_congr rfl; intro g _; exact sum_exp_eq g (2/5)
      _ ≤ ∑ g ∈ G, (2 * Real.exp ((2/5:ℝ) ^ 2 / 2)) ^ M := by
          apply Finset.sum_le_sum; intro g _
          apply pow_le_pow_left₀ (by positivity)
          have := Real.cosh_le_exp_half_sq (2/5)
          rw [Real.cosh_eq] at this
          linarith
      _ = 2 ^ M * (G.card * Real.exp ((2/5:ℝ) ^ 2 / 2) ^ M) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_pow]; ring
  set A : (Fin M → Bool) → ℝ := fun w => ((Finset.univ.filter (fun i => h w i = w i)).card : ℝ)
    with hA
  have hSA : ∀ w, 2/5 * (∑ i, (if h w i = w i then (1:ℝ) else -1)) = 4/5 * A w - 2/5 * M := by
    intro w; rw [sum_tau]; ring
  simp only [hSA] at hsum
  have hj := jensen_step M (fun w => 4/5 * A w - 2/5 * M) _ (by positivity) hsum
  rw [Real.log_mul hGpos.ne' (by positivity), Real.log_pow, Real.log_exp] at hj
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hcard, div_le_iff₀ hpos] at hj
  have hG2 := mul_le_mul_of_nonneg_left hG hpos.le
  have key : 5 * (∑ w, A w) ≤ 2 ^ M * (3 * M + 5 + 5 * c) := by nlinarith
  have e : (∑ w, A w) = ((∑ w : Fin M → Bool,
      (Finset.univ.filter (fun i => h w i = w i)).card : ℕ) : ℝ) := by
    rw [hA]; push_cast; rfl
  rw [e] at key
  exact_mod_cast key

lemma core2 (M c : ℕ) (G : Finset (Fin M → Bool))
    (hG : Real.log G.card ≤ 4 / 5 * (1 + c))
    (h : (Fin M → Bool) → Fin M → Bool) (hh : ∀ w, h w ∈ G)
    (fi : Fintype (Fin M → Bool)) (dec : ∀ w, DecidablePred (fun i => h w i = w i)) :
    5 * (@Finset.sum (Fin M → Bool) ℕ _ (@Finset.univ _ fi)
      (fun w => (@Finset.filter _ (fun i => h w i = w i) (dec w) Finset.univ).card)) ≤
      2 ^ M * (3 * M + 5 + 5 * c) := by
  have e1 : fi = Pi.instFintype := Subsingleton.elim _ _
  have e2 : dec = (fun w i => instDecidableEqBool (h w i) (w i)) := Subsingleton.elim _ _
  subst e1 e2
  exact core M c G hG h hh

/-- leaves reading the set J -/
def bl {d : ℕ} (J : Finset (Fin d)) : DMFormula d → ℕ
  | DMFormula.lit j _ => if j ∈ J then 1 else 0
  | DMFormula.and a b => bl J a + bl J b
  | DMFormula.or a b => bl J a + bl J b

def mg {d : ℕ} (J : Finset (Fin d)) (o y : Fin d → Bool) : Fin d → Bool :=
  fun j => if j ∈ J then y j else o j

lemma comb (op : Bool → Bool → Bool)
    (hop : ∀ c : Bool, (∀ x, op c x = x ∧ op x c = x) ∨ (∀ x, op c x = op c c ∧ op x c = op c c))
    {α : Type} [DecidableEq (α → Bool)] (SA SB : Finset (α → Bool)) (a b : ℕ)
    (hA : SA.card + 1 ≤ 2 ^ a) (hB : SB.card + 1 ≤ 2 ^ b)
    (rA rB : α → Bool)
    (mA : rA ∈ insert (fun _ => true) (insert (fun _ => false) SA))
    (mB : rB ∈ insert (fun _ => true) (insert (fun _ => false) SB)) :
    ∃ S : Finset (α → Bool), S.card + 1 ≤ 2 ^ (a + b) ∧
      (∀ rA' ∈ insert (fun _ => true) (insert (fun _ => false) SA),
       ∀ rB' ∈ insert (fun _ => true) (insert (fun _ => false) SB),
        (fun y => op (rA' y) (rB' y)) ∈ insert (fun _ => true) (insert (fun _ => false) S)) := by
  refine ⟨SA ∪ SB ∪ (SA ×ˢ SB).image (fun q y => op (q.1 y) (q.2 y)), ?_, ?_⟩
  · have h1 := Finset.card_union_le (SA ∪ SB) ((SA ×ˢ SB).image (fun q y => op (q.1 y) (q.2 y)))
    have h2 := Finset.card_union_le SA SB
    have h3 := Finset.card_image_le (s := SA ×ˢ SB) (f := fun q y => op (q.1 y) (q.2 y))
    rw [Finset.card_product] at h3
    rw [pow_add]
    nlinarith
  · intro rA' hA' rB' hB'
    have constcase : ∀ (c : Bool) (r : α → Bool),
        r ∈ insert (fun _ => true) (insert (fun _ => false) (SA ∪ SB ∪
          (SA ×ˢ SB).image (fun q y => op (q.1 y) (q.2 y)))) →
        (fun y => op c (r y)) ∈ insert (fun _ => true) (insert (fun _ => false) (SA ∪ SB ∪
          (SA ×ˢ SB).image (fun q y => op (q.1 y) (q.2 y)))) ∧
        (fun y => op (r y) c) ∈ insert (fun _ => true) (insert (fun _ => false) (SA ∪ SB ∪
          (SA ×ˢ SB).image (fun q y => op (q.1 y) (q.2 y)))) := by
      intro c r hr
      rcases hop c with h | h
      · have e1 : (fun y => op c (r y)) = r := funext fun y => (h (r y)).1
        have e2 : (fun y => op (r y) c) = r := funext fun y => (h (r y)).2
        rw [e1, e2]; exact ⟨hr, hr⟩
      · have e1 : (fun y => op c (r y)) = fun _ => op c c := funext fun y => (h (r y)).1
        have e2 : (fun y => op (r y) c) = fun _ => op c c := funext fun y => (h (r y)).2
        rw [e1, e2]
        cases op c c <;> simp
    simp only [Finset.mem_insert] at hA' hB'
    rcases hA' with rfl | rfl | hA'
    · refine (constcase true rB' ?_).1
      rcases hB' with rfl | rfl | hB' <;> simp_all
    · refine (constcase false rB' ?_).1
      rcases hB' with rfl | rfl | hB' <;> simp_all
    · rcases hB' with rfl | rfl | hB'
      · exact (constcase true rA' (by simp [hA'])).2
      · exact (constcase false rA' (by simp [hA'])).2
      · apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨(rA', rB'), Finset.mem_product.mpr ⟨hA', hB'⟩, rfl⟩

lemma fam {d : ℕ} (J : Finset (Fin d)) (φ : DMFormula d) :
    ∃ S : Finset ((Fin d → Bool) → Bool), S.card + 1 ≤ 2 ^ (bl J φ) ∧
      ∀ o, (fun y => φ.eval (mg J o y)) ∈
        insert (fun _ => true) (insert (fun _ => false) S) := by
  induction φ with
  | lit j b =>
    by_cases hj : j ∈ J
    · refine ⟨{fun y => if b then y j else !y j}, by simp [bl, hj], ?_⟩
      intro o
      apply Finset.mem_insert_of_mem; apply Finset.mem_insert_of_mem
      simp [DMFormula.eval, mg, hj]
    · refine ⟨∅, by simp [bl, hj], ?_⟩
      intro o
      have : (fun y => (DMFormula.lit j b).eval (mg J o y)) =
          fun _ => (if b then o j else !o j) := by
        funext y; simp [DMFormula.eval, mg, hj]
      rw [this]
      cases (if b then o j else !o j) <;> simp
  | and a b iha ihb =>
    obtain ⟨SA, hSA, mA⟩ := iha
    obtain ⟨SB, hSB, mB⟩ := ihb
    obtain ⟨S, hS, mS⟩ := comb (fun x y => x && y)
      (by intro c; cases c <;> simp) SA SB _ _ hSA hSB _ _ (mA (fun _ => false)) (mB (fun _ => false))
    exact ⟨S, by simpa [bl] using hS, fun o => by
      simpa [DMFormula.eval] using mS _ (mA o) _ (mB o)⟩
  | or a b iha ihb =>
    obtain ⟨SA, hSA, mA⟩ := iha
    obtain ⟨SB, hSB, mB⟩ := ihb
    obtain ⟨S, hS, mS⟩ := comb (fun x y => x || y)
      (by intro c; cases c <;> simp) SA SB _ _ hSA hSB _ _ (mA (fun _ => false)) (mB (fun _ => false))
    exact ⟨S, by simpa [bl] using hS, fun o => by
      simpa [DMFormula.eval] using mS _ (mA o) _ (mB o)⟩

lemma bl_sum {d p : ℕ} (bank : Fin p → Finset (Fin d))
    (hd : ∀ k l, k ≠ l → Disjoint (bank k) (bank l)) (φ : DMFormula d) :
    ∑ k, bl (bank k) φ ≤ φ.leaves := by
  induction φ with
  | lit j b =>
    simp only [bl, DMFormula.leaves]
    rw [← Finset.card_filter]
    apply Finset.card_le_one.mpr
    intro k hk l hl
    by_contra hne
    simp only [Finset.mem_filter] at hk hl
    exact Finset.disjoint_left.mp (hd k l hne) hk.2 hl.2
  | and a b iha ihb =>
    simp only [bl, DMFormula.leaves, Finset.sum_add_distrib]; omega
  | or a b iha ihb =>
    simp only [bl, DMFormula.leaves, Finset.sum_add_distrib]; omega

lemma log_bound (N L : ℕ) (hN : N ≤ 2 ^ L + 1) : Real.log N ≤ 4 / 5 * (1 + L) := by
  have h2 := Real.log_two_lt_d9
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases h0 : N = 0
  · simp [h0]; positivity
  have hle : (N : ℝ) ≤ 2 ^ (L + 1) := by
    have : N ≤ 2 ^ (L + 1) := by
      have := Nat.one_le_two_pow (n := L); rw [pow_succ]; omega
    exact_mod_cast this
  have := Real.log_le_log (by positivity) hle
  rw [Real.log_pow] at this
  push_cast at this
  nlinarith

lemma split {α β γ : Type} {_ : Fintype α} {_ : Fintype β} {_ : Fintype γ} (P : α × β × γ → Prop)
    {inst : DecidablePred P} :
    (Finset.univ.filter P).card =
      ∑ k, ∑ w : β, (@Finset.filter _ (fun i => P (k, w, i)) (fun i => inst (k, w, i))
        Finset.univ).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro k _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro w _
  rw [Finset.card_filter]


open PEqualNP.BranchingProgram

noncomputable def res (P : Program) (B : ℕ → Prop) (x : List Bool) : ℕ → ℕ → Next
  | 0, _ => Next.out false
  | F + 1, q =>
    match P[q]? with
    | none => Next.out false
    | some s =>
      if B s.var then Next.state q else
      match (if x.getD s.var false then s.hi else s.lo) with
      | Next.out b => Next.out b
      | Next.state q' => res P B x F q'

def val (P : Program) (x : List Bool) : Next → Bool
  | Next.out b => b
  | Next.state q => P.run x P.length q

lemma run_succ (P : Program) (x : List Bool) (F q : ℕ) : P.run x (F + 1) q =
    match P[q]? with
    | none => false
    | some s =>
      match (if x.getD s.var false then s.hi else s.lo) with
      | Next.out b => b
      | Next.state q' => P.run x F q' := rfl

lemma res_succ (P : Program) (B : ℕ → Prop) (x : List Bool) (F q : ℕ) : res P B x (F + 1) q =
    match P[q]? with
    | none => Next.out false
    | some s =>
      if B s.var then Next.state q else
      match (if x.getD s.var false then s.hi else s.lo) with
      | Next.out b => Next.out b
      | Next.state q' => res P B x F q' := rfl

lemma fwd_next {P : Program} (hF : P.Forward) {q : ℕ} {s : State} (hs : P[q]? = some s)
    {b : Bool} {q' : ℕ} (hn : (if b then s.hi else s.lo) = Next.state q') :
    q < q' ∧ q' < P.length := by
  apply hF q s hs q'
  cases b <;> simp at hn <;> simp [hn]

lemma none_of_ge {P : Program} {q : ℕ} (h : P.length ≤ q) : P[q]? = none :=
  List.getElem?_eq_none h

lemma run_mono {P : Program} (hF : P.Forward) (x : List Bool) :
    ∀ F q, P.length - q ≤ F → P.run x (F + 1) q = P.run x F q := by
  intro F
  induction F with
  | zero =>
    intro q hq
    rw [run_succ, none_of_ge (by omega)]; rfl
  | succ F ih =>
    intro q hq
    rw [run_succ P x (F + 1) q, run_succ P x F q]
    rcases hs : P[q]? with _ | s
    · rfl
    · simp only []
      cases hn : (if x.getD s.var false then s.hi else s.lo) with
      | out b => rfl
      | state q' =>
        have := fwd_next hF hs hn
        exact ih q' (by omega)

lemma res_mono {P : Program} (hF : P.Forward) (B : ℕ → Prop) (x : List Bool) :
    ∀ F q, P.length - q ≤ F → res P B x (F + 1) q = res P B x F q := by
  intro F
  induction F with
  | zero =>
    intro q hq
    rw [res_succ, none_of_ge (by omega)]; rfl
  | succ F ih =>
    intro q hq
    rw [res_succ P B x (F + 1) q, res_succ P B x F q]
    rcases hs : P[q]? with _ | s
    · rfl
    · simp only []
      by_cases hb : B s.var
      · rw [if_pos hb, if_pos hb]
      · rw [if_neg hb, if_neg hb]
        cases hn : (if x.getD s.var false then s.hi else s.lo) with
        | out b => rfl
        | state q' =>
          have := fwd_next hF hs hn
          exact ih q' (by omega)

lemma run_ex {P : Program} (hF : P.Forward) (x : List Bool) (q : ℕ) :
    ∀ k, P.run x (P.length - q + k) q = P.run x (P.length - q) q := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show P.length - q + (k + 1) = (P.length - q + k) + 1 by omega,
      run_mono hF x _ _ (by omega), ih]

lemma res_ex {P : Program} (hF : P.Forward) (B : ℕ → Prop) (x : List Bool) (q : ℕ) :
    ∀ k, res P B x (P.length - q + k) q = res P B x (P.length - q) q := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show P.length - q + (k + 1) = (P.length - q + k) + 1 by omega,
      res_mono hF B x _ _ (by omega), ih]

lemma run_eq {P : Program} (hF : P.Forward) (x : List Bool) (q F G : ℕ)
    (h1 : P.length - q ≤ F) (h2 : P.length - q ≤ G) : P.run x F q = P.run x G q := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h2
  rw [run_ex hF, run_ex hF]

lemma res_eq {P : Program} (hF : P.Forward) (B : ℕ → Prop) (x : List Bool) (q F G : ℕ)
    (h1 : P.length - q ≤ F) (h2 : P.length - q ≤ G) : res P B x F q = res P B x G q := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le h2
  rw [res_ex hF, res_ex hF]

lemma run_val {P : Program} (hF : P.Forward) (B : ℕ → Prop) (x : List Bool) :
    ∀ F q, P.length - q ≤ F → P.run x F q = val P x (res P B x F q) := by
  intro F
  induction F with
  | zero =>
    intro q hq
    rfl
  | succ F ih =>
    intro q hq
    rcases hs : P[q]? with _ | s
    · rw [run_succ, res_succ, hs]; rfl
    · by_cases hb : B s.var
      · rw [res_succ, hs]
        simp only [hb, if_true, val]
        exact run_eq hF x q _ _ (by omega) (by omega)
      · rw [run_succ, res_succ, hs]
        simp only [hb, if_false]
        cases hn : (if x.getD s.var false then s.hi else s.lo) with
        | out b => rfl
        | state q' =>
          have := fwd_next hF hs hn
          exact ih q' (by omega)

lemma res_state {P : Program} (hF : P.Forward) (B : ℕ → Prop) (x : List Bool) :
    ∀ F q q₂, res P B x F q = Next.state q₂ →
      q ≤ q₂ ∧ ∃ s₂ : State, P[q₂]? = some s₂ ∧ B s₂.var := by
  intro F
  induction F with
  | zero => intro q q₂ h; simp [res] at h
  | succ F ih =>
    intro q q₂ h
    rw [res_succ] at h
    rcases hs : P[q]? with _ | s
    · rw [hs] at h; simp at h
    · rw [hs] at h
      simp only [] at h
      by_cases hb : B s.var
      · rw [if_pos hb] at h
        simp at h; subst h; exact ⟨le_refl _, s, hs, hb⟩
      · rw [if_neg hb] at h
        cases hn : (if x.getD s.var false then s.hi else s.lo) with
        | out b => rw [hn] at h; simp at h
        | state q' =>
          rw [hn] at h
          have := fwd_next hF hs hn
          obtain ⟨h1, h2⟩ := ih q' q₂ h
          exact ⟨by omega, h2⟩

lemma res_indep {P : Program} (B : ℕ → Prop) (x x' : List Bool)
    (H : ∀ v, ¬ B v → x.getD v false = x'.getD v false) :
    ∀ F q, res P B x F q = res P B x' F q := by
  intro F
  induction F with
  | zero => intro q; rfl
  | succ F ih =>
    intro q
    rw [res_succ, res_succ]
    rcases hs : P[q]? with _ | s
    · rfl
    · simp only []
      by_cases hb : B s.var
      · rw [if_pos hb, if_pos hb]
      · rw [if_neg hb, if_neg hb, H s.var hb]
        cases (if x'.getD s.var false then s.hi else s.lo) with
        | out b => rfl
        | state q' => exact ih q'

lemma bank_eq {P : Program} (hF : P.Forward) (B : ℕ → Prop) (x x' : List Bool)
    (Hb : ∀ v, B v → x.getD v false = x'.getD v false)
    (HT : ∀ (q₁ : ℕ) (s : State), P[q₁]? = some s → B s.var → ∀ q',
      (s.lo = Next.state q' ∨ s.hi = Next.state q') →
        res P B x P.length q' = res P B x' P.length q') :
    ∀ (m q₁ : ℕ) (s : State), P.length - q₁ = m → P[q₁]? = some s → B s.var →
      P.run x P.length q₁ = P.run x' P.length q₁ := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro q₁ s hm hs hb
  have hlt : q₁ < P.length := by
    by_contra hc; rw [none_of_ge (by omega)] at hs; simp at hs
  obtain ⟨N, hN⟩ : ∃ N, P.length = N + 1 := ⟨P.length - 1, by omega⟩
  rw [hN, run_succ, run_succ, hs]
  simp only []
  rw [Hb s.var hb]
  cases hn : (if x'.getD s.var false then s.hi else s.lo) with
  | out b => rfl
  | state q' =>
    have hfw := fwd_next hF hs hn
    have hq' : s.lo = Next.state q' ∨ s.hi = Next.state q' := by
      by_cases hx : x'.getD s.var false = true
      · rw [if_pos hx] at hn; exact Or.inr hn
      · rw [if_neg hx] at hn; exact Or.inl hn
    have hT := HT q₁ s hs hb q' hq'
    dsimp only
    rw [run_val hF B x N q' (by omega), run_val hF B x' N q' (by omega),
      res_eq hF B x q' N P.length (by omega) (by omega),
      res_eq hF B x' q' N P.length (by omega) (by omega), hT]
    cases hr : res P B x' P.length q' with
    | out b => rfl
    | state q₂ =>
      obtain ⟨hle, s₂, hs₂, hb₂⟩ := res_state hF B x' _ _ _ hr
      simp only [val]
      exact ih (P.length - q₂) (by omega) q₂ s₂ rfl hs₂ hb₂

lemma eval_eq {P : Program} (hF : P.Forward) (B : ℕ → Prop) (x x' : List Bool)
    (Hb : ∀ v, B v → x.getD v false = x'.getD v false)
    (HT : ∀ (q₁ : ℕ) (s : State), P[q₁]? = some s → B s.var → ∀ q',
      (s.lo = Next.state q' ∨ s.hi = Next.state q') →
        res P B x P.length q' = res P B x' P.length q')
    (H0 : res P B x P.length 0 = res P B x' P.length 0) :
    P.eval x = P.eval x' := by
  unfold Program.eval
  rw [run_val hF B x _ 0 (by omega), run_val hF B x' _ 0 (by omega), H0]
  cases hr : res P B x' P.length 0 with
  | out b => rfl
  | state q₂ =>
    obtain ⟨_, s₂, hs₂, hb₂⟩ := res_state hF B x' _ _ _ hr
    simp only [val]
    exact bank_eq hF B x x' Hb HT _ q₂ s₂ rfl hs₂ hb₂

lemma card_image_factor {α β γ : Type} [Fintype α] [DecidableEq β] [DecidableEq γ]
    (f : α → β) (g : α → γ) (h : ∀ a b, g a = g b → f a = f b) :
    (Finset.univ.image f).card ≤ (Finset.univ.image g).card := by
  rcases isEmpty_or_nonempty α with he | hne
  · simp [Finset.univ_eq_empty]
  have hsub : Finset.univ.image f ⊆ (Finset.univ.image g).image
      (fun c => if hc : ∃ a, g a = c then f hc.choose else f (Classical.arbitrary α)) := by
    intro y hy
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hy
    refine Finset.mem_image.mpr ⟨g a, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    have hc : ∃ a', g a' = g a := ⟨a, rfl⟩
    rw [dif_pos hc]
    exact h _ _ hc.choose_spec
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

lemma getD_ofFn {d : ℕ} (f : Fin d → Bool) (v : ℕ) :
    (List.ofFn f).getD v false = if h : v < d then f ⟨v, h⟩ else false := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  by_cases h : v < d <;> simp [h]

/-- the bank state indices -/
noncomputable def bkS (P : Program) (B : ℕ → Prop) : Finset ℕ :=
  (Finset.range P.length).filter (fun q => ∃ s, P[q]? = some s ∧ B s.var)

lemma mem_bkS {P : Program} {B : ℕ → Prop} {q : ℕ} :
    q ∈ bkS P B ↔ q < P.length ∧ ∃ s : State, P[q]? = some s ∧ B s.var := by
  unfold bkS; simp only [Finset.mem_filter, Finset.mem_range]

def loT (P : Program) (q : ℕ) : ℕ :=
  match P[q]? with
  | some s => (match s.lo with | Next.state a => a | Next.out _ => 0)
  | none => 0

def hiT (P : Program) (q : ℕ) : ℕ :=
  match P[q]? with
  | some s => (match s.hi with | Next.state a => a | Next.out _ => 0)
  | none => 0

lemma bp_family {d : ℕ} (P : Program) (hF : P.Forward) (J : Finset (Fin d)) :
    ∃ G : Finset ((Fin d → Bool) → Bool),
      G.card ≤ ((bkS P (fun v => ∃ j ∈ J, (j : ℕ) = v)).card + 2) ^
        (2 * (bkS P (fun v => ∃ j ∈ J, (j : ℕ) = v)).card + 1) ∧
      ∀ o, (fun y => P.eval (List.ofFn (mg J o y))) ∈ G := by
  set B : ℕ → Prop := fun v => ∃ j ∈ J, (j : ℕ) = v with hB
  set Bk := bkS P B with hBk
  set T : Finset ℕ := insert 0 (Bk.biUnion (fun q => {loT P q, hiT P q})) with hT
  set C : Finset Next := insert (Next.out false) (insert (Next.out true) (Bk.image Next.state))
    with hC
  let g : (Fin d → Bool) → (∀ t ∈ T, Next) := fun o t _ =>
    res P B (List.ofFn (mg J o (fun _ => false))) P.length t
  refine ⟨Finset.univ.image (fun o => fun y => P.eval (List.ofFn (mg J o y))), ?_,
    fun o => Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hfac : ∀ a b, g a = g b →
      (fun y => P.eval (List.ofFn (mg J a y))) = (fun y => P.eval (List.ofFn (mg J b y))) := by
    intro a b hab
    funext y
    have hind : ∀ o, ∀ F q, res P B (List.ofFn (mg J o y)) F q =
        res P B (List.ofFn (mg J o (fun _ => false))) F q := by
      intro o
      apply res_indep
      intro v hv
      rw [getD_ofFn, getD_ofFn]
      by_cases h : v < d
      · rw [dif_pos h, dif_pos h]
        have : (⟨v, h⟩ : Fin d) ∉ J := fun hm => hv ⟨⟨v, h⟩, hm, rfl⟩
        simp [mg, this]
      · rw [dif_neg h, dif_neg h]
    have hgT : ∀ t ∈ T, res P B (List.ofFn (mg J a y)) P.length t =
        res P B (List.ofFn (mg J b y)) P.length t := by
      intro t ht
      rw [hind a, hind b]
      exact congrFun (congrFun hab t) ht
    apply eval_eq hF B
    · intro v hv
      obtain ⟨j, hj, rfl⟩ := hv
      rw [getD_ofFn, getD_ofFn, dif_pos j.isLt, dif_pos j.isLt]
      simp [mg, hj]
    · intro q₁ s hs hb q' hq'
      apply hgT
      have hq1 : q₁ ∈ Bk := by
        rw [hBk, mem_bkS]
        refine ⟨?_, s, hs, hb⟩
        by_contra hc; rw [none_of_ge (by omega)] at hs; simp at hs
      apply Finset.mem_insert_of_mem
      apply Finset.mem_biUnion.mpr
      refine ⟨q₁, hq1, ?_⟩
      rcases hq' with h | h
      · simp [loT, hs, h]
      · simp [hiT, hs, h]
    · exact hgT 0 (Finset.mem_insert_self _ _)
  calc (Finset.univ.image (fun o => fun y => P.eval (List.ofFn (mg J o y)))).card
      ≤ (Finset.univ.image g).card := card_image_factor _ g hfac
    _ ≤ (T.pi (fun _ => C)).card := by
        apply Finset.card_le_card
        intro r hr
        obtain ⟨o, _, rfl⟩ := Finset.mem_image.mp hr
        rw [Finset.mem_pi]
        intro t ht
        show res P B (List.ofFn (mg J o (fun _ => false))) P.length t ∈ C
        cases hres : res P B (List.ofFn (mg J o (fun _ => false))) P.length t with
        | out b => cases b <;> simp [hC]
        | state q₂ =>
          obtain ⟨_, s₂, hs₂, hb₂⟩ := res_state hF B _ _ _ _ hres
          have : q₂ ∈ Bk := by
            rw [hBk, mem_bkS]
            refine ⟨?_, s₂, hs₂, hb₂⟩
            by_contra hc; rw [none_of_ge (by omega)] at hs₂; simp at hs₂
          simp [hC, this]
    _ = C.card ^ T.card := by rw [Finset.card_pi, Finset.prod_const]
    _ ≤ (Bk.card + 2) ^ (2 * Bk.card + 1) := by
        have hCc : C.card ≤ Bk.card + 2 := by
          have h1 := Finset.card_insert_le (Next.out false) (insert (Next.out true) (Bk.image Next.state))
          have h2 := Finset.card_insert_le (Next.out true) (Bk.image Next.state)
          have h3 := Finset.card_image_le (s := Bk) (f := Next.state)
          rw [hC]; omega
        have hTc : T.card ≤ 2 * Bk.card + 1 := by
          have h1 := Finset.card_insert_le 0 (Bk.biUnion (fun q => {loT P q, hiT P q}))
          have h2 := Finset.card_biUnion_le (s := Bk) (t := fun q => ({loT P q, hiT P q} : Finset ℕ))
          have h3 : ∑ q ∈ Bk, ({loT P q, hiT P q} : Finset ℕ).card ≤ ∑ q ∈ Bk, 2 :=
            Finset.sum_le_sum (fun q _ => Finset.card_le_two)
          simp only [Finset.sum_const, smul_eq_mul] at h3
          rw [hT]; omega
        calc C.card ^ T.card ≤ (Bk.card + 2) ^ T.card := Nat.pow_le_pow_left hCc _
          _ ≤ (Bk.card + 2) ^ (2 * Bk.card + 1) := Nat.pow_le_pow_right (by omega) hTc

lemma bk_sum {d p : ℕ} (bank : Fin p → Finset (Fin d))
    (hd : ∀ k l, k ≠ l → Disjoint (bank k) (bank l)) (P : Program) :
    ∑ k, (bkS P (fun v => ∃ j ∈ bank k, (j : ℕ) = v)).card ≤ P.length := by
  unfold bkS
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  calc ∑ q ∈ Finset.range P.length, ∑ k : Fin p,
        (if ∃ s, P[q]? = some s ∧ ∃ j ∈ bank k, (j : ℕ) = s.var then 1 else 0)
      ≤ ∑ q ∈ Finset.range P.length, 1 := by
        apply Finset.sum_le_sum
        intro q _
        rw [← Finset.card_filter]
        apply Finset.card_le_one.mpr
        intro k hk l hl
        by_contra hne
        simp only [Finset.mem_filter] at hk hl
        obtain ⟨s, hs, j, hj, hjv⟩ := hk.2
        obtain ⟨s', hs', j', hj', hjv'⟩ := hl.2
        rw [hs] at hs'
        cases hs'
        have : j = j' := Fin.ext (by omega)
        subst this
        exact Finset.disjoint_left.mp (hd k l hne) hj hj'
    _ = P.length := by simp

lemma log_bound2 (N L : ℕ) (hN : N ≤ 2 ^ (L + 1)) : Real.log N ≤ 4 / 5 * (1 + L) := by
  have h2 := Real.log_two_lt_d9
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases h0 : N = 0
  · simp [h0]; positivity
  have hle : (N : ℝ) ≤ 2 ^ (L + 1) := by exact_mod_cast hN
  have := Real.log_le_log (by positivity) hle
  rw [Real.log_pow] at this
  push_cast at this
  nlinarith

lemma count_bound (s l M : ℕ) (hM : M < 2 ^ (l + 1)) (hs : s + 2 ≤ 2 ^ (l + 1)) :
    (s + 2) ^ (2 * s + 1) ≤ 2 ^ ((2 * l + 4) * s + 1) := by
  rcases Nat.lt_or_ge l s with h | h
  · calc (s + 2) ^ (2 * s + 1) ≤ (2 ^ (l + 1)) ^ (2 * s + 1) := Nat.pow_le_pow_left hs _
      _ = 2 ^ ((l + 1) * (2 * s + 1)) := by rw [← pow_mul]
      _ ≤ 2 ^ ((2 * l + 4) * s + 1) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  · have h2 : s + 2 ≤ 2 ^ (s + 1) := by
      have : s + 1 < 2 ^ (s + 1) := Nat.lt_two_pow_self
      omega
    calc (s + 2) ^ (2 * s + 1) ≤ (2 ^ (s + 1)) ^ (2 * s + 1) := Nat.pow_le_pow_left h2 _
      _ = 2 ^ ((s + 1) * (2 * s + 1)) := by rw [← pow_mul]
      _ ≤ 2 ^ ((2 * l + 4) * s + 1) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

lemma triv (M c : ℕ) (h : (Fin M → Bool) → Fin M → Bool) (hc : 2 * M ≤ 5 + 5 * c)
    (fi : Fintype (Fin M → Bool)) (dec : ∀ w, DecidablePred (fun i => h w i = w i)) :
    5 * (@Finset.sum (Fin M → Bool) ℕ _ (@Finset.univ _ fi)
      (fun w => (@Finset.filter _ (fun i => h w i = w i) (dec w) Finset.univ).card)) ≤
      2 ^ M * (3 * M + 5 + 5 * c) := by
  have e1 : fi = Pi.instFintype := Subsingleton.elim _ _
  subst e1
  have : (∑ w : Fin M → Bool, (@Finset.filter _ (fun i => h w i = w i) (dec w) Finset.univ).card)
      ≤ ∑ w : Fin M → Bool, M := by
    apply Finset.sum_le_sum; intro w _
    exact (Finset.card_filter_le _ _).trans (by simp)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, smul_eq_mul] at this
  have h2 := Nat.mul_le_mul_left (2 ^ M) hc
  nlinarith

end PEqualNP.Outside.L_lib_2836

theorem PEqualNP.Outside.L_lib_2836 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ (d p M : Nat) (bank : Fin p → Finset (Fin d)),
  0 < M → (∀ k l, k ≠ l → Disjoint (bank k) (bank l)) →
  let Word := Fin M → Bool
  ∀ (outside : Fin p → Word → Fin d → Bool)
    (query : Fin p → Fin M → Fin d → Bool),
    let wins := fun (eval : (Fin d → Bool) → Bool) =>
      (Finset.univ.filter (fun z : Fin p × Word × Fin M =>
        eval (fun j => if j ∈ bank z.1 then query z.1 z.2.2 j
                       else outside z.1 z.2.1 j) = z.2.1 z.2.2)).card
    let bound := fun (charge : Nat) => 2^M * ((3*M+5)*p + 5*charge)
    (∀ F : PEqualNP.MetaComplexity.DMFormula d,
      5 * wins F.eval ≤ bound F.leaves) ∧
    ∀ P : PEqualNP.BranchingProgram.Program, P.Forward → P.ReadsBelow d →
      5 * wins (fun x => P.eval (List.ofFn x)) ≤
        bound ((2 * Nat.log2 M + 4) * P.size)) := by
  intro d p M bank hM hd Word outside query wins bound
  simp only [wins, bound, Word]
  open PEqualNP.Outside.L_lib_2836 in
  constructor
  · intro F
    rw [split]
    have hb := bl_sum bank hd F
    refine le_trans (b := ∑ k : Fin p, 2 ^ M * (3 * M + 5 + 5 * bl (bank k) F)) ?_ ?_
    · rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro k _
      obtain ⟨S, hS, mS⟩ := fam (bank k) F
      refine core2 M (bl (bank k) F)
        ((insert (fun _ => true) (insert (fun _ => false) S)).image
          (fun r i => r (query k i))) ?_ _ ?_ _ _
      · apply log_bound
        have := Finset.card_image_le (s := insert (fun _ => true) (insert (fun _ => false) S))
          (f := fun (r : (Fin d → Bool) → Bool) i => r (query k i))
        have h2 := Finset.card_insert_le (fun _ : Fin d → Bool => true)
          (insert (fun _ => false) S)
        have h3 := Finset.card_insert_le (fun _ : Fin d → Bool => false) S
        omega
      · intro w
        refine Finset.mem_image.mpr ⟨_, mS (outside k w), ?_⟩
        funext i
        simp only [mg]
        congr 1
    · rw [← Finset.mul_sum]
      apply Nat.mul_le_mul_left
      rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum]
      simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      nlinarith
  · intro P hF hR
    rw [split]
    have hb := bk_sum bank hd P
    have hlog := Nat.lt_log2_self (n := M)
    refine le_trans (b := ∑ k : Fin p, 2 ^ M * (3 * M + 5 + 5 *
      ((2 * Nat.log2 M + 4) * (bkS P (fun v => ∃ j ∈ bank k, (j : ℕ) = v)).card))) ?_ ?_
    · rw [Finset.mul_sum]
      apply Finset.sum_le_sum; intro k _
      obtain ⟨G, hG, mG⟩ := bp_family P hF (bank k)
      set s := (bkS P (fun v => ∃ j ∈ bank k, (j : ℕ) = v)).card with hs
      by_cases hbig : s + 2 ≤ 2 ^ (Nat.log2 M + 1)
      · refine core2 M ((2 * Nat.log2 M + 4) * s)
          (G.image (fun r i => r (query k i))) ?_ _ ?_ _ _
        · apply log_bound2
          have := Finset.card_image_le (s := G)
            (f := fun (r : (Fin d → Bool) → Bool) i => r (query k i))
          have := count_bound s (Nat.log2 M) M hlog hbig
          omega
        · intro w
          refine Finset.mem_image.mpr ⟨_, mG (outside k w), ?_⟩
          funext i
          simp only [mg]
          congr 2
      · apply triv
        have : 2 ^ (Nat.log2 M + 1) ≤ s + 2 := by omega
        nlinarith
    · rw [← Finset.mul_sum]
      apply Nat.mul_le_mul_left
      rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, ← Finset.mul_sum]
      simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul, PEqualNP.BranchingProgram.Program.size]
      nlinarith
