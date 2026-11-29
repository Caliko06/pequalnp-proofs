import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.LinearCombination

namespace PEqualNP.Outside.L_lib_2775

inductive Wk {E V : Type} (A : Finset E) (s t : E → V) : V → V → List E → Prop
  | nil (x : V) : Wk A s t x x []
  | cons (e : E) (l : List E) (y : V) : e ∈ A → Wk A s t (t e) y l → Wk A s t (s e) y (e :: l)

theorem zkey : ∀ a b c f : ZMod 2, a + (f + c) = 0 → b + c = 0 → f = a + b := by decide

section H
variable {E V : Type} {A : Finset E} {s t : E → V}

theorem wk_append {x y z : V} {l m : List E} (h1 : Wk A s t x y l) (h2 : Wk A s t y z m) :
    Wk A s t x z (l ++ m) := by
  induction h1 with
  | nil x => simpa using h2
  | cons e l y he _ ih => exact Wk.cons e _ z he (ih h2)

theorem wk_split {x z : V} {l1 l2 : List E} (h : Wk A s t x z (l1 ++ l2)) :
    ∃ y, Wk A s t x y l1 ∧ Wk A s t y z l2 := by
  induction l1 generalizing x with
  | nil => exact ⟨x, Wk.nil x, by simpa using h⟩
  | cons e l1 ih =>
    rw [List.cons_append] at h
    cases h with
    | cons _ _ _ he h' =>
      obtain ⟨y, h1, h2⟩ := ih h'
      exact ⟨y, Wk.cons e l1 y he h1, h2⟩

theorem wk_mem {x y : V} {l : List E} (h : Wk A s t x y l) : ∀ e ∈ l, e ∈ A := by
  induction h with
  | nil x => simp
  | cons e l y he _ ih =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · exact he
    · exact ih g hg

theorem wk_count [dec : ∀ P : Prop, Decidable P] {x y : V} {l : List E} (h : Wk A s t x y l) (j : V) :
    (l.filter (fun e => decide (s e = j))).length + (if y = j then 1 else 0) =
    (l.filter (fun e => decide (t e = j))).length + (if x = j then 1 else 0) := by
  induction h with
  | nil x => simp
  | cons e l y he _ ih =>
    simp only [List.filter_cons]
    by_cases h1 : s e = j <;> by_cases h2 : t e = j <;> simp [h1, h2] at ih ⊢ <;> linarith

theorem dup_split : ∀ {l : List E}, ¬ l.Nodup → ∃ a b c e, l = a ++ e :: (b ++ e :: c)
  | [], h => absurd List.nodup_nil h
  | x :: l, h => by
    by_cases hx : x ∈ l
    · obtain ⟨b, c, rfl⟩ := List.append_of_mem hx
      exact ⟨[], b, c, x, rfl⟩
    · have : ¬ l.Nodup := fun hl => h (List.nodup_cons.mpr ⟨hx, hl⟩)
      obtain ⟨a, b, c, e, rfl⟩ := dup_split this
      exact ⟨x :: a, b, c, e, rfl⟩

theorem closed_zero [dec : ∀ P : Prop, Decidable P] (F : E → ZMod 2)
    (H : ∀ B : Finset E, B ⊆ A →
      (∀ j : V, (B.filter (fun e => s e = j)).card = (B.filter (fun e => t e = j)).card) →
      ∑ e ∈ B, F e = 0) :
    ∀ (n : ℕ) (l : List E) (x : V), l.length = n → Wk A s t x x l → (l.map F).sum = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l x hn hw
    by_cases hnd : l.Nodup
    · have key : ∀ p : E → Prop, (l.toFinset.filter p).card = (l.filter (fun e => decide (p e))).length := by
        intro p
        have : l.toFinset.filter p = (l.filter (fun e => decide (p e))).toFinset := by
          ext g; simp
        rw [this, List.toFinset_card_of_nodup (hnd.filter _)]
      have hB := H l.toFinset (fun e he => wk_mem hw e (List.mem_toFinset.mp he)) (by
        intro j
        rw [key, key]
        exact Nat.add_right_cancel (wk_count hw j))
      rw [List.sum_toFinset F hnd] at hB
      exact hB
    · obtain ⟨a, b, c, e, rfl⟩ := dup_split hnd
      obtain ⟨z, hz1, hz2⟩ := wk_split hw
      cases hz2 with
      | cons _ _ _ he hz3 =>
        obtain ⟨w, hw1, hw2⟩ := wk_split hz3
        cases hw2 with
        | cons _ _ _ he' hw3 =>
          have c1 := Wk.cons e b _ he hw1
          have c2 := wk_append hz1 (Wk.cons e c _ he hw3)
          simp only [List.length_append, List.length_cons] at hn
          have s1 := ih (b.length + 1) (by linarith) (e :: b) _ rfl c1
          have s2 := ih (a.length + c.length + 1) (by linarith) (a ++ e :: c) _ (by simp; linarith) c2
          simp [List.map_append, List.sum_append] at s1 s2 ⊢
          linear_combination s1 + s2

theorem fib_eq [Fintype V] [dec : ∀ P : Prop, Decidable P] {B : Finset E}
    (hbal : ∀ j : V, (B.filter (fun e => s e = j)).card = (B.filter (fun e => t e = j)).card)
    (P : V → Prop) :
    (B.filter (fun g => P (s g))).card = (B.filter (fun g => P (t g))).card := by
  have key : ∀ f : E → V, (B.filter (fun g => P (f g))).card =
      ∑ b ∈ Finset.univ.filter P, (B.filter (fun g => f g = b)).card := by
    intro f
    rw [Finset.card_eq_sum_card_fiberwise (f := f) (t := Finset.univ.filter P)
      (by intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)]
    refine Finset.sum_congr rfl (fun b hb => ?_)
    have hb' : P b := by simpa using hb
    congr 1
    ext g
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hg, _⟩, h⟩
      exact ⟨hg, h⟩
    · rintro ⟨hg, h⟩
      exact ⟨⟨hg, h ▸ hb'⟩, h⟩
  rw [key s, key t]
  exact Finset.sum_congr rfl (fun b _ => hbal b)

theorem back_walk [Fintype V] [dec : ∀ P : Prop, Decidable P] {B : Finset E} (hBA : B ⊆ A)
    (hbal : ∀ j : V, (B.filter (fun e => s e = j)).card = (B.filter (fun e => t e = j)).card)
    {e : E} (heB : e ∈ B) : ∃ l, Wk A s t (t e) (s e) l := by
  have hP := fib_eq hbal
  let R : V → Prop := fun x => Relation.ReflTransGen (fun a b => ∃ g ∈ B, s g = a ∧ t g = b) (t e) x
  have hconv : ∀ x, R x → ∃ l, Wk A s t (t e) x l := by
    intro x hx
    induction hx with
    | refl => exact ⟨[], Wk.nil _⟩
    | tail _ hstep ih =>
      obtain ⟨l, hl⟩ := ih
      obtain ⟨g, hg, rfl, rfl⟩ := hstep
      exact ⟨l ++ [g], wk_append hl (Wk.cons g [] _ (hBA hg) (Wk.nil _))⟩
  by_contra hno
  have hsR : ¬ R (s e) := fun h => hno (hconv _ h)
  have hsub : B.filter (fun g => R (s g)) ⊆ B.filter (fun g => R (t g)) := by
    intro g hg
    simp only [Finset.mem_filter] at hg ⊢
    exact ⟨hg.1, Relation.ReflTransGen.tail hg.2 ⟨g, hg.1, rfl, rfl⟩⟩
  have hlt : B.filter (fun g => R (s g)) ⊂ B.filter (fun g => R (t g)) := by
    rw [Finset.ssubset_iff_of_subset hsub]
    exact ⟨e, by simp only [Finset.mem_filter]; exact ⟨heB, Relation.ReflTransGen.refl⟩, by
      simp only [Finset.mem_filter]; exact fun h => hsR h.2⟩
  have := Finset.card_lt_card hlt
  rw [hP R] at this
  exact lt_irrefl _ this

theorem pot [Fintype V] [dec : ∀ P : Prop, Decidable P] (F : E → ZMod 2)
    (hcov : ∀ e ∈ A, ∃ B : Finset E, B ⊆ A ∧ e ∈ B ∧
      ∀ j : V, (B.filter (fun e => s e = j)).card = (B.filter (fun e => t e = j)).card)
    (H : ∀ B : Finset E, B ⊆ A →
      (∀ j : V, (B.filter (fun e => s e = j)).card = (B.filter (fun e => t e = j)).card) →
      ∑ e ∈ B, F e = 0) :
    ∃ φ : V → ZMod 2, ∀ e ∈ A, F e = φ (s e) + φ (t e) := by
  have hback : ∀ e ∈ A, ∃ l, Wk A s t (t e) (s e) l := by
    intro e he
    obtain ⟨B, hBA, heB, hb⟩ := hcov e he
    exact back_walk hBA hb heB
  have hsym : ∀ {x y : V} {l : List E}, Wk A s t x y l → ∃ m, Wk A s t y x m := by
    intro x y l h
    induction h with
    | nil x => exact ⟨[], Wk.nil x⟩
    | cons e l y he _ ih =>
      obtain ⟨m, hm⟩ := ih
      obtain ⟨l2, hl2⟩ := hback e he
      exact ⟨m ++ l2, wk_append hm hl2⟩
  let ρ : Setoid V := ⟨fun x y => ∃ l, Wk A s t x y l,
    ⟨fun x => ⟨[], Wk.nil x⟩, fun ⟨_, h⟩ => hsym h,
      fun ⟨l, h1⟩ ⟨m, h2⟩ => ⟨l ++ m, wk_append h1 h2⟩⟩⟩
  let rep : V → V := fun x => Quotient.out (Quotient.mk ρ x)
  have hrep : ∀ x, ∃ l, Wk A s t (rep x) x l := fun x => Quotient.mk_out (s := ρ) x
  choose P hP using hrep
  refine ⟨fun x => ((P x).map F).sum, ?_⟩
  intro e he
  have hst : ρ.r (s e) (t e) := ⟨[e], Wk.cons e [] _ he (Wk.nil _)⟩
  have hts : ρ.r (t e) (s e) := by
    obtain ⟨l, hl⟩ := hst
    exact hsym hl
  have hr : rep (t e) = rep (s e) := by
    show Quotient.out (Quotient.mk ρ (t e)) = Quotient.out (Quotient.mk ρ (s e))
    rw [Quotient.sound hts]
  have hPt := hP (t e)
  rw [hr] at hPt
  obtain ⟨Q, hQ⟩ := hsym hPt
  have c1 := closed_zero F H _ (P (s e) ++ e :: Q) (rep (s e)) rfl
    (wk_append (hP (s e)) (Wk.cons e Q _ he hQ))
  have c2 := closed_zero F H _ (P (t e) ++ Q) (rep (s e)) rfl (wk_append hPt hQ)
  simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at c1 c2
  exact zkey _ _ _ _ c1 c2


theorem card_filter_sum {α : Type} [Fintype α] [dec : ∀ P : Prop, Decidable P] (X : Finset α)
    (p : α → Prop) : (X.filter p).card = ∑ a, if (a ∈ X ∧ p a) then 1 else 0 := by
  have : X.filter p = Finset.univ.filter (fun a => a ∈ X ∧ p a) := by ext a; simp
  rw [this, Finset.card_filter]

end H

theorem projq (n : ℕ) (W : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Module.Projective (ZMod 2) ((Fin n → ZMod 2) ⧸ W) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact @Module.Projective.of_free _ _ _ _ _ (Module.Free.of_divisionRing (ZMod 2) _)

theorem zeq : ∀ a b : ZMod 2, 0 = a + b → a = b := by decide
theorem zdbl : ∀ a : ZMod 2, a + a = 0 := by decide

noncomputable def ind (p : Prop) : ZMod 2 := @ite (ZMod 2) p (Classical.propDecidable p) 1 0

def Lsub (n v : ℕ) (supp : Finset (Fin n)) (a b : Fin n → Fin v) :
    Submodule (ZMod 2) (Fin n → ZMod 2) where
  carrier := {g | (∀ i, g i ≠ 0 → i ∈ supp) ∧
    ∀ j : Fin v, ∑ i, g i * ind (a i = j) = ∑ i, g i * ind (b i = j)}
  ; add_mem' := by
    rintro g1 g2 ⟨h1s, h1e⟩ ⟨h2s, h2e⟩
    refine ⟨fun i hi => ?_, fun j => ?_⟩
    · by_contra hn
      apply hi
      have a1 : g1 i = 0 := by by_contra h; exact hn (h1s i h)
      have a2 : g2 i = 0 := by by_contra h; exact hn (h2s i h)
      simp [a1, a2]
    · simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h1e j, h2e j]
  zero_mem' := by simp
  smul_mem' := by
    rintro c g ⟨hs, he⟩
    refine ⟨fun i hi => hs i ?_, fun j => ?_⟩
    · intro h0; apply hi; simp [h0]
    · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, he j]

theorem vsum2 {n : ℕ} [dec : ∀ P : Prop, Decidable P] (Y : Finset (Fin n)) (c : Fin n → ZMod 2) :
    ∑ i, (if i ∈ Y then (1 : ZMod 2) else 0) * c i = ∑ i ∈ Y, c i := by
  rw [← Finset.sum_subset (Finset.subset_univ Y) (f := fun i => (if i ∈ Y then (1 : ZMod 2) else 0) * c i)
    (by intro i _ hi; simp [hi])]
  exact Finset.sum_congr rfl (fun i hi => by simp [hi])

theorem vsum {n v : ℕ} [dec : ∀ P : Prop, Decidable P] (Y : Finset (Fin n)) (a : Fin n → Fin v)
    (j : Fin v) :
    ∑ i, (if i ∈ Y then (1 : ZMod 2) else 0) * ind (a i = j) =
      ((Y.filter (fun i => a i = j)).card : ZMod 2) := by
  rw [vsum2, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  unfold ind
  by_cases h : a i = j <;> simp [h]

theorem fibsum {n v : ℕ} [dec : ∀ P : Prop, Decidable P] (X : Finset (Fin n)) (a : Fin n → Fin v)
    (φ : Fin v → ZMod 2) :
    ∑ i ∈ X, φ (a i) = ∑ j, φ j * ((X.filter (fun i => a i = j)).card : ZMod 2) := by
  rw [← Finset.sum_fiberwise X a (fun i => φ (a i))]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2] : ∀ i ∈ X.filter (fun i => a i = j), φ (a i) = φ j)]
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

end PEqualNP.Outside.L_lib_2775

theorem PEqualNP.Outside.L_lib_2775 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n h v : Nat, let E := Sum (Fin n) (Fin h)
  ∀ (s t : E → Fin v) (A : Finset E),
    let bal := fun (B : Finset E) => ∀ j : Fin v,
      (B.filter (fun e => s e = j)).card = (B.filter (fun e => t e = j)).card
    let vis := fun (B : Finset E) => (Finset.univ : Finset (Fin n)).filter (fun i => Sum.inl i ∈ B)
    let vec := fun (X : Finset (Fin n)) (i : Fin n) => if i ∈ X then (1 : ZMod 2) else 0
    let words : Set (Fin n → ZMod 2) := {g | ∃ B : Finset E, B ⊆ A ∧ bal B ∧ g = vec (vis B)}
    (∀ e ∈ A, ∃ B : Finset E, B ⊆ A ∧ e ∈ B ∧ bal B) →
    ∃ q : Fin v → Fin v,
      (∀ j : Fin h, Sum.inr j ∈ A → q (s (Sum.inr j)) = q (t (Sum.inr j))) ∧
      let deg := fun (f : E → Fin v) (X : Finset (Fin n)) (j : Fin v) =>
        (X.filter (fun i => q (f (Sum.inl i)) = j)).card
      (∀ B : Finset E, B ⊆ A → bal B → ∀ j, deg s (vis B) j = deg t (vis B) j) ∧
      ∀ X : Finset (Fin n), vec X ∈ Submodule.span (ZMod 2) words ↔
        X ⊆ vis A ∧ ∀ j, deg s X j % 2 = deg t X j % 2) := by
  let _inst : ∀ P : Prop, Decidable P := Classical.propDecidable
  intro n h v E s t A bal vis vec words hcov
  let H0 : Fin v → Fin v → Prop := fun x y => ∃ j : Fin h, Sum.inr j ∈ A ∧
    ((s (Sum.inr j) = x ∧ t (Sum.inr j) = y) ∨ (s (Sum.inr j) = y ∧ t (Sum.inr j) = x))
  let S : Setoid (Fin v) := Relation.EqvGen.setoid H0
  let q : Fin v → Fin v := fun x => Quotient.out (Quotient.mk S x)
  have hqS : ∀ x, Relation.EqvGen H0 (q x) x := fun x => Quotient.mk_out (s := S) x
  have hq1 : ∀ j : Fin h, Sum.inr j ∈ A → q (s (Sum.inr j)) = q (t (Sum.inr j)) := by
    intro j hj
    have : Quotient.mk S (s (Sum.inr j)) = Quotient.mk S (t (Sum.inr j)) :=
      Quotient.sound (Relation.EqvGen.rel _ _ ⟨j, hj, Or.inl ⟨rfl, rfl⟩⟩)
    exact congrArg Quotient.out this
  have hinv : ∀ φ : Fin v → ZMod 2,
      (∀ j : Fin h, Sum.inr j ∈ A → φ (s (Sum.inr j)) = φ (t (Sum.inr j))) →
      ∀ x, φ (q x) = φ x := by
    intro φ hφ x
    have key : ∀ x y, Relation.EqvGen H0 x y → φ x = φ y := by
      intro x y hxy
      induction hxy with
      | rel x y hr =>
        obtain ⟨j, hj, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hr
        · rw [← h1, ← h2]; exact hφ j hj
        · rw [← h1, ← h2]; exact (hφ j hj).symm
      | refl x => rfl
      | symm x y _ ih => exact ih.symm
      | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
    exact key _ _ (hqS x)
  refine ⟨q, hq1, ?_⟩
  intro deg
  have hsplit : ∀ (B : Finset E) (f : E → Fin v) (j : Fin v),
      (B.filter (fun e => q (f e) = j)).card =
        ((vis B).filter (fun i => q (f (Sum.inl i)) = j)).card +
          ∑ k : Fin h, if (Sum.inr k ∈ B ∧ q (f (Sum.inr k)) = j) then 1 else 0 := by
    intro B f j
    rw [PEqualNP.Outside.L_lib_2775.card_filter_sum B, PEqualNP.Outside.L_lib_2775.card_filter_sum (vis B), Fintype.sum_sum_type]
    congr 1
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp [vis]
  have hhid : ∀ B : Finset E, B ⊆ A → ∀ j : Fin v,
      (∑ k : Fin h, if (Sum.inr k ∈ B ∧ q (s (Sum.inr k)) = j) then 1 else 0) =
      ∑ k : Fin h, if (Sum.inr k ∈ B ∧ q (t (Sum.inr k)) = j) then 1 else 0 := by
    intro B hBA j
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hk : Sum.inr k ∈ B
    · simp [hk, hq1 k (hBA hk)]
    · simp [hk]
  have hpart2 : ∀ B : Finset E, B ⊆ A → bal B → ∀ j : Fin v, deg s (vis B) j = deg t (vis B) j := by
    intro B hBA hbal j
    have hbal' : ∀ j : Fin v, (B.filter (fun e => s e = j)).card = (B.filter (fun e => t e = j)).card := hbal
    have hP := PEqualNP.Outside.L_lib_2775.fib_eq hbal' (fun x => q x = j)
    rw [hsplit B s j, hsplit B t j, hhid B hBA j] at hP
    exact Nat.add_right_cancel hP
  refine ⟨hpart2, ?_⟩
  intro X
  have vecs : ∀ (Y : Finset (Fin n)) (a : Fin n → Fin v) (j : Fin v),
      ∑ i, vec Y i * PEqualNP.Outside.L_lib_2775.ind (a i = j) = ((Y.filter (fun i => a i = j)).card : ZMod 2) :=
    fun Y a j => PEqualNP.Outside.L_lib_2775.vsum Y a j
  have hmem : ∀ Y : Finset (Fin n),
      vec Y ∈ PEqualNP.Outside.L_lib_2775.Lsub n v (vis A) (fun i => q (s (Sum.inl i))) (fun i => q (t (Sum.inl i))) ↔
        (Y ⊆ vis A ∧ ∀ j, deg s Y j % 2 = deg t Y j % 2) := by
    intro Y
    constructor
    · rintro ⟨hs, he⟩
      refine ⟨fun i hi => hs i (by simp [vec, hi]), fun j => ?_⟩
      have := he j
      rw [vecs, vecs] at this
      exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mp this
    · rintro ⟨hY, hp⟩
      refine ⟨fun i hi => ?_, fun j => ?_⟩
      · by_cases h : i ∈ Y
        · exact hY h
        · simp [vec, h] at hi
      · rw [vecs, vecs]
        exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr (hp j)
  constructor
  · intro hX
    have hle : Submodule.span (ZMod 2) words ≤
        PEqualNP.Outside.L_lib_2775.Lsub n v (vis A) (fun i => q (s (Sum.inl i))) (fun i => q (t (Sum.inl i))) := by
      rw [Submodule.span_le]
      rintro g ⟨B, hBA, hbal, rfl⟩
      rw [SetLike.mem_coe, hmem]
      refine ⟨fun i hi => ?_, fun j => ?_⟩
      · simp only [vis, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hBA hi
      · rw [hpart2 B hBA hbal j]
    exact (hmem X).mp (hle hX)
  · intro hXc
    by_contra hnot
    obtain ⟨f, hfx, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot (PEqualNP.Outside.L_lib_2775.projq n _)
    have hw : ∀ g ∈ words, f g = 0 := fun g hg => by
      have : f g ∈ (Submodule.span (ZMod 2) words).map f :=
        Submodule.mem_map_of_mem (Submodule.subset_span hg)
      rw [hmap] at this
      exact (Submodule.mem_bot _).mp this
    let c : Fin n → ZMod 2 := fun i => f (fun j => if i = j then 1 else 0)
    have hfy : ∀ g, f g = ∑ i, g i * c i := fun g => by
      rw [LinearMap.pi_apply_eq_sum_univ f g]
      simp [c, smul_eq_mul]
    let F : E → ZMod 2 := fun e => Sum.elim c (fun _ => 0) e
    have hF : ∀ B : Finset E, ∑ e ∈ B, F e = ∑ i ∈ vis B, c i := by
      intro B
      rw [← Finset.univ_inter B, ← Finset.sum_ite_mem, Fintype.sum_sum_type, Finset.sum_filter]
      simp [F]
      exact Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl
    have hH : ∀ B : Finset E, B ⊆ A →
        (∀ j : Fin v, (B.filter (fun e => s e = j)).card = (B.filter (fun e => t e = j)).card) →
        ∑ e ∈ B, F e = 0 := by
      intro B hBA hb
      have := hw (vec (vis B)) ⟨B, hBA, hb, rfl⟩
      rw [hfy] at this
      rw [hF]
      rw [← this]
      exact (PEqualNP.Outside.L_lib_2775.vsum2 (vis B) c).symm
    obtain ⟨φ, hφ⟩ := PEqualNP.Outside.L_lib_2775.pot (A := A) (s := s) (t := t) F hcov hH
    have hφ' : ∀ k : Fin h, Sum.inr k ∈ A → φ (s (Sum.inr k)) = φ (t (Sum.inr k)) := by
      intro k hk
      have := hφ _ hk
      exact PEqualNP.Outside.L_lib_2775.zeq _ _ (by simpa [F] using this)
    obtain ⟨hXA, hpar⟩ := hXc
    apply hfx
    rw [hfy, PEqualNP.Outside.L_lib_2775.vsum2]
    have h1 : ∑ i ∈ X, c i = ∑ i ∈ X, (φ (q (s (Sum.inl i))) + φ (q (t (Sum.inl i)))) := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hiA : (Sum.inl i : E) ∈ A := by
        have := hXA hi
        simpa [vis] using this
      have := hφ _ hiA
      simp only [F, Sum.elim_inl] at this
      rw [this, hinv φ hφ', hinv φ hφ']
    rw [h1, Finset.sum_add_distrib, PEqualNP.Outside.L_lib_2775.fibsum X (fun i => q (s (Sum.inl i))) φ,
      PEqualNP.Outside.L_lib_2775.fibsum X (fun i => q (t (Sum.inl i))) φ, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero (fun j _ => ?_)
    have := (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr (hpar j)
    show φ j * ((X.filter (fun i => q (s (Sum.inl i)) = j)).card : ZMod 2) + φ j * ((X.filter (fun i => q (t (Sum.inl i)) = j)).card : ZMod 2) = 0
    have hd : ((X.filter (fun i => q (s (Sum.inl i)) = j)).card : ZMod 2) = ((X.filter (fun i => q (t (Sum.inl i)) = j)).card : ZMod 2) := this
    rw [hd, ← mul_add, PEqualNP.Outside.L_lib_2775.zdbl, mul_zero]
