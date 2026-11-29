import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Push
import Mathlib.Analysis.Complex.ExponentialBounds
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_2727

lemma geom (A K : ℕ) (x : ℕ → ℕ) (hx : ∀ t < K, x t * 2 ^ (t+1) ≤ A) :
    (∑ t ∈ Finset.range K, x t) * 2 ^ K + A ≤ A * 2 ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h1 := ih (fun t ht => hx t (by omega))
    have h2 := hx K (by omega)
    rw [Finset.sum_range_succ, pow_succ]
    rw [pow_succ] at h2
    nlinarith

lemma pow_le_fact (s : ℕ) : s ^ s ≤ 3 ^ s * s.factorial := by
  have h := Real.pow_div_factorial_le_exp (x := (s:ℝ)) (by positivity) s
  have he : Real.exp (s:ℝ) ≤ 3 ^ s := by
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le s
  have hf : (0:ℝ) < s.factorial := by exact_mod_cast s.factorial_pos
  rw [div_le_iff₀ hf] at h
  exact_mod_cast h.trans (mul_le_mul_of_nonneg_right he hf.le)

lemma core (n m t : ℕ) (h4 : 3*n ≤ 4*m) (ht : 2*(t+1) ≤ n) :
    n.choose (t+1) * m.choose t * (t^10)^(t+1) * 2^(t+1) ≤ (m^10)^(t+1) := by
  rcases Nat.eq_zero_or_pos t with rfl | htp
  · simp
  have h3t : 3*t ≤ 2*m := by omega
  have hc1 : n.choose (t+1) * (t+1).factorial ≤ n^(t+1) := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow _ _
  have hc2 : m.choose t * t.factorial ≤ m^t := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow _ _
  have hf1 := pow_le_fact (t+1)
  have hf2 := pow_le_fact t
  have hkey : 2*3*3*n*t^8 ≤ m^9 := by
    have h8 : (3*t)^8 ≤ (2*m)^8 := Nat.pow_le_pow_left h3t 8
    have : 2*3*3*n*t^8*19683 ≤ m^9*19683 := by
      calc 2*3*3*n*t^8*19683 = 18*(3*n)*(3*t)^8 := by ring
        _ ≤ 18*(4*m)*(2*m)^8 := by gcongr
        _ ≤ m^9*19683 := by ring_nf; nlinarith [Nat.zero_le (m^9)]
    exact Nat.le_of_mul_le_mul_right this (by norm_num)
  have htm : t ≤ 3*m := by omega
  have hP : 0 < (t+1)^(t+1) * t^t := by positivity
  apply Nat.le_of_mul_le_mul_right _ hP
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3 by norm_num)
  calc 3 * (n.choose (t+1) * m.choose t * (t^10)^(t+1) * 2^(t+1) * ((t+1)^(t+1) * t^t))
      ≤ 3 * (n.choose (t+1) * m.choose t * (t^10)^(t+1) * 2^(t+1) * ((3^(t+1) * (t+1).factorial) * (3^t * t.factorial))) := by gcongr
    _ = 3 * ((n.choose (t+1) * (t+1).factorial) * (m.choose t * t.factorial) * ((t^10)^(t+1) * 2^(t+1) * 3^(2*t+1))) := by ring
    _ ≤ 3 * (n^(t+1) * m^t * ((t^10)^(t+1) * 2^(t+1) * 3^(2*t+1))) := by gcongr
    _ = (2*3*3*n*t^8)^(t+1) * m^t * t * (t^(t+1) * t^t) := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow]; ring
    _ ≤ (m^9)^(t+1) * m^t * (3*m) * ((t+1)^(t+1) * t^t) := by gcongr; omega
    _ = 3 * ((m^10)^(t+1) * ((t+1)^(t+1) * t^t)) := by ring

lemma term (n m t : ℕ) (h4 : 3*n ≤ 4*m) (ht : 2*(t+1) ≤ n) :
    n.choose (t+1) * (m.choose t * ((t^10)^(t+1) * (m^10)^(n-(t+1)))) * 2^(t+1) ≤ (m^10)^n := by
  have hc := core n m t h4 ht
  have he : (m^10)^n = (m^10)^(t+1) * (m^10)^(n-(t+1)) := by
    rw [← pow_add]; congr 1; omega
  rw [he]
  calc n.choose (t+1) * (m.choose t * ((t^10)^(t+1) * (m^10)^(n-(t+1)))) * 2^(t+1)
      = (n.choose (t+1) * m.choose t * (t^10)^(t+1) * 2^(t+1)) * (m^10)^(n-(t+1)) := by ring
    _ ≤ (m^10)^(t+1) * (m^10)^(n-(t+1)) := by gcongr

lemma card_G (n m : ℕ) (S : Finset (Fin n)) (T : Finset (Fin m)) :
    (Fintype.piFinset (fun i : Fin n => if i ∈ S then Fintype.piFinset (fun _ : Fin 10 => T)
      else (Finset.univ : Finset (Fin 10 → Fin m)))).card
      = (T.card ^ 10) ^ S.card * (m ^ 10) ^ (n - S.card) := by
  rw [Fintype.card_piFinset]
  simp only [apply_ite Finset.card, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Fintype.card_fun]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  congr 2
  · simp
  · rw [Finset.filter_not, Finset.card_sdiff]; simp

lemma exists_good (n : ℕ) (hn : 0 < n) : ∃ a : Fin n → Fin 10 → Fin ((3*n+3)/4),
    ∀ S : Finset (Fin n), 2*S.card ≤ n →
    S.card ≤ ((S.product (Finset.univ : Finset (Fin 10))).image (fun z => a z.1 z.2)).card := by
  set m := (3*n+3)/4 with hm
  have h4 : 3*n ≤ 4*m := by omega
  have hm0 : 0 < m := by omega
  by_contra hcon
  push_neg at hcon
  let G : Finset (Fin n) → Finset (Fin m) → Finset (Fin n → Fin 10 → Fin m) := fun S T =>
    Fintype.piFinset (fun i => if i ∈ S then Fintype.piFinset (fun _ : Fin 10 => T) else Finset.univ)
  let U := (Finset.range (n/2)).biUnion (fun t =>
    (Finset.powersetCard (t+1) (Finset.univ : Finset (Fin n))).biUnion
     (fun S => (Finset.powersetCard t (Finset.univ : Finset (Fin m))).biUnion (fun T => G S T)))
  have hsub : (Finset.univ : Finset (Fin n → Fin 10 → Fin m)) ⊆ U := by
    intro a _
    obtain ⟨S, hS, hlt⟩ := hcon a
    obtain ⟨T, hNT, -, hT⟩ := Finset.exists_subsuperset_card_eq
      (Finset.subset_univ ((S.product Finset.univ).image (fun z : Fin n × Fin 10 => a z.1 z.2)))
      (n := S.card - 1) (by omega) (by rw [Finset.card_univ, Fintype.card_fin]; omega)
    simp only [U, Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ,
      true_and]
    refine ⟨S.card - 1, by omega, S, by omega, T, hT, ?_⟩
    simp only [G, Fintype.mem_piFinset]
    intro i
    split_ifs with hi
    · simp only [Fintype.mem_piFinset]
      intro j
      apply hNT
      rw [Finset.mem_image]
      exact ⟨(i, j), Finset.mem_product.2 ⟨hi, Finset.mem_univ _⟩, rfl⟩
    · simp
  have hcard := Finset.card_le_card hsub
  have hU : U.card ≤ ∑ t ∈ Finset.range (n/2),
      n.choose (t+1) * (m.choose t * ((t^10)^(t+1) * (m^10)^(n-(t+1)))) := by
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t ht => ?_)
    refine (Finset.card_biUnion_le_card_mul _ _ (m.choose t * ((t^10)^(t+1) * (m^10)^(n-(t+1))))
      fun S hS => ?_).trans (le_of_eq ?_)
    · refine (Finset.card_biUnion_le_card_mul _ _ ((t^10)^(t+1) * (m^10)^(n-(t+1)))
        fun T hT => ?_).trans (le_of_eq ?_)
      · rw [Finset.mem_powersetCard] at hS hT
        simp only [G]
        rw [card_G, hS.2, hT.2]
      · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hg := geom ((m^10)^n) (n/2)
    (fun t => n.choose (t+1) * (m.choose t * ((t^10)^(t+1) * (m^10)^(n-(t+1)))))
    (fun t ht => term n m t h4 (by omega))
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin] at hcard
  have hA : 0 < (m^10)^n := by positivity
  have h2 : 0 < 2^(n/2) := by positivity
  nlinarith

end PEqualNP.Outside.L_lib_2727

theorem PEqualNP.Outside.L_lib_2727 : (letI : ∀ P : Prop, Decidable P := Classical.propDecidable
∀ n : Nat, let m := (3*n+3)/4
  ∃ a : Fin n → Fin 10 → Fin m, ∀ S : Finset (Fin n), 2*S.card ≤ n →
    S.card ≤ ((S.product (Finset.univ : Finset (Fin 10))).image
      (fun z => a z.1 z.2)).card) := by
  intro n m
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun i => i.elim0, fun S _ => ?_⟩
    have : S = ∅ := Finset.eq_empty_of_forall_notMem (fun i => i.elim0)
    subst this
    simp
  · obtain ⟨a, ha⟩ := PEqualNP.Outside.L_lib_2727.exists_good n hn
    refine ⟨a, fun S hS => ?_⟩
    convert ha S hS
