import Mathlib

namespace PEqualNP.Outside.L_lib_124

lemma pow_succ_ge (p n : ℕ) (hn : 1 ≤ n) :
    p ^ n + n * p ^ (n - 1) ≤ (p + 1) ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have hk : 1 ≤ m + 1 := by omega
      have hih := ih hk
      have hmul : (p ^ (m + 1) + (m + 1) * p ^ m) * (p + 1) ≤ (p + 1) ^ (m + 1) * (p + 1) :=
        Nat.mul_le_mul_right (p + 1) hih
      have hexp : (p + 1) ^ (m + 2) = (p + 1) ^ (m + 1) * (p + 1) := by ring
      rw [hexp]
      calc p ^ (m + 2) + (m + 2) * p ^ (m + 1)
          ≤ (p ^ (m + 1) + (m + 1) * p ^ m) * (p + 1) := by
            have : (p ^ (m + 1) + (m + 1) * p ^ m) * (p + 1) =
                p ^ (m + 2) + (m + 2) * p ^ (m + 1) + (m + 1) * p ^ m := by ring
            omega
        _ ≤ (p + 1) ^ (m + 1) * (p + 1) := hmul

end PEqualNP.Outside.L_lib_124

theorem PEqualNP.Outside.L_lib_124 : (∀ p' q : ℕ, p' < q → ∀ k : ℕ, ∃ i : ℕ, 2 * k * p' ^ i ≤ q ^ i) := by
  intro p' q hpq k
  by_cases hp : p' = 0
  · refine ⟨1, ?_⟩
    subst hp
    simp
  · by_cases hk : k = 0
    · refine ⟨0, ?_⟩
      subst hk
      simp
    · refine ⟨2 * k * p', ?_⟩
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
      have hp1 : 1 ≤ p' := Nat.pos_of_ne_zero hp
      have hi : 1 ≤ 2 * k * p' := by nlinarith
      have h1 := PEqualNP.Outside.L_lib_124.pow_succ_ge p' (2 * k * p') hi
      have h2 : (p' + 1) ^ (2 * k * p') ≤ q ^ (2 * k * p') :=
        Nat.pow_le_pow_left (by omega) _
      have h3 : 2 * k * p' ^ (2 * k * p') = (2 * k * p') * p' ^ (2 * k * p' - 1) := by
        have hpow : p' ^ (2 * k * p') = p' ^ (2 * k * p' - 1) * p' := by
          rw [← pow_succ, Nat.sub_add_cancel hi]
        rw [hpow]
        ring
      omega
