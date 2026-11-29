import Mathlib.Tactic.Ring
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Lattice
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Algebra.Order.AbsoluteValue.Basic

namespace PEqualNP.Outside.L_lib_2754


theorem extend {ι : Type} [Fintype ι] [Nonempty ι] (Q : (ι → ℤ) → Prop)
    (hmax : ∀ x y, Q x → Q y → Q (x ⊔ y)) (hmin : ∀ x y, Q x → Q y → Q (x ⊓ y))
    (htr : ∀ x c, Q x → Q (fun j => x j + c))
    (D : ι → ι → ℤ) (hatt : ∀ i j, ∃ x, Q x ∧ x j - x i = D i j)
    (z : ι → ℤ) (hz : ∀ i j, z j - z i ≤ D i j) : Q z := by
  have hy : ∀ i j, ∃ y, Q y ∧ y i = z i ∧ y j ≤ z j := by
    intro i j
    obtain ⟨x, hx, hxe⟩ := hatt j i
    refine ⟨fun l => x l + (z i - x i), htr _ _ hx, by simp, ?_⟩
    have := hz j i
    simp only
    omega
  choose y hyQ hyi hyj using hy
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  let vv : ι → ι → ℤ := fun i => Finset.univ.inf' hne (y i)
  have hvQ : ∀ i, Q (vv i) := fun i =>
    Finset.inf'_induction hne (y i) (fun a ha b hb => hmin a b ha hb) (fun j _ => hyQ i j)
  have hvi : ∀ i, vv i i = z i := by
    intro i
    apply le_antisymm
    · calc vv i i ≤ y i i i := by
            have := Finset.inf'_le (y i) (Finset.mem_univ i)
            exact this i
        _ = z i := hyi i i
    · simp only [vv, Finset.inf'_apply]
      exact Finset.le_inf' _ _ (fun j _ => (hyi i j).ge)
  have hvj : ∀ i j, vv i j ≤ z j := by
    intro i j
    calc vv i j ≤ y i j j := by
          have := Finset.inf'_le (y i) (Finset.mem_univ j)
          exact this j
      _ ≤ z j := hyj i j
  let w : ι → ℤ := Finset.univ.sup' hne vv
  have hwQ : Q w := Finset.sup'_induction hne vv (fun a ha b hb => hmax a b ha hb) (fun i _ => hvQ i)
  have hw : w = z := by
    funext j
    apply le_antisymm
    · simp only [w, Finset.sup'_apply]
      exact Finset.sup'_le _ _ (fun i _ => hvj i j)
    · calc z j = vv j j := (hvi j).symm
        _ ≤ w j := by
          have := Finset.le_sup' vv (Finset.mem_univ j)
          exact this j
  rw [← hw]; exact hwQ



theorem abs1 {x : ℤ} (h : |x| = 1) : x = 1 ∨ x = -1 := by
  rcases abs_eq (by norm_num : (0:ℤ) ≤ 1) |>.mp h with h | h <;> simp [h]

theorem lip {V : Type} {G : SimpleGraph V} {H : V → ℤ}
    (hs : ∀ a c, G.Adj a c → |H a - H c| = 1) {a c : V} (w : G.Walk a c) :
    H a - H c ≤ w.length ∧ H c - H a ≤ w.length := by
  induction w with
  | nil => simp
  | cons hadj p ih =>
    rename_i x y z
    have := abs1 (hs _ _ hadj)
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

theorem parw {V : Type} {G : SimpleGraph V} {H H' : V → ℤ}
    (hs : ∀ a c, G.Adj a c → |H a - H c| = 1) (hs' : ∀ a c, G.Adj a c → |H' a - H' c| = 1)
    {a c : V} (w : G.Walk a c) : (H a - H' a) % 2 = (H c - H' c) % 2 := by
  induction w with
  | nil => rfl
  | cons hadj p ih =>
    have := abs1 (hs _ _ hadj)
    have := abs1 (hs' _ _ hadj)
    omega

theorem tipclose {V P : Type} {G : SimpleGraph V} (hc : G.Connected) {H : V → ℤ}
    (hs : ∀ a c, G.Adj a c → |H a - H c| = 1) (tip : P → V) (h : P → ℤ)
    (ht : ∀ i, H (tip i) = 6 * h i) (i j : P) (hd : G.dist (tip i) (tip j) < 6) : h i = h j := by
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist (tip i) (tip j)
  have := lip hs w
  rw [hw, ht, ht] at this
  omega

theorem distb {V P : Type} {G : SimpleGraph V} (hc : G.Connected) {H : V → ℤ}
    (hs : ∀ a c, G.Adj a c → |H a - H c| = 1) (tip : P → V) (h : P → ℤ)
    (ht : ∀ i, H (tip i) = 6 * h i) (i j : P) : h j - h i ≤ G.dist (tip i) (tip j) := by
  obtain ⟨w, hw⟩ := hc.exists_walk_length_eq_dist (tip i) (tip j)
  have := lip hs w
  rw [hw, ht, ht] at this
  omega

theorem abs1' {x : ℤ} (h : x = 1 ∨ x = -1) : |x| = 1 := by
  rcases h with h | h <;> simp [h]

theorem reach {V P E : Type} {G : SimpleGraph V} (hc : G.Connected) (tip : P → V)
    (u v : E → P) (A : E → Finset ℤ) {h h' : P → ℤ} {H H' : V → ℤ}
    (hs : ∀ a c, G.Adj a c → |H a - H c| = 1) (hs' : ∀ a c, G.Adj a c → |H' a - H' c| = 1)
    (ht : ∀ i, H (tip i) = 6 * h i) (ht' : ∀ i, H' (tip i) = 6 * h' i)
    (hA : ∀ e, h (v e) - h (u e) ∈ A e) (hA' : ∀ e, h' (v e) - h' (u e) ∈ A e) (s i : P)
    (hr : Relation.ReflTransGen (fun i j : P => G.dist (tip i) (tip j) < 6 ∨ ∃ e, ((u e = i ∧ v e = j) ∨ (u e = j ∧ v e = i)) ∧
        ∀ x ∈ A e, ∀ y ∈ A e, x % 2 = y % 2) s i) (h0 : h s % 2 = h' s % 2) : h i % 2 = h' i % 2 := by
  induction hr with
  | refl => exact h0
  | tail _ hl ih =>
    rename_i b c _
    rcases hl with hd | ⟨e, he, hpe⟩
    · rw [← tipclose hc hs tip h ht b c hd, ← tipclose hc hs' tip h' ht' b c hd]; exact ih
    · have := hpe _ (hA e) _ (hA' e)
      rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 h2 <;> omega

theorem clos {V P E : Type} {G : SimpleGraph V} (tip : P → V)
    (u v : E → P) (A : E → Finset ℤ) {h h' : P → ℤ} {H H' : V → ℤ}
    (hs : ∀ a c, G.Adj a c → |H a - H c| = 1) (hs' : ∀ a c, G.Adj a c → |H' a - H' c| = 1)
    (ht : ∀ i, H (tip i) = 6 * h i) (ht' : ∀ i, H' (tip i) = 6 * h' i)
    (hA : ∀ e, h (v e) - h (u e) ∈ A e) (hA' : ∀ e, h' (v e) - h' (u e) ∈ A e)
    (hconv : ∀ e x y z, x ∈ A e → z ∈ A e → x % 2 = y % 2 → y % 2 = z % 2 → x ≤ y → y ≤ z → y ∈ A e)
    (hP : ∀ a, H a % 2 = H' a % 2) (hp : ∀ i, h i % 2 = h' i % 2) :
    ((∀ a c, G.Adj a c → |max (H a) (H' a) - max (H c) (H' c)| = 1) ∧
      (∀ i, max (H (tip i)) (H' (tip i)) = 6 * max (h i) (h' i)) ∧
      (∀ e, max (h (v e)) (h' (v e)) - max (h (u e)) (h' (u e)) ∈ A e)) ∧
    ((∀ a c, G.Adj a c → |min (H a) (H' a) - min (H c) (H' c)| = 1) ∧
      (∀ i, min (H (tip i)) (H' (tip i)) = 6 * min (h i) (h' i)) ∧
      (∀ e, min (h (v e)) (h' (v e)) - min (h (u e)) (h' (u e)) ∈ A e)) := by
  have key : ∀ e y, (y = h (v e) - h (u e) ∨ y = h' (v e) - h' (u e) ∨
      (min (h (v e) - h (u e)) (h' (v e) - h' (u e)) ≤ y ∧ y ≤ max (h (v e) - h (u e)) (h' (v e) - h' (u e)) ∧
        y % 2 = (h (v e) - h (u e)) % 2)) → y ∈ A e := by
    intro e y hy
    have p1 := hp (v e)
    have p2 := hp (u e)
    rcases hy with hy | hy | ⟨h1, h2, h3⟩
    · rw [hy]; exact hA e
    · rw [hy]; exact hA' e
    · rcases le_total (h (v e) - h (u e)) (h' (v e) - h' (u e)) with hl | hl
      · exact hconv e _ y _ (hA e) (hA' e) (by omega) (by omega) (by omega) (by omega)
      · exact hconv e _ y _ (hA' e) (hA e) (by omega) (by omega) (by omega) (by omega)
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro a c hac
    have := abs1 (hs _ _ hac); have := abs1 (hs' _ _ hac); have := hP a; have := hP c
    exact abs1' (by omega)
  · intro i; rw [ht, ht']; omega
  · intro e; apply key; have := hp (v e); have := hp (u e); omega
  · intro a c hac
    have := abs1 (hs _ _ hac); have := abs1 (hs' _ _ hac); have := hP a; have := hP c
    exact abs1' (by omega)
  · intro i; rw [ht, ht']; omega
  · intro e; apply key; have := hp (v e); have := hp (u e); omega

end PEqualNP.Outside.L_lib_2754

theorem PEqualNP.Outside.L_lib_2754 : (∀ n p q k r : Nat, let P := Fin (p+1)
  let T := Fin (k+1)
  ∀ (G : SimpleGraph (Fin n)) (side : Fin n → Bool) (tip : P → Fin n)
      (u v : Fin q → P) (A : Fin q → Finset Int) (port : T → P) (bit : T → Bool)
      (seed : Fin r → P),
    G.Connected → (∀ a c, G.Adj a c → side a ≠ side c) →
    (∀ i, side (tip i) = false) → bit 0 = false →
    (∀ e x y z, x ∈ A e → z ∈ A e → x % 2 = y % 2 → y % 2 = z % 2 →
      x ≤ y → y ≤ z → y ∈ A e) →
    let link := fun i j : P =>
      G.dist (tip i) (tip j) < 6 ∨ ∃ e, ((u e = i ∧ v e = j) ∨ (u e = j ∧ v e = i)) ∧
        ∀ x ∈ A e, ∀ y ∈ A e, x % 2 = y % 2
    (∀ i, (∃ a, Relation.ReflTransGen link (port a) i) ∨
          (∃ b, Relation.ReflTransGen link (seed b) i)) →
    let trace := fun (g : Fin r → Bool) (z : T → Int) =>
      ∃ (h : P → Int) (H : Fin n → Int) (f : Fin n → Fin 3) (mid : Fin q → Fin 3),
        h (port 0) = 0 ∧ (∀ a, H a % 3 = ((f a).val : Int)) ∧
        (∀ a c, G.Adj a c → |H a - H c| = 1) ∧ (∀ i, H (tip i) = 6*h i) ∧
        (∀ a, h (port a) = 2*z a+(if bit a then 1 else 0)) ∧
        (∀ b, h (seed b) % 2 = (if g b then 1 else 0)) ∧
        ∀ e, mid e ≠ f (tip (u e)) ∧ mid e ≠ f (tip (v e)) ∧ h (v e)-h (u e) ∈ A e
    ∃ (live : (Fin r → Bool) → Bool) (D : (Fin r → Bool) → T → T → Int),
      ∀ g, (live g = true ↔ ∃ z, trace g z) ∧
        (∀ z, trace g z ↔ live g = true ∧ z 0 = 0 ∧ ∀ i j, z j-z i ≤ D g i j) ∧
        (live g = true → (∀ i, D g i i = 0) ∧
          (∀ i j a, D g i a ≤ D g i j+D g j a) ∧
          ∀ i, trace g (fun j => D g i j-D g i 0))) := by
  intro n p q k r P T G side tip u v A port bit seed hc hside htip hbit hconv link hreach trace
  have fin3 : ∀ x y : Fin 3, ∃ m : Fin 3, m ≠ x ∧ m ≠ y := by decide
  have key : ∀ g, ∃ (l : Bool) (Dg : T → T → ℤ), (l = true ↔ ∃ z, trace g z) ∧
      (∀ z, trace g z ↔ l = true ∧ z 0 = 0 ∧ ∀ i j, z j - z i ≤ Dg i j) ∧
      (l = true → (∀ i, Dg i i = 0) ∧ (∀ i j a, Dg i a ≤ Dg i j + Dg j a) ∧
        ∀ i, trace g (fun j => Dg i j - Dg i 0)) := by
    intro g
    let Q : (T → ℤ) → Prop := fun z => ∃ (h : P → ℤ) (H : Fin n → ℤ),
      (∀ a c, G.Adj a c → |H a - H c| = 1) ∧ (∀ i, H (tip i) = 6*h i) ∧
      (∀ a, h (port a) = 2*z a+(if bit a then 1 else 0)) ∧
      (∀ b, h (seed b) % 2 = (if g b then 1 else 0)) ∧ ∀ e, h (v e)-h (u e) ∈ A e
    have hTQ : ∀ z, trace g z ↔ Q z ∧ z 0 = 0 := by
      intro z; constructor
      · rintro ⟨h, H, f, mid, h0, -, hs, ht, hp, hsd, he⟩
        refine ⟨⟨h, H, hs, ht, hp, hsd, fun e => (he e).2.2⟩, ?_⟩
        have := hp 0
        rw [hbit] at this
        simp at this
        omega
      · rintro ⟨⟨h, H, hs, ht, hp, hsd, he⟩, hz0⟩
        choose mid hmid using fun e => fin3 (⟨(H (tip (u e)) % 3).toNat, by omega⟩ : Fin 3)
          ⟨(H (tip (v e)) % 3).toNat, by omega⟩
        refine ⟨h, H, fun a => ⟨(H a % 3).toNat, by omega⟩, mid, ?_, ?_, hs, ht, hp, hsd,
          fun e => ⟨(hmid e).1, (hmid e).2, he e⟩⟩
        · have := hp 0
          rw [hbit, hz0] at this
          simpa using this
        · intro a
          simp only
          omega
    have hmm : ∀ x y, Q x → Q y → Q (x ⊔ y) ∧ Q (x ⊓ y) := by
      rintro x y ⟨h, H, hs, ht, hp, hsd, he⟩ ⟨h', H', hs', ht', hp', hsd', he'⟩
      have hpp : ∀ i, h i % 2 = h' i % 2 := by
        intro i
        rcases hreach i with ⟨a, ha⟩ | ⟨b, hb⟩
        · exact L_lib_2754.reach hc tip u v A hs hs' ht ht' he he' _ i ha (by rw [hp, hp']; omega)
        · exact L_lib_2754.reach hc tip u v A hs hs' ht ht' he he' _ i hb (by rw [hsd, hsd'])
      have hPP : ∀ a, H a % 2 = H' a % 2 := by
        intro a
        obtain ⟨w⟩ := hc.preconnected (tip 0) a
        have := L_lib_2754.parw hs hs' w
        have := ht 0
        have := ht' 0
        omega
      obtain ⟨⟨m1, m2, m3⟩, n1, n2, n3⟩ := L_lib_2754.clos tip u v A hs hs' ht ht' he he' hconv hPP hpp
      refine ⟨⟨fun i => max (h i) (h' i), fun a => max (H a) (H' a), m1, m2, ?_, ?_, m3⟩,
        ⟨fun i => min (h i) (h' i), fun a => min (H a) (H' a), n1, n2, ?_, ?_, n3⟩⟩
      · intro a
        simp only [Pi.sup_apply]
        rw [hp, hp']
        omega
      · intro b
        have := hsd b
        have := hsd' b
        have := hpp (seed b)
        simp only
        omega
      · intro a
        simp only [Pi.inf_apply]
        rw [hp, hp']
        omega
      · intro b
        have := hsd b
        have := hsd' b
        have := hpp (seed b)
        simp only
        omega
    have htr : ∀ x c, Q x → Q (fun j => x j + c) := by
      rintro x c ⟨h, H, hs, ht, hp, hsd, he⟩
      refine ⟨fun i => h i + 2*c, fun a => H a + 12*c, ?_, ?_, ?_, ?_, ?_⟩
      · intro a c' hac
        have e1 : H a + 12*c - (H c' + 12*c) = H a - H c' := by ring
        simp only
        rw [e1]
        exact hs a c' hac
      · intro i
        simp only
        rw [ht]
        ring
      · intro a
        simp only
        rw [hp]
        ring
      · intro b
        have := hsd b
        simp only
        omega
      · intro e
        have e1 : h (v e) + 2*c - (h (u e) + 2*c) = h (v e) - h (u e) := by ring
        simp only
        rw [e1]
        exact he e
    have hbd : ∀ i j x, Q x → x j - x i ≤ G.dist (tip (port i)) (tip (port j)) := by
      rintro i j x ⟨h, H, hs, ht, hp, -, -⟩
      have := L_lib_2754.distb hc hs tip h ht (port i) (port j)
      rw [hp, hp] at this
      split_ifs at this <;> omega
    by_cases hl : ∃ z, trace g z
    · have hQne : ∃ x, Q x := ⟨_, ((hTQ _).1 hl.choose_spec).1⟩
      have hatt : ∀ i j, ∃ d : ℤ, (∃ x, Q x ∧ x j - x i = d) ∧ ∀ x, Q x → x j - x i ≤ d := by
        intro i j
        obtain ⟨d, ⟨x, hx, hxd⟩, hd⟩ := Int.exists_greatest_of_bdd
          (P := fun d => ∃ x, Q x ∧ x j - x i = d)
          ⟨_, fun d ⟨x, hx, hxd⟩ => hxd ▸ hbd i j x hx⟩
          (let ⟨x, hx⟩ := hQne; ⟨_, x, hx, rfl⟩)
        exact ⟨d, ⟨x, hx, hxd⟩, fun y hy => hd _ ⟨y, hy, rfl⟩⟩
      choose D hDa hDb using hatt
      have hext := L_lib_2754.extend Q (fun x y hx hy => (hmm x y hx hy).1) (fun x y hx hy => (hmm x y hx hy).2)
        htr D hDa
      have tri : ∀ i j a, D i a ≤ D i j + D j a := by
        intro i j a
        obtain ⟨x, hx, hxe⟩ := hDa i a
        have := hDb i j x hx
        have := hDb j a x hx
        omega
      have char : ∀ z, trace g z ↔ true = true ∧ z 0 = 0 ∧ ∀ i j, z j - z i ≤ D i j := by
        intro z
        rw [hTQ]
        constructor
        · rintro ⟨hq, h0⟩
          exact ⟨rfl, h0, fun i j => hDb i j z hq⟩
        · rintro ⟨-, h0, hz⟩
          exact ⟨hext z hz, h0⟩
      refine ⟨true, D, by simpa using hl, char, fun _ => ⟨?_, tri, ?_⟩⟩
      · intro i
        obtain ⟨x, hx, hxe⟩ := hDa i i
        omega
      · intro i
        rw [char]
        refine ⟨rfl, by simp, fun l j => ?_⟩
        have := tri i l j
        show D i j - D i 0 - (D i l - D i 0) ≤ D l j
        omega
    · refine ⟨false, fun _ _ => 0, by simpa using hl, fun z => ?_, by simp⟩
      simp only [Bool.false_eq_true, false_and, iff_false]
      exact fun hz => hl ⟨z, hz⟩
  choose live D hD using key
  exact ⟨live, D, hD⟩
