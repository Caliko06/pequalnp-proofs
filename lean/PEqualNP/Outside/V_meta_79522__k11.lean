import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sublists
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.GRewrite
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_79522__k11_aux

open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds

def mask256 : Nat := 2 ^ 256 - 1

def negD (d w : Nat) : Nat := (w ^^^ mask256) &&& d
def andD (d a b : Nat) : Nat := (a &&& b) &&& d
def orD (d a b : Nat) : Nat := (a ||| b) &&& d
def binD (d : Nat) (isOr : Bool) (a b : Nat) : Nat := if isOr then orD d a b else andD d a b

def kept {α : Type} (b : Bool) (x : α) (xs : List α) : List α :=
  if b then x :: xs else xs

def RunD (d y : Nat) (t : ℕ) (ws : List Nat) : Prop :=
  ∀ P : ℕ → List Nat → Prop, P 0 [y] →
    (∀ {s xs zs}, List.Perm xs zs → P s xs → P s zs) →
    (∀ {s a r} (save : Bool),
      negD d a ≠ 0 → negD d a ≠ d → negD d a ∉ (a :: r) →
      P s (negD d a :: kept save a r) → P (s + 1) (a :: r)) →
    (∀ {s a b r} (c ka kb : Bool),
      (if c then andD d a b else orD d a b) ≠ 0 →
      (if c then andD d a b else orD d a b) ≠ d →
      (if c then andD d a b else orD d a b) ∉ (a :: b :: r) →
      P s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r)) →
      P (s + 1) (a :: b :: r)) → P t ws

section
variable {d y : Nat}

theorem Run.done : RunD d y 0 [y] := fun _ dn _ _ _ => dn
theorem Run.perm {s xs zs} (p : List.Perm xs zs) (h : RunD d y s xs) :
    RunD d y s zs := fun P dn q u b => q p (h P dn q u b)
theorem Run.one {s a r} (save : Bool)
    (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
    (h : RunD d y s (negD d a :: kept save a r)) :
    RunD d y (s + 1) (a :: r) := fun P dn q u b => u save h0 hd hm (h P dn q u b)
theorem Run.two {s a b r} (c ka kb : Bool)
    (h0 : (if c then andD d a b else orD d a b) ≠ 0)
    (hd : (if c then andD d a b else orD d a b) ≠ d)
    (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
    (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))) :
    RunD d y (s + 1) (a :: b :: r) := fun P dn q u v => v c ka kb h0 hd hm (h P dn q u v)

theorem Run.fold {P : ∀ t ws, RunD d y t ws → Prop}
    (done : P 0 [y] Run.done)
    (perm : ∀ {s xs zs} (hp : List.Perm xs zs) (h : RunD d y s xs),
      P s xs h → P s zs (Run.perm hp h))
    (one : ∀ {s a r} (save : Bool)
      (h0 : negD d a ≠ 0) (hd : negD d a ≠ d) (hm : negD d a ∉ (a :: r))
      (h : RunD d y s (negD d a :: kept save a r)),
      P _ _ h → P _ _ (Run.one save h0 hd hm h))
    (two : ∀ {s a b r} (c ka kb : Bool)
      (h0 : (if c then andD d a b else orD d a b) ≠ 0)
      (hd : (if c then andD d a b else orD d a b) ≠ d)
      (hm : (if c then andD d a b else orD d a b) ∉ (a :: b :: r))
      (h : RunD d y s ((if c then andD d a b else orD d a b) :: kept ka a (kept kb b r))),
      P _ _ h → P _ _ (Run.two c ka kb h0 hd hm h))
    {t ws} (h : RunD d y t ws) : P t ws h := by
  have hex := h (fun s xs => ∃ h' : RunD d y s xs, P s xs h')
    ⟨Run.done, done⟩
    (fun hp ⟨h', ih⟩ => ⟨Run.perm hp h', perm hp h' ih⟩)
    (fun k h0 hd hm ⟨h', ih⟩ => ⟨Run.one k h0 hd hm h', one k h0 hd hm h' ih⟩)
    (fun c a b h0 hd hm ⟨h', ih⟩ => ⟨Run.two c a b h0 hd hm h', two c a b h0 hd hm h' ih⟩)
  exact hex.elim fun _ hp => hp
end

theorem kept_map {α β : Type} (e : α → β) (b : Bool) (x : α) (xs : List α) :
    (kept b x xs).map e = kept b (e x) (xs.map e) := by cases b <;> simp [kept]

theorem mem_kept {α : Type} (b : Bool) (x a : α) (xs : List α) :
    a ∈ kept b x xs ↔ (b = true ∧ a = x) ∨ a ∈ xs := by cases b <;> simp [kept]

theorem nodup_kept {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.Nodup) (hx : x ∉ xs) :
    (kept b x xs).Nodup := by
  cases b
  · simpa [kept] using h
  · simpa [kept] using And.intro hx h

theorem keep_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (b : Bool) (a : α) :
    (kept b a xs).Perm (kept b a ys) := by cases b <;> simpa [kept] using p

theorem run_len {d y s xs} (h : RunD d y s xs) :
    xs.length ≤ s + 1 := by
  induction h using Run.fold with
  | done => simp
  | perm hp _ ih => rwa [← hp.length_eq]
  | one save _ _ _ _ ih => cases save <;> simp_all [kept] <;> omega
  | two conj ka kb _ _ _ _ ih => cases ka <;> cases kb <;> simp_all [kept] <;> omega

theorem zero_done {d y t ws} (h : RunD d y t ws) :
    t = 0 → ws = [y] := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro ht; rw [ih ht] at p; exact List.perm_singleton.1 p.symm
  | one => simp
  | two => simp

def IsConst (d w : Nat) : Prop := (w &&& d) = 0 ∨ (w &&& d) = d
def isConstB (d w : Nat) : Bool := (w &&& d == 0) || (w &&& d == d)

theorem isConstB_iff (d w : Nat) : isConstB d w = true ↔ IsConst d w := by
  simp [isConstB, IsConst]

def Avail (d : Nat) (bank : List Nat) (w : Nat) : Prop :=
  IsConst d w ∨ ∃ v ∈ bank, (v &&& d) = (w &&& d)

def availB (d : Nat) (bank : List Nat) (w : Nat) : Bool :=
  let m := w &&& d
  m == 0 || m == d || bank.any (fun v => (v &&& d) == m)

theorem availB_iff (d : Nat) (bank : List Nat) (w : Nat) :
    availB d bank w = true ↔ Avail d bank w := by
  simp [availB, Avail, IsConst, or_assoc]

def NatReach (d : Nat) (roots : List Nat) : Nat → List Nat → Prop
  | 0, bank => bank = roots
  | p + 1, bank =>
    (∃ b a, bank = negD d a :: b ∧ NatReach d roots p b ∧ Avail d b a) ∨
    (∃ b a c op, bank = binD d op a c :: b ∧ NatReach d roots p b ∧ Avail d b a ∧ Avail d b c)

def Lower (d : Nat) (roots : List Nat) (T : Nat) (L : Nat) : Prop :=
  ∀ p bank, NatReach d roots p bank → Avail d bank T → L ≤ p

theorem mask256_bit (i : Nat) : mask256.testBit i = decide (i < 256) := by
  rw [mask256, Nat.testBit_two_pow_sub_one]

theorem negD_and_sub {d d1 : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d) (a : Nat) :
    negD d1 a &&& d = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := congrArg (fun v => v.testBit i) hd
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [negD, Nat.testBit_and, Nat.testBit_xor] at *
  cases hi : d.testBit i <;> simp_all

theorem andD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    andD d1 a b &&& d = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [andD, Nat.testBit_and] at *
  cases hi : d.testBit i <;> simp_all

theorem orD_and_sub {d d1 : Nat} (hsub : d &&& d1 = d) (a b : Nat) :
    orD d1 a b &&& d = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have h2 := congrArg (fun v => v.testBit i) hsub
  simp only [orD, Nat.testBit_and, Nat.testBit_or] at *
  cases hi : d.testBit i <;> simp_all

theorem negD_const {d : Nat} (hd : d &&& mask256 = d) {a : Nat} (hc : IsConst d a) :
    IsConst d (negD d a) := by
  rcases hc with h0 | h1
  · right; apply Nat.eq_of_testBit_eq; intro i
    have h0i := congrArg (fun v => v.testBit i) h0
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · left; apply Nat.eq_of_testBit_eq; intro i
    have h1i := congrArg (fun v => v.testBit i) h1
    have hdi := congrArg (fun v => v.testBit i) hd
    simp only [negD, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at *
    cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_const_left {d : Nat} {a b : Nat} (op : Bool) (hc : IsConst d a) :
    (binD d op a b &&& d = 0) ∨ (binD d op a b &&& d = d) ∨ (binD d op a b &&& d = b &&& d) := by
  rcases hc with h0 | h1
  · cases op
    · left; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, andD, Nat.testBit_and, Nat.zero_testBit, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h0i := congrArg (fun v => v.testBit i) h0
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
  · cases op
    · right; right; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, andD, Nat.testBit_and, ite_false] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all
    · right; left; apply Nat.eq_of_testBit_eq; intro i
      have h1i := congrArg (fun v => v.testBit i) h1
      simp only [binD, orD, Nat.testBit_and, Nat.testBit_or, ite_true] at *
      cases h1' : d.testBit i <;> cases h2' : a.testBit i <;> simp_all

theorem binD_comm (d : Nat) (op : Bool) (a b : Nat) : binD d op a b = binD d op b a := by
  cases op <;> simp [binD, andD, orD, Nat.and_comm, Nat.or_comm]

theorem avail_cons {d : Nat} {bank : List Nat} (z w : Nat) (h : Avail d bank w) :
    Avail d (z :: bank) w := by
  rcases h with hc | ⟨v, hv, he⟩
  · exact Or.inl hc
  · exact Or.inr ⟨v, List.mem_cons_of_mem _ hv, he⟩

theorem avail_of_eq {d : Nat} {bank : List Nat} {v w : Nat}
    (he : v &&& d = w &&& d) (h : Avail d bank v) : Avail d bank w := by
  rcases h with (h0 | h1) | ⟨u, hu, hue⟩
  · exact Or.inl (Or.inl (he.symm.trans h0))
  · exact Or.inl (Or.inr (he.symm.trans h1))
  · exact Or.inr ⟨u, hu, hue.trans he⟩

theorem countP_kept_ge {α : Type} (p : α → Bool) (b : Bool) (a : α) (xs : List α) :
    xs.countP p ≤ (kept b a xs).countP p := by
  cases b <;> simp [kept, List.countP_cons] <;> split <;> omega

theorem contraction {d d1 T : Nat} (hd : d &&& mask256 = d) (hsub : d &&& d1 = d)
    (hnc : ¬ IsConst d T) {s ws} (h : RunD d1 T s ws) {roots p bank}
    (hp : NatReach d roots p bank) (hs : ∀ w ∈ ws, Avail d bank w) :
    ∃ q next, NatReach d roots q next ∧ Avail d next T ∧
      q + ws.countP (isConstB d) ≤ p + s := by
  induction h using Run.fold generalizing p bank with
  | done =>
    have hfalse : isConstB d T = false := by
      cases hc : isConstB d T with
      | false => rfl
      | true => exact absurd ((isConstB_iff d T).1 hc) hnc
    exact ⟨p, bank, hp, hs T (by simp), by simp [hfalse]⟩
  | perm eq _ ih =>
    obtain ⟨q, next, hq, ht, hle⟩ := ih hp (fun w hw => hs w (eq.mem_iff.1 hw))
    rw [eq.countP_eq] at hle
    exact ⟨q, next, hq, ht, hle⟩
  | @one s a r save _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    by_cases hca : IsConst d a
    · have hc_neg : IsConst d (negD d1 a) := by
        have e := negD_and_sub hd hsub a
        rcases negD_const hd hca with h0 | h1
        · exact Or.inl (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h0))
        · exact Or.inr (e.trans (by simpa [negD, Nat.and_assoc, Nat.and_self] using h1))
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact Or.inl hc_neg
        · exact hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw])
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have h1 : isConstB d (negD d1 a) = true := (isConstB_iff _ _).2 hc_neg
      have h2 : isConstB d a = true := (isConstB_iff _ _).2 hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h1, h2, ite_true] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hreach' : NatReach d roots (p + 1) (negD d a :: bank) := Or.inl ⟨bank, a, rfl, hp, ha⟩
      have hneg_av : Avail d (negD d a :: bank) (negD d1 a) :=
        Or.inr ⟨negD d a, List.mem_cons_self, by rw [negD_and_sub hd hsub a]; simp [negD, Nat.and_assoc, Nat.and_self]⟩
      have hs' : ∀ w ∈ negD d1 a :: kept save a r, Avail d (negD d a :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hneg_av
        · exact avail_cons _ _ (hs w (by rw [mem_kept] at hw; rcases hw with ⟨_, rfl⟩ | hw <;> simp [hw]))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have h2 : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd ((isConstB_iff _ _).1 h) hca
      have hk := countP_kept_ge (isConstB d) save a r
      simp only [List.countP_cons, h2, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
  | @two s a b r conj ka kb _ _ _ _ ih =>
    have ha := hs a List.mem_cons_self
    have hb := hs b (List.mem_cons_of_mem _ List.mem_cons_self)
    set z1 := if conj then andD d1 a b else orD d1 a b
    set z0 := binD d (!conj) a b
    have hz_eq : z1 &&& d = z0 &&& d := by
      cases conj
      · simp only [z1, z0, Bool.false_eq_true, ite_false, Bool.not_false, binD, ite_true]
        rw [orD_and_sub hsub]; simp [orD, Nat.and_assoc, Nat.and_self]
      · simp only [z1, z0, ite_true, Bool.not_true, Bool.false_eq_true, binD, ite_false]
        rw [andD_and_sub hsub]; simp [andD, Nat.and_assoc, Nat.and_self]
    by_cases hcab : IsConst d a ∨ IsConst d b
    · have hz_av : Avail d bank z1 := by
        apply avail_of_eq hz_eq.symm
        rcases hcab with hca | hcb
        · rcases binD_const_left (!conj) hca with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm hb
        · dsimp only [z0]; rw [binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · exact Or.inl (Or.inl h0)
          · exact Or.inl (Or.inr h1)
          · exact avail_of_eq he.symm ha
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d bank w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact ha
          · exact hb
          · exact hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hp hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      have hcost : (if isConstB d a = true then 1 else 0) + (if isConstB d b = true then 1 else 0)
          ≤ 1 + (if isConstB d z1 = true then 1 else 0) := by
        rcases hcab with hca | hcb
        · have ha1 : isConstB d a = true := (isConstB_iff _ _).2 hca
          rcases binD_const_left (!conj) hca with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq.trans h0))
            simp [ha1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq.trans h1))
            simp [ha1, hz1]; split <;> omega
          · have hzb : isConstB d z1 = isConstB d b := by
              simp only [isConstB, hz_eq.trans he]
            simp [ha1, hzb]
        · have hb1 : isConstB d b = true := (isConstB_iff _ _).2 hcb
          have hz_eq' : z1 &&& d = binD d (!conj) b a &&& d := by rw [hz_eq, binD_comm]
          rcases binD_const_left (!conj) hcb with h0 | h1 | he
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inl (hz_eq'.trans h0))
            simp [hb1, hz1]; split <;> omega
          · have hz1 : isConstB d z1 = true := (isConstB_iff _ _).2 (Or.inr (hz_eq'.trans h1))
            simp [hb1, hz1]; split <;> omega
          · have hza : isConstB d z1 = isConstB d a := by
              simp only [isConstB, hz_eq'.trans he]
            simp [hb1, hza]
      simp only [List.countP_cons] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩
    · have hna : isConstB d a = false := by
        cases h : isConstB d a with | false => rfl | true => exact absurd (Or.inl ((isConstB_iff _ _).1 h)) hcab
      have hnb : isConstB d b = false := by
        cases h : isConstB d b with | false => rfl | true => exact absurd (Or.inr ((isConstB_iff _ _).1 h)) hcab
      have hreach' : NatReach d roots (p + 1) (z0 :: bank) := Or.inr ⟨bank, a, b, !conj, rfl, hp, ha, hb⟩
      have hz_av : Avail d (z0 :: bank) z1 := Or.inr ⟨z0, List.mem_cons_self, hz_eq.symm⟩
      have hs' : ∀ w ∈ z1 :: kept ka a (kept kb b r), Avail d (z0 :: bank) w := by
        intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact hz_av
        · rw [mem_kept, mem_kept] at hw
          rcases hw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | hw
          · exact avail_cons _ _ ha
          · exact avail_cons _ _ hb
          · exact avail_cons _ _ (hs w (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)))
      obtain ⟨q, next, hq, ht, hle⟩ := ih hreach' hs'
      have hkr : r.countP (isConstB d) ≤ (kept ka a (kept kb b r)).countP (isConstB d) :=
        le_trans (countP_kept_ge _ kb b r) (countP_kept_ge _ ka a _)
      simp only [List.countP_cons, hna, hnb, Bool.false_eq_true, ite_false] at hle ⊢
      exact ⟨q, next, hq, ht, by omega⟩

theorem mask_idemp (d w : Nat) : (w &&& d) &&& d = w &&& d := by
  simp [Nat.and_assoc, Nat.and_self]

theorem negD_mask (d a : Nat) : negD d (a &&& d) = negD d a := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [negD, Nat.testBit_and, Nat.testBit_xor]
  cases d.testBit i <;> simp

theorem andD_mask (d a b : Nat) : andD d (a &&& d) (b &&& d) = andD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [andD, Nat.testBit_and]
  cases d.testBit i <;> simp

theorem orD_mask (d a b : Nat) : orD d (a &&& d) (b &&& d) = orD d a b := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [orD, Nat.testBit_and, Nat.testBit_or]
  cases d.testBit i <;> simp

theorem pull_one {d Y k ws} (hd : d &&& mask256 = d) (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a : Nat} (ha : Avail d b a) (hsub : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := negD d a
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hc
        rcases negD_const hd hc with h0 | h1
        · exact hzp.1 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h0)
        · exact hzp.2 (by simpa [z, negD, Nat.and_assoc, Nat.and_self] using h1)
      obtain ⟨v, hv, hve⟩ := ha.resolve_left ha_nc
      set a' := a &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨v, hv, hve⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : negD d a' = z := negD_mask d a
      have h1 : RunD d Y k (negD d a' :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      have hne0 : negD d a' ≠ 0 := ez.symm ▸ hzp.1
      have hned : negD d a' ≠ d := ez.symm ▸ hzp.2
      by_cases ham : a' ∈ rest
      · have hp2 : rest.Perm (a' :: rest.erase a') := List.perm_cons_erase ham
        have h2 : RunD d Y k (negD d a' :: kept true a' (rest.erase a')) :=
          Run.perm (hp2.cons _) h1
        have hnm : negD d a' ∉ (a' :: rest.erase a') := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase (List.mem_of_mem_erase hm)
        refine ⟨k + 1, rest, le_rfl, hrest_nd, hrest_prop, hrest_sub, ?_⟩
        exact Run.perm hp2.symm (Run.one true hne0 hned hnm h2)
      · have h2 : RunD d Y k (negD d a' :: kept false a' rest) := h1
        have hnm : negD d a' ∉ (a' :: rest) := by
          rw [ez, List.mem_cons]; rintro (e | hm)
          · exact hzb (e ▸ ha'_mem)
          · exact hnd.not_mem_erase hm
        refine ⟨k + 1, a' :: rest, le_rfl, List.nodup_cons.2 ⟨ham, hrest_nd⟩, ?_, ?_, Run.one false hne0 hned hnm h2⟩
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_prop
          · exact hrest_prop w hw
        · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
          · exact ha'_mem
          · exact hrest_sub w hw
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem pull_two {d Y k ws} (hnd : ws.Nodup)
    (hprop : ∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) (h : RunD d Y k ws)
    {b : List Nat} {a c : Nat} (op : Bool) (ha : Avail d b a) (hc : Avail d b c)
    (hsub : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d)) :
    ∃ k' ws', k' ≤ k + 1 ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
      (∀ w ∈ ws', w ∈ b.map (· &&& d)) ∧ RunD d Y k' ws' := by
  set z := binD d op a c
  have hz_mask : z &&& d = z := by cases op <;> simp [z, binD, andD, orD, Nat.and_assoc, Nat.and_self]
  by_cases hzm : z ∈ ws
  · by_cases hzb : z ∈ b.map (· &&& d)
    · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
        rcases List.mem_cons.1 (hsub w hw) with rfl | hm
        · exact hzb
        · exact hm, h⟩
    · have hzp := hprop z hzm
      have ha_nc : ¬ IsConst d a := by
        intro hca
        rcases binD_const_left op hca with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans h0)
        · exact hzp.2 (hz_mask.symm.trans h1)
        · rcases hc with hcc | ⟨v, hv, hve⟩
          · rcases hcc with h0 | h1
            · exact hzp.1 (hz_mask.symm.trans (he.trans h0))
            · exact hzp.2 (hz_mask.symm.trans (he.trans h1))
          · exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he.symm.trans hz_mask)⟩)
      have hc_nc : ¬ IsConst d c := by
        intro hcc
        have hz' : z = binD d op c a := binD_comm d op a c
        rcases binD_const_left op hcc with h0 | h1 | he
        · exact hzp.1 (hz_mask.symm.trans (by rw [hz']; exact h0))
        · exact hzp.2 (hz_mask.symm.trans (by rw [hz']; exact h1))
        · rcases ha with hca | ⟨v, hv, hve⟩
          · exact absurd hca ha_nc
          · have he' : z &&& d = a &&& d := hz'.symm ▸ he
            exact hzb (List.mem_map.2 ⟨v, hv, hve.trans (he'.symm.trans hz_mask)⟩)
      obtain ⟨va, hva, hvae⟩ := ha.resolve_left ha_nc
      obtain ⟨vc, hvc, hvce⟩ := hc.resolve_left hc_nc
      set a' := a &&& d
      set c' := c &&& d
      have ha'_mem : a' ∈ b.map (· &&& d) := List.mem_map.2 ⟨va, hva, hvae⟩
      have hc'_mem : c' ∈ b.map (· &&& d) := List.mem_map.2 ⟨vc, hvc, hvce⟩
      have ha'_prop : a' ≠ 0 ∧ a' ≠ d := ⟨fun e => ha_nc (Or.inl e), fun e => ha_nc (Or.inr e)⟩
      have hc'_prop : c' ≠ 0 ∧ c' ≠ d := ⟨fun e => hc_nc (Or.inl e), fun e => hc_nc (Or.inr e)⟩
      have hne_ac : a' ≠ c' := by
        intro heq
        dsimp only [a', c'] at heq
        have hz_eq : z = a' := by
          cases op
          · simp only [z, binD, Bool.false_eq_true, ite_false]; rw [← andD_mask, ← heq]; simp [andD, a', Nat.and_assoc, Nat.and_self]
          · simp only [z, binD, ite_true]; rw [← orD_mask, ← heq]; simp [orD, a', Nat.and_assoc, Nat.and_self]
        exact hzb (hz_eq ▸ ha'_mem)
      set rest := ws.erase z
      have hrest_nd : rest.Nodup := hnd.erase z
      have hrest_sub : ∀ w ∈ rest, w ∈ b.map (· &&& d) := by
        intro w hw
        have ⟨hne, hm⟩ := hnd.mem_erase_iff.1 hw
        rcases List.mem_cons.1 (hsub w hm) with rfl | hmb
        · exact absurd rfl hne
        · exact hmb
      have hrest_prop : ∀ w ∈ rest, w ≠ 0 ∧ w ≠ d := fun w hw => hprop w (List.mem_of_mem_erase hw)
      have hp1 : ws.Perm (z :: rest) := List.perm_cons_erase hzm
      have ez : (if !op then andD d a' c' else orD d a' c') = z := by
        cases op
        · simp [z, binD, a', c', andD_mask]
        · simp [z, binD, a', c', orD_mask]
      have h1 : RunD d Y k ((if !op then andD d a' c' else orD d a' c') :: rest) := by
        rw [ez]; exact Run.perm hp1 h
      set ka := decide (a' ∈ rest)
      set kb := decide (c' ∈ rest)
      set tail := (rest.erase a').erase c'
      have htail_nd : tail.Nodup := (hrest_nd.erase a').erase c'
      have hna_tail : a' ∉ tail := by
        intro hm; exact hrest_nd.not_mem_erase (List.mem_of_mem_erase hm)
      have hnc_tail : c' ∉ tail := (hrest_nd.erase a').not_mem_erase
      have hna_mid : a' ∉ kept kb c' tail := by
        rw [mem_kept]; rintro (⟨_, h⟩ | h)
        · exact hne_ac h
        · exact hna_tail h
      have hrest_perm : rest.Perm (kept ka a' (kept kb c' tail)) := by
        refine (List.perm_ext_iff_of_nodup hrest_nd (nodup_kept ka a' _ (nodup_kept kb c' _ htail_nd hnc_tail) hna_mid)).2 ?_
        intro x
        rw [mem_kept, mem_kept, (hrest_nd.erase a').mem_erase_iff, hrest_nd.mem_erase_iff]
        by_cases hxa : x = a' <;> by_cases hxc : x = c' <;> by_cases hxr : x ∈ rest <;>
          simp_all [ka, kb]
      have h2 := Run.perm (hrest_perm.cons _) h1
      have hne0 : (if !op then andD d a' c' else orD d a' c') ≠ 0 := ez.symm ▸ hzp.1
      have hned : (if !op then andD d a' c' else orD d a' c') ≠ d := ez.symm ▸ hzp.2
      have hnm : (if !op then andD d a' c' else orD d a' c') ∉ (a' :: c' :: tail) := by
        rw [ez, List.mem_cons, List.mem_cons]; rintro (e | e | hm)
        · exact hzb (e ▸ ha'_mem)
        · exact hzb (e ▸ hc'_mem)
        · exact hnd.not_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase hm))
      have h3 : RunD d Y (k + 1) (a' :: c' :: tail) := Run.two (!op) ka kb hne0 hned hnm h2
      have hnd3 : (a' :: c' :: tail).Nodup :=
        List.nodup_cons.2 ⟨by simp [hne_ac, hna_tail], List.nodup_cons.2 ⟨hnc_tail, htail_nd⟩⟩
      refine ⟨k + 1, a' :: c' :: tail, le_rfl, hnd3, ?_, ?_, h3⟩
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_prop
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_prop
          · exact hrest_prop w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
      · intro w hw; rcases List.mem_cons.1 hw with rfl | hw
        · exact ha'_mem
        · rcases List.mem_cons.1 hw with rfl | hw
          · exact hc'_mem
          · exact hrest_sub w (List.mem_of_mem_erase (List.mem_of_mem_erase hw))
  · exact ⟨k, ws, by omega, hnd, hprop, fun w hw => by
      rcases List.mem_cons.1 (hsub w hw) with rfl | hm
      · exact absurd hw hzm
      · exact hm, h⟩

theorem reach_to_run_aux {d : Nat} {roots : List Nat} {p bank} (hd : d &&& mask256 = d)
    (hr : NatReach d roots p bank) :
    ∀ {Y k ws}, ws.Nodup → (∀ w ∈ ws, w ≠ 0 ∧ w ≠ d) →
      (∀ w ∈ ws, w ∈ bank.map (· &&& d)) → RunD d Y k ws →
      ∃ k' ws', k' ≤ p + k ∧ ws'.Nodup ∧ (∀ w ∈ ws', w ≠ 0 ∧ w ≠ d) ∧
        (∀ w ∈ ws', w ∈ roots.map (· &&& d)) ∧ RunD d Y k' ws' := by
  induction p generalizing bank with
  | zero =>
    intro Y k ws hnd hprop hsub hrun
    subst hr
    exact ⟨k, ws, by omega, hnd, hprop, hsub, hrun⟩
  | succ p ih =>
    intro Y k ws hnd hprop hsub hrun
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · have hsub' : ∀ w ∈ ws, w ∈ negD d a :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw; simp only [List.map_cons, negD, Nat.and_assoc, Nat.and_self] at this; exact this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_one hd hnd hprop hrun ha hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩
    · have hsub' : ∀ w ∈ ws, w ∈ binD d op a c :: b.map (· &&& d) := by
        intro w hw; have := hsub w hw
        have ez : binD d op a c &&& d = binD d op a c := by cases op <;> simp [binD, andD, orD, Nat.and_assoc, Nat.and_self]
        simpa [List.map_cons, ez] using this
      obtain ⟨k1, ws1, hk1, hnd1, hprop1, hsub1, hrun1⟩ := pull_two hnd hprop hrun op ha hc hsub'
      obtain ⟨k2, ws2, hk2, hnd2, hprop2, hsub2, hrun2⟩ := ih hrb hnd1 hprop1 hsub1 hrun1
      exact ⟨k2, ws2, by omega, hnd2, hprop2, hsub2, hrun2⟩

theorem reach_to_run {d : Nat} {roots : List Nat} {T : Nat} {p bank} (hd : d &&& mask256 = d)
    (hnc : ¬ IsConst d T) (hr : NatReach d roots p bank) (ha : Avail d bank T) :
    ∃ s ws, s ≤ p ∧ ws.Nodup ∧ (∀ w ∈ ws, w ∈ roots.map (· &&& d)) ∧ RunD d (T &&& d) s ws := by
  obtain ⟨v, hv, hve⟩ := ha.resolve_left hnc
  have hprop : ∀ w ∈ [T &&& d], w ≠ 0 ∧ w ≠ d := by
    intro w hw; rw [List.mem_singleton.1 hw]
    exact ⟨fun e => hnc (Or.inl e), fun e => hnc (Or.inr e)⟩
  have hsub : ∀ w ∈ [T &&& d], w ∈ bank.map (· &&& d) := by
    intro w hw; rw [List.mem_singleton.1 hw]; exact List.mem_map.2 ⟨v, hv, hve⟩
  obtain ⟨s, ws, hs, hnd, _, hsub', hrun⟩ := reach_to_run_aux hd hr (List.nodup_singleton _) hprop hsub Run.done
  exact ⟨s, ws, by omega, hnd, hsub', hrun⟩

theorem runD_bits {d y s ws} (hd : d &&& mask256 = d) (h : RunD d y s ws) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i = w.testBit j) : y.testBit i = y.testBit j := by
  have hmi : mask256.testBit i = true := by
    have := congrArg (fun v => v.testBit i) hd; simp [Nat.testBit_and, hi] at this; exact this
  have hmj : mask256.testBit j = true := by
    have := congrArg (fun v => v.testBit j) hd; simp [Nat.testBit_and, hj] at this; exact this
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self
    intro w hm; cases save <;> simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm
    · rcases hm with rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact hw _ (by simp [hr])
    · rcases hm with rfl | rfl | hr
      · simp [negD, ha, hi, hj, hmi, hmj]
      · exact ha
      · exact hw _ (by simp [hr])
  | two conj ka kb _ _ _ _ ih =>
    apply ih; have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; cases conj <;> cases ka <;> cases kb <;>
      simp only [kept, Bool.false_eq_true, ite_false, ite_true, List.mem_cons] at hm <;>
      rcases hm with rfl | hr <;>
      first | simp [andD, orD, ha, hb, hi, hj] | exact hw _ (by simp only [List.mem_cons]; tauto)

theorem runD_bits_le {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1) (i j : Nat)
    (hi : d.testBit i = true) (hj : d.testBit j = true)
    (hw : ∀ w ∈ ws, w.testBit i ≤ w.testBit j) : y.testBit i ≤ y.testBit j := by
  induction h using Run.fold with
  | done => exact hw _ (by simp)
  | perm hp _ ih => exact ih (hp.length_eq.trans hl) (fun w h => hw w (hp.mem_iff.1 h))
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h
    cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    apply ih (by simp [kept]; omega)
    have ha := hw _ List.mem_cons_self; have hb := hw _ (List.mem_cons_of_mem _ List.mem_cons_self)
    intro w hm; simp only [kept, Bool.false_eq_true, ite_false, List.mem_cons] at hm
    rcases hm with rfl | hr
    · cases conj <;> simp only [andD, orD, ite_true, Bool.false_eq_true, ite_false, Nat.testBit_and, Nat.testBit_or, hi, hj, Bool.and_true] <;> grind
    · exact hw _ (by simp [hr])

theorem lower_base {d : Nat} {roots : List Nat} {T : Nat} (h : availB d roots T = false) :
    Lower d roots T 1 := by
  intro p bank hr ha
  cases p with
  | zero =>
    dsimp only [NatReach] at hr; rw [hr] at ha
    have ht := (availB_iff d roots T).2 ha
    rw [h] at ht; contradiction
  | succ p => omega

def moveBits (tag d w : Nat) : Nat :=
  ((w &&& tag) <<< d) ||| ((w >>> d) &&& tag) |||
    (w ^^^ ((w &&& tag) ||| (w &&& (tag <<< d))))

theorem moved (tag d i w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    (moveBits tag d w).testBit i =
      (if tag.testBit i then w.testBit (d + i)
       else if (tag <<< d).testBit i then w.testBit (i - d) else w.testBit i) := by
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  simp only [moveBits, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_shiftRight, Nat.testBit_xor] at *
  by_cases hi : d ≤ i <;> simp [hi] at * <;> grind

theorem move_hom (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) (a b : Nat) :
    moveBits tag d (a &&& b) = (moveBits tag d a &&& moveBits tag d b) ∧
    moveBits tag d (a ||| b) = (moveBits tag d a ||| moveBits tag d b) ∧
    moveBits tag d (a ^^^ b) = (moveBits tag d a ^^^ moveBits tag d b) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, moved tag d i _ h] <;>
    split_ifs <;> simp

theorem move_zero (tag d : Nat) (h : (tag &&& (tag <<< d)) = 0) : moveBits tag d 0 = 0 := by
  apply Nat.eq_of_testBit_eq; intro i; rw [moved tag d i 0 h]; split_ifs <;> simp

def applyMoves (ms : List (Nat × Nat)) (w : Nat) : Nat :=
  ms.foldl (fun acc p => moveBits p.1 p.2 acc) w

def moveOK256 (p : Nat × Nat) : Bool :=
  (p.1 &&& (p.1 <<< p.2) == 0) && (moveBits p.1 p.2 mask256 == mask256)

theorem applyMoves_hom (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    (∀ a b, applyMoves ms (a &&& b) = applyMoves ms a &&& applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ||| b) = applyMoves ms a ||| applyMoves ms b) ∧
    (∀ a b, applyMoves ms (a ^^^ b) = applyMoves ms a ^^^ applyMoves ms b) ∧
    applyMoves ms 0 = 0 ∧ applyMoves ms mask256 = mask256 := by
  induction ms with
  | nil => exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    obtain ⟨⟨hz, hm⟩, hps⟩ := hok
    obtain ⟨hand, hor, hxor, h0, h256⟩ := ih hps
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).1]; exact hand _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.1]; exact hor _ _
    · intro a b; simp only [applyMoves, List.foldl_cons, (move_hom p.1 p.2 hz a b).2.2]; exact hxor _ _
    · simp only [applyMoves, List.foldl_cons, move_zero p.1 p.2 hz]; exact h0
    · simp only [applyMoves, List.foldl_cons, hm]; exact h256

theorem move_invol (tag d w : Nat) (h : (tag &&& (tag <<< d)) = 0) :
    moveBits tag d (moveBits tag d w) = w := by
  apply Nat.eq_of_testBit_eq; intro i
  have ht := congrArg (fun v : Nat => v.testBit i) h
  simp only [Nat.testBit_and, Nat.zero_testBit] at ht
  rw [moved tag d i _ h]
  by_cases h1 : tag.testBit i = true
  · simp only [h1, ite_true, moved tag d (d + i) w h]
    have h2 : tag.testBit (d + i) = false := by
      have htd := congrArg (fun v : Nat => v.testBit (d + i)) h
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit] at htd
      have hge : d ≤ d + i := Nat.le_add_right d i
      have hsub : d + i - d = i := Nat.add_sub_cancel_left d i
      simp [hge, hsub, h1] at htd; exact htd
    have h3 : (tag <<< d).testBit (d + i) = true := by
      simp [Nat.testBit_shiftLeft, Nat.le_add_right, Nat.add_sub_cancel_left, h1]
    simp [h2, h3, Nat.add_sub_cancel_left]
  · simp only [h1, ite_false]
    by_cases h2 : (tag <<< d).testBit i = true
    · simp only [h2, ite_true, moved tag d (i - d) w h]
      rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      simp [h2.2, Nat.add_sub_of_le h2.1]
    · simp [h1, h2, moved tag d i w h]

theorem applyMoves_inj (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true) :
    Function.Injective (applyMoves ms) := by
  induction ms with
  | nil => intro a b h; exact h
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true, moveOK256, beq_iff_eq] at hok
    intro a b h
    simp only [applyMoves, List.foldl_cons] at h
    have h1 := ih hok.2 h
    have := congrArg (moveBits p.1 p.2) h1
    rwa [move_invol p.1 p.2 a hok.1.1, move_invol p.1 p.2 b hok.1.1] at this

theorem applyMoves_runD {d Y s} (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d = d) (hY : applyMoves ms Y = Y) {ws} (h : RunD d Y s ws) :
    RunD d Y s (ws.map (applyMoves ms)) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hinj := applyMoves_inj ms hok
  have hneg : ∀ a, applyMoves ms (negD d a) = negD d (applyMoves ms a) := fun a => by
    simp only [negD, hand, hxor, h256, hd]
  have hand' : ∀ a b, applyMoves ms (andD d a b) = andD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [andD, hand, hd]
  have hor' : ∀ a b, applyMoves ms (orD d a b) = orD d (applyMoves ms a) (applyMoves ms b) := fun a b => by
    simp only [orD, hand, hor, hd]
  rw [← hY]
  induction h using Run.fold with
  | done => exact Run.done
  | perm hp _ ih => exact Run.perm (hp.map _) ih
  | @one s a r save hne0 hned hnm _ ih =>
    have e1 : (negD d a :: kept save a r).map (applyMoves ms) =
        negD d (applyMoves ms a) :: kept save (applyMoves ms a) (r.map (applyMoves ms)) := by
      simp [kept_map, hneg]
    rw [e1] at ih
    refine Run.one save ?_ ?_ ?_ ih
    · intro e; rw [← hneg] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← hneg] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← hneg, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)
  | @two s a b r conj ka kb hne0 hned hnm _ ih =>
    have eop : applyMoves ms (if conj then andD d a b else orD d a b) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) := by
      cases conj <;> simp [hand', hor']
    have e1 : ((if conj then andD d a b else orD d a b) :: kept ka a (kept kb b r)).map (applyMoves ms) =
        (if conj then andD d (applyMoves ms a) (applyMoves ms b) else orD d (applyMoves ms a) (applyMoves ms b)) ::
          kept ka (applyMoves ms a) (kept kb (applyMoves ms b) (r.map (applyMoves ms))) := by
      simp [kept_map, eop]
    rw [e1] at ih
    refine Run.two conj ka kb ?_ ?_ ?_ ih
    · intro e; rw [← eop] at e; exact hne0 (hinj (e.trans h0.symm))
    · intro e; rw [← eop] at e; exact hned (hinj (e.trans hd.symm))
    · rw [← eop, ← List.map_cons, ← List.map_cons, List.mem_map]; rintro ⟨x, hx, he⟩; exact hnm (hinj he ▸ hx)

theorem reach_map_moves (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    {d1 d2 : Nat} (hd : applyMoves ms d2 = d1)
    {roots1 roots2 : List Nat} (hroots : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r)) :
    ∀ {p bank}, NatReach d2 roots2 p bank →
      ∃ bank', NatReach d1 roots1 p bank' ∧ ∀ v ∈ bank, Avail d1 bank' (applyMoves ms v) := by
  obtain ⟨hand, hor, hxor, h0, h256⟩ := applyMoves_hom ms hok
  have hav : ∀ {b b' w}, (∀ v ∈ b, Avail d1 b' (applyMoves ms v)) →
      Avail d2 b w → Avail d1 b' (applyMoves ms w) := by
    intro b b' w hbb hw
    rcases hw with (hz | h1) | ⟨v, hv, he⟩
    · exact Or.inl (Or.inl (by rw [← hd, ← hand, hz, h0]))
    · exact Or.inl (Or.inr (by rw [← hd, ← hand, h1]))
    · have hve : applyMoves ms v &&& d1 = applyMoves ms w &&& d1 := by rw [← hd, ← hand, ← hand, he]
      exact avail_of_eq hve (hbb v hv)
  intro p
  induction p with
  | zero =>
    intro bank hr; subst hr
    exact ⟨roots1, rfl, hroots⟩
  | succ p ih =>
    intro bank hr
    rcases hr with ⟨b, a, rfl, hrb, ha⟩ | ⟨b, a, c, op, rfl, hrb, ha, hc⟩
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha
      refine ⟨negD d1 (applyMoves ms a) :: b', Or.inl ⟨b', applyMoves ms a, rfl, hrb', ha'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨negD d1 (applyMoves ms a), List.mem_cons_self, by simp only [negD, hand, hxor, h256, hd]⟩
      · exact avail_cons _ _ (hbb v hv)
    · obtain ⟨b', hrb', hbb⟩ := ih hrb
      have ha' := hav hbb ha; have hc' := hav hbb hc
      refine ⟨binD d1 op (applyMoves ms a) (applyMoves ms c) :: b',
        Or.inr ⟨b', applyMoves ms a, applyMoves ms c, op, rfl, hrb', ha', hc'⟩, ?_⟩
      intro v hv; rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr ⟨binD d1 op (applyMoves ms a) (applyMoves ms c), List.mem_cons_self, by
          cases op <;> simp only [binD, andD, orD, hand, hor, hd, ite_true, ite_false, Bool.false_eq_true]⟩
      · exact avail_cons _ _ (hbb v hv)

theorem lower_iso {d1 d2 T1 T2 L : Nat} {roots1 roots2 : List Nat}
    (ms : List (Nat × Nat)) (hok : ms.all moveOK256 = true)
    (hd : applyMoves ms d2 = d1) (hT : applyMoves ms T2 = T1)
    (hroots : roots2.all (fun r => availB d1 roots1 (applyMoves ms r)) = true)
    (h1 : Lower d1 roots1 T1 L) : Lower d2 roots2 T2 L := by
  obtain ⟨hand, _, _, h0, _⟩ := applyMoves_hom ms hok
  have hr : ∀ r ∈ roots2, Avail d1 roots1 (applyMoves ms r) := fun r hr =>
    (availB_iff _ _ _).1 (List.all_eq_true.1 hroots r hr)
  intro p bank hreach ha
  obtain ⟨bank', hrb', hbb⟩ := reach_map_moves ms hok hd hr hreach
  apply h1 p bank' hrb'
  rcases ha with (hz | ho) | ⟨v, hv, he⟩
  · exact Or.inl (Or.inl (by rw [← hT, ← hd, ← hand, hz, h0]))
  · exact Or.inl (Or.inr (by rw [← hT, ← hd, ← hand, ho]))
  · have hve : applyMoves ms v &&& d1 = T1 &&& d1 := by rw [← hT, ← hd, ← hand, ← hand, he]
    exact avail_of_eq hve (hbb v hv)

def pairOK (d T : Nat) (p : Nat × Nat) : Bool :=
  d.testBit p.1 && d.testBit p.2 && (T.testBit p.1 != T.testBit p.2)

def essOK (d T : Nat) (roots : List Nat) (a : Nat) (p : Nat × Nat) : Bool :=
  pairOK d T p && roots.all (fun v => (v == a) || (v.testBit p.1 == v.testBit p.2))

theorem countP_ge_sublist (p : Nat → Bool) {xs ys : List Nat}
    (hnd : xs.Nodup) (hsub : ∀ a ∈ xs, a ∈ ys) (hall : ∀ a ∈ xs, p a = true) :
    xs.length ≤ ys.countP p := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have ⟨hna, hnd'⟩ := List.nodup_cons.1 hnd
    have ham : a ∈ ys := hsub a List.mem_cons_self
    have hperm : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ham
    rw [hperm.countP_eq, List.countP_cons, hall a List.mem_cons_self]
    have ih' := ih hnd' (fun x hx => by
      have hne : x ≠ a := fun e => hna (e ▸ hx)
      exact (List.mem_erase_of_ne hne).2 (hsub x (List.mem_cons_of_mem _ hx)))
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    simp only [ite_true, List.length_cons]
    omega

theorem lower_slice {d dSub T TSub L : Nat} {roots rootsSub : List Nat}
    (hd : d &&& mask256 = d) (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub)
    (hnc : isConstB d T = false) (hncSub : isConstB dSub TSub = false)
    (hcov : roots.all (availB dSub rootsSub) = true)
    (singles : List (Nat × Nat × Nat))
    (hs_nd : (singles.map Prod.fst).Nodup)
    (hs_ok : singles.all (fun e => isConstB dSub e.1 && essOK d (T &&& d) (roots.map (· &&& d)) e.1 e.2) = true)
    (hprior : Lower dSub rootsSub TSub L) :
    Lower d roots T (L + singles.length) := by
  have hnc' : ¬ IsConst d T := fun h => by rw [(isConstB_iff _ _).2 h] at hnc; contradiction
  have hncSub' : ¬ IsConst dSub (T &&& d) := by
    intro h
    have e : (T &&& d) &&& dSub = TSub &&& dSub := by
      rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
    rcases h with h0 | h1
    · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
    · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
  intro p bank hr ha
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run hd hnc' hr ha
  have hws_av : ∀ w ∈ ws, Avail dSub rootsSub w := by
    intro w hw
    obtain ⟨r, hr_m, rfl⟩ := List.mem_map.1 (hws_sub w hw)
    have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hcov r hr_m)
    exact avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub]) hav
  obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hncSub' hrun (p := 0) (bank := rootsSub) rfl hws_av
  have hTSub_av : Avail dSub next TSub := avail_of_eq (by
    rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht
  have hL : L ≤ q := hprior q next hq hTSub_av
  have hsin_mem : ∀ a ∈ singles.map Prod.fst, a ∈ ws := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok (a', r1, r2) hm
    simp only [Bool.and_eq_true, essOK, pairOK, bne_iff_ne, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hok
    obtain ⟨_, ⟨⟨hr1, hr2⟩, hdiff⟩, hiso⟩ := hok
    by_contra hnot
    apply hdiff
    apply runD_bits hd hrun r1 r2 hr1 hr2
    intro w hw
    rcases hiso w (hws_sub w hw) with rfl | heq
    · exact absurd hw hnot
    · exact heq
  have hsin_const : ∀ a ∈ singles.map Prod.fst, isConstB dSub a = true := by
    intro a ha
    obtain ⟨⟨a', r1, r2⟩, hm, rfl⟩ := List.mem_map.1 ha
    have hok := List.all_eq_true.1 hs_ok _ hm
    simp only [Bool.and_eq_true] at hok
    exact hok.1
  have hcnt := countP_ge_sublist (isConstB dSub) hs_nd hsin_mem hsin_const
  simp only [List.length_map] at hcnt
  omega

def runChoices (d : Nat) (pool : List Nat) : Nat → Nat → Option (List Nat)
  | 0, _ => some pool
  | p + 1, bits =>
    let code := bits &&& 1023
    let op := code &&& 3
    let ia := (code >>> 2) &&& 15
    let ib := (code >>> 6) &&& 15
    if ia < pool.length && (op == 2 || ib < pool.length) then
      let a := pool.getD ia 0
      let b := pool.getD ib 0
      let w := if op == 2 then negD d a else binD d (op == 1) a b
      runChoices d (pool ++ [w]) p (bits >>> 10)
    else none

theorem getD_mem {xs : List Nat} {i : Nat} (hi : i < xs.length) : xs.getD i 0 ∈ xs := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact List.getElem_mem hi

theorem runChoices_sound {d : Nat} {roots : List Nat} :
    ∀ (p bits q : Nat) (bank pool result : List Nat),
      NatReach d roots q bank →
      (∀ v ∈ pool, Avail d bank v) →
      runChoices d pool p bits = some result →
      ∃ bank', NatReach d roots (q + p) bank' ∧ ∀ v ∈ result, Avail d bank' v
  | 0, _, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices, Option.some.injEq] at hok; subst hok; exact ⟨bank, hr, hsup⟩
  | p + 1, bits, q, bank, pool, result, hr, hsup, hok => by
    simp only [runChoices] at hok
    split at hok
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hcond
      obtain ⟨hia, hopb⟩ := hcond
      set code := bits &&& 1023
      set op := code &&& 3
      set ia := (code >>> 2) &&& 15
      set ib := (code >>> 6) &&& 15
      set a := pool.getD ia 0
      set b := pool.getD ib 0
      set w := if op == 2 then negD d a else binD d (op == 1) a b
      have ha : Avail d bank a := hsup a (getD_mem hia)
      have hr1 : NatReach d roots (q + 1) (w :: bank) := by
        by_cases h2 : op = 2
        · simp only [w, h2, beq_self_eq_true, ite_true]
          exact Or.inl ⟨bank, a, rfl, hr, ha⟩
        · have hib : ib < pool.length := hopb.resolve_left h2
          have hb : Avail d bank b := hsup b (getD_mem hib)
          simp only [w, h2, beq_iff_eq, ite_false]
          exact Or.inr ⟨bank, a, b, (op == 1), rfl, hr, ha, hb⟩
      have hsup1 : ∀ v ∈ pool ++ [w], Avail d (w :: bank) v := by
        intro v hv; rcases List.mem_append.1 hv with hv | hv
        · exact avail_cons _ _ (hsup v hv)
        · rw [List.mem_singleton.1 hv]; exact Or.inr ⟨w, List.mem_cons_self, rfl⟩
      obtain ⟨bank', hrb', hsb'⟩ := runChoices_sound p (bits >>> 10) (q + 1) (w :: bank) (pool ++ [w]) result hr1 hsup1 hok
      exact ⟨bank', by simpa [Nat.add_assoc, Nat.add_comm 1] using hrb', hsb'⟩
    · contradiction

def checkCutEntry (dSub : Nat) (rootsSub : List Nat) (LSub s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  let p := (hint >>> 8) &&& 15
  decide (s + p < LSub + ws.countP (isConstB dSub)) &&
  match runChoices dSub rootsSub p (hint >>> 12) with
  | none => false
  | some pool => ws.all (availB dSub pool)

theorem checkCutEntry_sound {d dSub T TSub LSub s : Nat} {rootsSub ws : List Nat}
    (hdSub : dSub &&& mask256 = dSub) (hsub : dSub &&& d = dSub)
    (hT : T &&& dSub = TSub &&& dSub) (hncSub : isConstB dSub TSub = false)
    (hprior : Lower dSub rootsSub TSub LSub) (hint : Nat)
    (hchk : checkCutEntry dSub rootsSub LSub s ws hint = true) :
    ¬ RunD d (T &&& d) s ws := by
  intro hrun
  simp only [checkCutEntry, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hineq, hmatch⟩ := hchk
  cases hrc : runChoices dSub rootsSub ((hint >>> 8) &&& 15) (hint >>> 12) with
  | none => rw [hrc] at hmatch; contradiction
  | some pool =>
    rw [hrc] at hmatch
    have hsup0 : ∀ v ∈ rootsSub, Avail dSub rootsSub v := fun v hv => Or.inr ⟨v, hv, rfl⟩
    obtain ⟨bank, hrb, hsb⟩ := runChoices_sound _ _ 0 rootsSub rootsSub pool rfl hsup0 hrc
    simp only [Nat.zero_add] at hrb
    have hws_av : ∀ w ∈ ws, Avail dSub bank w := by
      intro w hw
      have hav := (availB_iff _ _ _).1 (List.all_eq_true.1 hmatch w hw)
      rcases hav with hc | ⟨v, hv, he⟩
      · exact Or.inl hc
      · exact avail_of_eq he (hsb v hv)
    have hnc' : ¬ IsConst dSub (T &&& d) := by
      intro h; have e : (T &&& d) &&& dSub = TSub &&& dSub := by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]
      rcases h with h0 | h1
      · exact absurd ((isConstB_iff _ _).2 (Or.inl (e.symm.trans h0))) (by simp [hncSub])
      · exact absurd ((isConstB_iff _ _).2 (Or.inr (e.symm.trans h1))) (by simp [hncSub])
    obtain ⟨q, next, hq, ht, hle⟩ := contraction hdSub hsub hnc' hrun hrb hws_av
    have hL := hprior q next hq (avail_of_eq (by rw [Nat.and_assoc, Nat.and_comm d dSub, hsub, hT]) ht)
    omega

def coversP (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) : Bool :=
  if ws.length == s + 1 then
    pairs.all (fun p => ws.any (fun w => !w.testBit p.1 && w.testBit p.2))
  else
    pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem coversP_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : coversP pairs s ws = true := by
  unfold coversP
  by_cases hl : ws.length = s + 1
  · simp only [hl, beq_self_eq_true, ite_true, List.all_eq_true, List.any_eq_true]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have hle := runD_bits_le h hl v u hp.1.1.2 hp.1.1.1 (fun w hw => by
      have hbad := hall w hw
      cases hu : w.testBit u <;> cases hv : w.testBit v <;> simp_all)
    rw [hp.1.2, hp.2] at hle; contradiction
  · simp only [hl, beq_iff_eq, ite_false, List.all_eq_true, List.any_eq_true, bne_iff_ne]
    intro ⟨u, v⟩ hm
    have hp := List.all_eq_true.1 hpairs (u, v) hm
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    by_contra! hall
    have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
    rw [hp.1.2, hp.2] at heq; contradiction

def unorientedCov (pairs : List (Nat × Nat)) (ws : List Nat) : Bool :=
  pairs.all (fun p => ws.any (fun w => w.testBit p.1 != w.testBit p.2))

theorem unorientedCov_ok {d T s : Nat} (hd : d &&& mask256 = d)
    (pairs : List (Nat × Nat))
    (hpairs : pairs.all (fun p => d.testBit p.1 && d.testBit p.2 && !(T &&& d).testBit p.1 && (T &&& d).testBit p.2) = true)
    {ws : List Nat} (h : RunD d (T &&& d) s ws) : unorientedCov pairs ws = true := by
  simp only [unorientedCov, List.all_eq_true, List.any_eq_true, bne_iff_ne]
  intro ⟨u, v⟩ hm
  have hp := List.all_eq_true.1 hpairs (u, v) hm
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
  by_contra! hall
  have heq := runD_bits hd h u v hp.1.1.1 hp.1.1.2 hall
  rw [hp.1.2, hp.2] at heq; contradiction

def maskP (m : Nat) : Nat := 2 ^ m - 1

def projBit (rs : List Nat) (w : Nat) : Nat :=
  rs.foldr (fun r acc => (acc <<< 1) ||| (if w.testBit r then 1 else 0)) 0

theorem projBit_testBit (rs : List Nat) (w : Nat) (i : Nat) :
    (projBit rs w).testBit i = if h : i < rs.length then w.testBit rs[i] else false := by
  induction rs generalizing i with
  | nil => simp [projBit]
  | cons r rs ih =>
    cases i with
    | zero =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.not_le.2 Nat.zero_lt_one, decide_false, Bool.false_and, Bool.false_or,
        List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
      cases w.testBit r <;> simp
    | succ i =>
      simp only [projBit, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.succ_le_succ (Nat.zero_le i), decide_true, Bool.true_and, Nat.add_sub_cancel,
        List.length_cons, Nat.succ_lt_succ_iff, List.getElem_cons_succ]
      have h1 : (if w.testBit r = true then 1 else 0).testBit (i + 1) = false := by
        cases w.testBit r <;> simp [Nat.testBit_succ]
      rw [h1, Bool.or_false]; exact ih i

theorem projBit_negD {dm : Nat} (hd : dm &&& mask256 = dm) {rs : List Nat}
    (hrs : ∀ r ∈ rs, dm.testBit r = true) (w : Nat) :
    projBit rs (negD dm w) = projBit rs w ^^^ maskP rs.length := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_xor, projBit_testBit, maskP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < rs.length
  · have hdr := hrs rs[i] (List.getElem_mem hi)
    have hmr : mask256.testBit rs[i] = true := by
      have := congrArg (fun v => v.testBit rs[i]) hd; simp [Nat.testBit_and, hdr] at this; exact this
    simp [hi, negD, hdr, hmr]
  · simp [hi]

theorem projBit_andD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (andD dm a b) = projBit rs a &&& projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_and, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, andD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem projBit_orD {dm : Nat} {rs : List Nat} (hrs : ∀ r ∈ rs, dm.testBit r = true) (a b : Nat) :
    projBit rs (orD dm a b) = projBit rs a ||| projBit rs b := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [projBit_testBit, Nat.testBit_or, projBit_testBit, projBit_testBit]
  by_cases hi : i < rs.length
  · simp [hi, orD, hrs rs[i] (List.getElem_mem hi)]
  · simp [hi]

theorem foldl_or_testBit {α : Type} (g : α → Nat) (xs : List α) (acc i : Nat) :
    (xs.foldl (fun a x => a ||| g x) acc).testBit i = (acc.testBit i || xs.any (fun x => (g x).testBit i)) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, List.any_cons, Bool.or_assoc]

def coversD (mp s : Nat) (dws : List (Nat × Nat × Nat)) : Bool :=
  if dws.length == s + 1 then
    dws.foldl (fun acc d => acc ||| ((d.2.1 ^^^ mp) &&& d.2.2)) 0 == mp
  else
    dws.foldl (fun acc d => acc ||| (d.2.1 ^^^ d.2.2)) 0 == mp

theorem coversD_eq (pairs : List (Nat × Nat)) (s : Nat) (ws : List Nat) :
    coversD (maskP pairs.length) s (ws.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) =
      coversP pairs s ws := by
  set r1s := pairs.map Prod.fst
  set r2s := pairs.map Prod.snd
  set mp := maskP pairs.length
  have hr1 : r1s.length = pairs.length := List.length_map _
  have hr2 : r2s.length = pairs.length := List.length_map _
  unfold coversD coversP
  simp only [List.length_map]
  split
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
        Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true,
            Nat.testBit_two_pow_sub_one, decide_true, Bool.xor_true, r1s, r2s, List.getElem_map]
          exact hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_and, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Nat.testBit_two_pow_sub_one, decide_false, Bool.xor_false, Bool.and_false, not_false_eq_true, Bool.false_eq_true]
  · apply Bool.eq_iff_iff.2
    rw [beq_iff_eq, List.all_eq_true]
    constructor
    · intro heq pr hpr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hpr
      have hb := congrArg (fun v => v.testBit i) heq
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map] at hb
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one, hi, decide_true] at hb
      obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 hb
      simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true] at hwt
      exact List.any_eq_true.2 ⟨w, hw, by simpa [r1s, r2s, bne] using hwt⟩
    · intro hall
      apply Nat.eq_of_testBit_eq; intro i
      rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, List.any_map]
      simp only [mp, maskP, Nat.testBit_two_pow_sub_one]
      by_cases hi : i < pairs.length
      · simp only [hi, decide_true]
        obtain ⟨w, hw, hwt⟩ := List.any_eq_true.1 (hall pairs[i] (List.getElem_mem hi))
        exact List.any_eq_true.2 ⟨w, hw, by
          simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_true, r1s, r2s, List.getElem_map]
          simpa [bne] using hwt⟩
      · simp only [hi, decide_false, List.any_eq_false]
        intro w _
        simp only [Function.comp_def, Nat.testBit_xor, projBit_testBit, hr1, hr2, hi, dite_false,
          Bool.xor_false, Bool.false_eq_true, not_false_eq_true]

theorem erase_map_inj {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (hinj : Function.Injective f) (xs : List α) (a : α) :
    (xs.map f).erase (f a) = (xs.erase a).map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.erase_cons]
    by_cases h : x = a
    · subst h; simp
    · have hf : (f x == f a) = false := beq_false_of_ne (fun e => h (hinj e))
      have hx : (x == a) = false := beq_false_of_ne h
      simp [hf, hx, ih]

def value6 (a b c d e f : Bool) : Nat :=
  let x := b.toNat + c.toNat
  let y := (!e).toNat + (!f).toNat
  if a then (if d then y else max x (max y (x + y - 1))) else (if d then 0 else x)

theorem value6_and : ∀ a b c d e f g h i j l m : Bool,
    value6 (a && g) (b && h) (c && i) (d && j) (e && l) (f && m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem value6_or : ∀ a b c d e f g h i j l m : Bool,
    value6 (a || g) (b || h) (c || i) (d || j) (e || l) (f || m)
      ≤ value6 a b c d e f + value6 g h i j l m := by decide +kernel

theorem score_bound {d y s ws} (h : RunD d y s ws) (hl : ws.length = s + 1)
    (v : Nat → Nat) (hand : ∀ a b, v (andD d a b) ≤ v a + v b)
    (hor : ∀ a b, v (orD d a b) ≤ v a + v b) : v y ≤ (ws.map v).sum := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => rw [← (p.map v).sum_eq]; exact ih (p.length_eq.trans hl)
  | one save _ _ _ h _ => have hh := run_len h; cases save <;> simp [kept] at hh hl <;> omega
  | two conj ka kb _ _ _ h ih =>
    have hh := run_len h; cases ka <;> cases kb <;> simp [kept] at hh hl <;> try omega
    have ih' := ih (by simp [kept]; omega)
    cases conj <;> simp [kept] at ih' ⊢ <;>
      first | grw [← Nat.add_assoc, ← hand]; exact ih' | grw [← Nat.add_assoc, ← hor]; exact ih'

def eval6 (a b c d e f v : Nat) := value6 (v.testBit a) (v.testBit b) (v.testBit c)
    (v.testBit d) (v.testBit e) (v.testBit f)

theorem eval6_bound {dm y s ws} (h : RunD dm y s ws) (hl : ws.length = s + 1)
    (a b c d e f : Nat)
    (ha : dm.testBit a = true) (hb : dm.testBit b = true) (hc : dm.testBit c = true)
    (hd : dm.testBit d = true) (he : dm.testBit e = true) (hf : dm.testBit f = true) :
    eval6 a b c d e f y ≤ (ws.map (eval6 a b c d e f)).sum := by
  apply score_bound h hl
  · intro v w
    simpa only [eval6, andD, Nat.testBit_and, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_and
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)
  · intro v w
    simpa only [eval6, orD, Nat.testBit_and, Nat.testBit_or, ha, hb, hc, hd, he, hf, Bool.and_true] using value6_or
      (v.testBit a) (v.testBit b) (v.testBit c) (v.testBit d) (v.testBit e) (v.testBit f)
      (w.testBit a) (w.testBit b) (w.testBit c) (w.testBit d) (w.testBit e) (w.testBit f)

def sumBelow (v : Nat → Nat) : List Nat → Nat → Bool
  | [], n => n != 0
  | w :: ws, n => decide (v w < n) && sumBelow v ws (n - v w)

theorem sumBelow_iff (v : Nat → Nat) (ws : List Nat) (n : Nat) :
    sumBelow v ws n = true ↔ (ws.map v).sum < n := by
  induction ws generalizing n with
  | nil => simp [sumBelow]
  | cons w ws ih => rw [sumBelow, Bool.and_eq_true, decide_eq_true_eq, ih, List.map_cons, List.sum_cons]; omega

def scoreCheck (dm y s : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 255
  let b := (code >>> 8) &&& 255
  let c := (code >>> 16) &&& 255
  let d := (code >>> 24) &&& 255
  let e := (code >>> 32) &&& 255
  let f := (code >>> 40) &&& 255
  dm.testBit a && dm.testBit b && dm.testBit c && dm.testBit d && dm.testBit e && dm.testBit f &&
    ws.length == s + 1 && sumBelow (eval6 a b c d e f) ws (eval6 a b c d e f y)

theorem scoreCheck_no {dm y s ws} (h : RunD dm y s ws) (code : Nat) :
    scoreCheck dm y s ws code = false := by
  unfold scoreCheck
  by_cases hok : dm.testBit (code &&& 255) = true ∧ dm.testBit ((code >>> 8) &&& 255) = true ∧
      dm.testBit ((code >>> 16) &&& 255) = true ∧ dm.testBit ((code >>> 24) &&& 255) = true ∧
      dm.testBit ((code >>> 32) &&& 255) = true ∧ dm.testBit ((code >>> 40) &&& 255) = true ∧
      ws.length = s + 1
  · obtain ⟨ha, hb, hc, hd, he, hf, hl⟩ := hok
    simp only [ha, hb, hc, hd, he, hf, hl, beq_self_eq_true, Bool.true_and]
    by_contra hbad
    have hsum := (sumBelow_iff _ _ _).1 (Bool.eq_true_of_not_eq_false hbad)
    exact (Nat.not_lt_of_ge (eval6_bound h hl _ _ _ _ _ _ ha hb hc hd he hf)) hsum
  · by_contra hbad
    have ht := Bool.eq_true_of_not_eq_false hbad
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    exact hok ⟨ht.1.1.1.1.1.1.1, ht.1.1.1.1.1.1.2, ht.1.1.1.1.1.2, ht.1.1.1.1.2, ht.1.1.1.2, ht.1.1.2, ht.1.2⟩

def scr (dm y s : Nat) (pool : List Nat) (zs : List Nat) : Bool :=
  zs.length == s + 1 && pool.any (scoreCheck dm y s zs)

theorem scr_no {dm y s : Nat} (pool : List Nat) {zs : List Nat}
    (h : RunD dm y s zs) : scr dm y s pool zs = false := by
  unfold scr; rw [Bool.and_eq_false_iff]; right; rw [List.any_eq_false]
  intro x _; rw [scoreCheck_no h x]; simp

def nextD (dm : Nat) (slack : Nat) (ws : List Nat) (f : List Nat → Bool) : Bool :=
  ws.any fun a =>
    let ra := ws.erase a
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(ws.contains w) &&
         (f (w :: ra) || (slack ≥ 2 && f (w :: a :: ra))))) ||
    ra.any fun b =>
      a ≤ b && (let r := ra.erase b
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(ws.contains w) &&
            (f (w :: r) || (slack ≥ 1 && (f (w :: a :: r) || f (w :: b :: r))) ||
              (slack ≥ 2 && f (w :: a :: b :: r))))

theorem nextD_one {dm y a rest} {save : Bool} {s ws} (p : (a :: rest).Perm ws)
    (h0 : negD dm a ≠ 0) (hd : negD dm a ≠ dm) (hnm : negD dm a ∉ (a :: rest))
    (h : RunD dm y s (negD dm a :: kept save a rest))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pr : rest.Perm (ws.erase a) := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hsl : 1 ≤ s + 2 - ws.length := by cases save <;> simp [kept] at hh <;> omega
  have hnc : ws.contains (negD dm a) = false := by
    cases h : ws.contains (negD dm a) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : (negD dm a != 0) = true := bne_iff_ne.2 h0
  have hdb : (negD dm a != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; left; rw [Bool.and_eq_true]; refine ⟨decide_eq_true hsl, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm pr save a).cons _) h)
  cases save with
  | false => simp [kept] at ht; simp [ht]
  | true => simp [kept] at ht hh; simp [ht, show 2 ≤ s + 2 - ws.length by omega]

theorem nextD_two_sorted {dm y a b rest} {conj ka kb : Bool} {s ws} (hab : a ≤ b)
    (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  have ha := p.mem_iff.1 List.mem_cons_self
  have pp := (p.trans (List.perm_cons_erase ha)).cons_inv
  have hb := pp.mem_iff.1 List.mem_cons_self
  have pr := (pp.trans (List.perm_cons_erase hb)).cons_inv
  have hh := run_len h; have hl := p.length_eq; simp only [List.length_cons] at hl hh
  have hnc : ws.contains (if conj then andD dm a b else orD dm a b) = false := by
    cases h : ws.contains (if conj then andD dm a b else orD dm a b) with
    | false => rfl
    | true => exact absurd (p.mem_iff.2 (by simpa using h)) hnm
  have h0b : ((if conj then andD dm a b else orD dm a b) != 0) = true := bne_iff_ne.2 h0
  have hdb : ((if conj then andD dm a b else orD dm a b) != dm) = true := bne_iff_ne.2 hd
  apply List.any_eq_true.2 ⟨a, ha, ?_⟩
  rw [Bool.or_eq_true]; right; apply List.any_eq_true.2 ⟨b, hb, ?_⟩
  rw [Bool.and_eq_true]; refine ⟨decide_eq_true hab, ?_⟩
  apply List.any_eq_true.2 ⟨conj, by cases conj <;> simp, ?_⟩
  simp only [h0b, hdb, hnc, Bool.not_false, Bool.true_and]
  have ht := hf _ (Run.perm ((keep_perm (keep_perm pr kb b) ka a).cons _) h)
  cases ka <;> cases kb <;> simp [kept] at ht hh <;>
    simp only [ht, Bool.true_or, Bool.or_true, Bool.and_true] <;>
    first | (simp [show 2 ≤ s + 2 - ws.length by omega]) | (simp [show 1 ≤ s + 2 - ws.length by omega])

theorem nextD_two {dm y a b rest} {conj ka kb : Bool} {s ws} (p : (a :: b :: rest).Perm ws)
    (h0 : (if conj then andD dm a b else orD dm a b) ≠ 0)
    (hd : (if conj then andD dm a b else orD dm a b) ≠ dm)
    (hnm : (if conj then andD dm a b else orD dm a b) ∉ (a :: b :: rest))
    (h : RunD dm y s ((if conj then andD dm a b else orD dm a b) :: kept ka a (kept kb b rest)))
    (f : List Nat → Bool) (hf : ∀ ys, RunD dm y s ys → f ys = true) :
    nextD dm (s + 2 - ws.length) ws f = true := by
  rcases le_total a b with hab | hba
  · exact nextD_two_sorted hab p h0 hd hnm h f hf
  · have he : (if conj then andD dm a b else orD dm a b) = (if conj then andD dm b a else orD dm b a) := by
      cases conj <;> simp [andD, orD, Nat.and_comm, Nat.or_comm]
    have hnm' : (if conj then andD dm b a else orD dm b a) ∉ (b :: a :: rest) := by
      rw [← he]; intro hm; exact hnm ((List.Perm.swap _ _ _).mem_iff.1 hm)
    apply nextD_two_sorted (conj := conj) (ka := kb) (kb := ka) hba ((List.Perm.swap _ _ _).trans p)
      (he ▸ h0) (he ▸ hd) hnm' _ f hf
    rw [he] at h; apply Run.perm (List.Perm.cons _ ?_) h
    cases ka <;> cases kb <;> simp [kept]; exact List.Perm.swap _ _ _

theorem nextD_complete {dm y t ws} (h : RunD dm y t ws) :
    ∀ s, t = s + 1 → ∀ zs, ws.Perm zs → ∀ f : List Nat → Bool,
      (∀ ys, RunD dm y s ys → f ys = true) →
      nextD dm (s + 2 - zs.length) zs f = true := by
  induction h using Run.fold with
  | done => simp
  | perm p _ ih => intro s he zs q; exact ih s he zs (p.trans q)
  | one save h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_one p h0 hd hnm h f hf
  | two conj ka kb h0 hd hnm h _ => intro s he zs p f hf; cases he; exact nextD_two p h0 hd hnm h f hf

def span (f : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => true
  | n + 1, i => f i && span f n (i + 1)

theorem span_ok {f n o} (h : span f n o = true) : ∀ i, o ≤ i → i < o + n → f i = true := by
  induction n generalizing o with
  | zero => omega
  | succ n ih =>
    simp only [span, Bool.and_eq_true] at h; intro i hi hj
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact h.1
    · exact ih h.2 i (by omega) (by omega)

theorem range_split {P : Nat → Prop} {lo mid hi : Nat}
    (h1 : ∀ i, lo ≤ i → i < mid → P i) (h2 : ∀ i, mid ≤ i → i < hi → P i) :
    ∀ i, lo ≤ i → i < hi → P i := fun i hlo hhi =>
  if h : i < mid then h1 i hlo h else h2 i (Nat.le_of_not_lt h) hhi

def fld (T w i : Nat) : Nat :=
  (T >>> (w * i)) &&& (if w == 32 then 4294967295 else if w == 52 then 4503599627370495 else if w == 256 then mask256 else 2 ^ w - 1)

def bsr (read : Nat → Nat) (h : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | f + 1, lo, hi =>
    if lo + 1 < hi then
      (if read ((lo + hi) / 2) ≤ h then bsr read h f ((lo + hi) / 2) hi
       else bsr read h f lo ((lo + hi) / 2))
    else lo

def hw256 (seed w : Nat) : Nat :=
  let x := (((w &&& 4294967295) ^^^ seed) * 2654435761 +
            (((w >>> 32) &&& 4294967295) ^^^ seed) * 2246822519 +
            (((w >>> 64) &&& 4294967295) ^^^ seed) * 3266489917 +
            (((w >>> 96) &&& 4294967295) ^^^ seed) * 668265263 +
            (((w >>> 128) &&& 4294967295) ^^^ seed) * 374761393 +
            (((w >>> 160) &&& 4294967295) ^^^ seed) * 1274126177 +
            (((w >>> 192) &&& 4294967295) ^^^ seed) * 2869860233 +
            (((w >>> 224) &&& 4294967295) ^^^ seed) * 1640531527) &&& 4294967295
  let y := ((x ^^^ (x >>> 16)) * 2246822519) &&& 4294967295
  ((y ^^^ (y >>> 13)) * 3266489917) &&& 4294967295

def hz (seed : Nat) : List Nat → Nat
  | [] => 0
  | w :: t => hw256 seed w + hz seed t

def hk (seed : Nat) (zs : List Nat) : Nat := hz seed zs &&& 4294967295

def found (S : Nat → Nat → List Nat) (N : Nat → Nat) (idx : Nat → List Nat → Nat)
    (s : Nat) (zs : List Nat) : Bool :=
  decide (idx s zs < N s) && zs.isPerm (S s (idx s zs))

def foundH (S : Nat → Nat → List Nat) (N : Nat → Nat) (htAt : Nat → Nat → Nat)
    (idxH : Nat → Nat → Nat) (s h : Nat) (zs : List Nat) : Bool :=
  let i := idxH s h
  decide (i < N s) && (htAt s i == h) && zs.isPerm (S s i)

def nextD_decor (dm mp : Nat) (slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  dws.any fun da =>
    let a := da.1
    let ra := dws.erase da
    (slack ≥ 1 &&
      (let w := negD dm a
       w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
         let dw := (w, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
         (f (dw :: ra) || (slack ≥ 2 && f (dw :: da :: ra))))) ||
    ra.any fun db =>
      let b := db.1
      a ≤ b && (let r := ra.erase db
        [false, true].any fun conj =>
          let w := if conj then andD dm a b else orD dm a b
          w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
            let dw := if conj then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                      else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
            (f (dw :: r) || (slack ≥ 1 && (f (dw :: da :: r) || f (dw :: db :: r))) ||
              (slack ≥ 2 && f (dw :: da :: db :: r))))

theorem nextD_decor_gen (dm mp : Nat) (dec : Nat → Nat × Nat × Nat)
    (hfst : ∀ w, (dec w).1 = w)
    (hneg : ∀ a, (negD dm a, (dec a).2.1 ^^^ mp, (dec a).2.2 ^^^ mp) = dec (negD dm a))
    (hbin : ∀ (c : Bool) a b,
      (if c then (if c then andD dm a b else orD dm a b, (dec a).2.1 &&& (dec b).2.1, (dec a).2.2 &&& (dec b).2.2)
       else (if c then andD dm a b else orD dm a b, (dec a).2.1 ||| (dec b).2.1, (dec a).2.2 ||| (dec b).2.2)) =
      dec (if c then andD dm a b else orD dm a b))
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    nextD_decor dm mp slack (ws.map dec) g = nextD dm slack ws (fun zs => g (zs.map dec)) := by
  have hinj : Function.Injective dec := fun x y h => by rw [← hfst x, ← hfst y, h]
  have herase : ∀ (l : List Nat) x, (l.map dec).erase (dec x) = (l.erase x).map dec :=
    fun l x => erase_map_inj dec hinj l x
  have hcont : ∀ (l : List Nat) w, (l.map dec).any (fun x => x.1 == w) = l.contains w := by
    intro l w; apply Bool.eq_iff_iff.2; simp [hfst]
  unfold nextD_decor nextD
  simp only [List.any_map, Function.comp_def, hfst, herase, hcont, hneg, hbin, List.map_cons]

theorem nextD_decor_eq {dm : Nat} (hd : dm &&& mask256 = dm)
    (pairs : List (Nat × Nat))
    (hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true)
    (hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true)
    (slack : Nat) (ws : List Nat) (g : List (Nat × Nat × Nat) → Bool) :
    let dec := fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w)
    nextD_decor dm (maskP pairs.length) slack (ws.map dec) g =
      nextD dm slack ws (fun zs => g (zs.map dec)) := by
  intro dec
  apply nextD_decor_gen
  · intro w; rfl
  · intro a
    simp only [dec, projBit_negD hd hr1, projBit_negD hd hr2, List.length_map]
  · intro c a b
    cases c <;> simp only [dec, ↓reduceIte, Bool.false_eq_true, projBit_andD hr1, projBit_andD hr2,
      projBit_orD hr1, projBit_orD hr2]

def colB (mp : Nat) (d : Bool) (p : Nat × Nat) : Nat :=
  if d then (p.1 ^^^ mp) &&& p.2 else p.1 ^^^ p.2

def addC (x : Nat) (c : Nat × Nat × Nat) : Nat × Nat × Nat :=
  (c.1 ||| x, c.2.1 ||| (c.1 &&& x), c.2.2 ||| (c.2.1 &&& x))

def cov3 (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) : Nat × Nat × Nat :=
  dws.foldl (fun c dw => addC (colB mp d dw.2) c) (0, 0, 0)

def takeOne (c : Nat × Nat × Nat) (x : Nat) : Nat := (c.1 ^^^ x) ||| c.2.1
def takeTwo (c : Nat × Nat × Nat) (x y : Nat) : Nat :=
  (c.1 ^^^ (x ||| y)) ||| (c.2.1 &&& (x ^^^ y)) ||| c.2.2

theorem cov3_bit (mp : Nat) (d : Bool) (dws : List (Nat × Nat × Nat)) (i : Nat) :
    let k := dws.countP (fun dw => (colB mp d dw.2).testBit i)
    (cov3 mp d dws).1.testBit i = decide (1 ≤ k) ∧
    (cov3 mp d dws).2.1.testBit i = decide (2 ≤ k) ∧
    (cov3 mp d dws).2.2.testBit i = decide (3 ≤ k) := by
  have hgen : ∀ (xs : List (Nat × Nat × Nat)) (c : Nat × Nat × Nat) (k0 : Nat),
      (c.1.testBit i = decide (1 ≤ k0) ∧ c.2.1.testBit i = decide (2 ≤ k0) ∧ c.2.2.testBit i = decide (3 ≤ k0)) →
      let k := k0 + xs.countP (fun dw => (colB mp d dw.2).testBit i)
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).1.testBit i = decide (1 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.1.testBit i = decide (2 ≤ k) ∧
      (xs.foldl (fun acc dw => addC (colB mp d dw.2) acc) c).2.2.testBit i = decide (3 ≤ k) := by
    intro xs
    induction xs with
    | nil => intro c k0 ⟨h1, h2, h3⟩; simp [h1, h2, h3]
    | cons dw xs ih =>
      intro c k0 ⟨h1, h2, h3⟩
      simp only [List.foldl_cons, List.countP_cons]
      have hc : (addC (colB mp d dw.2) c).1.testBit i =
            decide (1 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.1.testBit i =
            decide (2 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) ∧
          (addC (colB mp d dw.2) c).2.2.testBit i =
            decide (3 ≤ k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) := by
        simp only [addC, Nat.testBit_or, Nat.testBit_and, h1, h2, h3]
        cases hb : (colB mp d dw.2).testBit i <;>
          rcases k0 with _ | _ | _ | k0 <;>
          simp [hb, Nat.le_add_left]
      have ih' := ih (addC (colB mp d dw.2) c) (k0 + (if (colB mp d dw.2).testBit i then 1 else 0)) hc
      cases hb : (colB mp d dw.2).testBit i <;> simp only [hb, ↓reduceIte, Bool.false_eq_true, Nat.add_zero] at ih' ⊢
      · exact ih'
      · simpa only [Nat.add_assoc, Nat.add_comm 1] using ih'
  simpa only [cov3, Nat.zero_testBit, Nat.zero_add] using hgen dws (0, 0, 0) 0 (by simp)

theorem cov3_perm (mp : Nat) (d : Bool) {xs ys : List (Nat × Nat × Nat)} (p : xs.Perm ys) :
    cov3 mp d xs = cov3 mp d ys := by
  have heq : ∀ i, (cov3 mp d xs).1.testBit i = (cov3 mp d ys).1.testBit i ∧
      (cov3 mp d xs).2.1.testBit i = (cov3 mp d ys).2.1.testBit i ∧
      (cov3 mp d xs).2.2.testBit i = (cov3 mp d ys).2.2.testBit i := by
    intro i
    obtain ⟨a1, a2, a3⟩ := cov3_bit mp d xs i
    obtain ⟨b1, b2, b3⟩ := cov3_bit mp d ys i
    rw [p.countP_eq] at a1 a2 a3
    exact ⟨a1.trans b1.symm, a2.trans b2.symm, a3.trans b3.symm⟩
  apply Prod.ext
  · exact Nat.eq_of_testBit_eq (fun i => (heq i).1)
  · apply Prod.ext
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.1)
    · exact Nat.eq_of_testBit_eq (fun i => (heq i).2.2)

theorem takeOne_eq (mp : Nat) (d : Bool) (a : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeOne (cov3 mp d (a :: rest)) (colB mp d a.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, _⟩ := cov3_bit mp d (a :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeOne, Nat.testBit_or, Nat.testBit_xor, h1, h2, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> simp only [ha, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, decide_true, Bool.xor_false, Bool.or_true]
  · decide
  · decide
  · decide
  · simp only [show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 1 ≤ k + 3 by omega,
      decide_true, Bool.xor_true, Bool.or_true, Bool.or_false]

theorem takeTwo_eq (mp : Nat) (d : Bool) (a b : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    takeTwo (cov3 mp d (a :: b :: rest)) (colB mp d a.2) (colB mp d b.2) = (cov3 mp d rest).1 := by
  apply Nat.eq_of_testBit_eq; intro i
  obtain ⟨h1, h2, h3⟩ := cov3_bit mp d (a :: b :: rest) i
  obtain ⟨r1, _, _⟩ := cov3_bit mp d rest i
  simp only [takeTwo, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, h1, h2, h3, r1, List.countP_cons]
  set k := rest.countP (fun dw => (colB mp d dw.2).testBit i)
  cases ha : (colB mp d a.2).testBit i <;> cases hb : (colB mp d b.2).testBit i <;>
    simp only [ha, hb, Bool.false_eq_true, ↓reduceIte] <;>
    rcases k with _ | _ | _ | k <;>
    (first | decide | simp only [
      show 1 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 3 ≤ k + 3 by omega,
      show 1 ≤ k + 3 + 1 by omega, show 2 ≤ k + 3 + 1 by omega, show 3 ≤ k + 3 + 1 by omega,
      show 1 ≤ k + 3 + 1 + 1 by omega, show 2 ≤ k + 3 + 1 + 1 by omega, show 3 ≤ k + 3 + 1 + 1 by omega,
      decide_true, Bool.xor_true, Bool.xor_false, Bool.or_true, Bool.or_false, Bool.and_true, Bool.and_false])

theorem cov3_coversD (mp s : Nat) (dw : Nat × Nat × Nat) (rest : List (Nat × Nat × Nat)) :
    let d := (dw :: rest).length == s + 1
    ((cov3 mp d rest).1 ||| colB mp d dw.2 == mp) = coversD mp s (dw :: rest) := by
  intro d
  have e : ∀ b : Bool, ((cov3 mp b rest).1 ||| colB mp b dw.2) =
      (dw :: rest).foldl (fun acc x => acc ||| colB mp b x.2) 0 := by
    intro b; apply Nat.eq_of_testBit_eq; intro i
    obtain ⟨h1, _, _⟩ := cov3_bit mp b rest i
    rw [foldl_or_testBit, Nat.zero_testBit, Bool.false_or, Nat.testBit_or, h1, List.any_cons]
    have hp : decide (1 ≤ rest.countP (fun dw => (colB mp b dw.2).testBit i)) =
        rest.any (fun x => (colB mp b x.2).testBit i) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.succ_le_iff, List.countP_pos_iff, List.any_eq_true]
    rw [hp, Bool.or_comm]
  have hf : ∀ b : Bool, (cov3 mp b rest).1 ||| colB mp b dw.2 =
      (dw :: rest).foldl (fun acc x => acc ||| (if b then (x.2.1 ^^^ mp) &&& x.2.2 else x.2.1 ^^^ x.2.2)) 0 := by
    intro b; simpa only [colB] using e b
  unfold coversD
  dsimp only [d]
  cases (dw :: rest).length == s + 1
  · simpa only [Bool.false_eq_true, ↓reduceIte] using congrArg (· == mp) (hf false)
  · simpa only [↓reduceIte] using congrArg (· == mp) (hf true)

def nextD_cov (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (f : List (Nat × Nat × Nat) → Bool) : Bool :=
  let len := dws.length
  let covF := cov3 mp false dws
  let covT := cov3 mp true dws
  let du0 := len == s + 1
  let du1 := len + 1 == s + 1
  let db0 := len - 1 == s + 1
  let db1 := len == s + 1
  let db2 := len + 1 == s + 1
  dws.any fun da =>
    let a := da.1
    (slack ≥ 1 &&
      (let pneg := (da.2.1 ^^^ mp, da.2.2 ^^^ mp)
       let uok0 := (takeOne (if du0 then covT else covF) (colB mp du0 da.2) ||| colB mp du0 pneg) == mp
       let uok1 := slack ≥ 2 && (((if du1 then covT.1 else covF.1) ||| colB mp du1 pneg) == mp)
       (uok0 || uok1) &&
       (let w := negD dm a
        w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
          let dw := (w, pneg)
          let ra := dws.erase da
          ((uok0 && f (dw :: ra)) || (uok1 && f (dw :: da :: ra)))))) ||
    (dws.erase da).any fun db =>
      let b := db.1
      a ≤ b &&
        [false, true].any fun conj =>
          let pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                    else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
          let ok0 := (takeTwo (if db0 then covT else covF) (colB mp db0 da.2) (colB mp db0 db.2) ||| colB mp db0 pz) == mp
          let ok1a := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 db.2) ||| colB mp db1 pz) == mp)
          let ok1b := slack ≥ 1 && ((takeOne (if db1 then covT else covF) (colB mp db1 da.2) ||| colB mp db1 pz) == mp)
          let ok2 := slack ≥ 2 && (((if db2 then covT.1 else covF.1) ||| colB mp db2 pz) == mp)
          (ok0 || ok1a || ok1b || ok2) &&
          (let w := if conj then andD dm a b else orD dm a b
           w != 0 && w != dm && !(dws.any (fun x => x.1 == w)) &&
             let dw := (w, pz)
             let r := (dws.erase da).erase db
             ((ok0 && f (dw :: r)) || (ok1a && f (dw :: da :: r)) || (ok1b && f (dw :: db :: r)) || (ok2 && f (dw :: da :: db :: r))))

theorem nextD_cov_eq (dm mp s slack : Nat) (dws : List (Nat × Nat × Nat))
    (g : List (Nat × Nat × Nat) → Bool) :
    nextD_cov dm mp s slack dws g =
      nextD_decor dm mp slack dws (fun dzs => coversD mp s dzs && g dzs) := by
  unfold nextD_cov nextD_decor
  dsimp only
  apply Bool.eq_iff_iff.2; simp only [List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, _, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      refine ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra
        rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 :
          (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra)
        rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hu0, hf0⟩ | ⟨⟨hsl2, hu1⟩, hf1⟩
      · left; exact ⟨hcov0 ▸ hu0, hf0⟩
      · right; exact ⟨hsl2, hcov1 ▸ hu1, hf1⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw]
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r
      rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r)
      rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r)
      rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r)
      rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with ((⟨hu0, hf0⟩ | ⟨⟨hsl1, hu1a⟩, hf1a⟩) | ⟨⟨hsl1, hu1b⟩, hf1b⟩) | ⟨⟨hsl2, hu2⟩, hf2⟩
      · left; left; exact ⟨hcov0' ▸ hu0, hf0⟩
      · left; right; exact ⟨hsl1, Or.inl ⟨hcov1a' ▸ hu1a, hf1a⟩⟩
      · left; right; exact ⟨hsl1, Or.inr ⟨hcov1b' ▸ hu1b, hf1b⟩⟩
      · right; exact ⟨hsl2, hcov2' ▸ hu2, hf2⟩
  · rintro ⟨da, hda, hrest⟩
    refine ⟨da, hda, ?_⟩
    rcases hrest with ⟨hsl, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩ | ⟨db, hdb, hab, conj, hcj, ⟨⟨hw0, hwdm⟩, hnw⟩, hfx⟩
    · left
      set dw := (negD dm da.1, da.2.1 ^^^ mp, da.2.2 ^^^ mp)
      set ra := dws.erase da
      have hp : dws.Perm (da :: ra) := List.perm_cons_erase hda
      have hcov0 : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: ra) := by
        have hl : (dw :: ra).length = dws.length := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc0 := cov3_coversD mp s dw ra; rw [hl] at hc0
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc0 ⊢
        · rw [hc false, takeOne_eq, hc0]
        · rw [hc true, takeOne_eq, hc0]
      have hcov1 : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
            colB mp (dws.length + 1 == s + 1) (da.2.1 ^^^ mp, da.2.2 ^^^ mp)) == mp) =
          coversD mp s (dw :: da :: ra) := by
        have hl : (dw :: da :: ra).length = dws.length + 1 := by simp [hp.length_eq]
        have hc : ∀ d, cov3 mp d dws = cov3 mp d (da :: ra) := fun d => cov3_perm mp d hp
        have hc1 := cov3_coversD mp s dw (da :: ra); rw [hl] at hc1
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hc1 ⊢
        · rw [hc false, hc1]
        · rw [hc true, hc1]
      rcases hfx with ⟨hc0, hg0⟩ | ⟨hsl2, hc1, hg1⟩
      · have hu0 : ((takeOne _ _ ||| _) == mp) = true := hcov0.symm ▸ hc0
        exact ⟨hsl, Or.inl hu0, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl ⟨hu0, hg0⟩⟩
      · have hu1 : ((_ ||| _) == mp) = true := hcov1.symm ▸ hc1
        exact ⟨hsl, Or.inr ⟨hsl2, hu1⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, hu1⟩, hg1⟩⟩
    · right
      refine ⟨db, hdb, hab, conj, hcj, ?_⟩
      set pz := if conj then (da.2.1 &&& db.2.1, da.2.2 &&& db.2.2) else (da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)
      set w := if conj then andD dm da.1 db.1 else orD dm da.1 db.1
      set dw := (w, pz)
      have hdw : (if conj = true then (w, da.2.1 &&& db.2.1, da.2.2 &&& db.2.2)
                  else (w, da.2.1 ||| db.2.1, da.2.2 ||| db.2.2)) = dw := by cases conj <;> rfl
      simp only [hdw] at hfx
      set ra := dws.erase da
      set r := ra.erase db
      have hp : dws.Perm (da :: db :: r) := (List.perm_cons_erase hda).trans (List.Perm.cons _ (List.perm_cons_erase hdb))
      have hlen_r : (dw :: r).length = dws.length - 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_a : (dw :: da :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_b : (dw :: db :: r).length = dws.length := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hlen_ab : (dw :: da :: db :: r).length = dws.length + 1 := by
        have := hp.length_eq; simp only [List.length_cons] at this ⊢; omega
      have hc2 : ∀ d, cov3 mp d dws = cov3 mp d (da :: db :: r) := fun d => cov3_perm mp d hp
      have hcov0 := cov3_coversD mp s dw r; rw [hlen_r] at hcov0
      have hcov0' : ((takeTwo (if dws.length - 1 == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length - 1 == s + 1) da.2) (colB mp (dws.length - 1 == s + 1) db.2) |||
          colB mp (dws.length - 1 == s + 1) pz) == mp) = coversD mp s (dw :: r) := by
        cases hd : (dws.length - 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov0 ⊢
        · rw [hc2 false, takeTwo_eq, hcov0]
        · rw [hc2 true, takeTwo_eq, hcov0]
      have hc_a : ∀ d, cov3 mp d dws = cov3 mp d (db :: da :: r) :=
        fun d => cov3_perm mp d (hp.trans (List.Perm.swap _ _ _))
      have hcov1a := cov3_coversD mp s dw (da :: r); rw [hlen_a] at hcov1a
      have hcov1a' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) db.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: da :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1a ⊢
        · rw [hc_a false, takeOne_eq, hcov1a]
        · rw [hc_a true, takeOne_eq, hcov1a]
      have hcov1b := cov3_coversD mp s dw (db :: r); rw [hlen_b] at hcov1b
      have hcov1b' : ((takeOne (if dws.length == s + 1 then cov3 mp true dws else cov3 mp false dws)
          (colB mp (dws.length == s + 1) da.2) ||| colB mp (dws.length == s + 1) pz) == mp) = coversD mp s (dw :: db :: r) := by
        cases hd : (dws.length == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov1b ⊢
        · rw [hc2 false, takeOne_eq, hcov1b]
        · rw [hc2 true, takeOne_eq, hcov1b]
      have hcov2 := cov3_coversD mp s dw (da :: db :: r); rw [hlen_ab] at hcov2
      have hcov2' : (((if dws.length + 1 == s + 1 then (cov3 mp true dws).1 else (cov3 mp false dws).1) |||
          colB mp (dws.length + 1 == s + 1) pz) == mp) = coversD mp s (dw :: da :: db :: r) := by
        cases hd : (dws.length + 1 == s + 1) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hcov2 ⊢
        · rw [hc2 false, hcov2]
        · rw [hc2 true, hcov2]
      rcases hfx with (⟨hc0, hg0⟩ | ⟨hsl1, ⟨hc1a, hg1a⟩ | ⟨hc1b, hg1b⟩⟩) | ⟨hsl2, hc2', hg2⟩
      · have u0 : ((takeTwo _ _ _ ||| _) == mp) = true := hcov0'.symm ▸ hc0
        exact ⟨Or.inl (Or.inl (Or.inl u0)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inl ⟨u0, hg0⟩))⟩
      · have u1a : ((takeOne _ _ ||| _) == mp) = true := hcov1a'.symm ▸ hc1a
        exact ⟨Or.inl (Or.inl (Or.inr ⟨hsl1, u1a⟩)), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inl (Or.inr ⟨⟨hsl1, u1a⟩, hg1a⟩))⟩
      · have u1b : ((takeOne _ _ ||| _) == mp) = true := hcov1b'.symm ▸ hc1b
        exact ⟨Or.inl (Or.inr ⟨hsl1, u1b⟩), ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inl (Or.inr ⟨⟨hsl1, u1b⟩, hg1b⟩)⟩
      · have u2 : ((_ ||| _) == mp) = true := hcov2'.symm ▸ hc2'
        exact ⟨Or.inr ⟨hsl2, u2⟩, ⟨⟨hw0, hwdm⟩, hnw⟩, Or.inr ⟨⟨hsl2, u2⟩, hg2⟩⟩

def bar (dm Y : Nat) (pairs : List (Nat × Nat)) (r1s r2s : List Nat) (mp : Nat)
    (SD : Nat → Nat → List (Nat × Nat × Nat)) (S : Nat → Nat → List Nat)
    (N : Nat → Nat) (htAt idxH : Nat → Nat → Nat)
    (ori : List Nat → List Nat) (seed : Nat) (pool : List Nat) (cutHitH : Nat → Nat → List Nat → Bool) : Nat → Nat → Bool
  | 0, i => !(S 0 i == [Y])
  | s + 1, i =>
    let dws := SD (s + 1) i
    !(nextD_cov dm mp s (s + 2 - dws.length) dws fun dzs =>
        let zs := dzs.map Prod.fst
        !(scr dm Y s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))

theorem bar_all {dm T : Nat} {pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH cap}
    (hd : dm &&& mask256 = dm)
    (hr1_eq : r1s = pairs.map Prod.fst) (hr2_eq : r2s = pairs.map Prod.snd) (hmp_eq : mp = maskP pairs.length)
    (hSD : ∀ s j, SD s j = (S s j).map (fun w => (w, projBit r1s w, projBit r2s w)))
    (hpairs : pairs.all (fun p => dm.testBit p.1 && dm.testBit p.2 && !(T &&& dm).testBit p.1 && (T &&& dm).testBit p.2) = true)
    (hr : ∀ {u ys}, RunD dm (T &&& dm) u ys → RunD dm (T &&& dm) u (ori ys))
    (hcut : ∀ {u ys}, cutHitH u (hk seed ys) ys = true → ¬ RunD dm (T &&& dm) u ys)
    (hc : ∀ s ≤ cap, ∀ i < N s, bar dm (T &&& dm) pairs r1s r2s mp SD S N htAt idxH ori seed pool cutHitH s i = true) :
    ∀ s ≤ cap, ∀ i < N s, ¬ RunD dm (T &&& dm) s (S s i) := by
  subst hr1_eq hr2_eq hmp_eq
  have hr1 : ∀ r ∈ pairs.map Prod.fst, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.1
  have hr2 : ∀ r ∈ pairs.map Prod.snd, dm.testBit r = true := by
    intro r hr'; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr'
    have h := List.all_eq_true.1 hpairs p hp; simp only [Bool.and_eq_true] at h; exact h.1.1.2
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro hs i hi hh
    have hb := hc s hs i hi
    cases s with
    | zero => simp [bar, zero_done hh rfl] at hb
    | succ s =>
      by_contra! hn
      let F (zs : List Nat) :=
        coversP pairs s zs && !(scr dm (T &&& dm) s pool zs) &&
        (let cz := ori zs
         let h := hk seed cz
         !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz))
      have hF (zs) (hz : RunD dm (T &&& dm) s zs) : F zs = true := by
        have hcz := hr hz
        have hcutf : cutHitH s (hk seed (ori zs)) (ori zs) = false := by
          cases h : cutHitH s (hk seed (ori zs)) (ori zs) with
          | false => rfl
          | true => exact absurd hcz (hcut h)
        simp only [F, coversP_ok hd pairs hpairs hz, scr_no pool hz, hcutf, Bool.not_false, Bool.true_and, foundH]
        simp only [Bool.not_eq_true', Bool.and_eq_false_imp, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
        rintro ⟨hj, _⟩
        by_contra! hp
        have p := List.isPerm_iff.1 (Bool.eq_true_of_not_eq_false hp)
        exact ih s (by omega) (by omega) _ hj (Run.perm p hcz)
      have hN := nextD_complete hh s rfl _ (List.Perm.refl _) F hF
      dsimp only [bar] at hb
      rw [hSD, List.length_map, nextD_cov_eq, nextD_decor_eq hd pairs hr1 hr2] at hb
      have hFeq : (fun zs => coversD (maskP pairs.length) s (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))) &&
          (let zs' := (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst
           !(scr dm (T &&& dm) s pool zs') &&
           (let cz := ori zs'
            let h := hk seed cz
            !(cutHitH s h cz) && !(foundH S N htAt idxH s h cz)))) = F := by
        funext zs
        have hfst : (zs.map (fun w => (w, projBit (pairs.map Prod.fst) w, projBit (pairs.map Prod.snd) w))).map Prod.fst = zs := by
          simp [List.map_map, Function.comp_def]
        rw [coversD_eq, hfst]
        simp only [F, Bool.and_assoc]
      rw [hFeq, hN] at hb
      contradiction

def pickMin (seed : Nat) (orig : List Nat) : List (List (Nat × Nat)) → List Nat → Nat → List Nat
  | [], best, _ => best
  | ms :: rest, best, bestH =>
    let img := orig.map (applyMoves ms)
    let h := hk seed img
    if h < bestH then pickMin seed orig rest img h else pickMin seed orig rest best bestH

theorem pickMin_runD {dm Y u} (seed : Nat) (orig : List Nat) (h0 : RunD dm Y u orig) :
    ∀ (syms : List (List (Nat × Nat))) (best : List Nat) (bestH : Nat),
      syms.all (fun ms => ms.all moveOK256 && (applyMoves ms dm == dm) && (applyMoves ms Y == Y)) = true →
      RunD dm Y u best →
      RunD dm Y u (pickMin seed orig syms best bestH)
  | [], _, _, _, hb => hb
  | ms :: rest, best, bestH, hok, hb => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hok
    unfold pickMin; dsimp only; split
    · exact pickMin_runD seed orig h0 rest _ _ hok.2 (applyMoves_runD ms hok.1.1.1 hok.1.1.2 hok.1.2 h0)
    · exact pickMin_runD seed orig h0 rest best bestH hok.2 hb

def gvN (w : List Nat) (g : Gate) : Nat :=
  match g.op with
  | .and => g.inputs.foldr (fun i acc => andD mask256 (w.getD i 0) acc) mask256
  | .or  => g.inputs.foldr (fun i acc => orD mask256 (w.getD i 0) acc) 0
  | .not => match g.inputs with | [] => mask256 | i :: _ => negD mask256 (w.getD i 0)
  | _ => 0

def execN (gs : List Gate) (w : List Nat) : List Nat :=
  gs.foldl (fun l g => l ++ [gvN l g]) w

theorem gvN_bit (w : List Nat) (g : Gate) (r : Nat) (hr : r < 256)
    (hop : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (gvN w g).testBit r = g.op.eval (g.inputs.map fun i => (w.map (·.testBit r)).getD i false) := by
  have hm : mask256.testBit r = true := by simp [mask256_bit, hr]
  have hgd : ∀ i, (w.map (·.testBit r)).getD i false = (w.getD i 0).testBit r := by
    intro i; simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases w[i]? with | none => simp | some v => rfl
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with h | h | h
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp [hm]
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.all_cons, id_eq, andD, Nat.testBit_and, Nat.testBit_and, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    induction g.inputs with
    | nil => simp
    | cons i l ih =>
      rw [List.foldr_cons, List.map_cons, List.any_cons, id_eq, orD, Nat.testBit_and, Nat.testBit_or, hm, Bool.and_true, hgd, ih]
  · simp only [gvN, GateOp.eval, h]
    cases g.inputs with
    | nil => simp [hm]
    | cons i l => simp only [List.map_cons, List.headD_cons, negD, Nat.testBit_and, Nat.testBit_xor, hm, Bool.and_true, Bool.xor_true, hgd]

theorem execN_bit (gs : List Gate) (w : List Nat) (r : Nat) (hr : r < 256)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execN gs w).map (·.testBit r) =
      gs.foldl (fun l g => l ++ [g.op.eval (g.inputs.map fun i => l.getD i false)]) (w.map (·.testBit r)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [execN, List.foldl_cons] at ih ⊢
    rw [ih _ (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))]
    simp [gvN_bit w g r hr (hfan g List.mem_cons_self)]

theorem execN_reach (gs : List Gate) (roots : List Nat)
    (hfan : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    ∀ (p : Nat) (w bank : List Nat), NatReach mask256 roots p bank →
      (∀ v ∈ w, Avail mask256 bank v) →
      ∃ p' bank', p' ≤ p + gs.length ∧ NatReach mask256 roots p' bank' ∧
        ∀ v ∈ execN gs w, Avail mask256 bank' v := by
  induction gs with
  | nil => intro p w bank hr hsup; exact ⟨p, bank, by omega, hr, hsup⟩
  | cons g gs ih =>
    intro p w bank hr hsup
    have hav_gd : ∀ i, Avail mask256 bank (w.getD i 0) := by
      intro i; by_cases hi : i < w.length
      · exact hsup _ (getD_mem hi)
      · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))

    have hstep : ∃ p1 bank1, p1 ≤ p + 1 ∧ NatReach mask256 roots p1 bank1 ∧
        (∀ v ∈ w ++ [gvN w g], Avail mask256 bank1 v) := by
      have hg := hfan g List.mem_cons_self
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      obtain ⟨hop, hlen⟩ := hg
      have hand_m : ∀ a, andD mask256 a mask256 &&& mask256 = a &&& mask256 := fun a => by
        simp [andD, Nat.and_assoc, Nat.and_self]
      have hor_0 : ∀ a, orD mask256 a 0 &&& mask256 = a &&& mask256 := fun a => by
        simp [orD, Nat.and_assoc, Nat.and_self]
      have lift_w : ∀ z, (∀ v ∈ w, Avail mask256 (z :: bank) v) := fun z v hv => avail_cons z v (hsup v hv)
      rcases hop with h | h | h
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hand_m _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 false (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, false, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by simp [binD, andD, Nat.and_assoc, Nat.and_self]⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, _ | ⟨j, _ | ⟨k, l⟩⟩⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inl (by simp [gvN, h, hgi]))⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
              exact avail_of_eq (hor_0 _).symm (hav_gd i)⟩
        · refine ⟨p + 1, binD mask256 true (w.getD i 0) (w.getD j 0) :: bank, le_rfl,
            Or.inr ⟨bank, _, _, true, rfl, hr, hav_gd i, hav_gd j⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi, List.foldr_cons, List.foldr_nil]
            exact Or.inr ⟨_, List.mem_cons_self, by apply Nat.eq_of_testBit_eq; intro r; simp [binD, orD]; cases mask256.testBit r <;> simp⟩
        · rw [hgi] at hlen; simp at hlen
      · rcases hgi : g.inputs with _ | ⟨i, l⟩
        · exact ⟨p, bank, by omega, hr, fun v hv => by
            rcases List.mem_append.1 hv with hv | hv; · exact hsup v hv
            · rw [List.mem_singleton.1 hv]; exact Or.inl (Or.inr (by simp [gvN, h, hgi]))⟩
        · refine ⟨p + 1, negD mask256 (w.getD i 0) :: bank, le_rfl,
            Or.inl ⟨bank, _, rfl, hr, hav_gd i⟩, fun v hv => ?_⟩
          rcases List.mem_append.1 hv with hv | hv; · exact lift_w _ v hv
          · rw [List.mem_singleton.1 hv]; simp only [gvN, h, hgi]; exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
    obtain ⟨p1, bank1, hp1, hr1, hsup1⟩ := hstep
    obtain ⟨p2, bank2, hp2, hr2, hsup2⟩ := ih (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')) p1 _ bank1 hr1 hsup1
    exact ⟨p2, bank2, by simp; omega, hr2, hsup2⟩

def xs256 : List Nat :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa,
   0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000,
   0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000,
   0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]

def pt8 (r : Nat) : Fin 8 → Bool := fun i => r.testBit i.val

theorem xs256_bits : ∀ r : Fin 256, xs256.map (·.testBit r.val) = List.ofFn (pt8 r.val) := by
  decide +kernel

theorem lower_to_circuit (f : (Fin 8 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 256, T.testBit r.val = f (pt8 r.val))
    (hlow : Lower mask256 xs256 T lb) :
    ∀ t : ℕ, HasCircuitSize 8 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ xs256, Avail mask256 xs256 v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates xs256 hfan 0 xs256 xs256 rfl hsup0
  have hout : (execN C.gates xs256).getD C.output 0 &&& mask256 = T &&& mask256 := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and, mask256_bit]
    by_cases hlt : r < 256
    · simp only [hlt, decide_true, Bool.and_true]
      have h1 := execN_bit C.gates xs256 r hlt (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [xs256_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates xs256).map (·.testBit r)).getD C.output false =
          ((execN C.gates xs256).getD C.output 0).testBit r := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates xs256)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      have h3 : (C.wires (List.ofFn (pt8 r))).getD C.output false = f (pt8 r) := hev (pt8 r)
      exact h2.trans (h3.trans (hT ⟨r, hlt⟩).symm)
    · simp [hlt]
  have hav_out : Avail mask256 bank ((execN C.gates xs256).getD C.output 0) := by
    by_cases hi : C.output < (execN C.gates xs256).length
    · exact hsup _ (getD_mem hi)
    · rw [List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hL := hlow p bank hr (avail_of_eq hout hav_out)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def sprW (x : Nat) : Nat := (((x >>> 0) &&& 65535) <<< 0) ||| (((x >>> 16) &&& 65535) <<< 32) ||| (((x >>> 32) &&& 65535) <<< 64) ||| (((x >>> 48) &&& 65535) <<< 96)

def dom_15 : Nat := 0xffff
def goal_15 : Nat := 0xe880e880e880e880e880e880e880e880e880e880e880e880e880e880e880e880
def roots_15 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0]

def dom_23 : Nat := 0xff000000ff
def goal_23 : Nat := 0xe8e8e8e880808080e8e8e8e880808080e8e8e8e880808080e8e8e8e880808080
def roots_23 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 5 0]

def dom_27 : Nat := 0xf0f00000f0f
def goal_27 : Nat := 0xcc88cc8888008800cc88cc8888008800cc88cc8888008800cc88cc8888008800
def roots_27 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_30 : Nat := 0x555500005555
def goal_30 : Nat := 0xccc0ccc0c000c000ccc0ccc0c000c000ccc0ccc0c000c000ccc0ccc0c000c000
def roots_30 : List Nat := [xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_31 : Nat := 0xffff0000ffff
def goal_31 : Nat := 0xece8ece8e880e880ece8ece8e880e880ece8ece8e880e880ece8ece8e880e880
def roots_31 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0]

def dom_63 : Nat := 0xffff0000ffff0000ffff0000ffff
def goal_63 : Nat := 0xeeeaeeeaeaa0eaa0ece8ece8e880e880eeeaeeeaeaa0eaa0ece8ece8e880e880
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 5 0, xs256.getD 6 0]

def S15_pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (5, 7), (5, 13), (6, 7), (6, 14), (9, 11), (9, 13), (10, 11), (10, 14), (12, 13), (12, 14)]
def S15_r1sG : List Nat := [3, 3, 5, 5, 6, 6, 9, 9, 10, 10, 12, 12]
def S15_r2sG : List Nat := [7, 11, 7, 13, 7, 14, 11, 13, 11, 14, 13, 14]
def S15_mpG : Nat := 0xfff
def S15_pool6G : List Nat := []
def S15_xsM : List Nat := roots_15.map (· &&& dom_15)
def S15_goalM : Nat := goal_15 &&& dom_15
def S15_NN : Nat → Nat
  | 2 => 8
  | 3 => 31
  | 4 => 37
  | 5 => 7
  | 6 => 1
  | _ => 0
def S15_HT : Nat → Nat → Nat
  | 2, 0 => 0x605f3efd56a0bd2d564201d02fe874b41bcffcc51b678827159eeec905616235
  | 3, 0 => 0x8678fad75fa1a63f58306a7357e3d3b0512186814ba3f1d14539af073e40b6b83e32d4793b7b20c336ca98df31d613fd2fe874b42fe25ded29bc830226691bc2220105622148cbee1f3844161a319c4d15922e2814cbd9c3147ab0d712c15abd108bc4580f12bc6b0d2c5d970cc3c9fc056162350309715802cd65c6
  | 4, 0 => 0x7c0bf2157b9564e87382472a6474b87f5ad2e0b759359c2e57e3d3b05432cccc512186813770bdeb2c89b5bf2b82f58429bc83021f3844161dbc04741b76bd5c191f402e16bd30491584bd8a14b7d57f129291b911ffefaf11013a8e1071b2d90fdaabe90f82c2060e4ebf250d5d28aa0d2c5d970c3cc1b207006be506acafb5035df65501390d860120021700af6bde006842cf
  | 5, 0 => 0x57e3d3b02c89b5bf16bd3049129291b90fdaabe90c3cc1b207006be5
  | 6, 0 => 0x57e3d3b0
  | _, _ => 0
def S15_dictB : Nat → Nat → Nat
  | 0, 0 => 0xccc0000000000000aaa0000000000000ff00000000000000c0c0000000000000a8a8000000000000f0f0000000000000cc00000000000000aa88
  | 0, 1 => 0xe0c0000000000000ea000000000000008888000000000000aa80000000000000f800000000000000cccc000000000000a0a0000000000000f000
  | 0, 2 => 0xcc88000000000000aaa8000000000000f0c0000000000000ffaa000000000000aa00000000000000fcfc000000000000aaaa000000000000c8c8
  | 0, 3 => 0xecec000000000000f0f3000000000000ff03000000000000ee00000000000000ffcc000000000000fafa000000000000fa00000000000000fc00
  | 0, 4 => 0xff000000000000f0f5000000000000e0e0000000000000eaea000000000000eecc000000000000ff88000000000000eaaa000000000000fccc
  | 0, 5 => 0xfefe000000000000f5f5000000000000cfcf00000000000000cc000000000000bbbb000000000000333300000000000055550000000000000f0f
  | 0, 6 => 0x33ff000000000000ffa0000000000000000f000000000000ffc000000000000080800000000000005f5f0000000000000303000000000000fff0
  | _, _ => 0
def S15_stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x14f34c828c315024c510332ca24c81c6308e34c20403
  | 3, 0, 0 => 0x16544d4642289408a5d3450229348820514142409415e29146022834164289416629146c2040414228341601114002040309c28d414284a4
  | 3, 0, 1 => 0x742291414229641592894142291415529141428cd408e291408a040415f111420a446414228c420a4c94005103369928941521114
  | 4, 0, 0 => 0x1422932545b82291514254a454508a4495142291dd526022915142b4a454014228341422919d454822915142291015b08a0515d0508a454508a4735142290454508a46c5
  | 4, 0, 1 => 0x52a9a1001422914d8508a4540155291416f08a45450882915142291c940152111401408a4d0568a44951427ca454508a24d50022919d30088291550508a4d541422915
  | 4, 0, 2 => 0x508a47550050a9a90508aad15142291c55b1552915
  | 5, 0, 0 => 0x142291414220a454008a467450508a454508a44951422919d454822915
  | 6, 0, 0 => 0x1422914
  | _, _, _ => 0
def S15_stateW : Nat → Nat
  | 2 => 22
  | 3 => 28
  | 4 => 34
  | 5 => 34
  | 6 => 28
  | _ => 0
def S15_wireAt (i : Nat) : Nat := sprW (fld (S15_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S15_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S15_wireAt (fld ids 6 0) :: S15_stateWires n (ids >>> 6)
def S15_S (s j : Nat) : List Nat :=
  let packed := fld (S15_stateB s (j / 256) (j / 16 % 16)) (S15_stateW s) (j % 16)
  S15_stateWires (packed &&& 15) (packed >>> 4)

def S15_wireSAt (i : Nat) : Nat := if i < 56 then S15_wireAt i else 0
def S15_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S15_wireSAt i; (w, projBit S15_r1sG w, projBit S15_r2sG w)
theorem S15_wireDAt_eq (i : Nat) :
    S15_wireDAt i = (let w := if i < 56 then S15_wireAt i else 0; (w, projBit S15_r1sG w, projBit S15_r2sG w)) := rfl
def S15_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S15_wireDAt (fld ids 6 0) :: S15_stateWiresD n (ids >>> 6)
def S15_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S15_wireSAt (fld ids 6 0) :: S15_stateWiresS n (ids >>> 6)
def S15_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (S15_stateB s (j / 256) (j / 16 % 16)) (S15_stateW s) (j % 16)
  S15_stateWiresD (packed &&& 15) (packed >>> 4)
def S15_SS (s j : Nat) : List Nat :=
  let packed := fld (S15_stateB s (j / 256) (j / 16 % 16)) (S15_stateW s) (j % 16)
  S15_stateWiresS (packed &&& 15) (packed >>> 4)
theorem S15_stateWiresD_eq (n ids : Nat) :
    S15_stateWiresD n ids = (S15_stateWiresS n ids).map (fun w => (w, projBit S15_r1sG w, projBit S15_r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [S15_stateWiresD, S15_stateWiresS, S15_wireSAt, S15_wireDAt_eq, ih]
theorem S15_SD_eq (s j : Nat) :
    S15_SD s j = (S15_SS s j).map (fun w => (w, projBit S15_r1sG w, projBit S15_r2sG w)) :=
  S15_stateWiresD_eq _ _

def S15_htAt (s i : Nat) : Nat := fld (S15_HT s (i / 64)) 32 (i % 64)
def S15_idxH (s h : Nat) : Nat := bsr (S15_htAt s) h 7 0 (S15_NN s)
def S15_idx (s : Nat) (zs : List Nat) : Nat := S15_idxH s (hk 0 zs)
def S15_CN : Nat → Nat
  | _ => 0
def S15_CH : Nat → Nat → Nat
  | _, _ => 0
def S15_CV : Nat → Nat → Nat
  | _, _ => 0
def S15_chAt (s i : Nat) : Nat := fld (S15_CH s (i / 64)) 32 (i % 64)
def S15_cidxH (s h : Nat) : Nat := bsr (S15_chAt s) h 1 0 (S15_CN s)
def S15_cidx (s : Nat) (zs : List Nat) : Nat := S15_cidxH s (hk 0 zs)
def S15_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def S15_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S15_cidxH s h
  decide (i < S15_CN s) && (S15_chAt s i == h) && S15_checkCutByIdx s ws (fld (S15_CV s (i / 32)) 52 (i % 32))

def S15_cutHit (s : Nat) (ws : List Nat) : Bool := S15_cutHitH s (hk 0 ws) ws

theorem S15_cutHitH_sound {u ys} (h : S15_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_15 S15_goalM u ys := by
  unfold S15_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold S15_checkCutByIdx at hc
  split at hc
  · contradiction
theorem S15_cutHit_sound {u ys} (h : S15_cutHit u ys = true) : ¬ RunD dom_15 S15_goalM u ys := S15_cutHitH_sound h

def S15_symsG : List (List (Nat × Nat)) := [[(0x2222222222222222222222222222222222222222222222222222222222222222, 1)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c, 2)], [(0xcc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc00cc, 6)], [(0xf000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f0, 4)], [(0x2222222222222222222222222222222222222222222222222222222222222222, 1), (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]]
theorem S15_symsG_ok : S15_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_15 == dom_15) && (applyMoves ms S15_goalM == S15_goalM)) = true := by decide +kernel
def S15_ori (zs : List Nat) : List Nat := pickMin 0 zs S15_symsG zs (hk 0 zs)
theorem S15_ori_ok {u ys} (h : RunD dom_15 S15_goalM u ys) : RunD dom_15 S15_goalM u (S15_ori ys) :=
  pickMin_runD 0 ys h S15_symsG ys (hk 0 ys) S15_symsG_ok h

def S15_Z (s : Nat) := bar dom_15 S15_goalM S15_pairsG S15_r1sG S15_r2sG S15_mpG S15_SD S15_SS S15_NN S15_htAt S15_idxH S15_ori 0 S15_pool6G S15_cutHitH s
private theorem S15_z0 : ∀ i, 0 ≤ i → i < 0 → S15_Z 0 i = true := by omega
private theorem S15_z1 : ∀ i, 0 ≤ i → i < 0 → S15_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S15_z2 : ∀ i, 0 ≤ i → i < 8 → S15_Z 2 i = true := span_ok (by decide +kernel : span (S15_Z 2) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S15_z3 : ∀ i, 0 ≤ i → i < 31 → S15_Z 3 i = true := span_ok (by decide +kernel : span (S15_Z 3) 31 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S15_z4 : ∀ i, 0 ≤ i → i < 37 → S15_Z 4 i = true := span_ok (by decide +kernel : span (S15_Z 4) 37 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S15_z5 : ∀ i, 0 ≤ i → i < 7 → S15_Z 5 i = true := span_ok (by decide +kernel : span (S15_Z 5) 7 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S15_z6 : ∀ i, 0 ≤ i → i < 1 → S15_Z 6 i = true := span_ok (by decide +kernel : span (S15_Z 6) 1 0 = true)
theorem S15_checked (s : Nat) (hs : s ≤ 6) : ∀ i < S15_NN s, S15_Z s i = true := by
  interval_cases s
  · exact fun i hi => S15_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S15_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S15_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S15_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S15_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S15_z5 i (Nat.zero_le i) hi
  · exact fun i hi => S15_z6 i (Nat.zero_le i) hi
def S15_RootG (s : Nat) : Bool :=
  scr dom_15 S15_goalM s S15_pool6G S15_xsM || S15_cutHit s (S15_ori S15_xsM) || found S15_SS S15_NN S15_idx s (S15_ori S15_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S15_rootChecked : span S15_RootG 4 3 = true := by decide +kernel

theorem S15_proper_failG : ∀ zs ∈ S15_xsM.sublists, zs ≠ S15_xsM → unorientedCov S15_pairsG zs = false := by decide +kernel

theorem S15_noRunFull (s : Nat) (hs : s ≤ 6) (h : RunD dom_15 S15_goalM s S15_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok S15_rootChecked s hmin (by omega)
  unfold S15_RootG at hr
  rw [scr_no S15_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S15_cutHit_sound hcut (S15_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S15_SD_eq (by decide +kernel) S15_ori_ok S15_cutHitH_sound S15_checked s hs _ hf.1 (Run.perm hf.2 (S15_ori_ok h))

theorem S15_noCircuit : Lower dom_15 roots_15 goal_15 7 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_15 goal_15 := by
    have h0 : isConstB dom_15 goal_15 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S15_xsM ∧ ws.Perm zs := by
    refine ⟨S15_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S15_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S15_xsM
  · subst heq; exact S15_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S15_pairsG (by decide +kernel) hrun'
    have hbad := S15_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_15 : Lower dom_15 roots_15 goal_15 7 := S15_noCircuit

def isoMv_23 : List (Nat × Nat) := [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]
theorem low_23 : Lower dom_23 roots_23 goal_23 7 :=
  lower_iso isoMv_23 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15

def S27_pairsG : List (Nat × Nat) := [(3, 11), (3, 35), (9, 11), (10, 11), (10, 42), (33, 35), (34, 35), (34, 42), (40, 42), (41, 43)]
def S27_r1sG : List Nat := [3, 3, 9, 10, 10, 33, 34, 34, 40, 41]
def S27_r2sG : List Nat := [11, 35, 11, 11, 42, 35, 35, 42, 42, 43]
def S27_mpG : Nat := 0x3ff
def S27_pool6G : List Nat := []
def S27_xsM : List Nat := roots_27.map (· &&& dom_27)
def S27_goalM : Nat := goal_27 &&& dom_27
def S27_NN : Nat → Nat
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | _ => 0
def S27_HT : Nat → Nat → Nat
  | 2, 0 => 0x4d66d9ea
  | 3, 0 => 0x3869959f1f1843b4
  | 4, 0 => 0x3869959f
  | _, _ => 0
def S27_dictB : Nat → Nat → Nat
  | 0, 0 => 0xf0f0000000000000c0c0c0c000000000a0a0a0a000000000f000f00000000000c0c00000000000008080808
  | _, _ => 0
def S27_stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x883
  | 3, 0, 0 => 0xaa3450b4
  | 4, 0, 0 => 0xaa34
  | _, _, _ => 0
def S27_stateW : Nat → Nat
  | 2 => 13
  | 3 => 16
  | 4 => 16
  | _ => 0
def S27_wireAt (i : Nat) : Nat := sprW (fld (S27_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S27_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S27_wireAt (fld ids 3 0) :: S27_stateWires n (ids >>> 3)
def S27_S (s j : Nat) : List Nat :=
  let packed := fld (S27_stateB s (j / 256) (j / 16 % 16)) (S27_stateW s) (j % 16)
  S27_stateWires (packed &&& 15) (packed >>> 4)

def S27_wireSAt (i : Nat) : Nat := if i < 6 then S27_wireAt i else 0
def S27_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S27_wireSAt i; (w, projBit S27_r1sG w, projBit S27_r2sG w)
theorem S27_wireDAt_eq (i : Nat) :
    S27_wireDAt i = (let w := if i < 6 then S27_wireAt i else 0; (w, projBit S27_r1sG w, projBit S27_r2sG w)) := rfl
def S27_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S27_wireDAt (fld ids 3 0) :: S27_stateWiresD n (ids >>> 3)
def S27_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S27_wireSAt (fld ids 3 0) :: S27_stateWiresS n (ids >>> 3)
def S27_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (S27_stateB s (j / 256) (j / 16 % 16)) (S27_stateW s) (j % 16)
  S27_stateWiresD (packed &&& 15) (packed >>> 4)
def S27_SS (s j : Nat) : List Nat :=
  let packed := fld (S27_stateB s (j / 256) (j / 16 % 16)) (S27_stateW s) (j % 16)
  S27_stateWiresS (packed &&& 15) (packed >>> 4)
theorem S27_stateWiresD_eq (n ids : Nat) :
    S27_stateWiresD n ids = (S27_stateWiresS n ids).map (fun w => (w, projBit S27_r1sG w, projBit S27_r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [S27_stateWiresD, S27_stateWiresS, S27_wireSAt, S27_wireDAt_eq, ih]
theorem S27_SD_eq (s j : Nat) :
    S27_SD s j = (S27_SS s j).map (fun w => (w, projBit S27_r1sG w, projBit S27_r2sG w)) :=
  S27_stateWiresD_eq _ _

def S27_htAt (s i : Nat) : Nat := fld (S27_HT s (i / 64)) 32 (i % 64)
def S27_idxH (s h : Nat) : Nat := bsr (S27_htAt s) h 3 0 (S27_NN s)
def S27_idx (s : Nat) (zs : List Nat) : Nat := S27_idxH s (hk 0 zs)
def S27_CN : Nat → Nat
  | _ => 0
def S27_CH : Nat → Nat → Nat
  | _, _ => 0
def S27_CV : Nat → Nat → Nat
  | _, _ => 0
def S27_chAt (s i : Nat) : Nat := fld (S27_CH s (i / 64)) 32 (i % 64)
def S27_cidxH (s h : Nat) : Nat := bsr (S27_chAt s) h 1 0 (S27_CN s)
def S27_cidx (s : Nat) (zs : List Nat) : Nat := S27_cidxH s (hk 0 zs)
def S27_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | _ => false
def S27_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S27_cidxH s h
  decide (i < S27_CN s) && (S27_chAt s i == h) && S27_checkCutByIdx s ws (fld (S27_CV s (i / 32)) 52 (i % 32))

def S27_cutHit (s : Nat) (ws : List Nat) : Bool := S27_cutHitH s (hk 0 ws) ws

theorem S27_cutHitH_sound {u ys} (h : S27_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_27 S27_goalM u ys := by
  unfold S27_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold S27_checkCutByIdx at hc
  split at hc
  · contradiction
theorem S27_cutHit_sound {u ys} (h : S27_cutHit u ys = true) : ¬ RunD dom_27 S27_goalM u ys := S27_cutHitH_sound h

def S27_symsG : List (List (Nat × Nat)) := [[(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7)], [(0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xaaaaaaaa00000000aaaaaaaa00000000aaaaaaaa00000000aaaaaaaa, 31)], [(0xaa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa00aa, 7), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem S27_symsG_ok : S27_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_27 == dom_27) && (applyMoves ms S27_goalM == S27_goalM)) = true := by decide +kernel
def S27_ori (zs : List Nat) : List Nat := pickMin 0 zs S27_symsG zs (hk 0 zs)
theorem S27_ori_ok {u ys} (h : RunD dom_27 S27_goalM u ys) : RunD dom_27 S27_goalM u (S27_ori ys) :=
  pickMin_runD 0 ys h S27_symsG ys (hk 0 ys) S27_symsG_ok h

def S27_Z (s : Nat) := bar dom_27 S27_goalM S27_pairsG S27_r1sG S27_r2sG S27_mpG S27_SD S27_SS S27_NN S27_htAt S27_idxH S27_ori 0 S27_pool6G S27_cutHitH s
private theorem S27_z0 : ∀ i, 0 ≤ i → i < 0 → S27_Z 0 i = true := by omega
private theorem S27_z1 : ∀ i, 0 ≤ i → i < 0 → S27_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S27_z2 : ∀ i, 0 ≤ i → i < 1 → S27_Z 2 i = true := span_ok (by decide +kernel : span (S27_Z 2) 1 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S27_z3 : ∀ i, 0 ≤ i → i < 2 → S27_Z 3 i = true := span_ok (by decide +kernel : span (S27_Z 3) 2 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S27_z4 : ∀ i, 0 ≤ i → i < 1 → S27_Z 4 i = true := span_ok (by decide +kernel : span (S27_Z 4) 1 0 = true)
theorem S27_checked (s : Nat) (hs : s ≤ 4) : ∀ i < S27_NN s, S27_Z s i = true := by
  interval_cases s
  · exact fun i hi => S27_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S27_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S27_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S27_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S27_z4 i (Nat.zero_le i) hi
def S27_RootG (s : Nat) : Bool :=
  scr dom_27 S27_goalM s S27_pool6G S27_xsM || S27_cutHit s (S27_ori S27_xsM) || found S27_SS S27_NN S27_idx s (S27_ori S27_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S27_rootChecked : span S27_RootG 2 3 = true := by decide +kernel

theorem S27_proper_failG : ∀ zs ∈ S27_xsM.sublists, zs ≠ S27_xsM → unorientedCov S27_pairsG zs = false := by decide +kernel

theorem S27_noRunFull (s : Nat) (hs : s ≤ 4) (h : RunD dom_27 S27_goalM s S27_xsM) : False := by
  have hmin : 3 ≤ s := by
    have hl := run_len h; change 4 ≤ s + 1 at hl; omega
  have hr := span_ok S27_rootChecked s hmin (by omega)
  unfold S27_RootG at hr
  rw [scr_no S27_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S27_cutHit_sound hcut (S27_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S27_SD_eq (by decide +kernel) S27_ori_ok S27_cutHitH_sound S27_checked s hs _ hf.1 (Run.perm hf.2 (S27_ori_ok h))

theorem S27_noCircuit : Lower dom_27 roots_27 goal_27 5 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_27 goal_27 := by
    have h0 : isConstB dom_27 goal_27 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S27_xsM ∧ ws.Perm zs := by
    refine ⟨S27_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S27_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S27_xsM
  · subst heq; exact S27_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S27_pairsG (by decide +kernel) hrun'
    have hbad := S27_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_27 : Lower dom_27 roots_27 goal_27 5 := S27_noCircuit

def isoMv_30 : List (Nat × Nat) := [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)]
theorem low_30 : Lower dom_30 roots_30 goal_30 5 :=
  lower_iso isoMv_30 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27

def S31_pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 35), (5, 7), (5, 13), (5, 37), (6, 7), (6, 14), (6, 38), (9, 11), (9, 13), (10, 11), (10, 14), (10, 42), (12, 13), (12, 14), (33, 35), (33, 37), (34, 35), (34, 38), (34, 42), (36, 37), (36, 38), (40, 42), (41, 43), (41, 45), (44, 45), (44, 46)]
def S31_r1sG : List Nat := [3, 3, 3, 5, 5, 5, 6, 6, 6, 9, 9, 10, 10, 10, 12, 12, 33, 33, 34, 34, 34, 36, 36, 40, 41, 41, 44, 44]
def S31_r2sG : List Nat := [7, 11, 35, 7, 13, 37, 7, 14, 38, 11, 13, 11, 14, 42, 13, 14, 35, 37, 35, 38, 42, 37, 38, 42, 43, 45, 45, 46]
def S31_mpG : Nat := 0xfffffff
def S31_pool6G : List Nat := []
def S31_xsM : List Nat := roots_31.map (· &&& dom_31)
def S31_goalM : Nat := goal_31 &&& dom_31
def S31_NN : Nat → Nat
  | 2 => 8
  | 3 => 78
  | 4 => 484
  | 5 => 1444
  | 6 => 1180
  | 7 => 166
  | 8 => 13
  | 9 => 1
  | _ => 0
def S31_HT : Nat → Nat → Nat
  | 2, 0 => 0xd77820e2b6f4dd089677d0987637fec1568af0982664c7251a5a813a10d69b3e
  | 3, 0 => 0x8e38c0968c01d3ff8878a3708054fc0f79fefeef79480dfe697ca539678948aa64f435c86316982563013c125dc54281586d03d7576bb7c654575a8853833a3d4e81ea324d755c134bd0e21149f3953d473e474045fbb55a45252fb844cff8eb41e9e7ee400f1da63ed610ca3a7536d837dea5ae37da8b1d34cfc2233333cc85325f8c333052e0992fc286fa2d8f187e29c06c8429417031262282ed2535ccc022c63810223408f021bd212120f1439f209f70c6208741c51ca5d2151ca1b7581a8b01441a882d8f1a3a0b3718f154fe186da93017343d1712ed3847127dc772119101ae111ff8fd0f0e398e0e8928ae09f104cc09f0a4be09df33f20171be8b
  | 3, 1 => 0xf04de9bae6c3c95fc7570b00c6166a2cc50b5c68c449623bb9ea872db68fb93baba21dc3ab9b915ea78a3913a741dd549ad86ece8f05c391
  | 4, 0 => 0xef3bdc80e6d1b5d0d9070160d5cdf2e0d1562240d05279d0cd120e10c8a3b660c6479cf0bfbd2130ba40e990b2b09fe0afcdc110a19aef209d0ff64098c4c5c098a8eb7097e8da40963608c08d1ec21087d6be0086d060a08395e8307d7650807b1e25f07475aa8070a16b506746740066ee75b065fe18b06476f0506433890062a31990608bcbb060344bb058a4e1504fba4ed04a6a5520402da2303f2aaec03b126220382ab06035a9e010350792402af12b702a909090265a5ea021a31190207f40201fe6e8701f988f101ec085a01e6a4df01b0f26c014d3b740132409a00f7b34400efca7d00e3469b00cf195e007d57c600695d420064e25e00165f2a
  | 4, 1 => 0x1b1b65b01a75be2c1a73310e1a67a4381a342c841a2f9f6919865556198557e81950d778193c45f21904a06a181fbfb217c7c33517af3543179ae715174b5abb17448db9172cc2031702e3881700f79a16fe51c916d4493716777509161eac5c161a51571614fab61611734f15f9382415c7ff9f1596cb91159482831565218114f2176d14db559e14a31c8e149d10a81480acd61444379714391a87138460371351acc1133cd4111303455912e3c621127a3521125a3ec71258d95f1212c82b11dc4d2f114425a31135f9a010e15b5910dc4e5f10d1df341049e6810ff1e7bd0fd52b830fa185e00f9c5ff30f8ccfc40f8008160f5101de0f5058c20f1e74ab
  | 4, 2 => 0x2817c58827b45d1c272f1df8272cd15f271242412709bb6926e75fb32673d00c266f88d525fe6c4e25deece825aa280625662fd62560f736255318c9254092b9253e58232532f2d7252ae73e24e6931424419f4e23f8fc8523d73097237af6cc233a545022b9c2d52268ce682252629022363fe521fbbf4521b9d8832128f61221204aec20f54af020eadea320d6b2d92035297d1ff55a551fe2800f1fd6556a1f852b2e1f78a1711f4a465b1f4883c51f2a1aa51f103b711f05ae411ec86c471e8a0e151e59c75d1e47f1001e396a0f1d81396d1d79eed41d2de4801d2aa8951d02af9b1ca5816e1c82e6021c66c3571c3e594f1bc9f6c51bc976f01b85f810
  | 4, 3 => 0x3c3f7e0a3bde47413bd8635f3b8346a53b54e0413a90d56f3a7d408b3a2ceb0f39be0cae3972f804391e32673907edee38e5ab6738c5298e387b3814383cf6dd3783518237568e8e36ec851e35f4b8f435176fdf340949bf33f8ab8a33b2618033992d9a334a7a533349b20832abd8ea322dbede322781d131b111df31aa21cf314459282f912ba22f6f9a232edc2bf62e72eb892e63f5ad2e2250772e1325412df41d692de0dda72da758822cc3d2a32cbcb0542b9d30632b6ed76f2b1406162adc05f22ad1c1982a6e0bad2a326ac22a1e05c029be0ccd29925e7a2969a4602964dd802928f570291d085828d37837289b50e72877b7f2283d4b5028349745
  | 4, 4 => 0x58c524375898dc2a58656e5057d4f8065778c2ad56a6d34655bccf4655a1c5825576d678555afa9b551e60d054dfcdc653b094ea5322765b5319573d5267b038525e8cf251b117dc51a5bf04516eb1055083f8d15027ff944f85cd974e241e0d4dfc2f084dd286c84dc927c74d0b04d94c2e21ee4abf545d4a70494649b8235849046ba948e4e4404897a724472677944664aae945c6261c45b4585445205a98450dc94b44f3feb544f2c3ab447a0699443fd47443380d3a42ebfef542a04d2c4274773e42450f8b41cad935419154104155a5a94137b6ff409866dc405124893e946d183e5308593dfcee313df19ab13ccd39643cbfa98f3cabbad73c660c35
  | 4, 5 => 0x782ecf7677e118ae76bc072a76a36acc75d6e84674978d0b738e32c67353d66572d61ced72966060720ada1870823e456e8f9e696e6b67d26dcd2e976c5551db6c1fe8276c0039b96bf879476be81d1e6b32c60e6b0853276ae2c0696a9fcb396a6830b36a5b29946a578fd86946c3ea68da671768c9224d688e29426870743f6731d6b8672c6cba662faefe65fcd602654026a465237067651fc8bf64859e2a63b13088634a8f5f62dcfc37625868e06167a38d611cae4a61179800604f22786009187d5f6b85505f0832515e84fde55e728e0e5e67c4625e06357a5dbfd0725d5e04d55c5262595badea1e5b48d4cf5b3125fb5a177afc58f06aef58ea13b2
  | 4, 6 => 0xaa283c4da96e0e44a8576e40a68e13f5a6486e06a460f99ca396c645a30c339ca255b829a21b4b87a1e0c81ba16d5b4ea11048fd9d2acc439cd261319caae6f69a5c248e99f831f599e9cba69942031b993090a298bdc62197c55b229743865596e747e89519f6d494c39b069419fdea939b115092f1b3f3922a99e4902de7b48f4f16de8d8a0a1f8be7b0df8b0e9e9e8ab4920c8aab51ed89c49a5d88fc90ec88b1f7f9884f2d56873aa41d8709962b85eacaa5844211da8338841681c73dec817ce63d814c11178134b88280e0044880d6a4ec7ffea4cd7e78c3d37e10b2e07da27b6d7cf8a3ac7bc3872c7b76a19e7aecd2a279f3c81578612d15785b2080
  | 4, 7 => 0xf79cc055f750b601f73e39faef20ef4cecd93974e9b14d07de6b5a5edd00f33fdcf1e431d88b7d06d65197e3d45f386ecd6197fccd0b29f2cc49f1a8cbad94e9c925de2ac6d19bcfc57f6b3dc273084cc104009bbfc42d97bec940ccbce4221dbb94f6fab9e83917b9c1e021b718af1cb68fb93bb2adcbfcb237e380b0f0b734afd54404aece173dad16f1eeabf9ece1
  | 5, 0 => 0x415fedb04113605040fcaa0040b105704088983040759b903f442ff03f01e2703db7d3c03bcab6503af19e6039511f8038cc3e90364245c03625ec90341ea00033fc334033e9751032be378031a2e0703127a190308aefd02eb859a02c712f802c4a0e902c29b0e02c265e302bcaa25028c1d5b0280c86a026cdc070243d8e00229e1a60215b14e01f8be2501f79fc001f3eb8301d6bad701cc8cf101ae394301aa0a1501a99541018780d00173f5c6016801d60159fece01341292012854d70114920d010e216a00fc2f7200e5ed3d00d16f5700bf35fd00bb5dda00b75eba0086c97e0075a69300754ea1004bb3fa004640860031659f001ac74f000a48c2
  | 5, 1 => 0x808481e08083c1007deaa8507c4e22b07b79d9f07ab385707a3e34e078633d8078293cb076e6b99071b3b7906fe40ad06fb40b406f0c09906d34ff506b817b106b3ff7906af2f9906a5ba85068dedd7066ee75b06631404065fe18b0647f77306385f0f0631958a06256203060547a60600ef6105f3b10105e620cd05df252205dded0505d7323805d2cd3805a773840598d8a405933f060582216f0568a96e055fa0f50546cd760540d3cc0529ddef0525dbb60511da8904f66b1304eed93004e6857b04d5b7ef04d3784b04c76d3004c0fa6d04bf074c049eb4ec0469e33d0465dc980440dc24043643420429a34c04207e2804204bf1041b0e120419a651
  | 5, 2 => 0xc46cd960c446a790c34178b0c33cdfe0c16f0e10c0badc20beba9bf0be826380be0b23a0bb216610bacef850b8d09a20b7725a60b4002990b1d531b0b13e5330ae59d170adb4a6b0ad39efc0acd339a0ac645dc0aac684c0aa732f30a8fef950a8864de0a797e3b0a66b5f10a663df70a5b091a0a5a7a840a264a9c0a24be770a087af109e91a7209baa32a09a1a76d09784941096e245c096846db09671e08095fbfed095ae6310935e8000935901409310e0309130cb0090ee7db090e63eb08f1696808d5d86d08d2b50d08d0fc1308a766c7089b779e089221d6087c68510874474508669f60086438de0857e127085411550834d13d0829f41b08153366
  | 5, 3 => 0x110c994a1100b5f310dac02410d22a3410b2b03010a2e77110824a0010799ab910694b0f105aa3ef1050c7721049e6811049a24a10496f7b103ab46e1026db531020a2d30fe6b86b0fca95c00fca6f590fac10de0f90f4cd0f7b9eec0f7b69cf0f6e41eb0f65d2b20f4369610f0b9cd40f05f4aa0f00c6470efce7a70efbd07d0eef0f4f0ee9d37c0ed7e4d70ed5788b0ed523f30ecd787e0e776aa50e4fd3fc0e4646760e44e3c10e286dc20de8c7350dcfa23f0db883750db874ed0d53cd020d4f09520d3858380d14afca0d0f89490cf7a48f0cf36bd80cda9a5b0cd556730cd2c7610ccd92b20cbbb4d80ca3fa3c0ca120ad0c8342c20c6a5e1f0c56303e
  | 5, 4 => 0x166a1525165d100d165b49f2164b67fc16440cc5163b31ea15eef4b015e66f9f15da645615d2268215b573a315a2e1f71595e7ec1585739d155feb67154f788e15387c711526738e1510fed214ff14c914af879e14a5b090148a08f014617ff9144d9459143ae39f14335e121405c741140189d613a7b3b61398fbe6138f658e13824975137ddad31370b1e4135ba15d13550571135254da132f57cc131eab261318b04c131715731316fdad12f28fce12eb57ac12d4a4f612b0810d12af2b2212a37fb612989f7f12972c04125785ed1235a9611227ec2e121f16f511fba9cf11f24bc4118c140f117b460a1177b4eb1158e23a114e855d114b2c8111117d98
  | 5, 5 => 0x1af614c31aef8dda1aee461f1ae19e8e1ab87eeb1ab818741ab502531aa787bb1aa6f51a1a99064c1a8decfd1a7eab4b1a5cd7ce1a53d04e1a4a07541a0dbb431a0543871a03797819fe87af19f9133119ed20b919e89f941987b3f819726e5c1965afb31945e1d1190ba08b18eedb3418c10cb218a8e63318929374186912ff1841b3051825c21e18169e77180d92361800d81917fb7fd717f90f9017f2130b17e0375b17dda72617dc245f17d5e94e17d0014d17b94ab0179206291788678e176575251751a3d5174f4707174b5abb172cc2031721cf0c17156baf16de563116c98a1216bf520316ba74e016b2ab1816a6146516886f9e16777509167642e9
  | 5, 6 => 0x1f34ac261f1ddd681f1dd48d1ef6fb821ef1a9b61edad4591ec7eeea1ea9a5521ea244c01e89d9811e7c0f391e78d96c1e6d9f9c1e6ac2661e6516761e4656c61e3355e31dfcceaa1dd71b881dcac95c1dc643851dbb588b1da7d9591d9938391d7ec1521d7a39ed1d2330ff1d1c5cad1d0500bb1d005db21ce8e69b1ce27f981cbddb521cbcb09b1ca526cc1c9155c41c912af01c82e6021c71cf551c64df9f1c505a581c504fde1c4abe4b1c476efb1c3bc5471c1f816a1c1ab7f31c10da181bed67551bead9d21ba627671b85f5e31b79cca91b78ae971b725e851b6a7a001b466e6f1b42fa011b3fe0a11b128cf71b01332c1aff75521afbdfee1af9b1de
  | 5, 7 => 0x24e83a2424d00ea724b98e8424ad27d924a6eba524a6d4302499cb0e2489b3be248451c624542c08242bf3be242771d6242638d02424d37224062fb02401e35a23f43d6323d8a5b423cdcdf723ba4dc123b4b561232d42ab22ec4a5222ebb23722a5c488229c09e422957ceb2291f6ad227f35db227bfc36226f78a7222fb346222b619f22252946221342ee220a122921f463c021e52c2a21d9d68d21ae225b21a84f2b21a6e067219b368f218622e02185e0172175d6ed214ec503213eb13d210f43df20fb649620eaf84120cda19d20ba60fa207f0b06206de697206212a2206018662046c4c92019d6271fea7ed21fc3f92b1f892f8a1f8558771f3ebef1
  | 5, 8 => 0x2a04166e29e61ee429de795129db428f29b37da529a77d1829978b242990738e2948289429471b65293e9d272928f5702928778a2917929a2905d0d928ef226d28ed2df528d6d0f228be090c28765e6d28718a3e285c6ac4282155ec280e0db027f4a08d27e2a0ce27cb5aa427a898da2797947d27894d19277bd1eb27603d9027411e3a2740e89c2703668e2700356e26ee91ca26e0590626c61e2726ae9e3926a19547267a13d326754f4226647aa92651347826495ca9262d052c2628e85826232e382619430b25ea1bfb25da6c0d25d76cc125d6751525971c762581bee2257aa097256ef60d25662fd625597092254092b9252b69fc250df43824eba1db
  | 5, 9 => 0x2f8db1d62f7eea262f79d51e2f51f6a12f38649c2f32efc82f2c9ee92f13ed722efbfcc92ee401652ed64d7d2ecabc852eaea7542e8c02b02e8abe752e88d7d22e72eb892e6678ef2e4dc7632e46cf432e332fb62e0973e92df981142df25fcc2df103712de8833d2ddfdf452dd3a1f82dc3cc222d9a13772d9554da2d8b1d092d58050e2d3c86bc2d03c6d12cfcd1052cdcd8392cd11b8f2c794a932c3f195b2c2475a22c1de3292c1477fc2c0968d02bd864722b9f80532b8a14ae2b7eb31e2b5fb3842b5d17452b52dc742b32ed832b309a6d2b2b15442b18045b2abf44ba2ab727082aae080d2aa0a7492a932fbe2a8928de2a409bc42a1439412a05c55e
  | 5, 10 => 0x3462fb573455b3253455901b34529459344a4a50343e1391342fb0ee3424212b33cf543a33bdc6b233b7d5a933a48451338ab390337eece8337334fb334fd11d3331a92a332a944b332042ca331fc2f832c55ca632c1258932ba842032a2fc68329dd7e6329a5d4d3299965f3287cf50323fd320323e8a42322781d13221aa3f320389da3201f2cb31f7340d31db2c7131cd761431b59136319369db3180c698317acda031728be8316221023155ffe0315153b1314874963115f7ae310b11c530f5f57a30d6aedd30c8bd0430a8e1f3309806d53085191c306ec87430597a143058ce28302e43bd3020bb6d3012c601300f84932fdfbab82fcb6b512f97a38f
  | 5, 11 => 0x3b7ead8b3b76a4603b6e3fe83b493ac63b2c2f6a3afd24823ac831543ab289c73aa384d53a8d1a623a668cfa3a5bf2463a4446553a29bb083a2812d23a0629803a0576b739f23b4739e44847392c99be392a089e3916a8d938e54f4e38a881bb388f0c94387b3814382ad24b380076af37fe3f0437fa2ed437c2cc13379f1514378bd8bc3786421737674bfe37588bb9374c6513374aae82372a53a3371aff6d3716510d36f85bde36e5c18c36daaf8c369ae93f36883d82363ec4fa362bef01361defc635f894c035ba79333593e6b9351b7a4c3510b6c834f3205b34e335d734ce047634c56a8334c4585334aa7bf834a3ac003499560034896725346e4836
  | 5, 12 => 0x441fed1443d2ce034398d2ef4381608743254dab42e14e3d42c47a74429ce08742867b2d4273a929426a40404227c5b641e669e341dd34c9419154104158a0f641542a4b412d127840f20d5e40edad5040b17efb40ad272b4067028140490a73404885a03fe68f743fdcc3823fd7934b3fbca53a3fb022f53f821a393f79438a3f4288243f40e8473ee894a73ee3af863eb83c633eb668fb3e7d00953e73e5a63e29859b3de4de2d3dd1995f3dccbe953d6db0f63d69f99c3d2ab8ba3d29105f3d1254c13d113fc73cd835df3cba14903cb5d16a3c89b1583c71a8673c5927bd3c3ce0263c04e2653bdf6c5e3bc945913bc35f1a3b9d30d33b9a96553b9587c9
  | 5, 13 => 0x4d0dbc8c4ce593704cd820114cb817fa4ca9f6854c696da04c2a28164bfc22cd4babed214b2291144b1991914b0ceca84afc91d74ac52cff4a838f774a5a24ef4a0f490a49cb2f6649c7a13a49b066b5497a1544496ec44a4945487a4903354248e459aa48d5a9b748ce48fe48bf817448aba79148a92a2948a052df486740964810379347db1f4047c10a9b47bad1f347a71e224776e4e846f34dee46f348d146f23cce46ecefba46db1f7c46d0f7e146cc4ed94662a65a46030f2e45f7ea2a45f2372645bf42a245bf1e32458d5a8e4585a2c0457c9223456fdedd456f2236456632764546237f4543df684540d57c451bca584474040c443fd4744439c430
  | 5, 14 => 0x5655c2cd563175c256259e0155d8e50b55cff35555b62a7d55b6075055af4819559e923455982e0b558717485572f9d055625684555c8cc0553e453755386155552514de55250c9b551ea515550dcb4154d714ec54c20ce154b334d05495c0ae5473daf25471da74546a7bbd542102d953f167175383d45f537a47575348790452db4f8152b325b8526e9da2524849cb5244b6cd5241a9bb5235cbea51cb96cb514fb64051152a2350cc64cc50ca220d50c2e5385077786d50455546500d447f4fb6ec7c4f7cf01a4f7434784f63e7044f4642a94f21fde14f118fb54ee05e454ed443f14ea9120d4e3506a54e2affb14de67f4b4db9d6a04d690c074d4b6837
  | 5, 15 => 0x61d4e17961cbb6d761c1073a61c0da2c617ea937613c96ec60dcb4e660c8f39a6067b1625ff90df45fe7b2c55fbb769d5f7fa6cb5f656c125f489fc95f3bcd5b5f38680d5f14fc375eedf4d55ee9f2cd5ec2a31d5eb40a685e86e0eb5e72af2e5e61b7c55e220fea5e101d675d90ae665d7974a45d6a050f5cf6e21b5cf04dd95cec0ed85cb29f8a5c84c1025c75bced5c3d515a5c32f7ab5c0c7bec5b90e5355b2e24535b1ec2685aef35625a908a2f5a7d432b5a0fc4fb59b2326f59a6f2405995a5f95958a1c1593388dc5902f3ef5900d0c558e3602158ca0e2c585b51fb57fc98cb57f5b7d157dbd1c75795a304578ab403570d9fab56fce3aa56d5e19d
  | 5, 16 => 0x6ba143226b8137c56b44ea086af061096ae781246ae718d66ae2c0696a9f18146a6f90996a5477936a3739a36a313d7d6a2e0d1a6a2c959d6a06445169ef324469b5a31569abb25e698eb008696d0cb5691e2a9b68ddf3556845ee996840f0956813567f680860b567d2fc9367bae42e67b08b926784ad51675c2cfe6752c9f1673707b667341cf766cabdc666b5c0bc66574d0966436e3e65ead40965c7097665891f1b6522f82665028c0a64ce9d196450d526634a8f5f6348a2596344241e6339ef86630b504462f05ba462e89fab62d344ae62b183d4629f487b629d9dae626eea52626ac76762633e126242a12b62402446623d9d9062340ee861eb1db9
  | 5, 17 => 0x77a45cc1779fc6057734a68a76dfe7f0765ef5727658c31d7638bab6761a0d2875e6061675ba98a07570e26975344c717521af9674daa42974bf5bf474accf1174a8d2c574a0798974961ffa7492ced7748656a1745f7e0d7446c4837440a3fa73e3098273b6f093739021e77382b90c7336740e72a4466471c194e171a84b637174665c71717e6d7168e8e571502a94714a086071150adf70d8c0a370c9036e70c5734070a18c947063a8ee7026a4b670004ba36f91aba36f88b24b6f86e6006f32a13e6f0b8c3a6eda35546e5873926e3d88d16e1bdc316e112bbc6dfd12776d4767de6c7fc56e6c638b4d6c2d57226c22bfce6c093b316bbbe12e6bbb283f
  | 5, 18 => 0x88d88866887720b6883566a187df808987cb65c88793763587037d2586e4090886a99c66863a92d5862d47bd860238b785c4e144857b29dc850077d284f2583484e0bbcd84d5561383bd7689838d3fcb82fea0fc82c1e80d82bba5228293c357826f2d158218834981ae00a8817a4a1f8150658e80ed3f9580e00e1f800a019680034ba77fc23f6e7fb448727f720ac97f6a88db7f68c0de7f4b6e617f38d7417f12e0d97ede95c07ea870137e8613467e45d6dd7e16912b7e05b9b77de3ef107dd452197db013f17d73d1577d4d3e347c8cd8a47c7d6da57c4b2dac7bd904707b96cd237b7582d47b06e9a579e30c3f79dbebb4787b5d84786bcf76785cfe2a
  | 5, 19 => 0x9878189797bbf1e9979a4662976ca074975fd626973575e297040e78967d82ae96690573965f681895ee5e2f956b0b9494e6fd8794e49420948bdc6b940a410293fe16ad9373ac7f930408d392f1b3f392c18f27924908ef920d23a091af6211914a5c36913c39f991082d0390a3831590883dc0904efae08faff7e78f4f16de8efd87818eb299a68ea3cffa8e6d505e8e4124ca8e1c5b728ded54e08d24dc4f8d2151658cc6e88d8cbd35948cb0a84c8c8352068c61cc578c3ab4168c1586e38c11f3908c071aed8bbad6868b725e868b69f3918b2b19bf8b2281d78b1d5bdf8afd16cb8af213c28ac367de8ab891e789ab87ce895a879989077a50890440ed
  | 5, 20 => 0xb0d60df2b0b255b7b03dc2f0afe4b313aefba7adae9a0bf2add2116dac970f5eac520a3babc98b4eab63f32aab5fecaeaafefbdfa8db2695a89fa480a81fb2dea7fbed50a79c9dcfa7947196a78309fca74d65bfa702f561a67cd74fa6752ac3a6439352a5efcc73a5ed0177a571edd2a53a2ff4a51c2ae7a46d7d72a3fd7614a39fd2b1a2f29eaba2e212f6a299f954a264a688a24bf57fa1fab819a1e3f3b9a15c1b2ba13e3809a11cb9c7a1110425a09c8d1c9f6b2b989f3b39a19f0ef6c79eef68ac9e3bd2d39d99fc289c8175139c79c4069c495e449c337d209be177179ba91dae9b956cc39b0cdead9b01eb149a6f524b99aa38949942031b98d40295
  | 5, 21 => 0xd958ee7cd915b52cd83ccc3bd6c21007d58ce11bd57f0443d4b9bc92d4087f14d2ee8c9cd2a28248d25fdf57d2004ff7d1a154dcd190da9dd14cd60fd13fed05cff40d37cfc6de35cf972f56ce5ba158cd6197fccc49f1a8cc3ac85bcb8cd648cb3fc120cb0342ceca72d5d6ca5f2472c901c396c7ca8bd7c5a03213c54744fbc394c484c3356e06c28b5825c2589a0ac2138e87c00cbf8fbfda4ffebf31a8d8bf26cb80bee83367bedc5841bd5f15f0bd57b2b6bd2b7c25bd2661fdbc7a3fa0bbf058a3bbaed1ffbb930e30bb82590ebb65f2a5bad8dd02b97c462ab8e56409b7fd0cb5b63e211db28a79aeb280d023b267841db1e34cc8b19978c0b1420110
  | 5, 22 => 0xf8101f9cf7e613a2f79a094ef440d071f2aeb524f11967e4ede730cbedbf3664ed3f5169ec2e1aa6eb9b546eeb650ddaeb22114cea85fa68ea69d225ea1a61d8e79795afe66b27e8e40ae089e409efe9e3f8637fe38be313e373b724e2ff6147e293fc81e27a0903e17505d7e17398d3df63940ade36874cdcc03547dc33a778db8b59d2da8df809d9be8b32d98186fa
  | 6, 0 => 0x489093204407216044066da043f57a2042c6987041783a30415368c04113605040363f403f6fc3303f11c0703f01e2703c9d01b0394376a036d91630357815c0354f5cd0352024a034b43e00318600a02feb47e02f8b4bf02f700fd02e92d5f02cfe57002cc8a6302cad7c402a5b6d4029f4303029aed2a02857072028140a0025be0c9025a0a1d0258af81023a23f00215b14e020b6cf90205a82401d9fe6101cb149401c87a2501b7983601aeb30301960177018b3ef60180eee4017fdbad0171f03a01675cc801656ce40151d95a01296e5d011ecdb80112296000f6fa2400f6126a00e6989000b79f6b008d273800827e070072984b007238fe000080df
  | 6, 1 => 0xbc62eb30bbbcef60b504e090b05fbea0afc247b0aec0c210ae79acc0adf02e80acd339a0abf0dfd0a914c770a6502ac0a325a5e0a140dff09dfeacd09bd602109b68b6d098ee8d9097b227809715ee3095388870946a8bc092d16930923517c0919a2d50906b46009002c6208f4da3408e1ac77088e27220886edb20857cc7707fc741807f2b60c07ef9f9707db5c3a07d81cd907baffa207788f31077835320761e902073d405d0738b74e072aef42071b82740716390a06ec8f8c06e56f6106da319606da2e16069e79d9069727b50659a1fe0646422f05fd802305db40e405c64ff905affcdd05a00a3d057104a1056a943e04e776fa04bf074c0492b818
  | 6, 2 => 0x11fb318c11e7e16411d1232a11bc32a511958b27117e0b211179f1e61176efe11175b67611722359115fceec115886ef11517b4b110ad0fb110a812c1100b5f310ea9bd310c078d91054c04010211242101db52a0ffe440c0ffa72b80fe6b86b0fdb77810fbef32e0fac10de0fa8b8300f95fe2b0f88cd810f8615460f49110e0f1efc8b0ef71fbd0ef6904d0ed571670ecf7e430eb04af50ea0aa8d0e5616a20e3328cd0e331e580e276eea0e06f74c0df0fc660dcb28e00d6f7cb20d673d650d622e2e0cb8ef060cb2fca80ca091890c9472d80c8240e80c6d30a00c33d5cf0c1b28770c1405810c0abd3e0c00657e0bde243f0bdc27d00bd438720bd053c5
  | 6, 3 => 0x18d1728818c9ab1718c8004a18c3165b189e82031871da1b186912ff184a1d8818192e79180edf441801c43817bc214e178ca3f41744a5111742ecfa173d961e1735155d1726d3c51707cf8916e4fe6216df8ada16da230816b8b17c16afde9316a80104169343671684878b166de8e616690e31160c1b5b1604692415f1fdcb15891699158100851578a6bc1569adc7155cc6e8155ab9b1151791941510fed214d82e6c14c2829714bf8d4014bc681a14b85c68149e0845144f80bd141c450a140e9e4b1409913713f7b20113f6e97213d043cc13b9154513a479c8136b5f16136930db130e81c812f3181e12e1a015127bf8c7124d6fdb123608d9121613b6
  | 6, 4 => 0x1e78d96c1e19db541e0f6cc51e0425bd1dde60781dd1b7f01dca43ff1da25f031d7e9d281d6aac491d6753d01d5688761d43eef41d38dc881d3667181d2777031d2406c61d15b2661cfffb001cec5dba1ceba4a61cca0a261cbcb09b1ca526cc1c64df9f1c42c22c1c3b25931c3a42fc1c353eb11c3434831c2e1ab51c1f2c001c139a9b1bf470101be96ba21bd883b61bc48b941bb76bd81b8e4d7d1b7b199b1b2971b51b24eacc1b0c39401addc1f81abdbcea1ab697d31aae3e671aa6f51a1a91c8681a787dd21a6a4a2b1a5926f91a4d739c1a2ad37719ed20b919bc8a3419a50bc11982d432196b3a751940a79e192fbe8e18fc991518e708b118d4bfb4
  | 6, 5 => 0x2565c534255d096b25157a3825013f4b24edfa9524d79f3824c5ed4824c565e924c3637224b9b3c924a6d430249a1512245501892445cec324457f05242dcde123f9bfac23edfdc723c7a8d923c1563623982551234af5be2316c004230353b722f819e222d8216022c8ba4122c1a2bf22a4b1e52298c37521b8d82e21853fd5216c8e492168edd5214bdac22147a8c1213e7bfd213a768d2121a52b2112dbba2109ec842103d12820976a3f2091f630208916d72008ff502003e6ce2002b3f6200145611fed9efe1fd78ba51fb855b91f9e12291f9706851f903c181f56c71b1f4b193d1f36ece41f2e1e481f19bca21f17085a1f0ea56d1ee8e7211ebe9698
  | 6, 6 => 0x2be2eeb02bd1d9282bc164112bbc17cf2bbb15d22ba0e59d2b94e8ed2b907ffc2b89a5ea2b7765592b56e3122b4d31872b2254e92afb4ffd2adf57cb2ad91c402accda0c2a7baee52a7198362a5ac1df2a2414f02a05c55e29fcf71229f57db929e84e8329c9316b29c39fc329b925cf2995d1cd29898b8229795c162976bc8a2940db1329353b60291d9294291274e628f9de4e28e5dd7c28c89da528c5586e28bba05c28585ebb28543e85285063a82841a13e2835f8ce2805b2ac27db42b227a9384c2792fda3278bad9a277f5b6e27746afc274709eb2736612c2702391726b5e28d26b2891526688c00262bac622612626025c6863425aff3a52572c7ed
  | 6, 7 => 0x3487447e347e3fb3346019b13434db8e3421f46e3414799733d6bde433ccde0933ada9fd33ac5809338c74a1338ab39033756802335e38ee3327623f33243d5733214405332042ca32acd744327bce6b3274d02a325a5a6532596b61321432e131fcb52231d1f926319872623165f22131452e2730d9151e30b7767430a95f28306d2fe430698f8d3050d72730378bb43016453b2fd80e462fb657362f9f757d2f7931982f1de3d82f1c30412e998e4e2e8c7c6f2e8b00b22e1ffddf2dca58ec2db5bf032d99e1242d6255bb2d4c41cd2d20e6362d07b1ac2cdde00d2cb5dc6f2ca0dbd52ca0c7e92c40774a2c3b07b32c2bc1482c2393a52c0961742be709d2
  | 6, 8 => 0x3d8289b63d710a0a3d46e20b3d178d1b3cf5015f3c76c39e3c7646703c46bd563c3b6c713c2bd9ad3c1904e23bf267513be9f05f3baf06ca3ba6b5dd3b8cc69b3b71d4df3b6818073b5cf3cb3b5916753b502d9f3b397f0c3b3414353b33b70b3b2061c73a9d9c1e3a93906c3a7f41ca3a7d77c53a69c9d139fa7f0039e4145a39e3d2d339ca3784399ce888399c84d2394a14f039369aaa391e02e838d325e738bc0af137f9daa237d8198e37a4360f3763c881375979d9372deeec371896cc36ad775136a85259369815573689a1433641d399361110f335f894c035e63b6c35aae2c035aa18c43593237a3586e206354134a535316d0434d24ecb34c860e7
  | 6, 9 => 0x472b439646ea479546a0b1c84669161746671f6b45d829e245c70ab445bf42a245aa94b5459854444590cb5a456d7e804564d443451e82c24498653e4492a61e44774d604458f54744475a30440dad5443d9318343816087434666594324f4cd42d619a3429692e54294d7db428f4a044281cdc84279b74a420694b941dd34c941d06c1e41c90a3941b523d941596a6a413f8d9e413bc753411e75c040d3c8ff40ad272b409da35240755b423f9c3d3a3f9632673f75bfae3f63e6a53f590ccb3f33c4923ef4a0a73eeadb903ee8e3333ed036843eb9b32c3e98d0a33e78a1bb3e4ae2523e1f8e013e1dbd503e0f52be3dd50fb43dc740113db4f57c3d876fcc
  | 6, 10 => 0x52af613c529ced2752928e3351eabfb351e2937551d8458251b79778518680aa518524fe516c4e7250d3c35450710227502e92735028bb334fefb5604fda71124faed5ad4f9ef5a44f7584d34f35976e4f3099d34f116fdc4f11078e4f03f3a64ecb1b7d4ebdbce84eb5ede34e9ece1b4e2f0d8c4e15e30c4da6c07d4d868cf94d706df64d4387ab4cf47dc54c8f60434bfdd5dc4bfc22cd4ba6bac14b8a6aaa4b74e99b4b71628d4b456b4b4a9409a14a0d08ce49bc95e44984872a495f0aa9494c888f48fe857248f1dae848a92a29484382db48372292482dd17c4810379347fd92ed47fa90ce47e8534847e3055c47b6e3f247a45d33479f8c6e47707c16
  | 6, 11 => 0x5f6f78405f3bcd5b5f3842145ef663e25ecbf8cd5eb40a685ea80d275e6399445e220fea5e1ffc4c5dee83095dbd96515d2f9ba25d09ae635c5c75e15c455ff35c32f7ab5c23fd275c105ab65b9368795b69a3745b45b1e85b29b3015a1543d55a0bbd7859d37e6559c51e5a59a22038599337385962d88f5958a1c1591d5d825900d0c5582439a558118ce6580b655d57d54cb357bc4cf557a6cc63571a1bf757063b5156fea4e556facfe2568b41f1565a86705601bdda55fa053855976a985543975355301bd1551a2cc8550dcb4155013f1054c5176a54bf0167549c52a6546bedb7545da67353fc0a9e53ef94bb53e03f8e5391dc56532edde452b15e9c
  | 6, 12 => 0x6d7f2ec06d6948f16d1ff08c6d028d016cb12b966c8b3fc36c7f5df86c2bb7bc6c2814d66b87e83f6b7e1d866b4f182c6af061096ac8e3b46a6db79b6a4c488c6a2d1a136a25979e6a11d4646951cd95688371916845ee996813567f68057d6967f5ea6e67c9371c67341cf76723d5526702bcac66f6b30566c42665664591666644341f661899756582b48b656601b465555db4654b4d8b643bcb12643589ab642e770c641b4c9463edc54f63ac2f12631131eb6303a84562a4cd4662830f656227612761eb1db96178f0be61709baf615f549860f49aa3609ef62f6082d8806060e7076031061260304aed600d712c5ff763025fe7a6fe5fdaed035f7f8cde
  | 6, 13 => 0x7c382e607c3404a97bbfda427b8c72607b86ccb67b84d4597b27a2c67a587f3879b0646179754e66796f9388793888c778c03e0b78a75d89784f62eb78490957782c931477cfa83177b46d7177748f8c77398d44773930c1772f8192772912e676dbe08576d5acb676bf6a86767fc3f976244b0c75e6061675d5b2e975b076507599fbc27557fc17754fa2c6750e4da075082a0e74de1c8874bf80bf741c99e674126c667372dd2a7372472f7334067d72ff181372cddf6d71e1419571de728f716e3ff170cb5ef370b90b2970a2e6e4705c2019703c696a7026a4b670004ba36faa26046f7326526f56ed546ea190fe6e20cb9a6dec07e46de2f86b6d91828a
  | 6, 14 => 0x8f0dbfea8ead2ce58e4e38718e083f988dd408aa8da841ba8cbd35948cabd3df8c96f0138c48ea508c3ae6ca8c20a4b48c1199e38bf2c9538bacf8b48bac94fe8b59ae0e8b2281d78ae06f5b8ad335d18ab891e78a877a3289c74e6e8941445188c977e8887c49c48871b84f8838788b883566a187d7bb0e87ccb3d3879406e486ba0207863fd70986257356862489c3861ebf2b857f707a857e0638853d32d1852a45b884643010834f303a831acfd7821bf4bb81dcde95819395d9813314fa80a99e7a807321238006dffd7f720ac97f17c1d87e9f9c477e050aab7e0358067ddb7ec47d73d1577d6f54397d3cad547d3400937ca8a04f7c8db3627c38ad25
  | 6, 15 => 0x9cb109e29c4ed26d9c4036bc9c21b0549bc9df589bb6bfbc9b6022829b1999889b01eb149afa23059ae8cf1d9abf96e89abbc7df9a7229359a54438699b310ad99abb96b99a54ddc99897723993dc5af98fa57c198cbeb8798a08e68987de5c49839dcb09834cb9a9826461997de701c97d5ca06977ffea99765b7ad9750f7ba9736ad44972c1b90971a671d97082f2896f5d4fc96bc75a6968414389669057396610f80962f285e95f39a9f94277cc093fd392993b60d1d934bd77f932a2d0b93285cd1931108f492d79888929c020491e4b50b91cbcd6c91ae8f5e918814da916dcdb6915af28d9139d446904fc08c8f8bdb0c8f892aa18f6cddfe8f1fd73a
  | 6, 16 => 0xb6efb193b6c1fc75b544813bb4d85308b4931f91b4505e97b414406db3cc1514b23a2c93b1dab946b17b566eb141f21eb0a4ae9faf76c5faaf5a4ffbaf57cbadaf21df34aec1973dae4e019eae0eff95adb2c71cad675019ad4ada1aab75f4d8aaeb4a51aac3017aaa771343aa0a507ea9d85223a9c7166fa908725fa8db2695a8911eeaa848e060a7df44f9a76eef63a74d65bfa5dbd85ca589ca69a5751117a53653a0a4cc891ca4c243f4a47af742a46df044a411cccea35c6578a32ad070a1cb1bd4a1704155a16a22aba13f7e7fa11c1ce8a09c8d1ca09c47f5a0729a9ea0683253a03611d89ebf47b29e53da289d69bf6e9d4a5e299d2afe2e9ce595d4
  | 6, 17 => 0xe40ae089e3f4c537e3dbdd98e32e6471e27a0903e1dce846e0d349e1e09cc718dfe418d6df1b7ab2de5a7b44dd8f6551dd68125bdd38391bd98186fad91be42bd8faa5b2d8bda17ad6f034acd5a5ff1bd4183489d3d29e6ad325c8a0d2ef5d91d0cb164fd01fb6cccf78145bcf4cbd80ce603355cdbdb488cd942572cc04030dcba9b110cb8cd648cad95ab4cabf1ae0ca74f542c8bc95dac7cf64d1c6c4fec5c6c1625cc5a0ab27c520e417c4eb5f49c0e69745bf8e498ebe9c9c6ebdf138adbd75487cbd3900e2bca2d123bc865b24bc1ad123bc131122bbf5bbecbb4a227cbab75c44baa228f0ba37939aba05fa9ab9d5aae3b9b934e4b8e56409b87e5da4
  | 6, 18 => 0xfc2a3ab4fb0844e9fac7d75bfa8d29d3f7e613a2f79a094ef7534d6af73accbef6dc9948f5d95b89f51a4ecaf400f055f3f81f52f39b9a8ef34f8eabf02a72f9eb8d48c3e9ee8048e8ed94f4e8d00f99e79795afe75c232fe759eedce6471540e5e8686be5146a69e498422de42c1221
  | 7, 0 => 0x32acd744321432e1315a125c312b9b1430e710b82fda8cfa2f9f757d2f41e4922db05b7e2ca0dbd52ba0e59d29ce8d862835f8ce27f7ce2326e19bf926cd203e23941d5b212ac2e41f7033c91d13697a1bd883b61bb76bd81af698e819fcdcbd19e066be19898e1c18d1728818c9ab1717e3da9316cbddfb167dd838158fceae14de6d0414bc681a11722359115886ef11517b4b0fdb77810f49110e0f1082c50d8eb3d30d8a78630ca19b180bf0396e0bde243f0b101f820aea335409dfeacd09bd6021097b2278094cab3006fa6a960641460f062b20790628cfec0612cec7058fe465053fdb7b0514ee4f0352024a0345a2390301517902a510990144182d
  | 7, 1 => 0x86b488f8853d32d182035668819395d98151f4be7f841ff87ec1478a7cb1d1a97c8fff5c7c1ba1ea7bde9db27b86ccb6794e7baa74126c66704f9b9e6eef96c16e9aaffb6ce020e06ccdcd166c512b576a6fe8176779fa3d6631b1d6643bcb12604338f9603106125ad8f34959dec8c055d9e04754bf0167532edde451eabfb350d3c354502e92734ec423294d81105f4caa10e14b8a6aaa494c888f48f8b06447fb747d47e3055c4626621545e89c5641596a6a413b5f0540a89afb3ff40e363f42ac8c3eeadb903d6e2c573d1f024d3b388eb53afda520399bc3833815205b380f406737ba67653752c90a374878f8369b90633654b14c3587aec633214405
  | 7, 2 => 0xf7ce6880f71d06d6f34f8eabefb05c7bed329c60ea312f18e645f105df1b7ab2dd60eb97dbe19e49db303c9fda270f2ed8bda17ac5a0ab27ba05fa9ab98a0a69b83c4765b4931f91a848e060a50cf6aaa16a22ab9fb6d0a99da04c4f9c21b0549a099c7098fa57c198e7d3eb983672419774e46f966905739480ddad934b6f31915af28d8d9cd6c78a37eba789bd03a789202c7386e30040
  | 8, 0 => 0xe9475e4ddb303c9fd975ad84983672418151f4be7bde9db23f42ac8c3c08d0233b576e7914de6d040bf0396e058fe46505616d1d
  | 9, 0 => 0x3b576e79
  | _, _ => 0
def S31_dictB : Nat → Nat → Nat
  | 0, 0 => 0xf8f8f88800000000eeeee0e000000000ffffa8a800000000fc00fc0000000000e8e8c0c000000000ffff000000000000f8f8f8f800000000eee0ee80
  | 0, 1 => 0xe0e0e0e000000000cc88888800000000fcf0fc0000000000ccccc0c000000000a8a8a8a800000000f8f8888800000000ee00ee0000000000ff00ff00
  | 0, 2 => 0xfcfc000000000000c0c0c0c000000000fafafa0000000000ccc8c8c800000000fffafa0000000000ccc8ccc800000000a0a0a0a000000000eeeeee00
  | 0, 3 => 0xfefe000000000000fe00fe00000000008888888800000000ffaaff8000000000fcfcfcfc00000000eaeaeaea00000000ff88ff8800000000eee0eee0
  | 0, 4 => 0xffee000000000000ffff111100000000c3c3c3c300000000eeeee00000000000a8a8000000000000ffe0ffe000000000eeeeeeee00000000e888e888
  | 0, 5 => 0xf0f0000000000000aaaaaa0000000000fca8fca800000000aa80aa8000000000feaafc0000000000eac0eac000000000ffffe0e000000000ff000000
  | 0, 6 => 0x9999999900000000fca8fc8000000000aaaaaaaa00000000ffaaffaa00000000eaeaeac000000000fff0fff000000000f888f88800000000eeee0000
  | 0, 7 => 0xffffff0000000000c8c8c8c800000000ecec000000000000ec00ec0000000000ff00fc0000000000aaaaa8a800000000abababab00000000f0f0f0f0
  | 0, 8 => 0xcc00cc0000000000cc88cc8800000000fffff0f000000000fcfcfc0000000000eeeeaa0000000000cccccccc00000000fffff00000000000ccc0ccc0
  | 0, 9 => 0xffa0ffa000000000fac8fac800000000ecececec00000000f8f8f80000000000ccc0c0c000000000ffaaaaaa00000000c888c88800000000f0c0f0c0
  | 0, 10 => 0xececa0a000000000ecececa000000000e8e8e8a000000000a4a4a4a400000000fafac8c800000000cccc808000000000e8e8e8e800000000cc80cc80
  | 0, 11 => 0xfa00fa0000000000fffffa0000000000fffaff0000000000fffafffa00000000ccccc8c800000000eca0eca000000000ffffc8c800000000fafafafa
  | 0, 12 => 0xf0e0f0e000000000f000f00000000000aaa0aaa000000000ffaaf0a000000000f0f0f00000000000fcf8fcf800000000fffafafa00000000fffa0000
  | 0, 13 => 0xffaa000000000000f0f0f0a000000000cccccc8800000000aa00aa0000000000ff00ee0000000000f0f0e0e000000000cccc888800000000aaaa0000
  | 0, 14 => 0xcccccc0000000000ccccccc000000000aaaaaaa000000000ff00cc0000000000f0f0f0c000000000aaaaaa8800000000cccc000000000000aaaa8888
  | 0, 15 => 0xffff131300000000a5a5a5a500000000fbfbfbfb00000000ff01ff0100000000ff03ff0300000000f3f3f3f300000000ff11ff1100000000fefefefe
  | 1, 0 => 0xffff8888000000000e0e0e0e00000000efefefef00000000ff0cff0c00000000f4f4f4f400000000555555550000000066666666000000000f0f0f0f
  | 1, 1 => 0x3c3c3c3c00000000ffa8ff0000000000e0e000000000000057575757000000001f1f1f1f000000008989898900000000fce8fce800000000f0f08080
  | 1, 2 => 0xfefcfefc00000000ffffaaaa000000000000ffff0000000000ff00ff00000000fffcfffc00000000ffeeffee00000000111111110000000077777777
  | 1, 3 => 0xaaaaaa8000000000fff0ff80000000003f3f3f3f00000000fcfcfca800000000fcfcfdfd00000000fcfca8a800000000aaaa808000000000fff0ff00
  | 1, 4 => 0xaaabaaab00000000c0c0c3c3000000000303030300000000ffff030300000000ffff1010000000009898989800000000f1f1f1f100000000fcfcfcc0
  | 1, 5 => 0xf0a0f0a000000000ffffcccc000000003333333300000000fcfcfcff00000000eaeac0c000000000ffffeeee00000000f0f0f0e000000000ffff0003
  | 1, 6 => 0xf010f01000000000ff10ff1000000000aabbaabb00000000f0f0c0c000000000aa88aa8800000000bbbbbbbb00000000eeaaee0000000000cccfcccf
  | 1, 7 => 0xffff000100000000ffff010100000000fe10fe1000000000ffff020200000000abababaa00000000ffff111000000000ffffaa0200000000fff1fff1
  | 1, 8 => 0xeecceecc00000000ffa8ffa800000000ececcccc00000000f8f0f8f000000000c8c8888800000000e000e00000000000efef010100000000a9a9a9a9
  | 1, 9 => 0xc8c8c8c000000000c8c8c0c000000000aaaaabab00000000f0f0f0f100000000ff00ff1100000000ccccdddd00000000feeef00000000000fafaf0f0
  | 1, 10 => 0xfff0888000000000ffff808000000000ff80ff8000000000cccccc8000000000ffff000700000000aaa8aaa800000000aaaaa0a000000000b5b5b5b5
  | 1, 11 => 0xfc00f80000000000eeeeeaea00000000ececec0000000000ff13ff1300000000d3d3d3d300000000f0f0f0f700000000f0f0f08000000000ffc0ffc0
  | 1, 12 => 0xfae8fae800000000ffffa0a0000000005a5a5a5a00000000a8a8a8a000000000eeeeeeaa00000000e0e0e0a000000000eeeeeeea00000000fcfcf8f8
  | 1, 13 => 0xfafa000000000000fafafac800000000fafafbfb00000000fefafefa00000000c8c8c800000000000404040400000000a1a1a1a100000000fafafaa0
  | 1, 14 => 0xffc8ffc800000000fafafaff00000000ccccccc800000000ffff000500000000cccdcccd00000000a0a0a5a500000000fffffafa00000000ff00fa00
  | 1, 15 => 0xff00ff1300000000cccccccd00000000cccccdcd00000000ff00ff0400000000ff00ff0500000000aaaaafaf00000000ff05ff0500000000fcfcfcf0
  | 2, 0 => 0xfffff0a000000000cccc888000000000ff11ff1300000000f0f0a0a000000000ccc0888000000000ffccff8800000000eeeaeeea00000000ccccccdf
  | 2, 1 => 0xff88ff8000000000ffff111500000000fffffcfc00000000fffc000000000000fffff3f300000000ffaa332200000000ffff333300000000ccccc888
  | 2, 2 => 0xaaaaaaaf00000000f0f0f0ff00000000ffffc08000000000f8f8f8f0000000008888888000000000aaaaaaa800000000f0f0e0a000000000fcf0fcf0
  | 2, 3 => 0xff00aa0000000000f0e0f0a000000000fffffff000000000ff00f00000000000f0f0f0f400000000ff00ff0f00000000cccccccf00000000ff00ff55
  | 2, 4 => 0xf0e0f0c000000000aaaaaabb00000000f0f0f0f300000000ccccccff00000000ffffffcc00000000ffff003300000000f0f0e0c000000000ffffffaa
  | 2, 5 => 0x1010101000000005454545400000000c0c0c00000000000abababaf00000000ffffaa8800000000a8a8a88800000000abababbb00000000ffaaffa0
  | 2, 6 => 0x3030303000000000b3b3b3b3000000001313131300000000cdcdcdcd0000000037373737000000003232323200000000050505050000000007070707
  | 2, 7 => 0xf5f5f5f500000000afafafaf00000000cececece0000000050505050000000004444444400000000cfcfcfcf000000000c0c0c0c00000000dddddddd
  | 2, 8 => 0x7373737300000000c4c4c4c400000000313131310000000055555550000000005f5f5f5f0000000055555544000000000000fcfc0000000055555454
  | 2, 9 => 0xffffff5000000000ff0aff0a00000000cc40cc4000000000ffdcffdc00000000dcdcdcdc00000000f5f5f50000000000f5c4f5c400000000ff8cff8c
  | 2, 10 => 0x4040404000000000ffffaeae000000000b0b0b0b00000000dddddd0000000000ddddd0d0000000000d0d0d0d00000000aeaeaeae000000000a0a0a0a
  | 2, 11 => 0xeeaeeeae00000000eeee0e0e00000000ff55ff5500000000ffff0f0f0000000044444400000000000c0c080800000000ffffff4400000000ffff0c0c
  | 2, 12 => 0xcfcecfce0000000055554040000000008f8f8f8f00000000ff54ff5400000000fdfdfdfd00000000ffaa0f0a00000000ffcc0f0c00000000ffffcc0c
  | 2, 13 => 0xcfcfcfcc00000000afafafaa00000000ffff0f0c00000000afafaeae0000000000ee00ee000000000f0f0f0a000000000f0f0a0a00000000ffff5550
  | 2, 14 => 0x2020202000000000077007700000000ffffffc000000000f080f08000000000ffffc0c00000000000000f0f00000000fffffefe00000000ffffeaea
  | 2, 15 => 0xb1b1b1b1000000000000333300000000ff33ff3300000000ffccffcc00000000000f000f00000000000000ff00000000fffffffc0000000000001111
  | 3, 0 => 0xf0f0f3f3000000000033003300000000ffecffec00000000d1d1d1d1000000002e2e2e2e00000000babababa00000000b8b8b8b800000000fff8fff8
  | 3, 1 => 0xfffffffe0000000003030300000000001111101000000000ffffff03000000000000eeee00000000ffffabab00000000ffffcfcf0000000010101010
  | 3, 2 => 0xffffe00000000000ffffffa800000000001f001f00000000fefefe00000000000000fefe000000000000010100000000fffefffe00000000fffe0000
  | 3, 3 => 0xfefefcfc00000000faf0faf000000000fcccfccc000000000000555500000000ffffffe000000000fffcfcfc000000000011001100000000a800a800
  | 3, 4 => 0xf0f1f0f100000000f0f0f1f10000000000000011000000000000fffc000000000000030300000000ffffffee00000000fff0eee000000000ffffaa00
  | 3, 5 => 0xfcfccccc00000000fcfcf00000000000ffff001100000000feeefeee000000000003000300000000f0f3f0f300000000cccccfcf00000000ff00ff03
  | 3, 6 => 0xfefefef000000000eeeeeee0000000000000545400000000fcfdfcfd00000000ffffeee000000000111f111f0000000000fc00fc00000000fafaaaaa
  | 3, 7 => 0x77777700000000007770777000000000000000fc00000000eeeeeeff00000000fefefeee00000000fcfcfccc00000000fafafaaa00000000030303ff
  | 3, 8 => 0xffffff8000000000eaeaea0000000000fff8000000000000ffffffea000000000000070700000000fffff8f800000000ffeaffea00000000ff15ff15
  | 3, 9 => 0xaabfaabf000000000000007700000000ffffff8800000000ffffaa8000000000ff88f080000000008080808000000000007f007f0000000000007f7f
  | 3, 10 => 0xeaeaeaaa00000000f0f5f0f50000000088888f8f00000000eeeceeec00000000ffc0ff8000000000ffffecec000000008d8d8d8d00000000ff00ff3f
  | 3, 11 => 0xfffffffa000000000000050500000000ffff05050000000000005f5f00000000ffffffa000000000aaaaaaff00000000888888ff00000000eeeeeecc
  | 3, 12 => 0xffffffc800000000ffff3737000000003332333200000000fa32fa3200000000ff32ff3200000000fffffbfb000000003333323200000000f0f0f5f5
  | 3, 13 => 0xff04ff04000000000032003200000000fffaccc800000000fffffac80000000005370537000000000504050400000000ffffcdcd0000000000003737
  | 3, 14 => 0x40400000000ffffccc800000000ffccffc800000000333733370000000033333737000000000505050000000000ffffff0500000000cc04cc04
  | 3, 15 => 0xffff4c4c00000000000000fa00000000050505ff00000000fefefecc00000000fefefefa000000000000fffa00000000000000050000000000050005
  | 4, 0 => 0xffffb3b30000000000ec00ec00000000ff00ec0000000000ffffffec0000000000001313000000005f5f5f00000000005f4c5f4c000000004c4c4c4c
  | 4, 1 => 0xff00ff5f00000000004c004c00000000ccccdfdf000000000000005f00000000ffccff800000000033337f7f00000000ffa0cc800000000033203320
  | 4, 2 => 0xffeeffea00000000ffffccc000000000a0a0a0ff00000000ecececcc00000000a0a0b3b300000000fafaf8f800000000ffa0ff800000000020202020
  | 4, 3 => 0xfc00ec0000000000fffffcec000000001113111300000000000f555f00000000ffeefcec000000000000555000000000fffff0f500000000fff0aaa0
  | 4, 4 => 0x3333333000000000fffaffaa00000000eeeeecec00000000bbb3bbb3000000000055005f00000000ccccc08000000000ffffaaa000000000fcfcecec
  | 4, 5 => 0xffaaff88000000003333332200000000ffff332200000000bbbbbaba00000000fff3fff300000000fffffff300000000ffbaffba00000000bbb0bbb0
  | 4, 6 => 0xffccffcf00000000ffaacc8800000000ffccaa88000000000033557700000000fffaeeea000000000000333000000000ffffaabb00000000fffafff8
  | 4, 7 => 0x8880888000000000eeea00000000000011111515000000000000444400000000ffff333f00000000bbbfbbbf000000000055005500000000000f000c
  | 4, 8 => 0xc0c0c080000000003333333f000000003333337700000000ffff000f00000000ffeeffaa00000000ffffcc0000000000ffffcc880000000000330077
  | 4, 9 => 0xc000c00000000fffffaaa000000000000000c00000000ccccccdd00000000f0f0f0f5000000000000000f000000000000005500000000fcfcfcf8
  | 4, 10 => 0xb0b0b0b00000000033333300000000002222222200000000cc00cc440000000000000a0a00000000c0c0c4c400000000ffff004400000000aaaaaeae
  | 4, 11 => 0xaaaa222200000000f2f2f2f200000000ffffff3000000000ff30ff3000000000ff22ff2200000000f0f0303000000000a2a2a2a200000000f3f3f300
  | 4, 12 => 0xffeeffcc00000000ffaaff0000000000faeafaea00000000000f003f000000000507050700000000f3f3f33300000000f3f3f3f000000000ffffbbbb
  | 4, 13 => 0x303033300000000e0e0e0c000000000ffcc000000000000fffffccc000000000000003300000000ff00ff3300000000aaaabbbb0000000000002222
  | 4, 14 => 0xaaaaaaee00000000000000aa00000000c0c0c0cc00000000000000cc00000000bbbbbbff00000000888888000000000011111155000000000505050f
  | 4, 15 => 0x5544554400000000ff0fff0f00000000cc44cc4400000000f050f05000000000ffff555500000000ffff0a0a000000008c8c8c8c00000000d0d0d0d0
  | 5, 0 => 0xffddffdd000000000f0a0f0a00000000ffffafaf00000000d5d5d5d500000000ff50ff500000000008080808000000000f0f0f000000000055555050
  | 5, 1 => 0xa0a0a00000000000a0a0808000000000005f005f00000000000077770000000000003f3f00000000ffffff550000000055554444000000000f0c0f0c
  | 5, 2 => 0x337733770000000033333f3f00000000ffccf0c000000000fff0ccc000000000333330300000000033223322000000003330333000000000555f555f
  | 5, 3 => 0xffffff33000000000044004400000000000a000a00000000ffff0055000000000000505000000000aaafaaaf00000000ccddccdd00000000c080c080
  | 5, 4 => 0x333333ff000000000f0f0fff00000000fafafaf000000000002200220000000055557777
  | _, _ => 0
def S31_stateB : Nat → Nat → Nat → Nat
  | 2, 0, 0 => 0x5414044c1003c0e304c12044c0200400302806024c050100330340c02cc0801c063
  | 3, 0, 0 => 0xec170583a4008630486540243d03c1d4008671182e4020170940b4180660486540200a08406405c040583a407c0903c1d4008190041840102f0300b40083406c3340203003c49405c4811c0b40bc060241d400808144504
  | 3, 0, 1 => 0x114441003540204c030354020531481141281003c4240c8310843040980903c1d40a0631d87541ac6a1c47040f43c0581d40c0090580b40d04303c4240081c06c1a40a4080282140c0090f81140fc320300b40080400c0b4
  | 3, 0, 2 => 0x1d0731c47240082208420404c3816c354170131081140fc5c16c1141ac6a1a46841bc6e1b46c409c0903c1d4020170a80b4054380503541041b1000b41745816c114008150481140fc62030354020070303540082d0582c4
  | 3, 0, 3 => 0x82d0582e405c0405839416408160574190631082e406c4412c3541805f0481140e03002437400836058354014040582341785c04811407c1e03c1d40202403c1d404c581081140a01003c1d40084f1384d40082b0580b4
  | 3, 0, 4 => 0xf43c0f81140fc2103c0e4008081544240e02110c4640a0731dc7240f43c03c1d41cc7111c72405c040580b41841510811405c0903c1d4008081583e4008080f8544008581385a407c1e0f8114
  | 4, 0, 0 => 0xe0210c0461b140818c0c0d41d50fcd70e0420d54f102063108d15008320e0100754020202103cc350089e004420d54270202103c1d50fcf117042045402010380300b50980819c420d5402278380841d5008080e05b02d40202121108705008043204202d4920203003c1d5
  | 4, 0, 1 => 0x8fc0e0420d54020ac1b0583552b86b1a8710d54f104c38108355008081b8120d540206c042ac3550081b010ce0d54022f4381083554811f0e06d1a1402020010181d50080803c420e54000080802c8f42580818c760d54040e0210c01d5290040e04202d445020630841d5
  | 4, 0, 2 => 0x114f00bc5b0d5402010161a00b5008040580b0754021700816c1152a0080e04202d4a802038108a754ac080e0771c9402370381341d50080825c1602d40202001030d150fc381a4400d54080840f1a4685098790e0420d5417010381080b5008080e056075402020581b4115
  | 4, 0, 3 => 0x8040e04233543b05c381080b50003003c1d2510020203816cfa500808068423414000080903c904000020207e2b50280400f10835500832130420d54020200c0f8115008091440f0754190203003c1d5008083780f0754ae0240f1c4355008341cc420b94020d0381dc725
  | 4, 0, 4 => 0x80806c0f2cd42702067108b35020150e05b0d54020c8071083550201f1603e045402380df05835500002020380dd002020381092c5008081605610947f020381080b525838084b110940202058108545008b6284420d54020d0381d82e50204d0f40f0754a4020420580b5
  | 4, 0, 5 => 0x8210f00f0754080c00f108b3500026020380dd0080c00f0f83550003d0f0160d503f0210416c355184150e0420d54020201b298355020300680f07540206c4811c0b5008341b8420b94080900f1083550080846c420d54bc0103810835521c080e01007550b02063108355
  | 4, 0, 6 => 0x98cb0e0420d54021e40f108355008081cc421d54020ec38108cd500867084090755090c8631083550087b0e0420e5402408381003553c4084105b1a144521c08004215008080681204548702001030355488080e0421c94022486711cb353980202051109402020af0843e5
  | 4, 0, 7 => 0x2010250d50023c10416c3554340818c0c0d54020201a11811500808364421c94450d0631082e54742818c760d54081603d0f81150080820c3e0d5402020d91b43552f87c0e0420d541f0780f1083552580806c162654081e0170580b5008084786d0d54020205816c115
  | 4, 0, 8 => 0xa4020240f075402460381b435500832054420454022381b0580b5430080e040349417010380f835505c0416042045426020381080b5008790e0210dd43f190381082e5008080e0761d540202038464755008083b03e04540206c040583a5008d50e0d40d54261e40f108355
  | 4, 0, 9 => 0x808270160d5402020770580b5258340e0101094022e0b7108355008081b8421d547c05c3810835506c042d0710d543f2583403c425008741cc421c943f0205816c115008b103c420d5402020770f81150fc960e10110941701021058355008080282103d40213c631082e5
  | 4, 0, 10 => 0x424080e0421c9402020e21082e5098b60e0420d54f4020383cc3550080903c422c94020201b33c3550083b06c160e9402020583cc1150203d03c4202d40241438108355020170e0c702d402020381d9175008080e11945d402021161d83550080806c2502d4020200f1001d5
  | 4, 0, 11 => 0xfc080e01a1a543f0d0380846952b8080e1060d55200a06e1082e50080803c6d0d54450204405835502038304420d54a41ec1b0583551fc08160420454ae0080903c1d502038084300dd4023c05816c1150e0210c0090754000080803c3743d008160420454020206a0841d5
  | 4, 0, 12 => 0x2073108711c94a402038108cd51ec1b05c160d540224c040580b50087c0e02107540202067108b550080849c421c94020204c1081154751c0bc421d5402020581087e505c380244202d4020240f074ad50201b0c01602d4ae02058148115008081483e04540005c040d49d4
  | 4, 0, 13 => 0x808160423c94020c8631d835508830308420d54bf020381083550080806c160e5487020381d83550080818c761d5408110380303551142f084090754381343d0f01d5008081e84d07545c1805f10811500808374160d550d0ec2f030355008080040c02d4d6020381dc355
  | 4, 0, 14 => 0x8081cc6d0d5402020a90841d50209a0e0420b9417010580583551fcdc0e0420d54020781b0580b50980816042045408160ef16c115370380f4420d54020203e044ea51bc081b86d0d55231d0731c4355008931984034947f020381083550e0300240f0754020201b058755
  | 4, 0, 15 => 0x808134db0d54080e0771a42e5008f70e0770d54080c00f0748050204d0f43e0454d302038108355084300240f075487020380181d500808004880854080043003c1d500804144160d5402020380dc8150084f13842045402020424b4e45008081cc421c94c605c381086c5
  | 4, 1, 0 => 0x7c38084090754021e41b0583550e03d0f04202d4020207a1080b5008081605a0f940243c383784250092818c421d5402010383140b50201b268161a14021e01e03c1d505c0403c420d548702038030d153c4f0410421a14020240f074915020173104202d4050201b058685
  | 4, 1, 1 => 0x24d0c120470d5402020383507551149806c4202d4b91ec381083550085c17c120454020201b00c0b5008081087e39543f2583804835500808411080d544518c0c11c35500808284210dd402284210241d50080806c250d541f0781b0583550080826c160d54020206a328355
  | 4, 1, 2 => 0x809435255002020e010035505c041e8420d5402020631089f500808368420d55230e07111c72500808330420d543f0209a058355008080e0774a9402020070e02153c0ef0e05b0d540202038048d250087c0e0420e5402020382c00b500008108e525503f00862058355
  | 4, 1, 3 => 0xfc020e0403494580f43c1081150fc38109030d54450102f1080b5008341cc770d54021ec1b05839519c30024420d5417010160d4a55008081dc163914960080903c1d5008081082502d4960080803c4650c03c03c420d54020201b058725000020241d22d0080e0300601d5
  | 4, 1, 4 => 0xfc0803c690d54020201003c1d5000020e009205002360631dc35512838084101094024683810875500808450760d5402020383f83550fc4a0840f10940205c040580b5008040580b2315230a0381dc725008040580b08d4270d0671086c50080806c1629d4450206316c355
  | 4, 1, 5 => 0xa4080848d075400008080943940089219c090754960206a1082e5268040e0421a14020d063108755008081cc4244943f1151003035500808494421c94020207803c1d50080838ce20754f1020151081150087903c422c94aa1ac380c01d500832198761d5496008040580b5
  | 4, 1, 6 => 0x2e8080e0420d54020206a108725008cb1a8420d540805c470580b52a00806c160d54020206a1b4355008210240f075402020381d9125000081087e25503b05c381083a5008780783e0454020204e13411500002020812010020240f0749552b8081cc711c9515020381b4355
  | 4, 1, 7 => 0x808444690d5459020581c41150087c0e04202d40202038385135008040841602d4920e0300241d5000080e08125500202067108d25000300241d2010380f43c1081d5438080e0420d54e6020b410870505c0405835209487064381dc3550204d0f41607541f010381080b5
  | 4, 1, 8 => 0x5c04068160d54020205803c4650087b06c1602d43f0e00c100355008082b0160d54020201b0589f500002020252091070d0381082e50080803c422d54083240f108355008080e0f51d54020200f1d8355008083e03e0d5417010420580b5008080e0422ed402020381d8e45
  | 4, 1, 9 => 0x8081e03e0454021f058108115008081cc760d5402010580f8115008081b9080d540202038400355008ff0e0420d54020203810929500808224160d54280e0210401d50fc280840f075402020583501151f01f0e0420d5402020420f87e528430024420d54021600903c1d5
  | 4, 1, 10 => 0x8080e1241c94022602103c1d500858138470454021f0381083552907b0e0420e54260206a108355008840e0400d540202038108c05008210243e0454020206e1d83550080403c4202d402020383841d5008f00e0fd0d54021e4380841d50081b0100f0754380c0090581d5
  | 4, 1, 11 => 0xfd0a0e0420d5402020e7108115008080840f0394020e0850241d5008080e02128940202063350355008091340f07545d1603816c3552b8e6020581354e6008081343e5008f90e0120d54020211438c4251e017010160d547b05c3810839528c080e02107540202058108e95
  | 4, 1, 12 => 0x4c580e0420d54300240f0d41d5008083d8420454e6020151081150a05805442045402020583d411505c040e021075402020a0058355000170101602d000008081085440080803c1d219402020ee1081150fc5c0e05b0d54080f45110811500808458421d540202058134525
  | 4, 1, 13 => 0x2020e52b5002020ed1081150fc281cc421c9417010160d4ad500808284420e5402020380848a500808108eb045402020381dc9f5008081f442045402020731dc72500002020421f905e17038048355008083a04204540202048134b35008fb0e05b0d543f0a0381d8755
  | 4, 1, 14 => 0x7c1e0e03e0d541f078581081150080849442499402020380686d5
  | 5, 0, 0 => 0x2f8080e021108356008080e04202d9c62900806c38108396000020e0422096b55c4020e00910835600808284420d58860209705c381083565e402020381087560085c02038108d265f0080e030108b360080819c420d4ad6009610203810835600980020381080b6008328bc381083560080806c160d4d160080800421058356
  | 5, 0, 1 => 0x8080e0421c9866000021e438108355008080e06d91c356008080e0425fc356088080e0301083560fc450205810811606c040e030108356008086e838084356000080e1384ec9550007b0e0420d49550fc34190381083560fc020d0381087560080806c1a0580b60000203c4207494500808920381083560097c96c38108356
  | 5, 0, 2 => 0xa43020381183560080816042045dc62b8021e438108356000020206310875500038108352518b50001f078381083555f00806c170583560097c1e4381083560084d0f00f10835600002010381088c500002020440583550081b0b4381086c611402020581080b6008581383811c35605c040e0420d41d6000020841d200945
  | 5, 0, 3 => 0x20170e0420d4d26008081e8420d5376008320201b0f8356290080e0211083560098502038140356008080e01a108706008081083e045316008081e8420d41163180805c381080b6008081cc420d472648c021d073108356009af0e02102435600808284420d41d60087b0e0420d4116008080e0426043560080814c420d4116
  | 5, 0, 4 => 0x2354380d4ad500832538381083560fc96020380841d60080803c420d57a60fc020e0211183560080806c381083a6008d50e0420d5c960fc028bc38108726008082bc42048356008080e04d108b2664460020381083560e03d0f0420d41166800806c381080b600832020380601d60000805c381092e5008081b8421b4356
  | 5, 0, 5 => 0x8080e0422ca106008080e0420d55b60c80805c38100356008080e0420d64060097c020381341d6020170e0420d5b16248270200f1083565f23502038108686008080e0420d5b26008080e0420d5f9600a26020af108356000080e0420d5fa5009d0020381083560207807c0f1083560201b05c381083964340202038108726
  | 5, 0, 6 => 0x25802020380483560fc02064381082e6008081603838c42600838084090581d6000261e438108355258021ac6a10835600017010381080b5000380c0420d56b5008080e0760d411600008058352949550201b05c160d4ad65f0080e0421c4726008790e0420d4ad643402020386a4356008080e0420d63469440202038108356
  | 5, 0, 7 => 0x8dc02038108356008080e04202d86671c02020381083563c402020381d83560080816038048116098081e0381083560080806c42094356020380c0181083563c4f03bc381083561706002038108656008080680f1081d60080869c381083560fc02600381083560fc020201b0580b60fc02020381b42e61140818c420d4826
  | 5, 0, 8 => 0x8081081602ca560fc0217038048356008080e04d074ad6008080e04276a76600808978420d537600879284420d49165cc9602038108996424020200f1083560083218c420d4ad60080803c420f8356008080e0422d4116008d80e04605835600008134160d4955020380843007494600002020420e88055c402020380841d6
  | 5, 0, 9 => 0x8080e0420d670600026020381088251142602038108356114020203810912600002020381087e52a8260203810835648d090203810835600808134420f81165c0020203810899600808268420583567100202038108356008080e04273c3560000202058108e55008080e0420d54060000218c421003550fd73020381dc356
  | 5, 0, 10 => 0x20207a209375008081604e108116020384063e10835643402020381080b60087b020381080b600a6702038108b36008080e0425b0356008081f438108116098080e0420d58b6258020240f108356474020207310835639802020581344265d496020381083561141b0102f108356008080e0422c8d160083211038108356
  | 5, 0, 11 => 0x87b0e0420d40b6008084fc4810835648c020200f108356008790e0b7108356000020210416c35500832020420f8116020170e04202c946008080e0420d60265cc080e0770583566cc020203810835600002020380d5e1500834020383784263c4020206e108356008080e05b0d59c6008080e0420d555600808134420580b6
  | 5, 0, 12 => 0x2020210f8115020170e0420d5ab6008340202103c1d60080803c420d5996000380841d25095590896020381a43560fc960e042118356000021e438208ad5008081e8420d40b6008080e0420d5d5600893021aa1083560fc020200f1081d60080806cb40843560fc020d0671083560097c0204d03c356008b8020a1108356
  | 5, 0, 13 => 0x8080e042948356000080e0422094150081b05c040583566b43402038108356008080e0b4108726008080e0210757265f26d0203810872600808004210581d6258023ec3810835600008160112b495500808160420457e6000020207d044ad5000020213d0d5395008080e0101081d600832020420580b6008080e0421d57b6
  | 5, 0, 14 => 0x8080e0420d56a647402020381d835647402020384643560080869c211083560081b010381080b6008080e18410835600002020210748b500002020420588c5008086742103c356009a8020381083560983808409108356008087584205835648c081cc421c4356008080e0420d5fe677c02020381d835600002020210580b5
  | 5, 0, 15 => 0x98502038108b360080806c160d4826008080e0210301d600002020424b8805008920201b05835625802021a6108356009850205810811600832020011003560080819c420d639600a170203810835600808161e010835600000008080e0374008d80e0421dc356098080e0420d4806000020224b108355008080e04202d396
  | 5, 1, 0 => 0x3c44502063108356008080e0420d5bd6480020206a10835600838084091a4356008081e8420441d6008080e0420e52f602067084301083565a0020203810835648c029a838108356614080e03d1083560fc021ec38108356020a10c0420d49160080800442030356008080e225030356008080e0420d6236000020202d058355
  | 5, 1, 1 => 0x8080e1340d4ea602017160380f8356008d8020011083565cc0206c040583560fc870d0381083560089301038108d26008080e13a1083960086b0e06a1083560000805c420580b50089302038108a76000020104202c805008d8020380841d60000232c381083552580206c04058356008080e0428b035677c020206e108356
  | 5, 1, 2 => 0x8081cc420d57a6008040e04202c82600002020420d4865434020203816c3560fcaa020381a43560fc0202015108116008080400f1083560080819c420d49160087b0e0420583565d402020381dc3560fc02020384643560085c020383d43562b80232c38108356008086e8381dc356474020206e108356008080e0420d5fd6
  | 5, 1, 3 => 0x98080e0420d588648c96020381dc3560080816051108116008080e1740841d600017010380583552a86b0e030108356008fb0e0420d5de6008080e06d0d4ad60201b6b838108356008080e0420d6036008080840f3081d6008080e0421d64a6008080e0100d41d60080803c420d56b62ba2102038108356008080e0420d5f26
  | 5, 1, 4 => 0x20e0420e89450080867c381080b60fc0216038048356000020205816c115000021e40f108355008080e076058356008080e0428a0356008080e0421c8ad6008080057410835629002020381083960fc020e0771183560083218c420d42e69b002020731083560fc0208838108356000021ec38108395008080e101048356
  | 5, 1, 5 => 0x808524381083560fc020204d058356290080e04202ca56008080e0420d5ee62b802020381347060080838ce21083562f808160381083560fc450c81b10835609c080e0420d5996008080e0e31dc1d600808160420459c60097d0e0420d6566008040e0421c40b60083b06c381080b6008790e0422c835600a2902038108356
  | 5, 1, 6 => 0x8080e042888356115a002038108d16000020204d03c1d5008080e04240c356008790e0420d4916009cb02038108356008083b8381083560097c02038108a76008080e1b61083560000806842044955008080e0420d5c360085c020580481160000202038108a7576c020206e108356008080e0420d6016008081e00f108356
  | 5, 1, 7 => 0x805c160d40b52900816038108356180080e0420483564341701038108356008080e0760d57a60080806c420f8116008080e0420d55a6114020201b100356000020200f1088250085c020380841d6000020240f0d4ad57c40202038108356008081603808469600a3002038108356008080e0420d63860083402038108396
  | 5, 1, 8 => 0x80806d9e1080b60086b1a821108356008080e10110a3f6000080e0424b8955008080e0420d6156008340200f118356008080e04245e4a6000020203808481547402470381087567a402020381083560080803c421a43568640202038108356008080e0630841d600002020160e4a55008080e0215941d6008d80e042118356
  | 5, 1, 9 => 0x81083522c955008080e04202cad648c020207310835600002020831093c5938020206e10835600002020381d875500027020671083550080806c420580b60a4080848d108356008080e0420d5ce60087b06c7a108356008080e0421b42e6008080e02104835600808364420d41d60fc020e018108356020170e04202ca56
  | 5, 1, 10 => 0x20170e04d1080b6000021a8091083550099102038048356000040e04202c955008780e0210241d60097c0201b03c356008b802038108356008080e021075306434020ec380303560097c0e04214035609d7c02067108356020170840f108356008080e15f108356008d8020380483560fc960d0381082e60201b05c380580b6
  | 5, 1, 11 => 0x980020381086567fc0202038108356009a102038108356008080040f1083560084a0202103c42607c1b0103810835624d0c0201b058356008080e042950356008080e0420d58d6008780781b058356114024a0381086c6008080e02103c1d60201b05c47058356008081b8420d57a6008080e042940356098790e0420d4916
  | 5, 1, 12 => 0x85c02038048656008081e01b0580b6008080e0429a6686008080e0420d5d965f0080c00f1083562b8020221210811600a2087c381083560083218c420d57b6008040e0420e43560087b06c160d4a5600808188af10835600002020380686950216305c381083562a8020e0210241d6008040e04202c116008080e00c118356
  | 5, 1, 13 => 0x80e04202d41548c02020381d8356008080e0511083568b402020381083560fc020d0381b4356008080e0b00d64f6020380c0420d48660080820c420d557678802020381083560fc02020f8058356434020205810811647402020631d8356008080e0210d4376008925f06711c35600832020387501d6000020213a209395
  | 5, 1, 14 => 0x203003c420d4ad600a1b0203810835628c080e0420d4916114080e0101083560097c0203816c35624d0c0c8661083560fc020d0381087260204d0f4420583560fc450200f10835600832020011081160080806c3e0d411600892020670841d600808160383d43560fe440c83810835600962020381083565e40202038108726
  | 5, 1, 15 => 0x80903c1d4000020d0380b8ad548045020381082e648002020a9108356008081f4a11083560085c02038048356009b00e02102442606c380c0091083560083206401108356008010e0210241d60a05805438108356008080e0211dc1d60000202042045305008080e06d0d42e600832064380841d6000080e0420d5c85
  | 5, 2, 0 => 0x8080e04202d2e61140202110030356480020d06e1086c6008080e06d0d639648c020206e10835600000008080d48f41140818c420d57a6008080e0420583a6008380240f1081d643402020b41083a600038084300241d52a09302038108356000020206a0841d5008080840f074956474020201b058356000a401038108355
  | 5, 2, 1 => 0x74802020381341d6008080e03e0d5396008d50e042118356114020c8081080b6008080e05b0d4ad68c402020381083560081b010380f8356008081e00f1081d63c402020383f43560081b010581081160097d0201b0583560083808409074806008080e0429d435609c3402038118356008080e0210757860097c0840f11c356
  | 5, 2, 2 => 0x80818842058356000081083e044955114020200f1081d60fc020d0380684262a8020200f1081d60081b0102105835600002020380dc9155e402020381080b600030024420d4805008080e0428903560fc450c8420d4116000020e00907491511402020010841d60080806c010580b6008080040c0d41d6008083d838108356
  | 5, 2, 3 => 0xe030024420d48260fc080e0420d5696008081a8420d482600002020380d5f35008080e24c0d6496008080e1191083560083246838108356008920206a10835600002020380d6455688020206710835648096020381b468600002020581087e5008080e0425343560fc020201a1081166b4080e02110835642ca402038108356
  | 5, 2, 4 => 0x2b8020e04d0f03560080852838108356008087626e10835600838084091087060003f0203816c355008083b0380483560000202073108825008080e0420d54760097c020a1108356008080e0420d646600834020389303560094c02038108356008080e0420d5f76008081f4581081160080806c380300b600002020a1108355
  | 5, 2, 5 => 0x8380240f0d41d6008080040f1081d648c45020631083562580202067108356008080e00f11835605c040e0420d4ad606c170104205835600808440580f835681c02020381083563c402020420f8116000020213f4f0ad587802020381083566450c020381083560fc020880f1083562900806c381080b600832020011080b6
  | 5, 2, 6 => 0x20201b05839502038084301080b6008080e0422c80b6008210240f1081d60080806d38058356008080e0760d4656008080e01a108b26008792843810835600808284420d4ad6000020200f1080b5008341e438108356008080e021075766000021ec381088258ec0202038108356114021ec38108356000081604250c955
  | 5, 2, 7 => 0x8080e0213283560080806c38058d26258080840f1086860000202042230805000080843007480500002020383cc355480020206e1082e60000803c352b495521c02020010e02160080898438108356020380c0420d52f600002020380e4ad50097d0e0420d42e6008081e00f0d41d6008080e067108b367980202038108356
  | 5, 2, 8 => 0x8920206711835676c02020381082e6008080e0420d5b56008080e04202c91600002020381d882548c02020381083a6008040e0420580b60d06f020381b4356008080e0511081d600002020380d62752b8e602038148356008080e0420d5a560fc960e0421003560080806c160d57a6008080e0210dc1d61155802038108356
  | 5, 2, 9 => 0x258020210406842600002020381d4ad500808054420d4116008081083e04533673402020381b43560fc020c8380841d643402020381091260000206c040d49d5000020201d2448050fc0253838108356000023c03816c3550083405438108356009850200f1083560080806c01108116008080e0420d5526000f402038108355
  | 5, 2, 10 => 0x258080e1041082e624c0805c38108d26008081603804835600808068420f81167340202038108726008343e438108356008080e0690d63c60080806c161a00b6008080e0731dc356008080e0d40d41160080899438108b360080806c1602c1d6008080e0e310a72656402020381083560007f02038108355008081e8380841d6
  | 5, 2, 11 => 0xe030024420d4116730d8020381083565cc8702038108356630a402038108356000020206e108825008080e021108396000ae020381483550087b0e0420d48062a8020206e1083560fce6020581081160080818c420b8116008080e0420d58360080816042044ad60080806c3e05835600002020b41083a5008081f47a108116
  | 5, 2, 12 => 0x4803f0a0381b4356008081f4381083565b4020203810835690434020381c43560d236020381c43560097d0e04810835600a3302038108356008081b8421a4356009640203810835600002020a1208ad5008080e0214f81d6008080e04202d7b6008080840903c1d6008080e0420d59562b802020b41083a6000020204d058825
  | 5, 2, 13 => 0x80806c384d0356008086d0381083567d80202038108356008790e0214e035648c020201b058356008080e0420d5426008081440f108356008083e042058356008081f44295c356008080e0760d4806008580240f108356008080e0420d663665c080840f108356480023603810835600808388421dc356000080c00f0d41d5
  | 5, 2, 14 => 0xfc0202125108356601c502038108356008080e20d1083560097c02073108726000d60e0420d49452b80202053108116008080e0121183560fc02020420f8116000020e04d0f01d50000202073108725008081345110811600002020531081155c0020201b058356008080e042100d260003f860381083555c0020201a108116
  | 5, 2, 15 => 0x2f00806c3810835600045020631088252900806c38058356008080e04d030356008080e0420d60a62b838084091c43560fc020203875c426008fb1603810835600a43020381b4356008080e0de0301d6008081cc420d41d618032020381086560081e0e0420d52f600808698420d5786008080e1bc108356008340e0420582c6
  | 5, 3, 0 => 0x87b0e0420d41d600002020670d4ad5008080e06d0d6496008081e0381083a6008080e04202d2f6258020210416c356000080e0420d5a450fc280840f108356008340e0421dc2e6008340224b10835600808134420581d611402470381087560fc020c83804835600a37020381083560080806c160d4b360082219821108356
  | 5, 3, 1 => 0x2b922020381083560081b01058058356008080e0423ac356434450202f1083a668802020381b43560000202042044ea52a802020381083a60003808430074945008081602103c1d6008080e1c61083560000202038109405008080e0420d61a60a03808410108356008080e0060d41d60080806c160d49060fc960c863108356
  | 5, 3, 2 => 0x8080e0420d61d64800202038109da64743f0a03810875600808284420d48660fc0202038350356000020207a0d537500808160470f81160097c02038109126008080e063108756008080e0760d41d60080898838108356008080e0400d4d260080806c510580b6688020203810872600808284422c8356008086b067108356
  | 5, 3, 3 => 0x9910206710835648002020383d4356008081b8420d41d6008081e01b058356008080e14b0d53b6008086dc38108356020170e04202d986000021e4380d4ad5008084fc63108356008080e00c100356434020200f1083560fc87020380841d6008080e0428e835600808284420d4916000020207a1080b576c0202038350356
  | 5, 3, 4 => 0x97c0200f108b36000020201b058825008080e0429dc356000020201602ca5500002020421f9315008081e84202cad6008081440f1081d6008080e02107531600838024420d48b670802020381083a6008080e0427c0356000020200f108b3500808160422c81160fcd602038108356000020201b094355008080e0420d60c6
  | 5, 3, 5 => 0x8790e02110835648c020212510835600832020384041d6000020202124080500878010381080b6008081604204491600832020383d43560fcf10d038108356008080e0690d53b6008340e0421182e6008380bc210241d6000020200f108905008080e0b00d41d6020170e0421b00b6000020204d0f81150080806cc41080b6
  | 5, 3, 6 => 0x80806c010583565cc02020381080b6000020e0420d60650080803c420d59560089e0e0420d41d6008080e0421dc756008080e10416c35607c1e0e02110835616402020581081160099a020381080b6008080a02103c1d6008080e021074a56170600d0381086c6008080e0420d52e6008080e0fd108356008080e0420d5666
  | 5, 3, 7 => 0x8080e0420d632600002360381dc35500a0f0203810835648cae020731c4356008080e0210748b6098790e021108356008080e0210580b60000202042045315008080e0e31b435600808160381083960081b084090583560fc454a038108356434020201b0580b61140818c420d41d60083218c21108356000081080b200955
  | 5, 3, 8 => 0xfc0297038108356008080e0120d5316008080e00c3441d6008300240f10835611402020383f4356008080e0420d5b8621c020202103c1d6008d80d0af1083565e40202038109126114870203803035600804004381080b6008081e8422c81162b8e6020381343560095d0201b0583560080892c3810835648ce602038108356
  | 5, 3, 9 => 0x4340202073108356008081e0420f8116000080e021240955008083b438108356008080e0420d60865c40207838108356009a80e0420d5a3647402468381083562b8e6020b41083560fce60206310835600002020160d53550080819c211081d609d7c02038108b360094802038108356008040e04202c806000352b480250955
  | 5, 3, 10 => 0x83808409108b260fc965f43810835600002010381083950080806c160d41d63c402021e0108356980020203810a5f65c402020381080b600808790381083564800202038048356000025f4380d65650fc02020a9108356008080e0423ea5360085c0543810835600808160420452f600002020381c8ad5008080e0420e97e6
  | 5, 3, 11 => 0x8790e0211081d6008081a4160d4116008080e0423503560082b06c3810835600834020a1108356008080e0760d6466008220200f1081d60fc320e0711003560080806c7a4e835600002020352b4865434021ec381083560fc02020381dc72624d0c02038108d260085c3e4381083560fc080e0421a42e60fc023dc38108356
  | 5, 3, 12 => 0x381080b250955000020203802cad5008040e04202c1d6009e302038108356000020201b0580b500002020381b42e5180080e0420d5f8643402020381d83562580274c38108356008080e0211b4356000020200f1a43550000236038118355008080e04d14835600808084c503c3560fc020c8381087561e01f01038108356
  | 5, 3, 13 => 0x80806c1602cad600879020380841d61e0380c0091083560fc020c916108356008081e0160d40b60080806c380841d600808650381083562b8028bc381086c6000020200f208ad5008080e05b0d5de6434020ecb4108356008081e03e0d41160080903c420d48b60080806c160d57e60097c0201b0580b6008084fc7a108356
  | 5, 3, 14 => 0x80816134108116008080e0420d5d160081b010160d4a560fc020206e1082e6000380c009108825000020200f1081d58a80202038108356008080e0420d60e6008080e0420d67162a8020206a108356008082bc420f8356008081ea5a1083563c4960203816c686008080e0420d6646008f71603811c3565800202038108356
  | 5, 3, 15 => 0x258023c03816c35600a0b02038108356008080840f0748b6008080e0631087260089806c381080b60087c1e0381083562f80202038108356008080e0631b43560fc020d00f108356008080844d03c1d607c1e160381083560fc020e101108356008080e0420d66f60097c0200f1081d600808284214e0356008080e0420d52f6
  | 5, 4, 0 => 0x434450206310835671cd602038108356008080e0850841d6008080e0420d6136008080e04276811655802020381083560080803c42074ad6008320202103c1d6008080e06a0841d673402020d9108356000080e0b29549550080806c5105835648c02020a91083564255c020381083560fc02170581081160080820c38108356
  | 5, 4, 1 => 0x85c020381080b600808284381083561ec170e0420d4a56000020201510811500808160381087e600002020384643550080803c422c8356008081603810951600002020620583550e030024420d48060000202025058355000021e438074915000380f43c108355000020207803c1d548c02020381dc726008d85f438108356
  | 5, 4, 2 => 0x20170e0661080b600002020120d48050fcf11703810835600017010380d4ad597402020381083560fc870c8381083560080803c420d4916008087ec3810835600002020160d4a55008080e1671083560081e160380f83560080816042045de6008080e13a1a43560080806cb41080b60fc02020381092a6008080e021109826
  | 5, 4, 3 => 0x80806c380583965c40202058108116008080e1240d6746008080e134108356008080e0421ca6b6008080e0421dc726000020840903c1d5624a402038108356008080e15e1083560fc0217038108656008080e04202d306008087500f10835600808160210f8116008080e04d0753560081b0240f108356008080e06d1dc356
  | 5, 4, 4 => 0x8920240f108356098020e00910835600808160381b435624d0c5f03811c35677c02020383d4356008080e0210dc9160e030024420d41d6008081b8420d4ad6008080e042545506008340206e1b43568589602038108356008080e02107537600002020421f811500002020381094250090a02038108356008080e0120d4826
  | 5, 4, 5 => 0x808144420f81160081e0840f1083560085c0203816c356008080e0420d5eb60080806c2103c1d60fc02021b91081160fc020d0731083565cc02020381089f6008080e0421dc0b6008080e0b41083a600058108112509550000202058044ad50080828421108356008d50e0421403560fc020e046058356008081e0384d0356
  | 5, 4, 6 => 0x48c3f0a03810872600808004af1083560000202038100d25008080e00c0f835600a0902038108356000080e0120d49550080816042030116008080e0e11d8356008080840f1080b600002020f80583550fc02020383d4356008080e12405835611402190381086c6008086e4381082e6008080e04249835643402010381080b6
  | 5, 4, 7 => 0x20204209435500008208ad200955000020e0352b56b5628a4020381083560097c99838108b360fc020d0381d83564740202001108356008080e0120d4116008080e0210f835647402020380841d60097c020381083a60080806c470580b6000080e0420d593500002020384e0b250080806c385183560fc0202038850356
  | 5, 4, 8 => 0xfc020e04204835600808160af0844260080800442058356008080e0420d5ea6008080e0dd1083560080816042045326008082840f1083560097c0201a108116008080e0420d5c96008080e0421180b6008080e0420d59260000202042045335008080e0420d5e86000020204d0581d5008080e0770d67460fe2102038108756
  | 5, 4, 9 => 0x20203810944521c02020381b43560080806c160d53b60080806c160d4ad600808160424d8116000080840f074955008086ec381083563c4023ec381083560080806842044ad677c0202038048356008080e01a04835648c020203849035600808284211081d6008080e04202d356008080e0770441d6008080e06e1b4356
  | 5, 4, 10 => 0x806c160d5415008083b0380f8356008080e0420e48260c80806c17058356008080e01a1183564806f020381b4356480020c863108356008080e1381dc356008080e00f108b36000020207a02cad500002020420e48050080806c38108756008080e0420e9a36008080e0422ca5960fc028ac38108356008080e154108356
  | 5, 4, 11 => 0x80806c160d52e60087b0e13a108356008080e0420d5326008080e0770f83560fc870643810835600808160421dc116008080e0120583562b8e60205810811639802020420f811600832020381341d600002020382409150080806c160d577605c04160381083560080896038108356008080e085108396008080e02152c356
  | 5, 4, 12 => 0x808160383cc356290021ec38108356020210f40f1083560201b05c381083a60097c020420f8116008080e0e30d41d6008080e0424d83560081b010160d40b6008080840f0f835600808450421dc3565e4020201b05835600002020420f8115000084fc424f0955000020200f1093b5008080e0420d63d6008080e0423d4356
  | 5, 4, 13 => 0x9c0020381083563980202038350356008081083e044ad6480020224b108356008f01603816c356008080e0420e41160080816042048116008080e16f10835670802020380303560097c02125108356008080e0420d5306008080e15310835600002020112b5315000080e0420e49550fc02020e21083560000202125108355
  | 5, 4, 14 => 0x258021ec38108356008080e0120d5f460098502038108d26000021e4380841d500002020383503550080818c77058356008080e04202d316008080e1010d41d65d40202063108356008080e0420d5be6000020213f1093e5008084040f1083560080816042148116008080e0210401d60d01b05c381086c600002020780f8115
  | 5, 4, 15 => 0xfc4513c38108356008080e0422c82e62b8d6020381083561fc080e0420d53560080806c160d57b63597c0203810835648002020381080b60080801c38108356008080840f10835606c17010381080b6020380f4420d53560080806d871083560080806c381341d60080816042045356008080e04233c356008080e0420d61c6
  | 5, 5, 0 => 0x8080e0420d4376008081e038048356008080e0429cc356008080e0427681d60001701042058355020583bc3816c3560fc0202038108396008080e03e0d4ea600838024420d58860080816042044ea62b802844381083564740202038108756358080e0420d4ad6098080e0420d5786000021f0381083550000202038108815
  | 5, 5, 1 => 0x20581343d1081160080806c38108726008081604d0f8116645900203810835600808160421f931679c02020381083560080806c381b4356008080e0420d5e560c8080c00f10835665802020381080b60fc02020387601d60080806c2d058356008080e0420d53560080806c160d52f6000020200f074ad50000218c420d57b5
  | 5, 5, 2 => 0x8080e0420d5bf6008080e0420d64d6008fb0203810835600002020381dc725008080e0420d4ea60080806c7a108396009ef02038108356008086e43808442606c17010380583561706002038048356000020202107486505c040e0420d4a560fc0202038109176009c1020380483560fc080e04214835616402020420f8116
  | 5, 5, 3 => 0x1fc080e04d1083560fc02020440583567740202058108116008080e0420d58e60085c17c38048356008080e04d0f83564800202058108116008081340f1080b60000000808108e54000020204250d315008080e0420d62e600808120422cc1160080806c160e4a56008081604204531663c0202038108356000020201b02c9d5
  | 5, 5, 4 => 0x8080e0e31082e6000020201a044ad5008081600f1081d647402020381b4356008080e056108356008087f038108356000020205110811506c170103810835666c0202038108356008081e0381083967b002020381083560080803c422c891648c0202038134356008080840f0748066300202038108356014020201b0580b6
  | 5, 5, 5 => 0x8081601510811600822020380841d63c4021700810811647402020381080b6008080e0421d480611402020380303a65d4020201b05835600892020a110835600002020352b48b5480020206e1b4356008080e0420e48065cc02020420580b6008080e0fd0d5de674802814381083560087c0e0420d52f64740202038108726
  | 5, 5, 6 => 0x20205850cad50080806c210581d60080806c381091260080818c420d4756000020207d10811500000008081087e4008080e0420d5456008080e021108b26000020203e044ad51e01f078381083560fc02020381d87560fce613c3810835600808160421f8116008080e0420e41d600002020383d4355009f50203816c356
  | 5, 5, 7 => 0x9ed020381083560000005c0405835477c020205810811600808160420453360080806c1602ca560080820c42058356008080e0420d47e62b8080e0520d411600878078380f8356008780785810811600808084420580b61fc080e0420d411605c040e0420d40b60080806c7a1080b6008081f442044ad6008080e0425b8356
  | 5, 5, 8 => 0x808160420457a6008080e0421c880681002020381083560e04d0f43c108356008080e06d0d4806008080e0420d53360080806c7a0583560090f0e0420303563c4023c05810811676c02020581081160fd095f43810835600002020381b482500002020380d43750097d02058108116000422088025095500002020822b4805
  | 5, 5, 9 => 0x808004420453060097c020380d6006008081613f1093e60fc02020381089f6008080e0420d5f36008081e0580f81160097c0205813411648c020205810811653c020203810835600002020420f9435008080e0770d5ca600008108114c495500808160420f81160fc0202073108726008080e02107491600808494420d66b6
  | 5, 5, 10 => 0x808284380841d6008081e0380f8356008081e05810811648c0202073108726
  | 6, 0, 0 => 0x2020382d0422098000081b10835200946008080e101108400d5c020c8080e04203035700834020381086d0d5c3f008080e0420d4917014020201b0e04202dcaa008080e0b410835725802248080e0420d5c020203810835240ad74740202038108355edc00020580e0422089560fc02020440e0420d5c00008080e035344ad600120008080e0420b9802020380844d108357
  | 6, 0, 1 => 0x20203852c420d5800020420d482200956008080e0420d53c2b5c000000806c1705835500000008790e0420d5400008340203804835625802020381a8420d5c0202038108350b97a75cc020203810835209c0202038084420d48b70000202038100352b58080e0210c042058357008080e042058b20d5c00008081093e208806000e6008080e0422098020213f0e0420d4807
  | 6, 0, 2 => 0xa1496008080e0420d5c00008081e0381083560083402038108357e1c4500a95020381083573c40202038410420d5c02170080e0420d531700002020582bc420d5800008384e8420d4946008080840f10835251c0806c170e0420583570081b0103810835201d58008080e0420d539700a2b0207a0e0420d5c0202038108354f13b7008080e0420d4d15c9c00008080e042209576
  | 6, 0, 3 => 0x83218c420d5400008080e04220a7f6009910c8080e0420d5c0000838410420d49460080816038108353a9cae008080e0420d4657008080e0420d41d619c00008081e8420d53760097c020780e0420d5c3f2580806c38108357008080e04205835245c00008081e8420d41160fc020203810835729cae008080e0421c06c700a830203810835209c020c8080e0420d69d7
  | 6, 0, 4 => 0x97c02038108690d5d0d008080e0420d41d700002020352b4804e5a4100834020381083575e523008080e0420d5c0224c080e0420d480721c02020580e0420d5c02020384e0420d49172a8025f0080e0420d5c020201b160381080b72580202104108160d5c00008080e0422089d6008080e0420d4705f9c0000002020381341d5000020201b0e0420e9802020381080c0d4d17
  | 6, 0, 5 => 0x8081e8420d4ad4ddc0202038108160d57b748002170080e0420d5c020207a10835044ad70083202038108356adc00008080e090208ad60085c0c8080e042195c9600a7e020381083570003f2580810835201802020780e0420d4ad75c4020201b0e0420d5c0202038084421003570083402038108354ddd230fc020d038108357008080e0420d4652b5c020207806c42058357
  | 6, 0, 6 => 0xfc02020381082e075c45008080e0420d53b70000202038108822b583f258080e0420d4827a700202038108358e5d23008080e0420d42e700002020382093c2b58000080806c420588267343f008080e0420d5d1d008080e0420d64a72a80202038108352b5c450080806c420583574240202038108b20d5c009f808108352009563c4020d0080e0420d5d20008080e063108357
  | 6, 0, 7 => 0x8080843003c420d5c000097d0e0420d586600158008080e0420d580017060020381083560003f0097d0e0352b5800020580e042044956398020203810835771c0000808108359e48060010d008080e04202d80000a5b020380d4ad60097c020010e0420d5c020d0080e0420d69e700002704080e0420d580202038108690d4ad700002020010e0420d5800008080e0422093b6
  | 6, 0, 8 => 0x80806c3810835349c00020420d41120095600002020381081d4f1845009280203810835716402020381083e0d5c002a802020381a43560097c5f43810835619c0202038108350753970001b0e0420d494255800008080e0212c8ad625802064080e0420d5cae0083808409108357000020201b0e0352b590d008080e0420d57e70081b01038108351a1c0202038108355ee4f7
  | 6, 0, 9 => 0x8320201b0e0400d5c005cc020e0420d49460000202038108357718020e021024420d4ad70003f008081cc420d580213c080e04d1083572b802574080e0420d5c000fc080e0421a43560fc02020384e8420d5cf10080816038108117008080e299108358e5c0202038108359548070080806c38108355c9c02020010e0420d4ad70fc020203810835929c000080806c381092e6
  | 6, 0, 10 => 0x8320203808442075c02020382d0420d41d7008080a01b0e04202dc001140202038208ad6008080e0420d53b201c020201b0e042030357000025f0080d4ad20180047402020381d8356008080e0420d4ad201ddf00834020381083570000206c040e04202d923008080e0481083570085c02038108400d5c020d0080e01a10835700000108352009425540000002020352b4805
  | 6, 0, 11 => 0x8080e06d0d543f008080e0424b43570087902038084420d5c0224d7c02048108357000381083520894255920008080e0421dc3570fc4502038108352b5c0000918020381083560095d02038108352b5c02020580e0420d531700002020352b655201800008080e035208ad60080806c38084420d5c00008930204810835600002248080e0352b58000080806c160d4826
  | 6, 0, 12 => 0x480020d0081b8420d5c3f0084f0e0420d41170004502038108355e980202038120420d4b370fc960203810835045c96008080e0af108357000025f0080e0421c980202038108352097270000202042030352018009ec020204220880600000008080e0421c9400008080e0422092e6000020203810a7d20989600834020380844270000202042208804c58023600806c38108357
  | 6, 0, 13 => 0x3f008340e042209800008d8020420d4806008080e04203035209c00008080e27c1088260fcf1258080e0420d5c00008080e0420d6886008080844d03c420d5c0000002020420d48653c4020203810835779c02020580e0420d4a57008080e0420d41d275c0000808084420d48065cc0202038068420d5d7911402020381083570003f008080e0760d5800008080e0420453b6
  | 6, 0, 14 => 0x20e00903c420d580202038108356729b70fc0236038108160d5c02020580e04d108357008080840f1083522dc96008080e04216c357258025f4080e0420d5c00008080e0822b48060027a008081083520180000808138381083560080806c38108356adc00008080e0420d692648002020580e0420d5c025f0080e0420d68876883f008080e0420d5c020c80816038108657
  | 6, 0, 15 => 0x8080e04202d4020203810835074ad7008320203808435075c87008080e0420d68c75c4f1008080e0420d5c020201b108160d41d7000020207803c420d58000095d02038208ad600991248080e0420d5c0202038214211083570003f008081b8420d58020c8080840f108357000029f8080e0352b58025f0081383810835700832020381c4400d5c000080810835045316
  | 6, 1, 0 => 0x97c02038108355f9c00114020200f108356000020213a108354e580202038108352b6927000020c808108822018005700202038108826000021e438108352458021700806c38108357000000201b058352554000097c020381080b600002020384e835295845008080e0420d6397000020e021024420758000080810816044826020780e0210c0420d5ddd0080816038108357
  | 6, 1, 1 => 0x80e0352b6552558000e0420d4112509560fc020d03810835201c00008080e0352b5376008080e0421dc359c9c00008080e035044ad63c496008f00e0420d5c02020f80e0421dc357008081e03810835245c0002038084301088260000202038108b2209845008080e0422c83570fc02020580e042045c020202103c8d1083570017c020380d4ad255800000020200f108825
  | 6, 1, 2 => 0x8080e0424f8354c5c020d0080e0420d697700a7e02038084420d5caa008080e0420d4917009855f0080e0420d5c020201b160380f835700002020381080b2b580048c0202073108356000020201b1081602d8000201b05c381088260201b05c38198420d5c000098502038108356248270d0080e0420d5c020203810846a603574800202038108460d5c0000819020380d4ad6
  | 6, 1, 3 => 0x2020380840f07580202038108350b88070080816038108400d5c028ac3202038108357008080e0420d482a01c020207a0e0420d4a57008080e0420d4115c9c0002042058352009564743f258080e0420d5c0000902020381083560000202038108822459230097c02073108357000f1008080e0352b5845008080e0420d4917000025f17d0e0420d58000085c020420d4806
  | 6, 1, 4 => 0x84f0201b0e0420d5c0000a6a02038108356008080e04203035045c3f114080e0420d42e70000202038074822b58020201b0e0211081d70000206c040e0160d58f1008080e0420d5727008080e04d108354d5c02170080e0420d48270003f1140818c420d58020d0080e0420f835700002020420d480a0589600808410661083570085c248080e0420d5c00008040e0420d4a56
  | 6, 1, 5 => 0x8080e0422c835201c00008080e0422097b6008080e021108354ddcf1008081603816c357a70020d0080e0420d5c45008080e0420d57b70097c5f438108352b5c960080878038108357008320203810835541cae00a6a02038108357000020e0420d4945c9800008080e021118356008080e0420d5313a9c00000080c00f108355008080e0429a4355f9c020d0080e0420d6867
  | 6, 1, 6 => 0x25802020381a4160d5c000080806c1a058356008080e0420d491201c0202038108160d68b7014020201b0e0420d5c020201b0e0421dc357008080e00f10835209c00000020203816c3550fc020203838c420d5c020203810835200867008920203803c420d5c020e021024420d4917000020e042030352518020c8081e8381083570000202038108355a58080e0210c0420d4807
  | 6, 1, 7 => 0x11d008080e0352b58020201b0e04202ca5700002a50080e0420d58000c8080e04220895600808160381c43e0d5c3f008340e0420d41d700808160381083e045c00008082c8352b4806008920203808442075c3f258080e04205835700002170080e0120d5800008080e03502cad60087807838084420d5c00008080e01a0d4ad60097c0203810835671d0d0081b01038108357
  | 6, 1, 8 => 0x4340224c080e0420d5c025f0080e0420d4707008320200110835075c0202038108352b59c70080806c3808435075c00008080e006108356008081e038108354bdc00008080e0420d696600002020421dc3520183f008320e0421003570080806c2103c420d5cae00a94020381083570083402038a64420d5c020201b2683810835700819020385d0420d5d20008080e06e108357
  | 6, 1, 9 => 0x8080e0af084420d5d0d008080e0b4108357000029f838108355ed80000808160380841d6000020201b1088220180000017010381083555c173008080e0420d5c0202038108770d4827000020213f0e0424f18969ec080e0420d59c7000020d00819c420d583f258080e0420d57a75c096008080e0420d5c020201b160381083570083202038108358fdc00170080e0420d4956
  | 6, 1, 10 => 0x8080e0420d4702b5c00008080e13a10882621c020c8080e0420d5c0202038108b20d41d7008320201b0e04202dc0000002020a110835500002020380441d2b58000080803c420d41d6008080e0420d491621c9600a18020381083570000202038108760d5802020380841a1083570085c0203810835045c45008080e0420d64a7570020203810835075c000fc020201b058356
  | 6, 1, 11 => 0x8080840f10835209c00008080e1041088260003f0203810835671800008086e438108356000080e00f1083525580000808160420d4806008920202103c420d5c0039802020581081160003f258320e0420d580000808108160d4a562a80202038410420d5c00008080e0420d63c63c402170080e0420d5c0202038109360d411700002020210d41d20191d008080e021108357
  | 6, 1, 12 => 0x80e0211081d255800008081344205835600892020580e0420d5c000087b020381083560000202038608352b583f008086e83810835700038108160d49425580202038108350749170000202038058352b5802248080e0210d41d70097d02038084420d5d0d0083b06c3810835700808160150e0420d5c000080820c38108826114020203810835a4dc000080806c381088c6
  | 6, 1, 13 => 0x5d40202038108160d5c0011402020381d8356000025f00816042045800008080e0352b57a600a875f0080e0420d5c02064080e0211081d70080806c3810835541c000000202058108115000080e0b20d4ad25583f008080e0420d676700834020780e0420d5c3f008080e077058357008080840f108710d5c00008080e1380d4ad60004f020381083525580224c3202038108d27
  | 6, 1, 14 => 0x2020420d48054180000808160380483560000202038108354e580000884020420d48062b8e60203810835045ddf0085c0203810835700002088080e0420d580202038084420583574340202038108350e9da22a802020381083570097c0213f0e0420d5c0000808108460d48060080806c7a0e0420d5c3f0083206c38108357008080e0420d41d5edc00008080e0b0108356
  | 6, 1, 15 => 0x80840f108352558025f0080e0422d43570080816038108357e1c00008084e8352b480600002021160e0420d583f008080e12410835700002020380f8352b5800008080e0422d43560000806c381088225591d008080e063108357008080e0423e8355c9c000080816042044ad6008080e04211835209c025f0080e0420d53970089202038108460d5c0202038108770d4117
  | 6, 2, 0 => 0x838108355ad400008080e0420d6566008080e0420d4ad4e5c005cc0202038108826008080840f10835045c0202038108390d4a57000020207d0e0420d58020c8080e0420d5317008080e021108355e9c020d00800438108357000080e0210d41d25580202038108355ea7670080806c3805835295ddd008080e0420d5317008084fc38108352b5c020207816038108117
  | 6, 2, 1 => 0x8081f438108352b5c02020384e8420d41d748c3f008080e0770d5c3f008080e0420d6817008080e0211083e0d5c020c8080e0420d4a5721c020201b0e0420d5c000080810811208806008080e25a108352b5ce60097c02038108357008080e0421dc35a91c0048c02020380d4ad60029f008080e0352b5800008080e0424f13b6a283f008080e0420d5c000000810882200955
  | 6, 2, 2 => 0x45008420d4802518000080816035044ad6258020e021024420d5c020c8080e04d10835700002020380d4ada458021e01e160381083570084f02038108500d5ce6008080e0420d4ad7008080e10410835075c020203810835964ad7008080e0420d4ad959c02170080e042058357008080e124108355e9c025f0080e06710835700087008080e02107590d008080e0420d5a37
  | 6, 2, 3 => 0x2020380d4902b5a41008080e042118357008080840f108351b1d23008080e0211083572a896008080e0690d5c0224c0806c38108d27008080e0420d53b55dc003580202038108356000020201b1080b20183f008080e042768357008080e04214835045c00008080e0352ccad60097c0203810835275c025f0080e0420d5437000020213f0e0822b583f008080e00f108357
  | 6, 2, 4 => 0x5c402020780e0420d5c00008080e0354f0ad6000020201b108160d5802020381083550cad7008080841a03c420d5c020d0081603808442776c0213c080e0420d5c025f008994381083570080806c381080b209c025f0080e0420d65574803f008080e06d0d5c020c8080e0420d4757000080e0420d55025580000808994381083560fcaa258080e0420d5c3f008080e0211081d7
  | 6, 2, 5 => 0x12b008080e0420d583f3c408160381083570085c020381083e0d5c0202038108352b6557008081e838108354ddc3f008080e0420d66b7008081e83810835045ddf008081603810835700000008081e8354dd402020580e01a108357008080e0420d4114d5c025f00806c420583570fc02022a20e0420d5c000fce602038108356000081e83810835255802020580e0420d5337
  | 6, 2, 6 => 0x20207a0d4112b583f008080840f108357000020d0080e01a109802020381087705835700002020780e0352b5800008081e01b05835600808160381085b0d5c025f408160381083570080806c42058352b5c000092802038108356008080e042768355e9c0202038a10420583574ac025f0080e0420d5c02020381083520a897000080e0424f83525580000808284420d4916
  | 6, 2, 7 => 0x8080840f108160d5c000fc0202042208806000aa0086b0e0420d580000808068420d4116000081083507480255973008080e0420d41d700034020380d4ad255800000020201b0588250083402038108355f9c00008081093e074806000450080806c160d580202038084101083570fc020203808435075c000081b0e0420d5b16000020207a0d4ad4dd8020201b0e0420d5317
  | 6, 2, 8 => 0x8081e038084420d5cae008080e0420d5a374743f008080e0421d5c00008080e0420d52e6000020203810a7d0d580202038084160d41d70000202038208ad955800008790e02110835600002020420d4804c58f1008f01603810835700002020381083568d8020201b0e0420d4a572a8ae0086b0e0420d5c0202038108770d57a700a2b5f4080e0420d5c00008220200f108356
  | 6, 2, 9 => 0x20204d108352018000094e02038108356001200080810835201802020580e0420d57a70fc02020381cc420d5c000000202042045315000020213810882201800008080e021108826008081f438108b20d5c0000838084090d4ad65e4025f0080e0420d5c005e40202038108356008080e0420d4824c5c0000808108162088060080806c38108390d5c870081902038108357
  | 6, 2, 10 => 0x80806c381086c02dc02020381081d2b65570097c0204205835045c3f008081e838108357020381343d10835045d23008080e0420d66b748c0202038108770d5d20008080e0420d4827008380840910835255c02020381084605835748002248080e0420d5c025f00806c380843570080806c3805835209c000fc45020380d4ad60fc020203810835541c0000832020380841d6
  | 6, 2, 11 => 0x808108160d4112b5c00008080e04220a80600002020440e0420d580202038084420d480700002020381093e4c583f008080e0424f83570085c020780e0420d5c0224c080e0420d57b70097c02038108b20d5c0202038108350b8ad70000202038108b20d5802170340203804835700808160381083e0d5c3f114080e0420d572700002020389e042209802020010e021108357
  | 6, 2, 12 => 0x2020210d4ad20183f008080e06e1083570000202038750420d58000080806c160d41d6008080e0422c8354edc0202078160380f8357008080e0422c8352b5c001640202038108356008080e0420d4114c5c00008080e06310882648c02020580e0420d5c0202038108460d69770097c0203810835245d20008080e0421b435700002020381083524580002038108354c4956
  | 6, 2, 13 => 0x80806c1602d40002038134420d49560027b008381083525180202038084420d5887000020203803c422098020203810835044a5700002020420583502d80202038108352b491700000008084e8354e5400008080e042a68356008080044205835075c025f0080e0420d5ca7000080e13810882255800020381083529495600002020420f835045802020780e00f108357
  | 6, 2, 14 => 0x20201b0e021075909008080e0420d65f700002020422093c201800008080e0b2208ad6000020d00816042045802020010e0420d5307001cd008080e0420d5845008080e2251083571140213c080e0420d5d23008080e073108357008080e0420d5ca2b5dd239802020381083570080806c381081602dd20008080e0420d411700000008080e00b2b550d0083402038108357
  | 6, 2, 15 => 0x8081e03808435075c00008080e0420d52f62a8ae008081a8420d5c02020385d0420d41d700002020380844202d800000020200f1081d50081b05c040e0420d5c02020780840f108357000aa008081a8420d5802020010e0211081d70000202038208ad2458000097c5f4380d4ad6008380840903c420d5c0000808108160441d60fc450203818c420d5c020203810835202817
  | 6, 3, 0 => 0x77d20008080e0420d5c000080820c3810835648002020382bc420d5c020201b0e0160d40b700002248080e0210758025f0080e13a108357008080e0420d40b295c022480806c38108357008320203810835a41c020207816038108357008080e0211081d201cae008080e0420d6a07000080e0210d4ad2558021e438084420d4917008080e021108355f9c00008080e0420d64a6
  | 6, 3, 1 => 0x8080e0420d41d4c1c02020830e0420d53b70fc4502038108770d5c020c8080e0420d40b7008080e042058354c5c3f008080e0420d68f700002020420d482201800020420d4804e4956008080e13a108352b5c00008080e0352b59c60000224808108352018020203818c420d41d747520008080e0420d5c020d0080e0b41083572580206c040e0420d5c3f008080e0420d5317
  | 6, 3, 2 => 0x21e0040e0420d580202038108350468d700000008081b8420d5400008080e0350749160fc020c83810835195c000080803c420d4916000000080805835295445008080e0421183570fc0202038134420d5c02160380840910835700002020a10e0420d58020203803c420d41d7008340203810835275c00008080e0b20d41d6000080e0422093c2558000fc0236038108356
  | 6, 3, 3 => 0x97c020580e042045c3f008080e0420d6a370203808430108470d5d730097c02038108357008320643810835075c02020381083e0d531700a7e0203810835209c96008340203810811700002020580d4ad20180000a5c02038108356000020207a0e0422098020d0080e0420d53b700002020384d0420d58020c8080e0420441d70fc45020580e0420d5d20008080e042058357
  | 6, 3, 4 => 0x20213f0e0352b5800020420d4ad2009560080816038108112b5c020201b1e8420d4a57008920203810835045d73008080e0420d4ad70000000808160112b54000080828421108356008840203810835201c02970080e0420d4ad700832020384e0420d5c00248080e0420d495600002020381093e2098000fc02170381083564800202038108355e9c005f00810835200956
  | 6, 3, 5 => 0x20205808442045800008080e25a0d4ad648d20008080e0420d5c45008080e0de108357000020203838c420d591d0080806c3810835700000008080e0420e940202058108350453170080806c381083502dc00008080e0420d5de6008081604e0e0420d5c00008080e0352b5396000020203810835a2d8000083202038108756000020d0080e0822b58020207a0e0420d4807
  | 6, 3, 6 => 0x81b01038084420d5c0039802020380d4ad6000020203808442241800008080e0420d679600002020380d6592b58005c4020203810835600002020380d4ad95980000808068420d480600008160380d4ad2558025f0080e021108b370080816038108355f9c00008081f4380d4ad60000202038084422cd800008080e0210f8356000ae008080e0420e980000808160381080b6
  | 6, 3, 7 => 0x25f00806c160d58020c808160420d41170097d0203810835209c00008080e101108356000000080806c160d5400008080e03550cad600000008080684204551d008080e0420d4827000025f408108352018020201b0e0420441d7000080e0420d53725580202038068420d4827008080e0af10835209c0202038084420d53975c4ae008080e0420d5c0047402020420d4806
  | 6, 3, 8 => 0x2020381dc160d5802020580e0420d59c700038108352b4942558000080806c160d4ad600002021ba0e0420d580000002020420d48b50000217008160420458020201b0e138108357000020207a0e0354dd8000080800442058356008080e0424f835075c3f0080805438108357008080e0b4084420d5d230fc0202038108727008081e038108354c5c00008340200f108356
  | 6, 3, 9 => 0x2020420f8352018025f4080e0420d537700002170080e042195800008080e1241083560097d0203810835045c0202038084420d53b7000020201b108354e580202038084420d4ad7008080e0420d4825e9c005f4080e0420d49560fc02020381086d0d5c0000808108352017a600002020381088229580002038068420d4956008080e04205835209c0202038084420d49d7
  | 6, 3, 10 => 0x202038118160d5800008080e0424d83560080806c5810835045cae0085c0203810835700000008081083e04540048c02020420d480676c020203810835045c3f008080e0420d5377008080e0420f835209c020203810835200a57008080e0214e035245c02020381083561aa170000202038108354c9802020a1084420d49173c402020381085b0d5c000203810811074956
  | 6, 3, 11 => 0x8080e0424d8352b5c002a8020e0091083560097c0203803c420d5c00008080e0350b8ad60fc020203810835a91c02170080e0420d4ad70000202038108354c18020d0080b43810835748c020203810835209d2300892020381083570000202038074ad95580202038108352b53270000202038084822b58e60084f0203810835700123008080e0770d5800008080e0420d6816
  | 6, 3, 12 => 0x8080e0420f835045d20008080e0420d41d7008081f4580e0420d5c002b8e60203810835677c3f008080e0420d5c3f008080e0420d67470fc0202038068420d5c020203803c420d4ad7000080e0420f835255800008080e0b20d4ad6474020c8080e0760d5c0000808108822013960080816038108354e5c0202038108350457a700000008081604250d40202038108b295c357
  | 6, 3, 13 => 0x8080e0421dc352b5c025f0080e04d0d41170097c0202103c420d5c025f4080e04205835748c020203810835045c00008081e0420d480600000358080e0420d5400008080840f10835600002020380d5ca2b58000080806c380580b6008080e0420d480a09ce600808160381083570097c02038108359adc00008080e0352b49160000202038108359ad8000083206438108356
  | 6, 3, 14 => 0x25f00810882201800008080e042048356000080e0420d4b32558000213f0e042208956000000080810882201402020780e0420d4827000020204250c82201802248081e038108357008080e02110835219c0202038108355ea7470097c0203808435075ddb0fc0202038108357008080e14b10835209c00008080e04d1080b60fc020203810811075c000086402038108356
  | 6, 3, 15 => 0x28ac080e0420d58020203818c420d42e70000202038108520d5802020580e0420d4ad70080806c58108160d5c0202038068420f8357008080e0210d41d2b5c0002038108352409560011d008080e0421d58ae008082d0420d41170098502038134420d5c3f0080818c420d411700002248080e042209802020381083e0d5337008080840f108352b5c025f0080e0420d6a17
  | 6, 4, 0 => 0xa7c025f4080e0420d5c00020780e0420d4956008080e0420d482201c3f008080e0420f8357008920203810835201c00008080e0420d535600a2b02038108352b5c0202038108160d57a70097c0203810835541d70008080e01a1083570097c020381cc420d5d090097d020381083570000202038108b224580000808004420d4806008080e021108355edc0000808108822b4806
  | 6, 4, 1 => 0x5c00202038108160d5c00008081083507480648c0202038108160d5c0202038084420749170000202038108353a980000808978381083560000202038108824dd80202038108770d42e7008080e021108354bde9f0fc0202038108357008080e04254435201c00008084fc420583564743f0080818c420d5c02020381083e058357008081e83810835955c02020780e0420d4117
  | 6, 4, 2 => 0x202035044ad201802020580e0424f93170000202058134420459a2008080e0211083570080816038108b20d5c00000080d4ad20095500002020420d4805f9923008080e0420d57a70fc020203810835241c020e021024420d4117000020213d10835201802248080e0420d41d70087b0203810835295c020225e0e0420d4ad70003808409108352558000080816042045316
  | 6, 4, 3 => 0x20381080b2554020207a0e0422c83570097c02038108354c5c0202038108350753770000202038108354c58000000202038084905008081e038108160d5c00008080e0420d6006008320213f0e0420d5c0202038108460d639716402020580e0420d5c3f008081e0381083575d573008080e0420d5c00020380d4822b4956008080e0420d4825f9c00020381343d108356
  | 6, 4, 4 => 0x4800202038108352b5c000fc02020352b4806000000e0352b49425540000838108352517e60080816038108354bdc02614080e0420d4117001dd008080e0420d5802020780e0420f83570097c02038134420d5c02020010e042058357000025f4080d4ad201800008080e04d108356000080e035044ad25580202038108350457e70001b05c040e0420d580202038108352b5317
  | 6, 4, 5 => 0x2020384d8352b5800008080e021108b2600893248080e0420d5c0002038058352b49560003f0097d0e0420d5800008080e0352b532600808160384d0420d5cae008080e0420d68e70003f008080e04202d80202038108160d41d70003f114320e0420d58005f4080e0352b49560080806d3f0e0420d5c0202038108352b6107008080e13810835201c0202038134420d4ad7
  | 6, 4, 6 => 0x580e0420d49425580000808160380d4ad6000020202103c352b5923008080e0420d57e75c402020580e0420d5c00008080e0770d4ad6488020203810835619c0000808108354ec806000080e0420d5392558020203818c21108357008080e021108b22b5c0000808054381083560fc025f438108352b5c000000816042044955008080e0420d490201c0202038108352cc807
  | 6, 4, 7 => 0x2020380841d24580077c02020381083560000202038108359d18020201b0e0420d49170000202038108354cd802020380840f1081d70080806c38108b20d5c3f008080e0420d5397000020203810835a918020203810835044ad7000021e01e0e0420d58000fc0202058108116008080e0420d537955c0000a2b020380d4ad60000000808208ad201400020381083550c956
  | 6, 4, 8 => 0x80e0420d5ca25580202038108352b57a700002020381083e0d5802020580e0421dc35700000008084fc424f140076c02020381083560fc02020381083550dc00008080d41d2b480600002020581083e0458ae0097d0203810835700002020010e04202d9a24800202038108357000020200f10835209802020580e0420d53270fc020203810835959c02020384d0420d5317
  | 6, 4, 9 => 0x2020380d4ad841923008080e0420d4ad7a7c0202038108352b5c00008080e04d0d4ad600002020780e03e0d5800008081e058108116000025f0080e04d0d5802020381083e0d4ad70029f008080e0420d5800008081604220880600002020380d4ad4c58025f0080e0420f8357
  | 7, 0, 0 => 0x202038108824ed800008080e042208ad61140202038108352b5c020d0080e0420d4117000025f0080e0422098aa2b802020381083570000202038108690d58450097c0203810835700000008080e0422094000d0080e0420d4956000aa008080e0420d5800008081e038108356008080e0420d4804e5c00008080e0420d46560083202038084420d5c96008080e0420d4827
  | 7, 0, 1 => 0x2020381083507580000808084420d48060080816038108354c5c00008080e035208ad60080806c38084420d5c0202038108352b480700000008080d4ad2014020d0080e0af1083570003f114080e0420d58000095d020381083560097c0203810835201c00008080e0420d4806000020201b0e0352b58021703202038108357000020e021024420d58000080800438108356
  | 7, 0, 2 => 0x2020381083567180202038084420d4117000080e02110835255973008080e04205835700002020380d4ad4dd800008080e035044ad62b80202038108355f9c00000080e0352b49550000202038108355f98020c8081603810835700000008080e04202d4020203810835074ad70083402038108160d5c0202038084420d48270089202038084420d5c025f0080e0420d41d7
  | 7, 0, 3 => 0x202038108354e58020203808442058357000020d0080e0422098450083402038108357000020213f0e0420d580213c080e0420d411700000008081604204543f008080e021108357008081603810835209c00008080e0160d4ad60000202058108352018000fc02020380d4ad60080806c580e0420d5cae008080e0420d47070000202038108351c18000097d020380d4ad6
  | 7, 0, 4 => 0x202038108352b58000080806c420583560000202038108359558ae0097c02038108357000020203810835275800008080e0420d54363c402020580e0420d5c3f008080e063108357008081603810835045c020d0080e0420d480700002020424f83520180039802020381083562580202038108690d5c00020580e0420d49562a896008080e0420d5c000080810835201506
  | 7, 0, 5 => 0x202038108b20d5802020580e0420f8357000020204205835045800008080e0420d42e6008320201b0e0420d5c00008080e021108826008081e038084420d5c02020580e0420583571140202038108355c9c020201b0e0420d4a570fc02020580e0420d5c0011402020380d4ad6008080e0420d4ad955c3f008080e0421dc357008340203810835075c025f0080e0420d4ad7
  | 7, 0, 6 => 0x2020420d411201800000081083520095500002020580e0420458005cc0202038108356000029f808108352019200fc0202038108357474020c8080e0420d5c00008081083520880600002020384e8420d58020207816038108357008080e02110835075c0202038134420d411700002020381083572980202038108b20d4ad700002020381083524580202038084420d4807
  | 7, 0, 7 => 0x114020c8080e0420d5c0202038084420d4ad70097c02038084420d5c0202038108160d48270000202038084420d580000808108160d48060fc020203810835209c000fc02020420d4806000025f0080e0352b5800000381083525095500000008080e0352b5400000020201b058355000080e0420d4112558020201b0e0420d40b7008080e0420d480541c000203810835208956
  | 7, 0, 8 => 0xfc0202038108355e9c02020580e0420d4ad70fc0202038108160d5c0000002020422088050097c020580e0420d5c000080816038108356000020203808435075800008080840f108356008080e01a108160d5c00008080e0421dc35600002020382c8352b5800008080e00f108356000080e042058352558000085c020381083560fc020203810835045c000083202038108826
  | 7, 0, 9 => 0x25f4080e0420d58020203810835044ad7000080e0420d4ad2558025f0080e0420d41170000202038108350458005f0080e0420d495600002020580e0352b580202038108160d41d70000202038134420d5800480020203810835600002020384e042209800008080e0420d531600002020420d41d2019230fc0202038108357008080e0420d482201c00008080e0420d5506
  | 7, 0, 10 => 0x48c025f0080e0420d5c0048c020203810835600002020381083e0d5800008080e0420d57a60fc0202038108352b5c025f4080e0420d4ad7
  | 8, 0, 0 => 0xfc0202038108356008080e0420d4116000080e0420d49550080816038108356008080e02110835600002020380d4ad5008080e0420d4ad60097c020381083560000202038108355008080e0420d41d6008080e0420d480600002020381088251140202038108356
  | 9, 0, 0 => 0x202038108355
  | _, _, _ => 0
def S31_stateW : Nat → Nat
  | 2 => 34
  | 3 => 44
  | 4 => 54
  | 5 => 64
  | 6 => 74
  | 7 => 74
  | 8 => 64
  | 9 => 54
  | _ => 0
def S31_wireAt (i : Nat) : Nat := sprW (fld (S31_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S31_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S31_wireAt (fld ids 10 0) :: S31_stateWires n (ids >>> 10)
def S31_S (s j : Nat) : List Nat :=
  let packed := fld (S31_stateB s (j / 256) (j / 16 % 16)) (S31_stateW s) (j % 16)
  S31_stateWires (packed &&& 15) (packed >>> 4)

def S31_wireSAt (i : Nat) : Nat := if i < 677 then S31_wireAt i else 0
def S31_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S31_wireSAt i; (w, projBit S31_r1sG w, projBit S31_r2sG w)
theorem S31_wireDAt_eq (i : Nat) :
    S31_wireDAt i = (let w := if i < 677 then S31_wireAt i else 0; (w, projBit S31_r1sG w, projBit S31_r2sG w)) := rfl
def S31_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S31_wireDAt (fld ids 10 0) :: S31_stateWiresD n (ids >>> 10)
def S31_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S31_wireSAt (fld ids 10 0) :: S31_stateWiresS n (ids >>> 10)
def S31_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (S31_stateB s (j / 256) (j / 16 % 16)) (S31_stateW s) (j % 16)
  S31_stateWiresD (packed &&& 15) (packed >>> 4)
def S31_SS (s j : Nat) : List Nat :=
  let packed := fld (S31_stateB s (j / 256) (j / 16 % 16)) (S31_stateW s) (j % 16)
  S31_stateWiresS (packed &&& 15) (packed >>> 4)
theorem S31_stateWiresD_eq (n ids : Nat) :
    S31_stateWiresD n ids = (S31_stateWiresS n ids).map (fun w => (w, projBit S31_r1sG w, projBit S31_r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [S31_stateWiresD, S31_stateWiresS, S31_wireSAt, S31_wireDAt_eq, ih]
theorem S31_SD_eq (s j : Nat) :
    S31_SD s j = (S31_SS s j).map (fun w => (w, projBit S31_r1sG w, projBit S31_r2sG w)) :=
  S31_stateWiresD_eq _ _

def S31_htAt (s i : Nat) : Nat := fld (S31_HT s (i / 64)) 32 (i % 64)
def S31_idxH (s h : Nat) : Nat := bsr (S31_htAt s) h 12 0 (S31_NN s)
def S31_idx (s : Nat) (zs : List Nat) : Nat := S31_idxH s (hk 0 zs)
def S31_CN : Nat → Nat
  | 2 => 11
  | 3 => 109
  | 4 => 818
  | 5 => 1865
  | 6 => 1405
  | 7 => 119
  | 8 => 4
  | _ => 0
def S31_CH : Nat → Nat → Nat
  | 2, 0 => 0xf172c1afa1ddcc536e44652c616674e35e2e4c8b51a4c0293df96b063ce07d2b2c5b845914b102f70d0d1e23
  | 3, 0 => 0x365cd69e340681bd33653a5e31f7681d313816ae30a27a1b2f883e752f661c462e2f9ad62d6f86802bed5d012a97282a29af3e24286cda16261d659a25760a0224e83a2424d64ed824bce2ca23982bd222ecfb482256e49d2211a87d2169d6d61ffba6971fc1f16c1e5c89f41e42af471e3fcd631e3dcd681d5829cc1d33254d1d26d5ff18be9079187807c917637e9014ed3abc1480acd614386b2a1384b98812651aab10b3cf090fde70f80d72ea8b0ca5aa500c53661d0b3edce4093c988608ebabb70855859f07fdbd7b06ea7bcf0672211c061d065f05f1740b0522fa8204a235760483e241041d67a10316f212022b135700e7554900477ee2003eb674
  | 3, 1 => 0xd915b52cd6d35db8cc5f6ae4c59cbe90bca65420b3066690adabd87faba2afa9a82bf99aa63dca5da25cfc079c612c12974f9f1490a1cca181fda6707e7232ad7ccd6b3e7bd7b7177729ae65765874887049f16d700f84cb6ecb755e6d06c0546613ac0b645ded895a09be735280d59b50851f674e884084496ee37b491b770d48ae31cc462d2fd445fc617e438b523b4285d350418273c741379af9405c5b1a3f27b3493d0ac7de3c79f6c93bb54f36369c73f5
  | 4, 0 => 0x50bb8bf04eafea804e776fa04dfe32304bfe15c04b747c404ae4fd304abd1f304a42cb2048eb47f048d53ba04890932047f63a404789c50046a7926044e4cde0443373d04309e3504212ffc040be43003f896c703dd1f0a03af756103ab6df5039d29810399c69a036c930e0352af97034db2b5034ce1af0346a1f50345ddba031a2e070319296e030df2ac0308c30c030417a102dc66f302c265e302ada06102a53c1002908ef7028a8b2c023a23f0022b13570215b14e0198a1b40190c9630189fe50011c2354010c856800d9257000c1618500b4d76100ac636300ab7273009007c3008b52c3006ed6b8006464ed003bee0e002b6f5f001dc2350011b046
  | 4, 1 => 0xc018a2a0bf65e8c0bc38ef00ba7e62c0b8610a00b84015d0b55f34c0b4784d70b3609c20b35d7880b2a48c30b02a0be0af3f8cb0af1ee9b0ae785ab0ac349d60abb74b90aaf1bee0aa7ee770a997caf0a86cfe40a3335a60a2f2e930a1ee4b80a0f720a09ee9d8c09cfc45009caa7e20972d513095797c309514c55091c2f50086c5ca70855ad80084c3b2f08329d1d081cf81307f5ba7a07b82bee079817f2077594bb0743b17d06d3265706cbb37506ba44020691d4470681e5c8067ea5b106788c470662944b065f1f7e065a7b6206505ea006218c4d05b8b5eb05ad9096058eccd4058a2373057a3a12056a958a0553e5fc053bbf41051f0b4c050e3e58
  | 4, 2 => 0x13b3b674137fdc2e136e3ba21318b04c12f3181e12eb57ac12a17367127eddc1127c0cca121a8d4711fb318c11c8584811b7401f11ae80e7117dae50116be921116b3bd61150398a1113196611117d9810f48c0210ee2fc810ad24ce1099c86010431828103ab46e102e85241025f4940ff6abdf0fcfb1d00fac1b410f633d330f4aaa5c0efbd07d0ef34b4b0eedb0e00e714b700e6769f80e32231d0e2961610e285d290e23439b0e1ba1540df2b16f0da8993e0d961a620d8f69a90d838fa10d7606cd0d4f09520d0629d70cd832410cd697d50ca5e3060c83bd7c0c7f4f5c0c766fa90c656eac0c49880c0c3b16150c3390880c25e8c10c16f0e10c1592a8
  | 4, 3 => 0x1bdab88f1bd569c81bc50e031b9d63541b4e81b21b4158be1b354d161af614c31ad518d81ab91d801aadad3a1aa310ec1a7874cc1a77a9331a57b4901a13b5f91a0c790d1a05e98919fe87af19eef4bd19bea01619a712dd199b53fb199ae886198d3e91198ad85519494d9818fc4c1918da6b8418d1728818c10cb218817dc9186a01891833540c18188d4c17d7ff6417c0167e17a619b8173fb326173e60af173a857017363ead171c517c16eaa5ef16cb7b5b165fe77316415a48163069c11618fa4d15fd97a815c1d6f2157f007e157a4e15154b586c15384e8814d9ae0814d3f9b814b2428114760fc11447a1711443844c140ad5db1401b55113e5d9fd
  | 4, 4 => 0x2491e01923dc46c52370db66230353b722ecfb4822bf84862206c51c21fe7a2521cbf07e21905850217f5a47217c7f612117c510210d6f4120eada4620d860e020c809ee20c3a48920b35044209db5e92095aed82076bc80205af2b52059fed7204754f3203d21cf203a3cec2008ff501fea7ed21fdb10301fcf2eb11f6cf46e1f68d8dc1f620c5c1f0d410b1ef33ac91eb68f1b1e567e7a1e4d13b01e1ebebf1e1c30291e08a55e1dfcceaa1def1da81dcd54d01daa9a321d8929ff1d3e70f61d38f7331cf8bb1a1cf69d551cd564f11cd37b661cd222901c8d0f4c1c71cf551c69dc501c5a74651c2a0bb61c253bf71c2505e81c15fe301c0770801bea370c
  | 4, 5 => 0x2f9f757d2f9eae922f8a18412f84d42e2f4799882f32efc82ef7f71f2ecbfd392ec7c2e92e33bb542e2f9ad62e0e9f132de8833d2de685ea2ddfa8242dbf98872dbb6c362ca80f162c9a7e4a2c8e67b42bf4dfa72bd2e45e2bb8081f2ba30d242b8300402b436a1a2b309a6d2a9e0a5c2a4a811f2a115c672a0ffc662a05c55e29f7668329ebde9629e4ccce29e285192956cd15290f45cf28e5dd7c28d9efe528d6e15328462735282147b2280a28d327de38f32789d85427475bb727328d3727319dfc27303fd32643f71d263c3952262eecfb2623021125d6751525d402d925a2627025999bce254194f0253d50e424f56f5e24eba1db24e83a2424d8ef15
  | 4, 6 => 0x387e20dd387de23738568e4e3848b81638478f9d3825eada380076af37e8e1ad37c2cc1337a6cff737a2ad3d379a016b37966e2536ac7186366f5461366475bf365cd69e363a6ece362ad0343615e3df35fa110b35e510a3356578fc355642d73550728534f47a5434e2b2583492736c346f5dd434547b07342fb0ee3425e9d233ca2ea333b046f6337bfead3373728a337334fb336a2c933325d6583306ae29330418bd32fe130a32d83f4a32c863ca3228a27c3205a92d31f1ef0931d6ed8031c45647316221023122951c310b11c530c3c46030acab8030a93f8c30a8b431307a0e91305b55e630563d5c304d165e301384853012ca7f2fa39e4b2fa245f7
  | 4, 7 => 0x46a15c5e462b897e46030f2e45dea7ef45c192794589fd2f4576a17f4545e5904540d57c450e557a4400812e43a801134329f3ba42fe48da42bab0754254a7114234f7c44211cf6a420ddf8f4199e7d9414f879540d4f33240c4113a4051b97f3fcf46903f97a8c93f6aabf23f6a5a7c3eb855e93e9984353dbc29883d6b5bf83d5b14c93d31d0b33d22afb73d1c56cb3d0ac7de3cc7e4463cb542793c8624833c7c24f93c745dbe3c02b4953bdef21e3ba23a2a3ba0b9403b576e793b4c0d513b1bc2b93ab692be3a7740cf3a6e6de93a2e5e3739d0526c39bc836239b2975f39ac5486398f67b838e7c4d038b9314f38b1b171389bfa1938902daa388f0c94
  | 4, 8 => 0x55f2e12555a8d6c2551ea51554f4faa45436d9ab5414ec22540cae625405db7b53ca015752dd4b6e5249eb84522a6a12520bcec851ce917f51af046f516558c750e3929750de25a350d94cb350b1924d50a4709c5017a7325011838e4fd823894fc7f9b94fabbf264f8734444f7901c14f5fc4924f4c23d24f0b1fac4ebcde8d4e9087f04e3a8a404df5cae34de9464f4d7c69614d732c464d52fe104cc194514c8cb5b84c6aae334c2ad8614bd566eb4bac5b684b6188f94b4642b74b442dff4b41c7e34b2556114a923b894a50f4004a3fb90549ed842549b63bc44981e50449808d2549195dd248dfa23e4846f42047e210624737922446f6f7fc46e92a56
  | 4, 9 => 0x69153d55685358c967e302d867da429467a540bf66dfd86566b5c0bc66640b0266436e3e662ed2f165c10ae16593966c65891f1b65886b9e656dcf53654c7bbc6506a11f648f173062e74b4c62a369e0628f62076268fd3e6232f8fd6220cb4361f8f7f661f4802861ec032f61e66ce361684849612cb825610d250e60a8ff5e6063152d6035cc515fd88e455f77fa095f62447c5f5c5f745f31b6c85f0828985eb5f3325eb40a685df498955cf4963c5cc4db8b5b3f2d405ae5677f59bff3b559b4e91059858921596f1e1a59532bf459257f6659168e9a5900d0c558e360215898cbbc58151c4857dbd1c75795a3045785d5f856ea2543568f45b05671dd29
  | 4, 10 => 0x7fc5504c7da32a827c9606d67b86ccb67b8199387b27a2c679d659dc793c73ac78ee835278c7ee6a787b5d84783ab85977dbcbe2769b80b1767246d6766c56ac76587488763458d47609e74f753d909e74f4b78274e592ce74bf80bf74a95cc274961ffa748d0b1a7453d6a273b6f09372c3bbd5725e1f7a71de942371d0714d71392c2871099e8a70d89dc9708084a570563df5704c66da7006a2846ff316b96f4b36836f2c49a66f06be836eb0bd6c6ddcd2366d9e6f586d80a8496d03aa3f6cd9dd9c6cad01876ca3892a6c192f256b90545d6b6a5fa76b39fa3a6b03e6f26afc36a86aa478da6a1e16e86a11d46469bf9e7b699b59ba694884b46921797f
  | 4, 11 => 0xa19e27f6a10f9595a06721cd9fbb98499f833c729f7d774a9e89091c9d3a626a9c9175129c024bbc9b9370229afbec4f9a376c9299f6ac83991cec3d96c6979a96841438967a8d4695faa6ff95f24e2f954152959513c8e19433af9693cb000793405d8b92c18f2792acd54892a5645992463ae8914f1a2190a1cca190667307905477268fc7e0678fc01cf28fa12b698f7e683a8f19dbe98edb4dcc8ebf66758e7fb5908c6c014f8c1586e38bbb544c8acc1b3c8ab891e78a49a2058a493b65894a8eac873063718649862985a31c3c85a0ef1084e1214084455684843ae68c83d281578294cb2982820c4f824c369380c74d368069443d800a62fa7ff391c4
  | 4, 12 => 0xffdedcfbf39826faef706719e5bf68dadebcffccdc1de46fd9c716d6d6d35db8d69b1c4fd56882c0ccd281c5c6bcdf3dc65bd3cec5a03213c2ea068cc26142c8c239d976c0e6e49ac0acb2d6bea9ebd8bca65420bb6f381ab97f2856b97c462ab96c3d2ab913ef6bb8f0349eb8a28f5cb61f2e3eb4862cffb3f08b19b287136aaef6f246aebcde00ae7ffa64ac520a3babe35feaaba2afa9aa2873b4a999ab36a8fa356fa8b2882da78309fca7730563a6635d70a5e811dba5a1c4a2a44c4bfaa3873353a25cfc07
  | 5, 0 => 0x27a40b30269776f02689813025be0c9025b108402594946024ff82b02475766023a23f002354b6002318f2b0226ff6b021b442c020b6cf90202a44b0202742d01f1723b01ec0d7801b6bde301ae6f7801ae5bf601a5d8db0190c9630187348e0183b7aa0175286a015fc73a0150e8e101487c40013db50101395ddf0130bd5101304c21012c09cc012548fb0119d54b0116568a0108412200ffa62c00fb904000f10d2e00e31a7700e11d3500d8817900cef6e100cb701100c7520200c6c5ec00bf23a300b85c9500ac57cb009e62ee009844ca00964321007b4d61006e62e80063733c005372a400437808003be288001b915c001a70870017de530001b2a9
  | 5, 1 => 0x55929050553e5fc054d36140547f75c0545260f0532cc470524b0f6051f0b4c051c1aa70514ee4f04fa6d4d04ecfd9f04eafea804e776fa04dca70004d6968e04b747c404a4cd130493c28c048f4c1d04801b10047dcff4045ba008045067c3044b221a0445aa860443f3b4043826000420859a041ca33b04151721040287e603f0a7cc03d07fe503be532603bb9f8803a7f10103a46578038582d503751bdf035ecf310352024a0350561a034ea04f0336f8dc032e13950322a40f031ae22e030aa1540308c30c0301517902f700fd02eaf43502ea48a902e6975e02ce695602c2eca302b6a5b602b5f63902b3aec2029aed01029728df0291f4ec0288091f
  | 5, 2 => 0x83d805b0830136f0820bf63081f10a808054bf807f72c5b07d29ec607bf2e5f07b729460789b46f076e54e80762ebc4075e3eb9075c8723073647380724c6f5072363a0071ec3dc071865e9070890ed06e2f91a06dda86106d3fa7006d188e006cfb0b906cb84ab06b214b906b04e9b06a099200691e87206762ea1066da5f0066a182606633fea065910130651a5b10649f93a06485a7c0644bc27063d17ae06335b43062ec081062a48090628cfec06069d9205e42df105cd328505cb191205c3e2b4059f3b5c0591e700058fe4650588cad7058847cc057a3a1205750fc905712f86056faf28056c6492056a11b80569bd030568c74a05616d1d055e74c7
  | 5, 3 => 0xaf1ee9b0aea33540ad91c1a0ad544f90ad30ed70ad0482a0ab5dbfe0aa7ee770aa5c2df0a893b390a78a5e60a7708f80a6f20f50a6932ce0a677e7f0a6292160a5ae0680a59dc870a597b1d0a58b4bb0a50e0100a4315890a3969fc0a325a5e0a2f96fe0a137e440a081fd409f9079309eaa28a09e813da09e17dd909e0f8b609e0e25009dfeacd09da990109cc2b7309c9b8c209c3becf09c1b954099f7e660996fc150994ff220989f6c6095d901509514c5509447e75093fb6190931a3dd09267408090f7e6d08fe1e9108f52bc408d63cbb08ccb53408c9e46308c179a008b0f13f0888f35c08864ee908708790085ba8850859de280857034a084e2b6b
  | 5, 4 => 0xe93b80b0e855bb20e774d200e71af940e6114c70e5e6d6f0e5616a20e477c9d0e4403060e3f80df0e3431020e2c12760e23439b0e049b9a0e01e2980df23d5e0dd5e4ef0dc608fb0dbf34970dbaa2400db158be0dafce060d8f66900d8eb3d30d8a78630d89bf180d5234500d2901d20d23c5ca0d1d431e0d1520d30d08ac790ce834fe0ce2f7bb0ce2b87f0cbdd6eb0cbb96640cb5120f0ca4887b0c89b9cf0c8589950c83acd50c8240e80c6b60a60c4fb3330c4872900c016b630bf89ac20bf32da10bf0396e0bcceb270baecbbf0baaedf50ba202cc0b9b93510b8b54d30b8943fb0b6445ab0b504e090b31de840b2729530b265a110b10b9e10af3f8cb
  | 5, 5 => 0x12126b321210df18120f156c1200bab911fb318c11ebd73c11e6dd9d11e5f15511e32d9f11c4939c11b0cf9511a4153711a1cc921176efe11173b69b11655d291144827f1136cf1b1133847f1126682c11186f181116fc9a1113aee2110ad0fb1107b0e210efb0fc10dac40710cd377610c8231c10b5f03410ad24ce10a18c03108248cd10705ae1105e9732105da1f1104da54e104a006c1045f8b91039edf8102119a7101c758d101459471001f6ae0ffda3820ff994240ff29be10fde280b0fd646e40fcc5e610fbea0640f9d7a980f76488b0f49110e0f2d9d1a0f21c1030f1f6a570f0ffbeb0f056fd70f0038180edd2cae0ecf7e430e9fad460e9e9955
  | 5, 6 => 0x14de6d0414d98f7c14cb746414c6fc9414c27d0714b87b7b14b5486314abc54614a87cca1498ee1b14984ee51490808814879d37147ff7e0147185ad146cc86a1453ac40144f80bd1445b0d61425d707141e0bfa1412c37f13eeb1b013ee167113e6eaa913e422da13de945313dd906513d190b813bd6f1d13bb62d013b239d813aa43b213a479c8138482231373bb9a135945fc1355423d134cada2134b19c21330da19132b77f81327f51013159bae13131c3512f3181e12f149aa12ddbfca12cea6ba12bdef6012b1272912aef89612ad2de412ac9336129f6240129d035b12982f111296fa981296d40f128275d21271626a125e9ae6125d1b2f12377128
  | 5, 7 => 0x18d1728818c8976f18a2748d1894716118838b75187714a51872a56518542baa1829c0f0182961c518277e77181c0b0c1818f75f1818622e1801c43817fdc20d17fa5bd417f8eda917e63c8617d7301317d039fd17ce819d17be765c17ba7b7317ad57ea177648161776199d17434515173a85701735155d171ddff01711491d1704c59d16eaa5ef16b5160e169343671677e7ca166de8e6165fe7731658e233165526b71653ee5e1644e3e31639f3b9161bdcb0161adadf161995231618e713161773f216107ae61605cb5a15f23e0815dd490c15b7abef15b2419a15b193c015acb72715969a0c155ab9b11556395f1546a1701515c1e8150e954b150e2219
  | 5, 8 => 0x1beb19b41be80aac1bdd2dfc1bdb2b091bd78a681bcc55b41bca1ba41bbd39421ba46e111b9ed0741b80b2ba1b6e375a1b68bc251b5f9adc1b52f6df1b4f09641b29a2fd1b275cd41b1535261b03a2cb1af84c581aec625e1aeb20cf1ae830661ae2f93a1ae250841ad412871ac555f61abf009a1ab98da41a8400b81a8245891a787dd21a720e0c1a626b621a5adf161a5692511a4f06b91a4b25861a22272b19fec66b19fcdcbd19f54d4419f3548a19ec9e2e19e066be19d207ad19c47a6f19c21bc719aad34119a8c12919a50bc119a4fb7b1988b9071982d43219806106196c15c31961c8ca1952d0291933f271192fbe8e1909a69d18fc4c1918d7bf91
  | 5, 9 => 0x1fed9efe1fe0a2b51fc53f911fb383e61fadaefb1f9c9feb1f9bdad31f90ead11f8cddad1f8c9b4b1f69e8c81f68d8dc1f5762dd1f32507c1f2bccaf1f1a092a1f0b83501f02c9961ee9c97b1ed1291c1ed033901ecb2fd11ebe96981e89a6861e88144d1e5ea34b1e492cfa1e48b4921e4883341e42b5761e3f81531e32fc2c1e283ba91e2515131e1a659a1e16c2a71e15c1a41df0b94f1de8132c1ddf88501da1d68c1d8f540d1d7af81f1d6aac491d3d3d5d1d3667181d31bd381d099b021cfeee441ceef3e71cd2bdcf1cbc95be1cbc00181c878bc11c7a56e11c50a1dd1c46b0491c40805c1c3a42fc1c346eff1c1c66b11c19d4f51c0969ab1bed811e
  | 5, 10 => 0x237d9ff5237848ca2375c66e2375b30b23627fd9234cde89234a0ba8233d3a4f2339c1112331aa18232a733e23167585230bba64230353b722feb09f22dc08e322b9ed4b22af709322ad4a2522aa718f22a18918228fd6b12264a94e2264362922631d7d22531f25222b1076221c622722057f5e22006c9721e3a52121df424f21d0170221bf4d9521ba231321b8d82e21b48cd6219a70de2176ef0021644b3121568e9b213e5a0a211f317a2118159e210bf89f21074a232105e99d20e1126320ddc17920b6565220b40ba020ada2c320a83c522091f630206522322057f66c204ed1442049303220327b24201b83a02010c0fd200b068d2008ff501ff77a2a
  | 5, 11 => 0x28535188284ff5bb2837be2a2829c79727fd819f27f0fd2c279d75ea276681ba275f16af274709eb2744da21272edf40272c49ea2727101d271e164e2702391726f4de4826e19bf926e0209d26cbd06a26c680db26c5972226ada6722699c0c42644197a263c0cc4261ad67b26048c3925ec56cb25d00fe825bcf4cd25b7955125a9ec202594513d258de4ff258a5f7025867131258567f4257a5f572577a32c256ed3c32553c2ac252f17bc251cba0425157a382514b4372507e42224f1469024c9b725249161842488d00e247568ba246416a1245e29ea243df490243b9ea2241985e12400750123eee2ee23edfdc723d716aa23cb005d23a27d2a23941d5b
  | 5, 12 => 0x2bf833482be31d6d2bd7f8352bd77d542bbc17cf2bac8a7f2b92dbef2b907ffc2b8be7fc2b8300402b7e29462b574b992b56176e2b54fb122b4d31872b1067c22afb146e2afae3042af3d9fc2aef44412adde6302adc29952ac37c4c2aa726152a776a0f2a6264fc2a6230ac2a6078ac2a56fe162a425a7b2a08091c29f57db929ee879429ebde9629ea8bf929e43aaa29c39fc329a5261629999bba29973f2629960598297df7a72976bc8a296fd448295bbac8292330132922f66329143c9a29128e7f291274e6290f45cf2909d66f2909203728fc310928f7a54628e4e3bb28d05eb828ca23cf28bcc5ee28ba3aa6289cb695289b3c61285c5fbf28543e85
  | 5, 13 => 0x30e710b830c6363f30b1a4f130a95f2830a93f8c3092d34e30906a3c30698f8d3051f0f93050d727304dffba3010d46b300e21ab3001f5662ff352832fddb91b2fa928752fa509c42f9f757d2f6ddb572f64e3912f58e59e2f4799882f45ac242f36f2052f344baf2f2e21622f2693ca2f2497992ef130162eea24e32ed7cf522ece6e812eb5d9502ea78b342e80629c2e5c9fe42e3756de2e2ead382e2837d62e12f4122e0a79d72d9c7a252d99e1242d8094442d755fbf2d4c41cd2d4662062d35f3792d2f8f982d298c492d182f232d0e4bab2d07f6ae2cdeb0ac2cce39982cada42d2c9a4a0b2c66f4a72c6634852c3e27382c14ac0d2c046bd42bfdfd75
  | 5, 14 => 0x355babbb354d569d35342b7c3504ee3434fbc9a934d0ccde34c62bcb34b731c5349df6ea34947d9f348c4dd43442adb7342c0c233421f46e33fff91833f1683c33ccde0933b7384933a83893338cf9113373728a336e06553364f37833613a5533598d883353e4563342e3b4332712553319f9ad3301313032ff9e0732fab80c32f5a45632c9591d32b58db032b45fe732acd74432a5a229329883773290f66e326d73e032596b613244e05a324082a53224757532233e0a31f2eaa631e7146131c9168531bf71b631b6335b319d7b9d319d1afe319cb74831966e7f31785964315aa1363147da7d3145bafd3143d5c53133e35e310b034331058a7f30f53a52
  | 5, 15 => 0x3b73ce503b6f07c73b576e793b426cac3b388eb53afda5203ad302ac3aaaa30b3aaa9f593a97b3883a85e4783a502d973a4862eb3a3a6a183a27d08539fa7f0039dd31c839d79fc639ce5d3a39c5af1739b86827393bf9c9390902b738bfefaa38b0729d3890997638845ef6385ba172385a19053848cab438209939380c44ce37f66e1737ede01037aef97237ac6f7f37ab080337a840be37a7fa93379a9d7c379664dd377549d7375e69bc375c9686374878f8371896cc370c4e7036fe9bb636d5f38536b528bb36b25e0b36ad775136a852593690b1a8368e5750365ce25e364f72da362219d235dc17d435cd282b359cf99e3587a2423585e625356578fc
  | 5, 16 => 0x4176fb244174ec584158f52d413baf664127e33640f7adf140dd7db44061c36d4034c9064023b4cd4020fd36401bafd9401469d03fe1de3d3fcf46903fafc92b3fac554e3f97a8c93f6a5a7c3f5ce06b3f42ac8c3f39e39e3f36cf633f1fd9d13eeadb903eea7a0b3ebf20fc3e87fe9e3e7363463dfe42c83deb22f23dd041763dc740113dc5062d3db6360a3db16e8b3d6e2c573d690fef3d6506b93d61f0d03d5b14c93d32c4573d2d8efa3d1730453d00ba3e3ce84b133ccbc1253cb714e23ca0d5d73c7e0f2f3c684d383c5e1aa03c46bd563c1f21013c131d153c0c46ee3c08d0233bcfeef53bb9ee623ba6bf663b9131dc3b80ccf03b7ad00a3b7a0253
  | 5, 17 => 0x4746525b4735c9e447113a0446fd208446d2a7ea466d9dc1466916174642c8ea462513ed45fe216d45f607ff45dea22c45d85dab45d5db8345b2721d45a6f2f34590cb5a45758b29457236f445722de1454772e04531a16a4526ce374508c8af44f7e94544f35c1144e5166144a3681044a2faa54492c5664453027644475a30442636824407a65743fe085243bcd0d54396797743492f3e43364e4c432d71fc432248ff431baac94317b17b4306094c42fe087542da53d042d2e0a942ca53a242a81eff429692e54286781c4262935f423c6d24422a156a420b546841fbd47a41efe51741e1173541d6f96941d06c1e41c9176341c612a041900c7b417bbd65
  | 5, 18 => 0x4d81105f4d5fdb694d52fe104d4e8c444d4387ab4d304e474d2108ce4ce241ca4c7a1cb44c5d98224c2d14314c1efb7d4bf91f534bd2f1294bb3b7914b95dc2c4b4422864b13b3664b002b4f4ae1fd3f4ad397964ac54e684abd81ea4a99b7534a9409a14a92c0a94a894b484a75f6c84a679d6e4a44ab4c4a4401d24a2491104a21e74b4a1e87f14a1ad70e4a04656949f357ec49e2c82e49dd63a449d877f849c5dd7f49c4a80449aa3a4c49a9a04d498f96eb48f0908548e463b648dd25c248c85f2348bfb4d54895639c48820d01485d332348495c91484382db47e8534847e3c03747d8060547d6461047c997ac47b4936547a361b4479ae2a947707c16
  | 5, 19 => 0x555a258f553e34df553abdda552e6e22551d531a551a2cc854dfc56454ac8d81549c52a6549ac5fe54407a29542d7dcd53c8bf1753c6e79653c09399532edde45316ca45530456b352fb377452d970a152928e3352853d0c520b2c2c51e3827a51e1c3e751c5f3fa51c066d251a244fe5174086f5141e614513a021b5134d04a50e4226350d3c35450c5cdf050779599506fc6005055aa52504f9f6a50398416502276165011838e5000902c4fe91c144fe1d8964f58ce794f4222d84f3fb67e4ed4f7904ec423294ebf8eaf4e620d234e61ac624e59c75a4e15ca624e052e674df67ab54de9464f4da3ef3c4da179d74d8bf5fb4d8a80df4d868cf94d846c0b
  | 5, 20 => 0x5b69a3745b59d99f5b32f7c45b29b3015b041cce5af93d455aa1292f5a895a7a5a8341db5a7e2cba5a7ab30b5a623c055a5d08b45a406f655a3efade5a2aa6745a0f60fd5a0f0a9d5966bcbc5965ddce592f86655929e4ca5916ad995912adac590957f158fe8abd58ed9e6358e1f10158771c2f585a206b5859c779585169b25829ba1157baf84757b4ace557a6cc6357a28864578aea25575d2d2757063b5156fea4e556e9eb2456e716ac56d4004756acc488568f45b0568b7444566c085b564ae116563b82995636d24f56345f1d5623ba675619e38e55fa053855f6bbc955eb282c55e16a4055dc19b555db8eb155d9e04755c7547755953601556edb7b
  | 5, 21 => 0x61c67ac261826c296173da80615f5498614f3d2a6128c306611c000360e63a7e60c8a6b76099325b607463d360645d86604cceac604487e7604338f96026ebca5ff61ce45fb266ab5f7f8cde5f77fa095f62447c5f3ba1c55f2a6b535ef73f025ecbf8cd5ecb7f895eca11645ea5e3865e9779965e6a56a35e49cec15e05b7fe5df81e9f5df5c3f95dde69245dd3a1195dadfcf45da28ef65d99ebd45d67d0685d6624865d4b80015d3236545d09ae635cfe24075cd483d45cc8908a5cc32a485cc19a445cb25ab15cae4a125ca5eef55c82cd3e5c7934e25c7332a15c698b495c6180295c5a6db85c555f6a5c1575d55be420325be339565bce3d0d5bb57e78
  | 5, 22 => 0x6af2da896af00e926ac3360e6a2d1a136a16f2866a11d46469fefdde6973a33a6970bf396917b4166905d37c68f8056768a54fc16895ed2968839784687dd9b4687b14f767d4a03567cd6ed167bfedad67822d1167794abc6762ccde6728f69667243b1367241c34669190ef668a746066415376663d9d6865cef08765c3bc586593966c658b7116657b537665697b67654f28ce653dbd7a65303b5d651ee91465096e4064eb82a964e9931364d2bed564c57ca16492c07c648f4d11648a34cd64843df063f7f19063b8e0e263b5005a63b115c363a206b06355d4bb62db37cf62bfc87262aa438e62a1518e629821146229d62561f4802861ed17f661d6cc80
  | 5, 23 => 0x755a49ae753cdfca7520501c75082a0e74eee87e74bf80bf749f41d8741d0d64741ab84b73cade9a7383429373805da67372dd2a733eeb3b733a260d732efc447314198072dc358172cddf6d72ae84dc727d5d69725cf89e71ed3e8571e739ce718ddfb771788fb671306ec57103596b7082407770740eb370563df5703e803a701644666fdd3c5e6fd21be66f65da656f62b0396f559dba6e7abebd6e5b62dc6dec07e46dbda66f6d9cfc3a6d76059a6d56de206d0f99146ce020e06ccdcd166c8a615a6c7ca2a06c75f1216c6b3e256c605f256c512b576c2a9cb56b8e42166b87e83f6b764df76b6a5fa76b5ba5a86b3d32da6b3d1c796b16dad66b10964e
  | 5, 24 => 0x7e0dc6927e050aab7db7b5667d5ae5717d0ffd5a7c8680b97c6b77207c38ad257c382e607c1ba1ea7bde9db27b8c72607b86ccb67b67ecf27b676cc37b58fdcc7b5240e57b4f62b07b4a8b3a7b27a2c67b1b024d7acdd96d7aaa94d27aa6facf7aa4054d7a76df497a2cbcf379e72f4d79cb175079c380fd797ef8b7796fa75e796e154f7947f57f7945309979367c3678e7336878b9aed67849aa787846b8b077e1a0b777d3e759779c100f77748f8c7772da8e7768d88b77463b12773930c1771912cb7718ad457702ad6176b073f176a3c5d1768aa6007665cb31763a191b76244b0c75d5b2e975b1eb3275b076507599fbc27583ac6f758069bb75701ce3
  | 5, 25 => 0x8d8843548cb6be588ca9bc668c0829788bd4efa08bac94fe8b59ae0e8a5ec88e8a3d6afd8a1fdd4989e4e78189cbffe289bd03a789b0eaee89aec1d48943eb5d893dff18890b36d188aaf3d687fc381787f06ab187179e3486e142908695611286257356862489c385ecd17585d43b2085794c35852d914d8517d92284de2df284bdb97b84adb07b84a9f5da8467e46684312ed68404a52883eb3e5d83b5349183ad2b2a8206c5ea81e4ddcb81753c3581683c0c8151f4be814176c781234ff980f949e280f1ddad80d7f48680bb7e8780ba260080874bc2805539b37fe6f7387f78323c7f17c1d87eef8e787edfd41e7ed85e4a7eaf494d7e9f9c477e7bef8f
  | 5, 26 => 0x9cb109e29c6e22ba9c4036bc9c1fea309a8045109a73ee2099a54ddc9986ff8399542e8e993fb0f5991d0f8a9910a1f19901af0398fa57c198e14fa498d59dd99867e5b198367241977ffea99774e46f9750f7ba97233ca896c6979a96841438967a8d46962f285e96093e8495ac51be95aa1494948261339462037f944f04e39440dc0493b8c7f2934bd77f934b6f31931d83a892bfc95e925874379229bee091ddd90391ddce3891694fca909f028f908cc9bc908bee84904144bb900bec848fdea2928f9b988b8f6d2d8d8f6cddfe8f65ea238f4974138edb4dcc8ead2ce58e7bf34c8e3bce6c8e395f348e01ae768dea7de78dc406e78dae31728d9cd6c7
  | 5, 27 => 0xb954b463b8aa40aeb836e12fb75b5db7b6efb193b690d8cdb66a6f35b638b599b5a276e4b5393358b4931f91b490c8d9b47e267eb4505e97b3cc1514b2f625e8b20d3495b060928eafeb127fafe36aa5af57cbadaec28642ae4e019eadfa6a99add32d2bada2ee5aad675019abf840e2abd9d0b0aba364bbab3ce330aa79f0e2aa51f53baa38f957aa08231ea9ca5acfa9422494a923fe6aa8cb581ba76429e3a7402bfda653264ca5dbd85ca5a1c4a2a5708439a5631a85a53b03b5a51a9c96a4993af0a47af742a2eb7cc7a2db35a4a294f291a269b11ea245ebd1a12d67cfa12a445d9fb6d0a99e89091c9e0de6089deb7c869d75438d9d5037159cccbb92
  | 5, 28 => 0xefc76035efb05c7bef350027ee7e32e6eb8d48c3e9ee8048e759eedce645f105e5e8686be3f4c537e3dbdd98e0edc76adfe418d6de5a7b44dd8f6551dc9874a3dbed0874db303c9fd89cf98ed8886e68d806a68ed673cefad58f97c7d58041efd52624c3d3cc0128d232567ed0350f78cf4cbd80cedff6e3ce997a10ce5807a5cdc2df21cdbdb488cd0c5e05cb9b5ce1ca74f542ca548ec4c8aff5bac74ceff6c6c1625cc637d193c5aecc9bc44fd747c3a6b4dbc371dc93c256f079c20ae625c014b002bfcbdb66bf79591dbec194d2bc53d8c1bc0a6dc0bbf5bbecbba30b7bbb492bfcbb26cab3bacc7cf8ba9bacb8ba05fa9ab9f6d39fb98a0a69b96c3d2a
  | 5, 29 => 0xfbca0291fb230c99faaf9492f7534d6af71d06d6f6dc9948f49a530af34f8eabf23c5912
  | 6, 0 => 0x43063a40420f29f0400323803f839a703eda5ec03ea113f03dbc46c03d375ba03cc513b03b2b323039ee6df038afbb30369a9040352291f0345a2390328c9d70314fe55030151790300d48302fc7d1202fa000702cfa2b202ccca4002c37d0402a510990291f4ec027e0540027a40b302796cb10247b65301e435bd01d30fa701b338080197ed7b0181ef400179524b01723162017071ea016d5b16016c5c6f016a53a10154c4230152779c01487c400144182d014378f20130bd51012b00940128d639011211a70101d65e00e448e400c7597600b49bae008b727d0083c79c007e1eec00689a84005880d600466185003d1efd0038407200326c1b001c071f
  | 6, 1 => 0x7c0405807b89eda07a6a24307a63cf707a4266d079f05aa07918b6707916a0f07483e2a073f0216073a97d407239e37072115910719d49e0712ff8c07069d6d06fa6a9606f90c5306f55b2e069c1e6a066da5f00641460f0639a976062b207906291fc50628cfec061eb11a0614322105f2644e05edf33205eddccc05e5ef5705c51afb05c2e5b805a94385059f871e058fe465058847cc057f45f0057e6b8d057b9d40057ad9f90569680805616d1d056137be05428d59053cd5d1053bf25105361b0c05353e5e052e7e73052067bd0514ee4f05115126050da4000507a3c404f4a93804f1441204e60a0004b792b8049d523e049210eb0474a253044a7ad7
  | 6, 2 => 0xbdc0e820bd159aa0bcc2d950bc014940ba350450b9b94fe0b9670150b81ce430b800d3e0b784c620b6c1cd90b6bba450b584ce50b465f090b432dcd0b2c56a00b101f820b013ea00b00c9a30af1ee9b0aefd6860aea33540aba589b0a893c5b0a6f6a620a6e0f430a6748e00a625ec20a374d250a2a6dcf0a2476400a11b0e40a0ea07009f0d80409ec22ed09e0e25009b5c388098b4d370975abfc097385df095e487f09547100094cab300941a1200931a3dd09267408091bb4e308fca0ad08c96ec508adf70408a8dea508773fd408556d0c085527c5084d28480847b7de08054bf807ef87ad07e7802207e477a207e143ed07d8b27107d4066807d24543
  | 6, 3 => 0x101459471003b4810feba7040fc1619f0fa4d07f0fa4accf0f98d3480f9401e00f8953100f83a6850f830a570f7c3fd10f67a9d30f4fa2dd0f4289e30f37dd2f0f1082c50eeff2a20edd2cae0ed7d2390ed4fa2a0ecd08c00e9f36a90e77035d0e488c150e471b2b0e40157d0e3bda0d0e1939be0e135c2e0e10540d0df09feb0dee37fb0de2e4dc0dde7ccb0dbb5ba00dac87970d9f0f820d955a9e0d939b810d8a78630d5766c60d49d7050d15dc7d0d0f149a0cf55e8e0cd7c7670cd20daf0cd1c6fb0cc8045b0ca19b180ca0a5620c678d7c0c5fc8eb0c52b9570c4b62e80c41349c0c39c0000c29f97d0c1db0a60c0820c50c02d8390bf0396e0be3d827
  | 6, 4 => 0x1540eced153ff5d015320660151846d814ef6d5d14de6d0414daba5814d7586614ba2fb314b23fdf14abc54614a38d23149f3fca149e8b0c1484a3ab14643a1c1435616114313dd81411d724140214ae13e8e19513c03a6813bdfd7813bd656613b70ab213aba9ae13aa43b21377275b1356d0ac13508282132f07ef12a2c9fe12948f96125ba15f124a9c48123618a3121a8d471210df1812101efc11e5f15511de6a6f11c7119111b7f41f116209cb115da610115be9351156ef0e1146dcb311245d8e1111d7a31105771c10eaa49b10dba5f110cf778310cd377610c0496810af052c10a8c3f210a2438610619d5f104f35ab1047ecf11042f0a01015036d
  | 6, 5 => 0x1a74ad3d1a720e0c1a7166701a589c011a58787e1a411b2b1a3a04251a24b7141a2336de1a03b56819fcdcbd19fc5c2f19f97bd819cdff7019898e1c197f6a8419756bba194269d7192ed629192715d8190be8c018d5e84618c750c718962f86188facf4188d073318406969182aea381829c0f01822347b17ffad3c17fa5bd417e3da9317b9864b17b1e9b2179eb3c4178b0f03176b1a41172dceea1720d1bf171b592b171057fa1709c06e1700d79216f9767916f52ae216e0864716cbddfb169d6a0c167dd8381673e043165fe773162189141614ecd515d6ddb415bd5ea515987ade15942817158fceae15855c58156609b415635a9c155c63f8155a9f51
  | 6, 6 => 0x1f6d56951f6cb41a1f6745fa1f612e861f4e9aa01f3d095f1f34cd251f323ca61f1124c81ee9c97b1ee7cabe1ee177821eb7e8551eb01f331e9226da1e7ae6c51e7017f91e629f531e3973a81e1cfc8a1ded1e771ddc4d651dcba4d11d9c5d541d92e6271d900b391d8a50a51d6441c51d5fb7371d13697a1cef5fab1cd0dba81cca6cda1c84231e1c7437ad1c4504421c2f5b641c2c9dca1c16e6bc1c144ae41c1307991c0fb4e41bf641b71bf181331beb6c4a1bdb2b091b9038841b8af34b1b7a8a721b5f9adc1b130ee71b049ca71af698e81af673841ae6a9b31ae65ce41ad6c6a81ad5523e1ad032d31ad010b41aa9f4b61aa0ed1a1a9f58811a768cc5
  | 6, 7 => 0x2466582724625c9b2454ce8e244a5ecc242a81e32428f56723f5497523e9c98723dc7c202385a21d234f238523482a4a234609f523340a992333e36e2312c33d22e734cd22d7a0e922bc7a4a2264a94e225c4b982248a783221b0c0222186b342213c75621f6808021e78eb921e5d39421e07aa321de4b0821cebffc21c873e221c3601121ba231321a2b2702189c1c52185dc322170a4672169b2e42161513c214d4bd3214869fb2146febc21352d7e212ac2e4210dd19421074a2320f9ff8e20ec007520ca2f93209da7e4208b2880204879842038eb7a20125633200b068d200ab99a1ff4eb951fe3deeb1fe04fd21fc6691c1f8c9b4b1f857df61f7033c9
  | 6, 8 => 0x29fdfead29e43aaa29ce8d8629c22f7f29bf584329bdf40f29ba31da29af788e2994892e2988f4a6297804d0297347f9294b4c5328f469c128d8d49d28c5f1ba28bd821a28664ecc285c427a284b21b428436f922842b051282fd156282535d02823b51a27f7ce2327f6552627f3ce0227c942de27baf6f427b2611e279f87b3279f0646276f303d2746f51e2744da2127421708272ff80427273cf727233c02271daf0027080eea26e3080726e19bf926dc9a1726cd203e26c9b2ad26bce70226ac17ee26ab16c52672ab3c266cda972613667925f0ea6625631d91253b71892535ab91251e7d0d251cb63824e716ca24d7c38224cf527124ae5df724aa4f85
  | 6, 9 => 0x2ff352832fda8cfa2fc802a22f985b6b2f7fd02b2f7556b32f704e1e2f64f1df2f64e3912f45fbb32f45ac242f41e4922f2d17fa2ef77cf92eea24e32ee404ed2ecd3e5b2ecb2d4e2eaeba5f2e8a8b2e2e542e5e2e0a8cdc2deead532db05b7e2d8b6c982d854b762d75a4ed2d56b0022d1399f82d08502e2ceecdac2cdeb0ac2cda3a2a2cd109872c999f432c66f4a72c62f80d2c5399fb2c44ac1f2be9e0e92bd9ae762bca3c8f2bbcac362ba742a72ba361e02b7c8cba2b74ddf62b6ee62d2b3018342b13ed9b2ad312412ac37c4c2abfba742aa1e2e92a8ea0832a75eef72a75ee392a74124c2a5892d32a5226322a357e642a3532522a2a29472a26d92e
  | 6, 10 => 0x361f1b8e3613e26a360407d835fd707d35ef554a35a2d593359cf99e3587aec63585e625353688363530b9e63527df7d35148c743504ee3434d0ccde34b10b1b348c7616347ab35f3420ce3f33fe57be33e7dc3b33d0a50a33b73849339c2ce3339144a4337411f03348b908331e190f32ff9e0732f67c0032dabc3132b9ac9432b0e35532a7b33a329dac2432731c7c325c59e632322e313207b39431e4b9a231d76d753169ae3c315a125c315275c3314741ec3145bafd3143d5c53130f11e3124f601311dcebd30fe814d30e710b830dc03ee30d27ecf30c0fba230ae5e9a30a93f8c309ae03f30748fec307307053059e93d3036de75301552d12ffa94c5
  | 6, 11 => 0x3b731c8b3b6bce423b64d6eb3b6327e33b576e793b3b8edf3b394c113b388eb53b26d2b43b034c3f3afdeeff3afda5203afcc8723ae9ce7c3ad2bed03aa540343a4cd64f3a3f46a13a294bc93a0852713a08402a39f4e07f39dd4f5939cf7df339b86827399bc38339691e96395285c7393b917b38cc0c3c38bfefaa38872ff338807b023863a274385eab2238551ee13848cab4383058453815205b380f40673807191e37f0a52937cc780437ba676537acf37b37ac6f7f3758cccf3752c90a374db295374878f837463fc5373076d43710fa3336fea66936eeaf9f36ea1f8436dca19236bc1c9236b25e0b369b9063368204aa3654b14c3645a90036305869
  | 6, 12 => 0x420b546841b760cb41b34b984165be5d413b5f054101cd5340f1e9a140dc42a640db6f1340a89afb4075f33d4050c54d403fd127402f6bb0401bafd93ff40e363fe1de3d3fd834593fc799073fab52683fa52c753f8f9ecf3f827f9b3f72d6c93f5f6e2a3f5525243f4c20413f4a0a253f42ac8c3f155dd73f144ed93eee8a523ee302ef3ecbfbcc3ec1d0f73e5f14ea3e52c1073e26948b3e2018343e084d953dfd38da3df1aea83de4bb3e3dc4c75f3db16e8b3d6e2c573d66980b3d5d1d613d06448d3cf736bc3cef0daf3cea31f03ce9f64c3ca7f3e73c6cb98b3c699caa3c6010753c5416243c0bccaa3c08d0233bfd31913bc3b3c83bb9ee623b7de6aa
  | 6, 13 => 0x49b63bc4498f96eb4943305a49420bd949239fb848f8b06448dd25c24881381a4829cb8447fedcc447fb747d47804c1747654dbf473cf8094732ea7346c1b3ad46a943ca4694ad41468a6e4746562bfc4654cba14642c8ea4634c66d462662154625a08e46115fe545e89c5645e07b3345c9a95745b7a60945ad3358459a7b18457f48174554bf9b454772e044fc48b544e6f67344e5385d44d95b5d44a2faa5448b6f04448adb95444086e64426368244168eec43e9e7d243e8671843daf33c43d437e143c123d4436c54b8431cdf6f431517a542f5e0c242f3729442d51ba842d2e0a942cfd23e42b403ca42a9f4d9425f9fdc424fa5db4222ec90420f8a8f
  | 6, 14 => 0x558798a4554466a6551a74cb54dfc56454b9bb0254835eb8539d73c75389d78b5384fea8537675045329f937531ec89f52f4c46552dc314052a8d3045229719651e0f2e651d66dce51caeac650fc70ea50f98f0450bb39fb509dd55250790ecc506c1664502276165006f5cb4fbd847a4f9553574f8b39294f7fe3d74f45f8dd4f4222d84ee8597f4ee052f04ec423294ea543654e6a59d04e5573b54e3272094dc9b8304d19fe9d4d10ee294cb6968d4caa10e14c47667c4c1f97ab4c1efb7d4bd2f1294bbd04f14bb3b7914b96ad044b82ce114b4266b54ae2d5414aa5c9154a816c824a60b6134a5327354a4ec00f4a40f8954a2f96d24a21e74b49f357ec
  | 6, 15 => 0x5c5a6db85bf9bad95bf3f2be5bf08eea5bc69b995b9cf17f5b7bd9a15b7628385b70fc295b4c75365b3f2d405b363cc35ad8f3495ad355d65abdfb7c5aae514f5a69964c5a6795f75a6022245a4016f45a2cdfc35a1b908959dec8c059db467459dac81b59da5e4559c80f4359c2945659a1a80359a0e922596d4d5e5965ddce5929e4ca591fd8cc5918d0735916ad9958e90e9258c1b66f58855edc58771c2f585a206b584a3be0581dc7f257da93fa57cdb01a57b66df357a849745798a1c4578aea2557733f935767c15e573cd5bb57342bdd573423a6573120cc56f48d2756c92f24569d40385652f16b5619e38e5602ca4855f5a86055d9e0475591270e
  | 6, 16 => 0x67d2181567cd6ed167ac3ac56779fa3d677505846762ccde67455c566728f69667243b136709038566fe58a366ac3273664ca8b2664153766631b1d6662cdfd165c3bc586595a3c765879ac16523195664cd5ddf647f21a863f7f19063adb8b5636ee734635f2f4a635b8854634917dd62eeff4362c9acce62657a416264aff96173da80611c55606117e7fb60e5074d60e3d73260d17c1e609988256067e701605650ce604338f96035f32c5f9300e75f8491825f7a2cb35ef83cbe5ef73f025ee3dbf65ea0ce015e829ea55e35a1bc5e0f9ac35e09a81d5ddc3dc15dc14ee75d1522dd5d01ebac5ceb18a25cb25ab15cae4a125ca554685ca470585c625a42
  | 6, 17 => 0x7644b6d07640cd1775cd8f6675b1eb32759fbe6d75583a76752a9aed74e036b774b2041f74b14de8748120a37436c2fc73a5484873805da67353b39b733eeb3b733a260d73294659720d5bf37166f1b17118ebee70be029170aa25dc7082407770562b23704f9b9e6fc4a5d16f577bd06f559dba6eef96c16e9aaffb6e6f202a6e0c0c8d6df6530a6d675d816d2a0ea46ce020e06ccdcd166c8a615a6c7403bd6c605f256c512b576c25d9376c1bc1516bb8ace46b50db0a6b4aab856b27fb7d6ae38d356ad5c9756ac838bd6ac2685f6a6fe81769ef469569e7a9fc698976a669124e0368e3a0fb68da15a2687ed07b68759f9c683a6d3d6833372c682453fa
  | 6, 18 => 0x86e3004086d39d2586a0c6dd8556609f84c5bcaa84c45b10840f067d83bae3bc83b5349183976db0835f56a8835da4d3834534f0832394b582faa5e082cbc3b982867ae58249247e820e19378203566881642de98151f4be81205ee98107320080f82b6580b6ebe5805539b3802577867fe9b84c7fc08d497f9c71d37f841ff87ede8d497ec1478a7e88b1d57e7341c77d506b9d7ceb9b1d7ccd03947cb1d1a97c8fff5c7c52a59d7c3a39737bde9db27bc5d69a7b8a7b787b80fa517b6c02177b69cbca7b67ecf27b2a22a37b2961217a89d9dd79f593d0798f74ef794e7baa793dcf34782b43f27822010f77af344e76ccd83976c17a0076b0c82a768dbf6d
  | 6, 19 => 0x9a2d6b439a099c7099e3f0db99bac87099b114039933dbc79910a1f19901af0398f2bb2898e7d3eb98aced7a9836724197dca8e897b2a0d19774e46f976dc48897233ca8968e391396093e8495bd72f295a07ec5953b45e1952150029480ddad9435e0d993fcd0db927d8a1892313f399209cee69161f8889150bf5d90835fb790253ae5901e8f37900b01e590011a2d8ffafd588f8a28418f6d2d8d8e6cf7fb8dce9b868d9cd6c78d73380f8d286a8e8d23cd9d8caf46978c939d018c8076ce8c450a768bf27ac28bead2528be4cc038bad72498b17e4868af577f48a9c7c228a6e65518a37eba78a1fdd4989bd03a7893dff1889202c7388ebe56b87a28014
  | 6, 20 => 0xbba30b7bba74ef79ba3b6c13ba0e92ceb9ac3141b98a0a69b8da2328b8aa40aeb83c4765b7fea5c9b7fe442db75b5db7b64a85efb504d78ab3724bbbb2c5b39eb2b8e40fb1f7563db119d46eb1068606b0fd2bb4b0c8a508adef78ddac353a80abea1f72ab8622a0aa601427aa585641aa2fdee2a997ee62a8549e0aa7eccc30a7e86e84a76429e3a7402bfda6c673b7a6a73267a6880811a66ea2bba50cf6aaa4d65e63a3af58f5a2816c4b9fb6d0a99f5d07509f59d40a9f0c3b679ee66f9e9ee1ce359ecc40239e112c7e9e0de6089dfae36e9de305429db386809da04c4f9d0d29209cd428a39c00d2139bd4668c9b44063e9b0231099a4334349a309e6f
  | 6, 21 => 0xffba396cfacf365cfaaf9492f7ce6880f71d06d6f5b2ae6df061be25ed329c60eb21c323ea312f18e9475e4de7b08ef1e6f752afe645f105e532ced6e5326f6be36264dde2d1656fdfd84687df3d2c1ade26f9f0dd60eb97dd033a9edbe19e49db3274b9db303c9fdad67346d975ad84d9193d3bd8b36c20d72c575ad6825908d5b1fed8d4ab1eebd4886c68d3d71f83d2b5d9dad285a56ad1ee4fe1d098c201cdc2df21cd6970b2cb83d6d1caaffd9dcaab456fca9c4a72c97314a4c7f6e4cbc7eccc91c7d05692c791691ac733d069c5aecc9bc5a3ae04c320573ec0e5507cc0bb038dbfbf85dbbf79591dbd5da772bcc168ac
  | 7, 0 => 0x443e8d7143aa6ef042be05b742b403ca3f144ed93c08d0233bb9ee623b576e7938551ee13645a90035fb084335d42d9432dabc3132b0e355316976a1315275c330dc03ee3059e93d2ffa94c52ece6e812eaeba5f2d2846762ac37c4c29af788e29116a51282fd1562823b51a242e517f22bc7a4a21de4b0821c360112194e8c9208b28801f1124c81c13079919756bba15118c4414b23fdf140214ae137fdc2e12a80b8812a2c9fe12550207117b9b0a112d08c50ffda3820f37dd2f0dff79080af1ee9b09c790d6097385df084d2848069e79f6069c1e6a06779f470639a97605eddccc058847cc057ad9f905616d1d05427a1e049d523e03eda5ec008b727d
  | 7, 1 => 0xffba396cf5b2ae6de9f8bff7e9475e4de36264dde14790c3dc9e6a1edbed0874dad67346da8bdfaed975ad84d6825908d4ab1eebcaa52767bfbf85dbb64a85efaa585641a6c673b7a38c974ea2db35a49b02310998f2bb2890253ae58f6d2d8d8bf27ac287659d58870a39e1832394b5820e193780538a1c804e88cc7fe9b84c7f3856a27c3a397377af344e7620d9db759fbe6d748120a37353b39b70aa25dc6b6a5fa76b4aab8567cd6ed160e5074d5e850c2e5b7628385a6022245929e4ca5916ad9958a11c4f583c4bcf578aea25539d73c750cb25784b82ce11
  | 8, 0 => 0xa2db35a47f3856a2578aea25058847cc
  | _, _ => 0
def S31_CV : Nat → Nat → Nat
  | 2, 0 => 0x80410813000014c1044030000140214843010014c104403010014021484300000404304130000144204803010008443085300000404204130000144204803010004042041301
  | 3, 0 => 0x14c1044030000080410813000000043041200000004204120000084400853006314520084400001402148430000000310402020000043041201000002148420000000310842020014420480301000c4400c53010014c10440300001481044030000000210852000014c2048030100140324c83000014c2148430000084430853006314910084400000404304130000000100c42020014c104403000014c104403010000021484201000004204120100000000000020014810440301000c8400c9300000844008530000000324c8200
  | 3, 1 => 0x40300c43000014810440300000c0410c1301001481044030000000200402030014c214843010014c21484300621453004040000144204803010014021484301000c8400c93000014810440300001442048030000140214843010004042041300000c0410c130100040420413010014c1044030163145200844000014810440300000844008530100000214842000008440085301631491008040000000310842020014021484300001402148430100148314c430000144204803010014c20480300000804108130062141310c0400
  | 3, 2 => 0x404204130060149310844010014c10440301000003008020300141430843000014c214843010014810440301000002048020000144204803000008041081301000004308520000000310402026014931084401000004108120000144324c8300000844008530100000410c9200321404348440000000410c12000004043041301000004108120031140414c84000000030040203000004204120100000200812010014c2048030100000300402030014c214843000008041081301000844008530000144204803000000043085200
  | 3, 3 => 0x14c214843000014420480300311404348440000000200812000008041081300000804108130020144404c8400001402148430000000420412000000000000002001442048030132144434804000000020480200
  | 4, 0 => 0xc8400c930000084400853010004042041300000804308130000000000000020014021484300000844308530000000000801030014d0488530100000400852010004042041301000002148420000040420413010014d048413000008440085301000804048430000148104403010014c10440300000003104020200000420412010000000040102000000004010000000400c920000000000c01030000000000000000000004010300144204803010000030040203000000000000200000420c5200000c0410c13010014520084301
  | 4, 1 => 0xc8400c9301000000000000000040414803000014c21484301001412108030100000400c5200000004304120000140434843000014810440300000000000000200000400c920100000324c820000140434853010014c204803000014c2148430000148434413000014c2148430100000304c0200000844008530000000430852000000021484201000004008520000000420412000014c2148430000145048c13000000042041200000c0420c130100144424c03000008442440300001484344130100145200843000014443481301
  | 4, 2 => 0x1442048030000144434813000014420480301000844008530000000000c4102000402008430100000000000020014021484300001490484130100000000801000014810440301001442048030100000000c01030000000040103001402148430000145048c13000000040085200000002048020000000000000000008440085301000000000610000149048c13010014c1044030000000304c020000140214843010014c214843000000040085200000844008530100000400c5200000844008530100000214842010014904841301
  | 4, 3 => 0x144204803000000000000002000844008530000145320c4300001491008030100000000000020000000000001000000000000300000400c92010014c104403010014c1044030000141210403010000041081201000000000000000141210803010000030040203000000000000200000410c1200000002048020100000410c920000000000000030000043041200000c0404c430000000204802010014c21484300000001044020000000420c120100000420c5200001481044030100000000c010300000410c12000000042041200
  | 4, 4 => 0x410c92000000000040103000000000000200140214843010014c21484300001450488130100148104403010000000000001000000000000100000400852000000000000002001484344130100140214843000014c104403000000043041201000c0410c13000000000084102000000004010300141048c9300000000000000000000320c92000014c20480300001444348030100140214843010014d04885300000404204130100148304c03010014d210c430000145048c9300000404204130100080410813000014c10440300
  | 4, 5 => 0x10000000000000000c443440300000844008530000000400c52000014d0484130000000000000020014d0488130000000410c1200000000000000000000410c12000000030040203000001044020000000000401020014810440301001442048030000000000000030014810440301000004204120000084400853010000000000003000404304130000040420413000000000040100001490484130000149048c13000014443480301001452008430000141310403000014810440301000004108120000000410c1200
  | 4, 6 => 0x144324c830000000000c410200000200812010000000080100001404348530000141048853010000040085200000804108130100000210c420000000000061000014132080301000404148030000140434843000014c42441300000804108130100145048c93000014121040300000844008530100144324c83000014c214843010014c214843010014c1044030000140424c4300001491008030000000420412000014c4148030000000000c010000144304c030000000410c920100000420c520000144204803000014d04885301
  | 4, 7 => 0x8010000149048c53010014443481300000004108120000000304c020100000000401030000000000001001402148430000000000401020014d04841301001442048030100000420c120000144204803010008041081300000000004010000000000000000000041081201000002148420100000000401020004043041300001402148430000149310843000000010440201000000000000200000420c520000000410c9200001442048030000000400852010004042041300000004008520000141048853010000043085200
  | 4, 8 => 0x8042440300001444348130100000410c9200001444348130100000420412000014104885300001450488130000080410813010014910080300000c843484300001484344130100144324c83000014d04885300000004008520000080410813000008440085301001410488530100000000000010014c21484300000000000000300000400852010000000000000000844008530100148434413000014c1044030100084400853010000000000002001402148430100144304c03000000043041201000c0434803010004042041301
  | 4, 9 => 0x14d04881301000001044020100084400853000000041081200001402148430100000420c1200000000004010300000000000000014c10440300000000008010100140214843010004042041301001412108030000000000000020014910084301001481044030000084400853000000000000003000000000000000140434843010000040085200001444348130000000420c120100000410c120100140414c83010000040085200000000008510100000420412000004040484300001402148430100000210852000014520084300
  | 4, 10 => 0x14c2048030000000000c810000000000c01030000042041201000844008530000080424c0300000004308520000144324c83010014d200c030000000430412000000000080103000000004010300000000000030014d420403000000000000001000004340a200000004204120000000400852010014d4204030100000410c9200000000000000000000000000020000000000002000844008530000080410813010004042041301000004308520000000410812000014c414803000014d0488530100040420413010000021484200
  | 4, 11 => 0x2048020000000104402010000000040101000002048020100084414c830000145048813010000042041201001410488530000000214842000000000081100001442048030100000000000020000000040102000000004010200000420412000000043041200001481044030000084424403000014d200c0300000003004020300000000401030000021484200000c83008030000000410c9201000844308530000000310c5200000004108120000148314c4300000c8434803000014520040300000c4400c53000014904841300
  | 4, 12 => 0x14c1044030100000410c920100144434803010014810440300000844008530000140434853000014d04885300000000000610000141210403000014943040300001410488530100141430843000014d0484130000149048c5300000000000000300000000000010014543080300001444348130100000000000030014d04881301000000008110100144324c83000000000000000001442048030000000420c5200001444348130100000430412000000000000000000000008010100148434413010014c414803000008043081300
  | 4, 13 => 0x4008520000145200843000014443480301000c8400c9300000002048020000141048c53000008041081300000004308120000000400c9200000001044020100000420c520000000104402000000043085201000000000000000000000000020014810440300000c0410c130100148434413010014021484301001444348130100000410c92000014c404843000000042041200000004204120100140214843000014810440300000404204130000000000000030000043081201000004304120100000420402000000000040102
  | 4, 14 => 0x8441480300000000000000300000410c9200000004108120100144204803010014c214843000014c10440300000000000000100145048c13010000042041200000000000000300141048c9301000000000000100148104403000000000000000000004204120100000104402010000040085200000000000000300084100803010014d100c030100145200843000014810440301000000004010000000420c1200001444348130100000000c910000000400852000014443480300001444348130000148104403000014520040301
  | 4, 15 => 0x14021484301000002048020100000000401020014d4204030100000104402010014d100c43000014810440300000c4400c5300001481044030100000000000010014021484300001491008430100000000000030014d0484130000000200402030014c10440300000c0410c130100000400c520000148434413000014810440301000844008530000000420c120000140214843000004042041300001404348430000140434853000000020040203000004108120000148104403010014c4148030000144204803010014143084300
  | 4, 16 => 0x149048413000000000000003001402148430000000400852000000010440200000c4400c530000140424c430000000204802010000043085200001484344130000000000000020000040085200000404204130100145200843000014910080301000c0410c1300001484344130000000000000020000000080103001481044030000145048813000014904841300000004308120000040404c4301001412108030000000420412000000000040100000000004110000148314c4300000000000000200140314c43010014443481300
  | 4, 17 => 0x14c1044030100140324c83000014104885301631452004040000000430412000014c214843000014c4244130000040420413000014121040300000804108130100000214842000000000080100000004108120100000000000020000031084202001402148430000144304c030000000000c0103001402148430100000204802010014043485301000004008520000000400c5200000000004010200140434853010000042041201000002048020000144204803010014c2148430100000204802000000030080203000c0420c1300
  | 4, 18 => 0x400c9201000001044020100000000c8101001442048030000000300c420000140414c8300001494304030000000000401030014c204803000004042041300000000004010200144434813000014104885300000000000000000000000c41020014420480300000004108120100000420c52010014d4204030100148104403010014c104403010014c204803000000000040102000c0410c1300001412108030000000400c920000148104403000000021040201000404048430100148304c030000000214842010000020480201
  | 4, 19 => 0x14132080300000004204120100148404c43010014121040300001442048030000000000000020008043081300001444348130000145048c930000000314c420100144204803010000000000002000844244030100144434813000014c1044030000140434853000014c204803010014443481301000c4400c530000000204802000000042041201001442048030000084400853010014d04841301000000000000200000400c9200001402148430100148104403010000040085200000804108130100145200843010014443481301
  | 4, 20 => 0x14c214843000004042041301000002148420000000400c52000000042041200000000000000200000000c41020014d420403000008440085301000841008030100140214843000014d048813010014420480301001442048030100140214843010000000000003000004204120000145430803000014d048413010014530040300001444348130000000000000000000010440201000404204130000000304c020000141320c0300000004204120000000420c12000000042041200001442048030100000000841000000000000003
  | 4, 21 => 0x20480201001444348130100144204803000000021484200000000000000000141210803000014021484300000004204120000000310842020008440085300000000004010200000400852000014104885301001402148430100000100c020100000410c120100148104403010000000040103000004108120100144434803000014d4204030000000300802030000040085200000004008520000084400853010014c4148030000149048c530100084424c430000000400c9200000002148420100000000401020000000000001
  | 4, 22 => 0x148434413010008440085301000000000000200000404c820000141048c53000000020480201000004308520000000000000020004041480301001481044030100149048c53000014810440300000000000000200144204803000014043485300000c8310843000014d210c830000000200812000014c104403010000020480200000404204130100000104402000014d0484130100148404c4300000003008020300145048813010000000000000000000000000000000420c5200001404348530000144204803000014c21484301
  | 4, 23 => 0x14c41480301000003008020300000204802010000000080100000c4400c53000000000040103000000000000300141048c93000014443481301000004308520100000410c1201000000000000300144204803000014d420403000014530040300000004108120100000420402000000020480201000000004010300000420412000000021085200000c4400c53010014104885300001444348130100000104402000014443480300000000000000100000000401020000041081200001481044030100148104403000008041081300
  | 4, 24 => 0x401020000000040102001442048030000000310842020000000000003000000004010200140414c83000000000000001000000000000000000420c120100000000c0100000004204120100141310c03000000000000000000000000000300000000000030014043485301000000000000200000410c9200001402148430000000400c92000014d04885300000c0420c13000014c21484300000c4400c5300001404348530000000420c520000145200843010000041081201000004108120000040430413000014420480301
  | 4, 25 => 0x14d42040300000003108420200000000401020014043484300001444348030000000410c92000014c21484301001442048030000000410c9201000000000000200148104403000014543080300000c8400c930000144434813000014443481300000000000000300000000000030000000040103
  | 5, 0 => 0x420c52000000000040101000004344120000000434402000000000000003000000000000100000400852010000000000002000004304120100000000c11000000031084200000000000000300140434853000014843441301000004344020100000000000000000000000002000000000000200000000c01000000010440201000000000000200000434412000000021484200000000004110100000000c010000000000000020000000000003000004300620000000048c92000000000000001000004108120100000000c1101
  | 5, 1 => 0xa10100000420c12000000000000002000000008410100145200843000004041480301000004100a200000002108520000000420c12000000000000000000000000000300000000c4102000004108120100000000801010000000000000000000488520000000410c920000000300402000000000000002000004108120100000420412000000000000002000000004010000000420c120100000420c5200000002148420100000400c9201000004300a200000000000000200000420412010000000000002
  | 5, 2 => 0x420412010000000080103000004344020100000100412010014904841300000000000000300000420c520100149048c53000000021484201000004244120000000210852000000021484201000004008520000000420c120000000420c1200000000004010300000410c120000000400c920100000400c920000000204802010014d42040301000000004110000000000401010000041081200000000000e10100000048c520000000000000000000040406201000000004110000000420c520000000000061000000043085200
  | 5, 3 => 0x400c920000000400c52000000000000000000004348520000000400852010000010440201000004048420100000214842010000000000002000000004110000000000000030000000000003000000000000000000000000030000000000000000000004010100000400c5200000000000a100000004204120000000410c120000000400c920100000410c920000000000000030000000006101000000000000300000204802010000000000000000000000000300000000000020000043406200000000000610000000400c5200
  | 5, 4 => 0x400c520000000048c9201000002048020100000000000030000000000003000000000000300000000801000000043484200000004140a20000000000c01000000010041201000000004010000000100412000000010440201000000000000100000414c8200000004308520000000324c820000148104403010000000002100000004308520100000000c810000000400852000000020480200000004204120100000048c920000000000000020000020480200000000000000100145048c930000000000000000000000085101
  | 5, 5 => 0x4008520000000420c120000000424062010000000000000000000004110000000430852010000043485201000002048020100000400c920000000048c9201000000000000100000410812000000040085200000000000000200000000c4100000000000000100000000000020000000081101000004340a2000000040085200000000008010000000410c1201000000008410000000400c920000000420c52000000000000003000000008410000000410c92000000010084200000004000a20100000000c41020000042402201
  | 5, 6 => 0x400852000000042440200000000004110000000000c510000000410c120000000000411010000042041200000000000000000000410c920100000100412000000000000000000000008410100000410c120000000410c9200000002048020100000104402010000000000003000004240220000000000811010000000006101000000000610000149100803000000043484200000000000000300000000c11000000000081100000000000000300000410c92010000043485201000002008120100000000000030000042440200
  | 5, 7 => 0x411010000000000003000004100a20000000048842000000043484201000000000000200000204802010000000000001000000080e201000000280e20000141048853010000021085200000000488520100000410c120000000420c1200000000000000100000000000030000000000001000000004010200000000c510000000000000010000000000003000004048420100000000c51010014c4148030000000000000020000021484200000000000000200000430842000014d048413010000040085201
  | 5, 8 => 0x404c420000000400852000000000085101000000000000100000410c9200000000000000300000000401030000043440201000004244120100000048812000000010041200000000008410100000410c92000000040085200000000008410000000420412000000041081201000000000a1000014d048413000000000084101000004344020000000400852010000040085201000000000000000000420412010000042006200000004100a200000004100a2000000000000002000000000000300000000000030000041081201
  | 5, 9 => 0x1044020000000214842000000000000002000004204120100000000000030000000084100000000004010000000400c520000000430412010000000000003000000008010000000210852010000040085200000004344120000000000c01000000021484200000004348520000000400c52000000010440201000000008410000000048c92010014910080301000002108520100000000000000000043402200000000000000200000304c020100000000000030000000000000000000000e101000000180a2000000040006200
  | 5, 10 => 0x40103000004348120000000000000000000000000002000000000a10100000424412000000000084100000000000000200000000000030000021484201000001044020000000420c120000000000c01000000043440201000000000000000000048c92000000000000001000000000610000000410c9201000000000000200000000401020000002806200000000000000200000000c91010000041002200000000000000300000000000010000000000003000000000610000000420c520000000100802000000020081201
  | 5, 11 => 0x401030000000000002000000004110100000420c120000000410c1200000000000000300000048c1201000000000000200000000000020000000081101000004244120100000000000030000000000002000004340220000000000000020000000000001000000004010300000420c5200000000008110000000420c12010000042041200000000000000200145200843010000021085201000000000000200000420c12010000000085100000004000a2010000010440201000000008510100040420413000000000040103
  | 5, 12 => 0x2148420000000400c52010000000000002000004344120100000420c12000000000081101000000004010000141210803000000042041201000000000000100000204802010000000806200000000000000200000400c5200000000004010300000400852000000000000002000002048020000000210802000014104885301000004244120100000410c120100000000000000000000000002000004204120000000000c8100000000000000200000000000020000042002200000000000000200000000021010000000040100
  | 5, 13 => 0x4010000000000c110100000000000010000042041201000000000000300000214842010000000000000000004040e200000002048020100000000000010000000000003000002008120000000410c1201000004148020100000214842010000000000001000004308520000000410c9200000000000a10000000400852000000000000000000004108120000000000021010000000000003000004108120100000324c820100000414802000000021484200000004048420000000000c810100000430022000000000000003
  | 5, 14 => 0xc510000000000000030000043480200000004108120100000400852010000040006201000000000000100000434062000000000002100000004348020000000048852010000040085201000004000620000000000000010000000000000000004204120000000420c52000000020081200000000000610000000410c1201000004304120100000000000020000043006200000000080620000000000000010000040006200000004100a2010000000000002000004200620000000000000020000000000002000004140a200
  | 5, 15 => 0x40085200000000000000000000000021010000000000003000000000e10000000000411010000043440201000000004010200000420402000000040085200000004344120100000324c82010000000000002000000004010300000420c1200000000000000200000424c4200000004140a20000000104402000000000000002000002148420000000048c520000000104402000000040085201000004100220000000410c920000000000c5101000000000000100000410c9201000004204120100000424402000000000000001
  | 5, 16 => 0x42041200000000000a101000004348120100000204802000000000080101000000000a1010000000006101001444348130000000000c41000000000006100000004308520000000214842010000000000000000000000610000000000c910000000000801000000000006101000004204120000000400c92000000021484200001404348530000000100802000000040085201000004148020100000400c520000000410c1201000000484120000000400852010000010041201000000000000200000400852010000043041200
  | 5, 17 => 0x2000002104020100000000000020000000006101000002148420000000400c9201000000000000300000000c4101000000000000100000410c9200000000000000200000048812010000010084201000000000000200000400c52000000000000001000000000000300000434842000014904841300000002148420000000404c420000000048c120000000000c11000000000000003000001044020000000410c1201000000000000200000320c92010000043480200001410488530000000400852000000000000000
  | 5, 18 => 0x1044020000000104402010000040085201000004140220000000100412000000000084101000004040a20100000000000010000040085201000000000000000000400852000000043440200000004348420100000000061010000043085200000000000000200000000000030000000000001000001044020000000000c4102000000008010100000000000030000040085200000000180e20000000434022010000041002201000004148020100000000c010000000214842000000021484200000000000000300000000c9101
  | 5, 19 => 0x434062000000000000002000000000000100000400c9201000000080a200000000280220000000104402000000010440200000000000a10000000100412010000000040102000000000000300000104402010000000000000000000000000100000000000020000020480200000000000a101000000008110000000048c12000000000000000000002148420100000048852010000021484201000004008520100000200842000000004841201000000004010300000434812010000041002200000000080620000000400c9201
  | 5, 20 => 0x104402000000043081201000004200e200000004000a20000000000401000000043481201000002148420000000404842010000010084201000000000000200000420412000000000000003000004240620100000000000020000042440200000004148020100000000000030014420480301000000008010000000000000000000000081101000001044020100000000c1101000000004010300000420412010000010440201000000004010300000104402000000004885200000000000000200000420412000000000000003
  | 5, 21 => 0x420c5200000000000610000000410c920100000000000020000041081200000000000000300000000000030000000040101000004244120000000000401020000004881201000002048020000000048c520100000410812000000042441200001442048030000145200403000000040085200000000000000200000400c920000000000401030000000040100000002148420100000000801010014021484301000004140a200000000004010000000000401000014121080301000000000000200000000841000000000040103
  | 5, 22 => 0x42006200000000488520000000000000010014043485301000000000000300000420c520100000000411010000000002100000000000000000000200812010000000000003000000000000300000410c9200000004204120100000414c82000000020480200000000000610000000000c11010014021484300000000000000100000000000020000043406200001484344130000000400c520100000410812000000000000000000000008410200000000000020000042040201000000000000300000048802010000000002100
  | 5, 23 => 0x4048420100000410c1201000000180e20000000304c0200000004340620100000000401010000021484201000001008420000000048c120000000420412000000000006100000000008510000000414022000000040085201000004000e2000000004884200000000000000200000000401000014043485300000000488520100000400c9201000004348020000000420412000000031084200000004204120000000414802000000000000000000000000000100000000c9100000000000000100000000000000000000000002
  | 5, 24 => 0x200000000c81000000000084100000000000000000000410c920000000000401020000000040102000004308520100000420412010000000000002000002148420000000314c4200000004108120000000304c020100000000c1101000000000000100000434802000000000000003000000000000300000000c41020000043006200000004040620000000000000020004042041301000000000000200000420c12000000000002100000000080a20100000420c5201000004204120000000000000030000042041201
  | 5, 25 => 0x14d42040300000000000a100001481044030100000404c820000000324c820000000000000010000020480200000001008020000000410c920100000400c5200000000484120000000000801010000000000002000004100220000000420c5201000000000000300000414802010000020480200000000000000200000424062010000000084100000000000000000000420c52010014d0488530100000000c910000000424c4201000004000a201000004108120100000410c920000000048412010000000040103
  | 5, 26 => 0x380a200000004204020000000420022000000002806201000000484120100000410c12010000040085200000004040a200000002004020100000400852010000000000002000004040a20100000420412000000004885201000000080e20100000400c9200000000000000300000000000020000042002201000000484020000000204802010000000000002000004344020000000430412000000000080100000000000000100084400853000000000040102000004140e20000000000401000000000000003
  | 5, 27 => 0x4240220000000420402010000000000003000004140a2010000000000000000000000000300000410c920100000410c9200000000000000100000204802010000041081201000000000000100000000c110000000204802010000000000000000004140a20000000400c5201000844008530100000204802000000000080103000004140220100000048c92000000000000002000000000000200000000000020000043085201000004340220000000400c52010000000000000000000484020100000420022000000040085200
  | 5, 28 => 0x801000000042041201000004100220000000420c5201000004100a2000008440085300000004140220100000100c020000000104402010000042041201000004100220100000000000030014104885300000002048020100000048c12010000043480201000842004030000000000000000000000000003000000008410000000314c4200000004300a2000014420480301000000000000200000000c510000000000c0103000000000000000000048842010000000080100000004340620100000424062010000041081201
  | 5, 29 => 0x400c92000000020081200000000000e100000004008520100000324c820000000420062000000000040100000000000000200000430852000000000006100000000000610000000420c1201000004040e200000004240e2000000000000002000001044020000000404062010000010440200000004040a20100000420412000014810440300000000080e2010000042441200000004040a201000000000000200000000401020000004841201000000080a2000000043402201000000008410200000000000020000000000000
  | 5, 30 => 0x48c42000000041402201000004344120000000000021010000000081101000004008520000000048c9200000000000610100000424c02000000000000003000000004110100000434812010000000080100000000080a20000000410c12000000000000002000000004010100000420c520000000000000030000000041101000004300620000000400852010000000000002000000000000200000204802000000000041100000000488120000000000c4101000000000a101000001044020000000000000020000042041200
  | 5, 31 => 0x4200620000000000c8100000000000000000148434413010000004884200000000488020000000000c11000000000080101000000000000200000000000030000042041200000000000000200000000000020000000000003000004200620000000104402000000000000002000000008510000000400852000000000000000000004204120100000048c520000000000c9101000000000000100000000000000000042041201000001044020000000420412010000041081200000000000000200000000000000000043481201
  | 5, 32 => 0x404842010014443481300000000008410200000000c11000000040006200000000000000000000104402000014d420403010000000000002000001044020100000400c9200000004200620000000400c920100000434812000000000000002000002148420100000000c5100000004008520100000204802000000042041200000004204020000000430412010000042002201000000000000100000000c510000000414c820000000000c410000000000c01030000041081200000000000610100000000401020000004841200
  | 5, 33 => 0x2000000008410100000204802010000000000001000000000000300000424412010000043041200000001044020000000000c0103000000000000100000430852000000000002100000004308120100000000c010000000000000030014504881300000000008410000000000000030000041081200000004304120100000000061000000000000000001444348130100000000000010000021484200000000080a200000000000000200000410c92000000000085101000002048020100000420c12010000042041201
  | 5, 34 => 0x400852000014d4204030100000420c52000000000040103000000004010300000000000020000000081101000001044020100000000c11010000000000000000004204120000000400c52000000000000002000000008410000000000c8100000000000000200000410812010000043480200000000000a100000000080e2000014c214843000000000000001000000008010100000000c1101000004000a2000000040085201000000000000200000400c52000000000000003000000008510000000048402010000004885201
  | 5, 35 => 0x2000004240620000000314c4200000004108120000000000c11010000042041201000000000000200000000000010000000000003000000004010300000304c020000000104402000014d0488530100000420402000000000000002000004000a200000002148420000000000000020000000000001000000000610000000400852000000000000002000000000000200000000c510000000000000030000043085200000000008510100000000c5100000000000000300000000c110000000048812010000040484201
  | 5, 36 => 0x2000001044020000000424402010000000000003000000000610000000430852000000040085201000004040a200000004148020100000000c91000000000040100000004344120100000314c420000000324c820100000400852000000000006100001452004030000000400c92010000000000000000000000000100000400c920100000000000020000041002201000000488520000000410c920000000404842010000020480201000000000000300000410c1201000000488520100000000000010000042041201
  | 5, 37 => 0xc0100000000000000200000000000030000000006100000004000a20100000420c12000000000006101001442048030000000410c920000000210852000000000000003000004108120100000000c410000000204802010000000000003000004344020000000000c91000000000002100001444348130000000000000030014121040301000000000a10000000410c1201000004048420100000434852000000043085200000000000000100000048c52000000000000001001404348530000000000000030000000084100
  | 5, 38 => 0x811000000040406200000004340620000000410c92000014c10440300000004040620000000000000020000000000002000004308520000000400c520000000434062000000000000000000004148020100149048c13000000004880200000004200220000000410c9201000002108020000000404c4200000000000000000000400852000000000000003000000488120000000434062010000010440201000004008520000000048812000000000006101000000000a100000004344020000000104402010000043481201
  | 5, 39 => 0x4348520000000000000010000040085201000000000000200000048c920000000414802010000000000000000000000000300000410812000014d0488530000000000000010000000080100000000008510100000000c910100000420412010000004841200000004148020000000000000010000040085201000002148420000000430852000000000040103000000004010200000000000010000043081200000002148420000000210402000000000080101000000000a100000000000000300000414c020000000404c8200
  | 5, 40 => 0x21085201000000380620100000048c52000000000040103000000180e20100000000c410000000214842000000000000002000004040a20100000410c1200000000000610100000400c520000000434802000000021484201000000000e10100000000c9100000004348120100000000000010000000000003000004340a200000004040a200000000000a100000000004010300000200c020100000000c1101000002048020000000410c120000000200402010000042040200001410488530000000434852000000004841201
  | 5, 41 => 0x204802010000042041201001490484130100000434402000000000000000000000180a20100000048c52000000020480201000000488120000000410c920100000400c5201000000004010000000000000020000043406201000004348420000000410812010000000000002000000000000100000000c9100000000488020100000000021000000000000000000004300a20000000410c9201000000000000300000400c9200000000000000300000000401020000000006101000000000a10100000100412000000000000002
  | 5, 42 => 0xc510100000424412010000000084101000000488520000000410c12000000000041100000000000000100000000061010000040085201000004308020000000000000000000000040102000000004010200000420402010000000080100000004240620100000420c52010000040085200000000000000100000420c12000014d4204030000000000801000000000000001000000000000100000410812000000000041101000000000000000000204802000014d048413010000043481201000002048020000000000c5100
  | 5, 43 => 0x300000000801000000042040200000001004120100000000801000000004881201000000000000000000420c520100000410c1201000000000000200000000c5100000000000000200000000000030000000000002000004140a20000000000000000000041480200000002048020000000048c9200001442048030000000304c0201000000000000200000000061000000004840200000000000000300000400c9200000002148420000000400c52000000000000003000000000000100000434802000000000081100
  | 5, 44 => 0x20000010041200000004244020000000048c8200000004308520100000434812000000000040101000000008410100000000000020000004841200000004200620100000000000020000000081101000000000000100000420c1200000001044020000000400852000000043084200000000008010000000210852010000000000001000000008010100000420402000000000000001000004100a200000000004010200000000000010000000040103000000000000100000400c920000000000000030000041081200
  | 5, 45 => 0x21484200000004348020100000420c12010000042441201000000000000200000420c120000000210852000000010440200000004008520000000100842010000041081201000000000000300000420412010000000085100000000000000100000000401020000000000002000000000000300000000000000000010440200000002048020000000000000020000000000002000000000000300000000000000000000084100000004348020000000000061010000000000001000000000000300000400852000000000000001
  | 5, 46 => 0x4340a20000000410c1201000000000000300000400c9200000004108120100000000061000014d04881300000000000000000000434812000000042406200000000000000100000420c120000000404842010000043081200000000000a100000002048020000000000000030000043481201000000000000200145200403000000000000002000000008410000000400852010000020480201000004200620100000400c5201000000000000000000000851000000042040201000000000000300000000401020000004880200
  | 5, 47 => 0x20000043081200000001044020000000404c42000000000000003000004008520000000410c12000000042440201000000000000000000420c52000000000040102000002048020000000048812000000000081101000000000000000000000000020000000000002000000000000200000400c920100000000000030000010440201000000000000200000000000010014843441300000004040620000000414c820000000000061000000041081200000002048020100000000c910000000420412000000010440201
  | 5, 48 => 0x4240620000000320c920000000000000020000000040102000004108120100000000000020000000040101000004240e20100000000000020000000000000000004140220100000000000020014d04841300000002148420000000000801010000042441200001444348130100000000000020000000000001000000000000200000000411000000000000003000004348120000000410c120100000104402010000040085200000000008410100000000000030000000000003000000000000200000000000010000010440200
  | 5, 49 => 0x314c420000000200812010000000040100000000000610000000000000030014810440300000002148420000000420412010000021484201000000000e100000000000610000000404842010000021484200000000000000200000000000000000000000001000002048020000000410c120000000400852010000000000002000000280e200000000000000200000414802000000043485200000000000000100000400c5200000000000000300000048402010000000000003000000000000300000410c12000000000000000
  | 5, 50 => 0x40103000000000000300000430062000000000000000000004108120100000000851000000000080100000002008120100000314c42000000000000003000000000000200000320c9200000000000000200000000411000000042006200000000004010300000000000020000000080100000000180e20100000048c52010000000000003000000000000200000400852000000000000003000004108120000000414c820000000000c910100000000000030014c2148430000000000c110000000000000020014443481300
  | 5, 51 => 0x81100000000000000200000420c520100000000000020000000000003000004300a20000000210402010000000040102000000000610100000000000020000043481200000004100e2000000043481200000004240220000000404842000000000000003000004340220000000430412000000000000002000004344120000000000841000000000000003000002148420100000204802010000020081201000004140e200000004204020000000048c42000000000000001000000008010100000420c52010000000040102
  | 5, 52 => 0x324c8200000004240620100000048c520000000000c410000000000841020000032080200000804244030100000410c9201000001044020000000410c920100000000061010000000040102000002048020000000104402010000000081101000000488520000000434802000000004881201000004308120000000000000020000020040200000000000000300000430852000000043441201000004040620100000214842010000041081201000000000210100000404c4200000004148020000000000000020000042041200
  | 5, 53 => 0x4240620100000324c82000000042040200000000004010300000000c110000000420412010000041081201000000000610100000000000020000041081200000000004010200000000000030000040006201000000080a200000000180a2010000000006101000000000000300000000811000000000000003000001044020000000420c1200000002048020000000410812010000000000002000002048020100000000401020000000000002000000004010300000000000020000000040102000000000a10100000320c0200
  | 5, 54 => 0x410c1200000004308520100000410c9201000000000a101000004244120000000000000010014c42441300000000000000200000420c1200000004108120100000000000030000041081201000000000000200000430412000000000040102000004100a201000000000000000000000401030000004840200000000000000000148104403000000040085201000002008120000000420412000000000000002000004000a200000000000000300000420c5200000000000000100000310c020000000000401010000043406200
  | 5, 55 => 0x200000000401020000000040103000004308020000000400852000000000000003000000000000100000000801010008041081301000000180a2000000004881200000004100a201000000000e1010000000000003000000000000200000000000030004042041301000003104020100000000000020014443481300000004148020000000000811010000000000002000000000000000000214842010000000000003000000180a200000000000000200000000021010000000000002000004008520000000400c5200
  | 5, 56 => 0x2048020000000000801000014420480301000004340620000000000000020000000000002000004308120000000400852000014810440300000004204020000000000000010000042040201000004140e201000004108120000000204802000000043480200000000000000000000048c82000000040085200000000000000300141210803010000004881200000000000000200144434803000000041081200000002148420000000000000030000041480200000000000000200000000c11000000000000003
  | 5, 57 => 0x81100000000000e100000004348120000000324c8200000000000000300000434802000000000000003000004340620000000000401030000043481200000004100e200000000488020000000048c420000000424412010000020480200000004300620000000000000000000000080100000004100a2000000000000002000000000000200000410812010000020480200000000004010200000204802000000000000003000004108120100000204802000000043081200000002148420100144204803000000041081201
  | 5, 58 => 0x4204020000144434813010000000000002000004148020100000000c51000000043406200000000000610000000410812000014420480300
  | 6, 0 => 0xc5100000000000000300000000401000000043480201000000008010000000000841000000000002101000000000610000000420c5201000000000000200000000801000000000000001000000000210000000000841000000000000002000000000e100000000000000300000000c9101000000000000000000000021000000000000002000000000000200000000c91000000000040100000000080a2000000000040100000000280620000000400852010000000000002000000000000200000000c11000000000000002
  | 6, 1 => 0x48c5200000000000000000000000851010000000040102000000000000000000000061010000010440201000000000a10000000000801000000000080101000000000e1000000003802200000000008410100000000000030000000000002000000008510000000000411010000000080101000000000a10000000000c41000000042041200000000000a101000000000000100000000061010000000041101000000000610000000400c520100000000000000000000006101000000000000300000000000030000000084101
  | 6, 2 => 0x84101000000000610000000100802010000000041100000000000210000000000c810000000410c12000000000000003000000008510000000000c410000000048842010000000000000000000080a201000000000000200000000c11000000000000003000000000000300000000021010000004880201000000000a101000000004110000000410c92000000000000003000000000000200000100412000000020480200000000000210100000000c91010000000081101000004240620000000000841000000000040100
  | 6, 3 => 0x85101000000000000200000000000030000000080100000000000000200000400062010000000040101000000008510100000200402000000000040100000004000a2000000000080101000004140a201000000000000000000000401010000000000001000000008010100000000c910100000000851000000000000002000000000000300000000021010000000000001000000004110000000000000020000000040100000000000000200000000000030000000002101000000004010100000000401000000000000003
  | 6, 4 => 0x200000400c9201000000008410000000400852000000041002201000000280e200000000008010100000000061010000041480200000002148420000000000061000000020480200000001044020100000000000030000021484201000000008510100000424062000000000000002000000488120100000420c1201000000004010000000000851010000000084101000000000000200000000411000000000084101000000008110000000000851010000000000002000000484020000000000000020000000000002
  | 6, 5 => 0x10000000000002000000000e101000000000a10100000000c5100000000004110100000000000020000000000002000000008110100000000c8101000004040a20000000000c510000000000c9100000000000a1010000000080100000000180e200000000008110100000000811010000000080100000000000000000000000061000000000041101000000000000000000424022000000000084100000000000000300000000c81000000000040101000004140220100000000851000000000000001000000000e101
  | 6, 6 => 0x61010000000002100000000000a101000000000610100000424062010000000000002000000000a10000000000811000000000002101000000000610000000000c9100000000000a1010000000084100000000008110000000000c91000000010041200000000000000200000000c9101000000000a10100000000c5101000000000a1010000000000000000000000a1010000000000002000000000610000000000851010000000000002000004000a201000000000000000000000c9100000000000a100000000000e101
  | 6, 7 => 0x104402000000000000001000000008510100000000000030000000002100000000000a1010000043406201000000180e200000000008010000000000000020000041081201000004000a20000000400852000000043485200000000000a10000000000851000000000080101000000000000200000000061000000000080101000000008510100000000c11010000002806201000000000210100000000c9101000000000000200000000c9101000000000210100000000851000000000000002000000000e1000000003806200
  | 6, 8 => 0xc8101000000000000200000000000030000000000002000000000000000000000000020000000006101000000000000200000000c51000000000000002000000000000300000400c920000000410c9200000000000a1000000000080101000000000000300000000000020000000041101000000000000200000000801000000000084100000000000000300000000000030000000000001000000000000100000000c910100000000401000000043441201000004040a20100000018022010000000000001000000080e201
  | 6, 9 => 0x40101000000000000300000000000020000000006100000000000610000000000401000000004884200000000000a1010000000000002000000000210000000000000010000000002100000000000000300000000c410100000000000030000043441200000000000610000000000c510000000000811010000000006100000000000610100000000c9101000000280e201000000004110000000000c9101000002048020100000214842000000000000001000000000a10100000000c51010000043484201000000000a100
  | 6, 10 => 0x84101000000000000300000000c0101000000004010100000000c0100000000000610000000000841000000000000001000000000e1010000040006200000000008510000000000c8100000000000a10000000000000030000043484201000000000000300000000c11010000000041101000000000e10100000000000010000000081100000000000a1000000000000001000000000000000000000c910000000000000020000000040101000004344020100000000021010000000000002000000008510100000000c1100
  | 6, 11 => 0xa100000000000a10100000048c12000000000040100000000000e101000000008410000000434842000000000000002000004340a20100000000801000000000006100000000000a1000000000081101000000000000300000000811010000000081100000000004110000000000401000000004840201000004100220000000000000030000000080101000000000a101000000004010100000000841000000021484200000004348020000000000000010000000000003000000008410000000000c91000000000000001
  | 6, 12 => 0x300000000021000000000006100000000004010100000000061000000000084100000000488120000000000851000000000080101000000000a1000000000085100000000000a1010000000000001000000000610100000000811000000000002101000000000e101000000000000200000000061000000040406201000000000610000000000411000000000002100000004340a200000000000210100000000c11010000000000003000000000a1000000000041100000004200220100000420412010000000000003
  | 6, 13 => 0x610000000000851010000004885200000000000a1000000000040101000004340a20000000000801010000042006200000000008010000000000811000000000080100000000000610100000000000030000000085101000000004110000000000851010000021040201000000008510000000410812010000000084100000000000000200000000c110000000000061000000000000002000000000a101000000000000200000000000020000000000003000000484120100000000841000000000002100000000000e100
  | 6, 14 => 0x2101000000000000200000000411000000041480200000000008510100000000021000000000002101000000000a10100000000000000000043441201000000000a1000000042440200000000000000300000000c110000000000000020000004881201000000008010100000000851000000000081100000000000a100000000000000000000214842000000000000003000000000000200000420402010000000000002000000000000200000000000030000000006101000001004120100000424412010000000041100
  | 6, 15 => 0x2100000000000000300000000411010000004885201000000000210100000000c51010000000002101000000000000100000000411010000000000001000000000210100000000c910000000420c520000000000401010000000000000000000000000100000000c5101000000000a1010000000006101000002148420100000410c120100000000c8100000000000a1010000000000003000004348120000000424022000000000041100000000000a1010000043481200000000000e10000000000061000000000000000
  | 6, 16 => 0x2000000008010000000000000030000000006100000000004110000000000c510000000420c120000000000c0100000000004110100000000000030000000080100000000004010000000410c92010000000006101000000000210100000434852000000000085100000000000000300000000000020000041480201000004244020100000000c1101000000000000000000000000020000000080101000000000000200000000801000000000002101000000008510100000048c920100000420062010000000002100
  | 6, 17 => 0x20000000000000000000000610000000000c9101000000008410100000000021010000000000003000000000a101000000000a1000000000002101000000000a10100000000c910100000000c1100000000008410100000048c120000000000c4100000000000210000000210802000000000040101000000004010300000000c8100000000000a10100000000411010000043480200000000000a101000000004010000000000811010000040085200000000000a101000001044020000000424402000000040484200
  | 6, 18 => 0x400062000000004841200000000000e10100000000000010000000081101000000000210100000000061000000000000002000000000000000000420c1201000000008410100000000000010000000080100000000280620100000000c510000000000c41000000000006100000000000e10000000000021010000000000000000000000000000000000811000000000041100000004040620000000000c8100000004140a201000001008020100000000021010000000002101000000004010000000000000010000043406200
  | 6, 19 => 0x801010000042441200000001044020000000000c5100000000000000100000000000030000000002100000000000000300000000801010000000000002000000004110000000000c91010000020081200000000000000200000000c910100000000000030000000000000000000000610000000000000030000000080101000000004010100000000841000000000000003000000000e10100000420c5200000000000000200000100802000000000000003000000180a20100000000000030000000000002
  | 6, 20 => 0x4010000000000801010000000040101000000000610100000000c1100000000000000200000000c91000000041402200000000000000000000000c41000000000002101000000000000100000000811000000000000000000000000000200000000000010000000000002000000080a20000000000c11000000000000003000000000000200000434812010000000084100000000008410100000000000000000000081101000000000e100000000000a1010000000081100000000000000000000000c81000000000084100
  | 6, 21 => 0x8410100000048c5201000000000000200000000c910100000410c92000000000002100000000000a101000000004110000000000000020000000002100000000000000300000000411000000000000003000004008520100000000000020000000080101000000000000000000420412010000041002200000000000000300000000000020000000000003000001044020000000000c4100000000000e1000000000000003000000008410100000000000010000000000002000000000e10100000000851000000000006100
  | 6, 22 => 0x851010000000000003000000008010000000000021000000000000002000000000000200000000c81000000000000002000004344120000000000801010000000084100000000000a10100000000811010000000002101000000000000300000000000020000000000003000000008010000000000061000000041081200000000280e20100000204802010000000000002000000000a10000000400c920100000000c11000000000000003000000004010000000434842010000000081100000000000a100000000180e201
  | 6, 23 => 0x2000000000e1000000000000002000000000e1000000000000000000000008010000000000811010000000000002000000000e101000000000000000000000c5100000000000000200000000000010000000006101000000000000300000000000020000043041200000000008510100000000c410100000000401000000000000002000000004010300000000401010000000000000000000000000200000000811000000042406200000000000e10000000000c4100000000008110000000000000010000000081100
  | 6, 24 => 0x100000000000020000020480200000000000000200000104402010000000081100000000000000300000000061000000000000003000000008010100000000c1100000000000000300000000c1100000000000000300000000000020000000000001000000000000200000000c11000000000000001000000004110100000000000020000000002100000000004110100000000c010000000000c11000000000000003000004040a20000000000c51000000002802201000002048020100000000c41000000000081101
  | 6, 25 => 0x8010100000000000020000000040101000000000000300000000c4100000000000a10000000000000030000004840200000000000000300000000401010000000000001000000000e101000004040620000000000841010000000000003000000000610100000000c0100000000080a20100000048c1201000000488520100000000061010000000000002000000008010000000000841010000000006101000000004110100000400c520000000000c11000000000006100000000000610100000000811010000000006100
  | 6, 26 => 0x210000000000c5101000004008520000000000401000000000000002000000000000100000000401010000000000003000000488020100000414022000000000081100000004008520000000048c520000000000c11010000000041100000000004010000000000c51010000000000002000000000a101000000000000300000400c520100000000000030000000084101000004200620000000000c810000000000c51000000000080100000000008510000000000c9101000000000e100000000000e1010000043406201
  | 6, 27 => 0x100000000c510100000000000030000000085100000004348120100000000000020000000006100000000008110100000000061010000000040101000000000a100000000000a10100000410812010000000000002000004244120000000000061010000000006101000004000a201000000008010000000000851000000000000003000000000000100000000000000000000081100000000000e1000000000000003000000000610000000434412000000000006100000002148420100000000061000000000084101
  | 6, 28 => 0x20000000000002000004100a201000000000000200000000000020000000000002000000008110100000000c010100000434062000000000085101000000000000100000048812000000000085101000000008410100000000000020000041081201000002048020100000000000030000000000003000004008520000000000411010000040484200000000000000300000000c5101000000000000300000000c91000000000006100000000000610100000000c510100000410c920100000000000020000000006100
  | 6, 29 => 0x41402200000000000000300000414802000000000000000000000000000000000000000010000000084100000000000210000000000000030000000000003000000180a20000000000851010000000084101000000000610000000000801000000041480200000000008510100000000411010000000000002000000000a1010000010080200000000000000000000000c51010000000000002000004100a201000000000000100000048852000000042402200000000000210100000000000030000000000003000000000e100
  | 6, 30 => 0xa101000000000000300000000000010000000002101000000000000000000000c91010000000006101000000000a1010000000000003000000000210100000048812010000042041201000000000000100000000c1100000000000000200000000c41000000000000001000004244120100000000000030000000000002000000000e10000000048802010000000040100000000000000200000000021010000000000002000000000a1000000000081100000000000a101000000000000200000000c5100
  | 6, 31 => 0x4110100000000c0101000000004010100000000c5100000000000000300000000000020000000000002000000000610100000048812010000000000002000000000000000000000000000000000000003000004108120000000000000020000000000003000000000210100000000061000000000081100000000000000000000000c51010000000041101000000000000200000000c510000000000c11000000000000003000000000000100000420022000000040006201000000008410000000000000020000000000002
  | 6, 32 => 0x20000000000002000000000000200000000021000000041480201000000000a101000000000610100000000c11010000000000001000000000000200000000c51000000021484201000000000000000000000c110000000410c12010000000000003000000004010100000000c510000000000000030000000000002000000280e2000000000080100000000000e101000000000610000000000061000000000006101000000004010100000400852000000000000001000000004010100000000000020000000006101
  | 6, 33 => 0x401010000000000000000000008410000000000c110000000000021000000000000002000000000a100000000000000300000000000000000000000002000000000000200000000000000000000000002000000000000100000000c91000000000000000000000000000100000000c9100000000000000200000000c91010000000000002000000484020000000000000020000000085100000000008010000000434812000000000002100000000000000300000400c520000000000c9100000000180e2000000020480200
  | 6, 34 => 0x81100000000000a10000000000841000000000000003000000000a10000000000000020000000000003000000000000200000000000030000000084100000004340a20100000000c5100000000000610000000000000020000000006100000000008010000000000c9100000004244120000000000000020000000000003000000000a1010000000000003000004000a20100000000c810000000000021000000000000000000004344120000000000c51000000000000000000000000000000000000841000000000000003
  | 6, 35 => 0x80100000000000000000000000811000000000084101000000000a10100000000c910000000000000000000000081100000000000a10000000000c110100000000000020000000000000000000000610100000204802000000000080100000000008110100000000000000000000041101000004204020100000000021000000043441200000000004110000000000000030000020480201000000008110100000000000020000000002100000000000a10000000000061000000000002100000000000000200000048c5200
  | 6, 36 => 0x4880200000000000210000000000c4101000000004110100000000c51010000000000001000000000e101000000000a100000000000610100000000c910100000000000010000000006100000000008010000000000061000000000080100000000000000300000420c1200000000000000200000000000020000000080100000000000000200000000c9101000000000000300000000801000000000000003000004348020100000000061000000000002101000000180a20000000000021000000000000002000004100a200
  | 6, 37 => 0x210100000000000020000000080100000000000a10100000000061010000000080101000000000610100000000c1101000002008120100000000000020000000006100000000000610100000000061010000000006100000000000a101000002148420000000000841010000000006100000000008010100000000411010000000006100000000004110000000000801000000000000003000000000000300000000801000000040085200000000000610100000000c5100000000000000200000434022010000000000002
  | 6, 38 => 0xc010000000000000010000000000002000000000e10000000048c1201000002148420000000000000010000000000002000000000e1000000000000002000000000e100000000000000300000000061010000000084100000000000000200000000c410000000000c9100000000000000200000000021000000000000001000000008110000000000021000000000006100000004048420100000000811010000000084100000000000000200000000811010000000000003000000008010000000000061010000000081100
  | 6, 39 => 0x41081201000000008410000000000000020000042040200000000000610000000000c010000000000000030000000000003000000000a1010000000081101000000000a1000000000081100000000000000200000000c5100000000000000300000000c51000000020480200000000000e10100000000000020000042441200000000000e10000000000c510000000000c91010000000000002000000000610100000000c410100000000c11010000000000003000000008410000000000c0100000000000000100000000c5101
  | 6, 40 => 0xe10000000000000020000000000002000000000610000000000811000000004841201000002148420000000000c510000000000000000000043480201000000488020000000000000030000000000002000000000000300000000061000000000081100000000000000300000000801000000000040101000000000000200000000c510100000000000020000000000003000000000e10000000000c5100000000000000300000400c52000000000000003000000000000300000000021010000043406201000004100a200
  | 6, 41 => 0x2000000000000300000000c11010000000040102000000000000200000000c1100000000004110100000000000030000000000003000000000610000000000000030000000000002000000008410100000000c0100000000000000200000000000020000000000002000000000000300000000000030000000000002000000000000200000434812000000040484201000000008010100000000000020000000000002000000000000300000000000030000042441201000000000000200000000061000000000000002
  | 6, 42 => 0xc41000000000000003000004340620000000000411010000000000002000000000000200000434842000000000000002000000000610000000000c41010000000000000000000000e1000000000000003000000000000100000048c52010000000080100000000000610100000048c92010000000006100000000000610000000000061000000000000003000000000000200000000000030000000081101000000000000200000000000030000000006100000000000000200000420402000000000006101
  | 6, 43 => 0x8110000000000c4100000000000000200000000c510000000000c51000000000000002000000000e1010000000006100000000000000300000000061010000000000000000000000e100000000000610100000000061010000000006100000004204020100000000061000000000006100000000000610000000000c510100000000c510100000000061000000000000000000000008010100000000000020000000080100000000000000200000000000000000000081101
  | 7, 0 => 0x2000000008010000000000801010000000041100000000000000100000000021000000000006100000000000000000000000c1101000000000a100000000000000000000000000000000000000000000000000000100000000851000000000000001000000000000000000000000010000000006101000000008410100000000c5101000000000000200000000000000000000000001000000004010000000000000010000000000001000000000000000000000000000000000081101000000000000000000000c9100
  | 7, 1 => 0x100000000000000000000000001000000008010000000000811010000000000001000000000000100000000000000000000002100000000000a10000000000c110100000000000000000000085100000000004010000000000c910000000000000010000000000002000000008110000000000841000000000000000000000000610000000000000000000000000000000000000a10100000000000010000000041101000000000a10100000000c91000000000006101000000000e100000000000210100000000c9101
  | 7, 2 => 0x100000000000020000000000000000000000000000000000061000000000080101000000000e101000000000000000000000c5100000000000000000000000000010000000002101000000000e100000000000a10100000000000020000000080100000000000000300000000000000000000006100000000000000000000000021000000000000000000000000610100000000811000000000000000000000000000100000000c510100000000000010000000000001000000008410000000000000000000000041101
  | 7, 3 => 0x811000000000000002000000000000100000000000000000000006100000000000000000000000c5100000000000000000000000000020000000000000000000000000000000000000030000000041101000000000e100000000000610000000000841010000000000003000000000610000000000c510000000000000000000000002101000000000a1010000000000001
  | 8, 0 => 0x10000000000001
  | _, _ => 0
def S31_chAt (s i : Nat) : Nat := fld (S31_CH s (i / 64)) 32 (i % 64)
def S31_cidxH (s h : Nat) : Nat := bsr (S31_chAt s) h 12 0 (S31_CN s)
def S31_cidx (s : Nat) (zs : List Nat) : Nat := S31_cidxH s (hk 0 zs)
def S31_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_15 roots_15 7 s ws hint
  | 1 => checkCutEntry dom_23 roots_23 7 s ws hint
  | 2 => checkCutEntry dom_27 roots_27 5 s ws hint
  | 3 => checkCutEntry dom_30 roots_30 5 s ws hint
  | _ => false
def S31_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S31_cidxH s h
  decide (i < S31_CN s) && (S31_chAt s i == h) && S31_checkCutByIdx s ws (fld (S31_CV s (i / 32)) 52 (i % 32))

def S31_cutHit (s : Nat) (ws : List Nat) : Bool := S31_cutHitH s (hk 0 ws) ws

theorem S31_cutHitH_sound {u ys} (h : S31_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_31 S31_goalM u ys := by
  unfold S31_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold S31_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_15 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_23 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_27 _ hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_30 _ hc
  · contradiction
theorem S31_cutHit_sound {u ys} (h : S31_cutHit u ys = true) : ¬ RunD dom_31 S31_goalM u ys := S31_cutHitH_sound h

def S31_symsG : List (List (Nat × Nat)) := [[(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3)], [(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)], [(0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a, 3), (0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem S31_symsG_ok : S31_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_31 == dom_31) && (applyMoves ms S31_goalM == S31_goalM)) = true := by decide +kernel
def S31_ori (zs : List Nat) : List Nat := pickMin 0 zs S31_symsG zs (hk 0 zs)
theorem S31_ori_ok {u ys} (h : RunD dom_31 S31_goalM u ys) : RunD dom_31 S31_goalM u (S31_ori ys) :=
  pickMin_runD 0 ys h S31_symsG ys (hk 0 ys) S31_symsG_ok h

def S31_Z (s : Nat) := bar dom_31 S31_goalM S31_pairsG S31_r1sG S31_r2sG S31_mpG S31_SD S31_SS S31_NN S31_htAt S31_idxH S31_ori 0 S31_pool6G S31_cutHitH s
private theorem S31_z0 : ∀ i, 0 ≤ i → i < 0 → S31_Z 0 i = true := by omega
private theorem S31_z1 : ∀ i, 0 ≤ i → i < 0 → S31_Z 1 i = true := by omega
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z2 : ∀ i, 0 ≤ i → i < 8 → S31_Z 2 i = true := span_ok (by decide +kernel : span (S31_Z 2) 8 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z3_0 : ∀ i, 0 ≤ i → i < 64 → S31_Z 3 i = true := span_ok (by decide +kernel : span (S31_Z 3) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z3_64 : ∀ i, 64 ≤ i → i < 78 → S31_Z 3 i = true := span_ok (by decide +kernel : span (S31_Z 3) 14 64 = true)
private theorem S31_z3 : ∀ i, 0 ≤ i → i < 78 → S31_Z 3 i = true := (range_split S31_z3_0 S31_z3_64)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z4_0 : ∀ i, 0 ≤ i → i < 64 → S31_Z 4 i = true := span_ok (by decide +kernel : span (S31_Z 4) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z4_64 : ∀ i, 64 ≤ i → i < 128 → S31_Z 4 i = true := span_ok (by decide +kernel : span (S31_Z 4) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z4_128 : ∀ i, 128 ≤ i → i < 192 → S31_Z 4 i = true := span_ok (by decide +kernel : span (S31_Z 4) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z4_192 : ∀ i, 192 ≤ i → i < 256 → S31_Z 4 i = true := span_ok (by decide +kernel : span (S31_Z 4) 64 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z4_256 : ∀ i, 256 ≤ i → i < 320 → S31_Z 4 i = true := span_ok (by decide +kernel : span (S31_Z 4) 64 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z4_320 : ∀ i, 320 ≤ i → i < 384 → S31_Z 4 i = true := span_ok (by decide +kernel : span (S31_Z 4) 64 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z4_384 : ∀ i, 384 ≤ i → i < 448 → S31_Z 4 i = true := span_ok (by decide +kernel : span (S31_Z 4) 64 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z4_448 : ∀ i, 448 ≤ i → i < 484 → S31_Z 4 i = true := span_ok (by decide +kernel : span (S31_Z 4) 36 448 = true)
private theorem S31_z4 : ∀ i, 0 ≤ i → i < 484 → S31_Z 4 i = true := (range_split (range_split (range_split S31_z4_0 S31_z4_64) (range_split S31_z4_128 S31_z4_192)) (range_split (range_split S31_z4_256 S31_z4_320) (range_split S31_z4_384 S31_z4_448)))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z5_0 : ∀ i, 0 ≤ i → i < 64 → S31_Z 5 i = true := span_ok (by decide +kernel : span (S31_Z 5) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z5_64 : ∀ i, 64 ≤ i → i < 128 → S31_Z 5 i = true := span_ok (by decide +kernel : span (S31_Z 5) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z5_128 : ∀ i, 128 ≤ i → i < 192 → S31_Z 5 i = true := span_ok (by decide +kernel : span (S31_Z 5) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z5_192 : ∀ i, 192 ≤ i → i < 256 → S31_Z 5 i = true := span_ok (by decide +kernel : span (S31_Z 5) 64 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z5_256 : ∀ i, 256 ≤ i → i < 320 → S31_Z 5 i = true := span_ok (by decide +kernel : span (S31_Z 5) 64 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z5_320 : ∀ i, 320 ≤ i → i < 384 → S31_Z 5 i = true := span_ok (by decide +kernel : span (S31_Z 5) 64 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z5_384 : ∀ i, 384 ≤ i → i < 448 → S31_Z 5 i = true := span_ok (by decide +kernel : span (S31_Z 5) 64 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z5_448 : ∀ i, 448 ≤ i → i < 512 → S31_Z 5 i = true := span_ok (by decide +kernel : span (S31_Z 5) 64 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z5_512 : ∀ i, 512 ≤ i → i < 576 → S31_Z 5 i = true := span_ok (by decide +kernel : span (S31_Z 5) 64 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z5_576 : ∀ i, 576 ≤ i → i < 640 → S31_Z 5 i = true := span_ok (by decide +kernel : span (S31_Z 5) 64 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z5_640 : ∀ i, 640 ≤ i → i < 704 → S31_Z 5 i = true := span_ok (by decide +kernel : span (S31_Z 5) 64 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z5_704 : ∀ i, 704 ≤ i → i < 768 → S31_Z 5 i = true := span_ok (by decide +kernel : span (S31_Z 5) 64 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z5_768 : ∀ i, 768 ≤ i → i < 832 → S31_Z 5 i = true := span_ok (by decide +kernel : span (S31_Z 5) 64 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z5_832 : ∀ i, 832 ≤ i → i < 896 → S31_Z 5 i = true := span_ok (by decide +kernel : span (S31_Z 5) 64 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z5_896 : ∀ i, 896 ≤ i → i < 960 → S31_Z 5 i = true := span_ok (by decide +kernel : span (S31_Z 5) 64 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z5_960 : ∀ i, 960 ≤ i → i < 1024 → S31_Z 5 i = true := span_ok (by decide +kernel : span (S31_Z 5) 64 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z5_1024 : ∀ i, 1024 ≤ i → i < 1088 → S31_Z 5 i = true := span_ok (by decide +kernel : span (S31_Z 5) 64 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z5_1088 : ∀ i, 1088 ≤ i → i < 1152 → S31_Z 5 i = true := span_ok (by decide +kernel : span (S31_Z 5) 64 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z5_1152 : ∀ i, 1152 ≤ i → i < 1216 → S31_Z 5 i = true := span_ok (by decide +kernel : span (S31_Z 5) 64 1152 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z5_1216 : ∀ i, 1216 ≤ i → i < 1280 → S31_Z 5 i = true := span_ok (by decide +kernel : span (S31_Z 5) 64 1216 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z5_1280 : ∀ i, 1280 ≤ i → i < 1344 → S31_Z 5 i = true := span_ok (by decide +kernel : span (S31_Z 5) 64 1280 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z5_1344 : ∀ i, 1344 ≤ i → i < 1408 → S31_Z 5 i = true := span_ok (by decide +kernel : span (S31_Z 5) 64 1344 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z5_1408 : ∀ i, 1408 ≤ i → i < 1444 → S31_Z 5 i = true := span_ok (by decide +kernel : span (S31_Z 5) 36 1408 = true)
private theorem S31_z5 : ∀ i, 0 ≤ i → i < 1444 → S31_Z 5 i = true := (range_split (range_split (range_split (range_split S31_z5_0 S31_z5_64) (range_split S31_z5_128 (range_split S31_z5_192 S31_z5_256))) (range_split (range_split S31_z5_320 (range_split S31_z5_384 S31_z5_448)) (range_split S31_z5_512 (range_split S31_z5_576 S31_z5_640)))) (range_split (range_split (range_split S31_z5_704 (range_split S31_z5_768 S31_z5_832)) (range_split S31_z5_896 (range_split S31_z5_960 S31_z5_1024))) (range_split (range_split S31_z5_1088 (range_split S31_z5_1152 S31_z5_1216)) (range_split S31_z5_1280 (range_split S31_z5_1344 S31_z5_1408)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z6_0 : ∀ i, 0 ≤ i → i < 64 → S31_Z 6 i = true := span_ok (by decide +kernel : span (S31_Z 6) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z6_64 : ∀ i, 64 ≤ i → i < 128 → S31_Z 6 i = true := span_ok (by decide +kernel : span (S31_Z 6) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z6_128 : ∀ i, 128 ≤ i → i < 192 → S31_Z 6 i = true := span_ok (by decide +kernel : span (S31_Z 6) 64 128 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z6_192 : ∀ i, 192 ≤ i → i < 256 → S31_Z 6 i = true := span_ok (by decide +kernel : span (S31_Z 6) 64 192 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z6_256 : ∀ i, 256 ≤ i → i < 320 → S31_Z 6 i = true := span_ok (by decide +kernel : span (S31_Z 6) 64 256 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z6_320 : ∀ i, 320 ≤ i → i < 384 → S31_Z 6 i = true := span_ok (by decide +kernel : span (S31_Z 6) 64 320 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z6_384 : ∀ i, 384 ≤ i → i < 448 → S31_Z 6 i = true := span_ok (by decide +kernel : span (S31_Z 6) 64 384 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z6_448 : ∀ i, 448 ≤ i → i < 512 → S31_Z 6 i = true := span_ok (by decide +kernel : span (S31_Z 6) 64 448 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z6_512 : ∀ i, 512 ≤ i → i < 576 → S31_Z 6 i = true := span_ok (by decide +kernel : span (S31_Z 6) 64 512 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z6_576 : ∀ i, 576 ≤ i → i < 640 → S31_Z 6 i = true := span_ok (by decide +kernel : span (S31_Z 6) 64 576 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z6_640 : ∀ i, 640 ≤ i → i < 704 → S31_Z 6 i = true := span_ok (by decide +kernel : span (S31_Z 6) 64 640 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z6_704 : ∀ i, 704 ≤ i → i < 768 → S31_Z 6 i = true := span_ok (by decide +kernel : span (S31_Z 6) 64 704 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z6_768 : ∀ i, 768 ≤ i → i < 832 → S31_Z 6 i = true := span_ok (by decide +kernel : span (S31_Z 6) 64 768 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z6_832 : ∀ i, 832 ≤ i → i < 896 → S31_Z 6 i = true := span_ok (by decide +kernel : span (S31_Z 6) 64 832 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z6_896 : ∀ i, 896 ≤ i → i < 960 → S31_Z 6 i = true := span_ok (by decide +kernel : span (S31_Z 6) 64 896 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z6_960 : ∀ i, 960 ≤ i → i < 1024 → S31_Z 6 i = true := span_ok (by decide +kernel : span (S31_Z 6) 64 960 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z6_1024 : ∀ i, 1024 ≤ i → i < 1088 → S31_Z 6 i = true := span_ok (by decide +kernel : span (S31_Z 6) 64 1024 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z6_1088 : ∀ i, 1088 ≤ i → i < 1152 → S31_Z 6 i = true := span_ok (by decide +kernel : span (S31_Z 6) 64 1088 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z6_1152 : ∀ i, 1152 ≤ i → i < 1180 → S31_Z 6 i = true := span_ok (by decide +kernel : span (S31_Z 6) 28 1152 = true)
private theorem S31_z6 : ∀ i, 0 ≤ i → i < 1180 → S31_Z 6 i = true := (range_split (range_split (range_split (range_split S31_z6_0 S31_z6_64) (range_split S31_z6_128 S31_z6_192)) (range_split (range_split S31_z6_256 S31_z6_320) (range_split S31_z6_384 (range_split S31_z6_448 S31_z6_512)))) (range_split (range_split (range_split S31_z6_576 S31_z6_640) (range_split S31_z6_704 (range_split S31_z6_768 S31_z6_832))) (range_split (range_split S31_z6_896 S31_z6_960) (range_split S31_z6_1024 (range_split S31_z6_1088 S31_z6_1152)))))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z7_0 : ∀ i, 0 ≤ i → i < 64 → S31_Z 7 i = true := span_ok (by decide +kernel : span (S31_Z 7) 64 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z7_64 : ∀ i, 64 ≤ i → i < 128 → S31_Z 7 i = true := span_ok (by decide +kernel : span (S31_Z 7) 64 64 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z7_128 : ∀ i, 128 ≤ i → i < 166 → S31_Z 7 i = true := span_ok (by decide +kernel : span (S31_Z 7) 38 128 = true)
private theorem S31_z7 : ∀ i, 0 ≤ i → i < 166 → S31_Z 7 i = true := (range_split S31_z7_0 (range_split S31_z7_64 S31_z7_128))
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z8 : ∀ i, 0 ≤ i → i < 13 → S31_Z 8 i = true := span_ok (by decide +kernel : span (S31_Z 8) 13 0 = true)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
private theorem S31_z9 : ∀ i, 0 ≤ i → i < 1 → S31_Z 9 i = true := span_ok (by decide +kernel : span (S31_Z 9) 1 0 = true)
theorem S31_checked (s : Nat) (hs : s ≤ 9) : ∀ i < S31_NN s, S31_Z s i = true := by
  interval_cases s
  · exact fun i hi => S31_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z5 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z6 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z7 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z8 i (Nat.zero_le i) hi
  · exact fun i hi => S31_z9 i (Nat.zero_le i) hi
def S31_RootG (s : Nat) : Bool :=
  scr dom_31 S31_goalM s S31_pool6G S31_xsM || S31_cutHit s (S31_ori S31_xsM) || found S31_SS S31_NN S31_idx s (S31_ori S31_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S31_rootChecked : span S31_RootG 6 4 = true := by decide +kernel

theorem S31_proper_failG : ∀ zs ∈ S31_xsM.sublists, zs ≠ S31_xsM → unorientedCov S31_pairsG zs = false := by decide +kernel

theorem S31_noRunFull (s : Nat) (hs : s ≤ 9) (h : RunD dom_31 S31_goalM s S31_xsM) : False := by
  have hmin : 4 ≤ s := by
    have hl := run_len h; change 5 ≤ s + 1 at hl; omega
  have hr := span_ok S31_rootChecked s hmin (by omega)
  unfold S31_RootG at hr
  rw [scr_no S31_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S31_cutHit_sound hcut (S31_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S31_SD_eq (by decide +kernel) S31_ori_ok S31_cutHitH_sound S31_checked s hs _ hf.1 (Run.perm hf.2 (S31_ori_ok h))

theorem S31_noCircuit : Lower dom_31 roots_31 goal_31 10 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_31 goal_31 := by
    have h0 : isConstB dom_31 goal_31 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S31_xsM ∧ ws.Perm zs := by
    refine ⟨S31_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S31_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S31_xsM
  · subst heq; exact S31_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S31_pairsG (by decide +kernel) hrun'
    have hbad := S31_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_31 : Lower dom_31 roots_31 goal_31 10 := S31_noCircuit

def S63_pairsG : List (Nat × Nat) := [(3, 7), (3, 11), (3, 35), (5, 7), (5, 13), (5, 37), (5, 69), (6, 7), (6, 14), (6, 38), (9, 11), (9, 13), (9, 73), (10, 11), (10, 14), (10, 42), (12, 13), (12, 14), (33, 35), (33, 37), (33, 97), (34, 35), (34, 38), (34, 42), (36, 37), (36, 38), (40, 42), (41, 43), (41, 45), (41, 105), (44, 45), (44, 46), (65, 69), (65, 73), (65, 97), (67, 71), (67, 75), (67, 99), (68, 69), (70, 71), (70, 78), (70, 102), (72, 73), (74, 75), (74, 78), (74, 106), (76, 77), (76, 78), (96, 97), (98, 99), (98, 102), (98, 106), (100, 101), (100, 102), (104, 105), (104, 106), (108, 109), (108, 110)]
def S63_r1sG : List Nat := [3, 3, 3, 5, 5, 5, 5, 6, 6, 6, 9, 9, 9, 10, 10, 10, 12, 12, 33, 33, 33, 34, 34, 34, 36, 36, 40, 41, 41, 41, 44, 44, 65, 65, 65, 67, 67, 67, 68, 70, 70, 70, 72, 74, 74, 74, 76, 76, 96, 98, 98, 98, 100, 100, 104, 104, 108, 108]
def S63_r2sG : List Nat := [7, 11, 35, 7, 13, 37, 69, 7, 14, 38, 11, 13, 73, 11, 14, 42, 13, 14, 35, 37, 97, 35, 38, 42, 37, 38, 42, 43, 45, 105, 45, 46, 69, 73, 97, 71, 75, 99, 69, 71, 78, 102, 73, 75, 78, 106, 77, 78, 97, 99, 102, 106, 101, 102, 105, 106, 109, 110]
def S63_mpG : Nat := 0x3ffffffffffffff
def S63_pool6G : List Nat := []
def S63_xsM : List Nat := roots_63.map (· &&& dom_63)
def S63_goalM : Nat := goal_63 &&& dom_63
def S63_NN : Nat → Nat
  | _ => 0
def S63_HT : Nat → Nat → Nat
  | _, _ => 0
def S63_dictB : Nat → Nat → Nat
  | _, _ => 0
def S63_stateB : Nat → Nat → Nat → Nat
  | _, _, _ => 0
def S63_stateW : Nat → Nat
  | _ => 0
def S63_wireAt (i : Nat) : Nat := sprW (fld (S63_dictB (i / 128) (i / 8 % 16)) 64 (i % 8))
def S63_stateWires : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S63_wireAt (fld ids 1 0) :: S63_stateWires n (ids >>> 1)
def S63_S (s j : Nat) : List Nat :=
  let packed := fld (S63_stateB s (j / 256) (j / 16 % 16)) (S63_stateW s) (j % 16)
  S63_stateWires (packed &&& 15) (packed >>> 4)

def S63_wireSAt (i : Nat) : Nat := if i < 0 then S63_wireAt i else 0
def S63_wireDAt (i : Nat) : Nat × Nat × Nat := let w := S63_wireSAt i; (w, projBit S63_r1sG w, projBit S63_r2sG w)
theorem S63_wireDAt_eq (i : Nat) :
    S63_wireDAt i = (let w := if i < 0 then S63_wireAt i else 0; (w, projBit S63_r1sG w, projBit S63_r2sG w)) := rfl
def S63_stateWiresD : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | n + 1, ids => S63_wireDAt (fld ids 1 0) :: S63_stateWiresD n (ids >>> 1)
def S63_stateWiresS : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, ids => S63_wireSAt (fld ids 1 0) :: S63_stateWiresS n (ids >>> 1)
def S63_SD (s j : Nat) : List (Nat × Nat × Nat) :=
  let packed := fld (S63_stateB s (j / 256) (j / 16 % 16)) (S63_stateW s) (j % 16)
  S63_stateWiresD (packed &&& 15) (packed >>> 4)
def S63_SS (s j : Nat) : List Nat :=
  let packed := fld (S63_stateB s (j / 256) (j / 16 % 16)) (S63_stateW s) (j % 16)
  S63_stateWiresS (packed &&& 15) (packed >>> 4)
theorem S63_stateWiresD_eq (n ids : Nat) :
    S63_stateWiresD n ids = (S63_stateWiresS n ids).map (fun w => (w, projBit S63_r1sG w, projBit S63_r2sG w)) := by
  induction n generalizing ids with
  | zero => rfl
  | succ n ih => simp [S63_stateWiresD, S63_stateWiresS, S63_wireSAt, S63_wireDAt_eq, ih]
theorem S63_SD_eq (s j : Nat) :
    S63_SD s j = (S63_SS s j).map (fun w => (w, projBit S63_r1sG w, projBit S63_r2sG w)) :=
  S63_stateWiresD_eq _ _

def S63_htAt (s i : Nat) : Nat := fld (S63_HT s (i / 64)) 32 (i % 64)
def S63_idxH (s h : Nat) : Nat := bsr (S63_htAt s) h 1 0 (S63_NN s)
def S63_idx (s : Nat) (zs : List Nat) : Nat := S63_idxH s (hk 0 zs)
def S63_CN : Nat → Nat
  | 5 => 1
  | 6 => 1
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | _ => 0
def S63_CH : Nat → Nat → Nat
  | 5, 0 => 0x8166842f
  | 6, 0 => 0x8166842f
  | 7, 0 => 0x8166842f
  | 8, 0 => 0x8166842f
  | 9, 0 => 0x8166842f
  | 10, 0 => 0x8166842f
  | _, _ => 0
def S63_CV : Nat → Nat → Nat
  | _, _ => 0
def S63_chAt (s i : Nat) : Nat := fld (S63_CH s (i / 64)) 32 (i % 64)
def S63_cidxH (s h : Nat) : Nat := bsr (S63_chAt s) h 2 0 (S63_CN s)
def S63_cidx (s : Nat) (zs : List Nat) : Nat := S63_cidxH s (hk 0 zs)
def S63_checkCutByIdx (s : Nat) (ws : List Nat) (hint : Nat) : Bool :=
  match hint &&& 255 with
  | 0 => checkCutEntry dom_31 roots_31 10 s ws hint
  | _ => false
def S63_cutHitH (s h : Nat) (ws : List Nat) : Bool :=
  let i := S63_cidxH s h
  decide (i < S63_CN s) && (S63_chAt s i == h) && S63_checkCutByIdx s ws (fld (S63_CV s (i / 32)) 52 (i % 32))

def S63_cutHit (s : Nat) (ws : List Nat) : Bool := S63_cutHitH s (hk 0 ws) ws

theorem S63_cutHitH_sound {u ys} (h : S63_cutHitH u (hk 0 ys) ys = true) : ¬ RunD dom_63 S63_goalM u ys := by
  unfold S63_cutHitH at h
  simp only [Bool.and_eq_true] at h
  have hc := h.2
  unfold S63_checkCutByIdx at hc
  split at hc
  · exact checkCutEntry_sound (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_31 _ hc
  · contradiction
theorem S63_cutHit_sound {u ys} (h : S63_cutHit u ys = true) : ¬ RunD dom_63 S63_goalM u ys := S63_cutHitH_sound h

def S63_symsG : List (List (Nat × Nat)) := [[(0xff00ff0000000000ff00ff0000000000ff00ff0000000000ff00ff00, 24)]]
theorem S63_symsG_ok : S63_symsG.all (fun ms => ms.all moveOK256 && (applyMoves ms dom_63 == dom_63) && (applyMoves ms S63_goalM == S63_goalM)) = true := by decide +kernel
def S63_ori (zs : List Nat) : List Nat := pickMin 0 zs S63_symsG zs (hk 0 zs)
theorem S63_ori_ok {u ys} (h : RunD dom_63 S63_goalM u ys) : RunD dom_63 S63_goalM u (S63_ori ys) :=
  pickMin_runD 0 ys h S63_symsG ys (hk 0 ys) S63_symsG_ok h

def S63_Z (s : Nat) := bar dom_63 S63_goalM S63_pairsG S63_r1sG S63_r2sG S63_mpG S63_SD S63_SS S63_NN S63_htAt S63_idxH S63_ori 0 S63_pool6G S63_cutHitH s
private theorem S63_z0 : ∀ i, 0 ≤ i → i < 0 → S63_Z 0 i = true := by omega
private theorem S63_z1 : ∀ i, 0 ≤ i → i < 0 → S63_Z 1 i = true := by omega
private theorem S63_z2 : ∀ i, 0 ≤ i → i < 0 → S63_Z 2 i = true := by omega
private theorem S63_z3 : ∀ i, 0 ≤ i → i < 0 → S63_Z 3 i = true := by omega
private theorem S63_z4 : ∀ i, 0 ≤ i → i < 0 → S63_Z 4 i = true := by omega
private theorem S63_z5 : ∀ i, 0 ≤ i → i < 0 → S63_Z 5 i = true := by omega
private theorem S63_z6 : ∀ i, 0 ≤ i → i < 0 → S63_Z 6 i = true := by omega
private theorem S63_z7 : ∀ i, 0 ≤ i → i < 0 → S63_Z 7 i = true := by omega
private theorem S63_z8 : ∀ i, 0 ≤ i → i < 0 → S63_Z 8 i = true := by omega
private theorem S63_z9 : ∀ i, 0 ≤ i → i < 0 → S63_Z 9 i = true := by omega
private theorem S63_z10 : ∀ i, 0 ≤ i → i < 0 → S63_Z 10 i = true := by omega
theorem S63_checked (s : Nat) (hs : s ≤ 10) : ∀ i < S63_NN s, S63_Z s i = true := by
  interval_cases s
  · exact fun i hi => S63_z0 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z1 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z2 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z3 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z4 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z5 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z6 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z7 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z8 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z9 i (Nat.zero_le i) hi
  · exact fun i hi => S63_z10 i (Nat.zero_le i) hi
def S63_RootG (s : Nat) : Bool :=
  scr dom_63 S63_goalM s S63_pool6G S63_xsM || S63_cutHit s (S63_ori S63_xsM) || found S63_SS S63_NN S63_idx s (S63_ori S63_xsM)

set_option maxRecDepth 40000 in
set_option maxHeartbeats 0 in
theorem S63_rootChecked : span S63_RootG 6 5 = true := by decide +kernel

theorem S63_proper_failG : ∀ zs ∈ S63_xsM.sublists, zs ≠ S63_xsM → unorientedCov S63_pairsG zs = false := by decide +kernel

theorem S63_noRunFull (s : Nat) (hs : s ≤ 10) (h : RunD dom_63 S63_goalM s S63_xsM) : False := by
  have hmin : 5 ≤ s := by
    have hl := run_len h; change 6 ≤ s + 1 at hl; omega
  have hr := span_ok S63_rootChecked s hmin (by omega)
  unfold S63_RootG at hr
  rw [scr_no S63_pool6G h, Bool.false_or, Bool.or_eq_true] at hr
  rcases hr with hcut | hf
  · exact S63_cutHit_sound hcut (S63_ori_ok h)
  · rw [found, Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hf
    exact bar_all (by decide +kernel) rfl rfl (by decide +kernel) S63_SD_eq (by decide +kernel) S63_ori_ok S63_cutHitH_sound S63_checked s hs _ hf.1 (Run.perm hf.2 (S63_ori_ok h))

theorem S63_noCircuit : Lower dom_63 roots_63 goal_63 11 := by
  intro p bank hr ha
  by_contra! hsmall
  have hnc : ¬ IsConst dom_63 goal_63 := by
    have h0 : isConstB dom_63 goal_63 = false := by decide +kernel
    intro h; rw [(isConstB_iff _ _).2 h] at h0; contradiction
  obtain ⟨s, ws, hs_le, hnd, hws_sub, hrun⟩ := reach_to_run (by decide +kernel) hnc hr ha
  have hperm_sub : ∃ zs, zs.Sublist S63_xsM ∧ ws.Perm zs := by
    refine ⟨S63_xsM.filter (fun x => decide (x ∈ ws)), List.filter_sublist, ?_⟩
    refine (List.perm_ext_iff_of_nodup hnd (List.Nodup.filter _ (by decide +kernel : S63_xsM.Nodup))).2 ?_
    intro x; simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun hx => ⟨hws_sub x hx, hx⟩, fun h => h.2⟩
  obtain ⟨zs, hsub, hpz⟩ := hperm_sub
  have hrun' := Run.perm hpz hrun
  by_cases heq : zs = S63_xsM
  · subst heq; exact S63_noRunFull s (by omega) hrun'
  · have hcov := unorientedCov_ok (by decide +kernel) S63_pairsG (by decide +kernel) hrun'
    have hbad := S63_proper_failG zs (List.mem_sublists.2 hsub) heq
    rw [hcov] at hbad; contradiction

theorem low_63 : Lower dom_63 roots_63 goal_63 11 := S63_noCircuit

def domR : Nat := 0xffffffffffffffff
def goalR : Nat := 0xeeeaeaa0ece8e880eeeaeaa0ece8e880eeeaeaa0ece8e880eeeaeaa0ece8e880
def rootsR : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]
def isoMvR : List (Nat × Nat) := [(0xffff000000000000ffff000000000000ffff000000000000ffff0000, 16), (0xffff0000ffff00000000000000000000ffff0000ffff0000, 48)]
theorem lowR : Lower domR rootsR goalR 11 :=
  lower_iso isoMvR (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) low_63

def pt6 (r : Nat) : Fin 6 → Bool := fun i => r.testBit i.val
theorem rootsR_bits : ∀ r : Fin 64, rootsR.map (·.testBit r.val) = List.ofFn (pt6 r.val) := by decide +kernel
theorem domR_lt : ∀ r : Fin 64, domR.testBit r.val = true := by decide +kernel
theorem lower_to_circuit6 (f : (Fin 6 → Bool) → Bool) (T lb : Nat)
    (hT : ∀ r : Fin 64, T.testBit r.val = f (pt6 r.val))
    (hncT : ¬ IsConst domR T)
    (hlow : Lower domR rootsR T lb) :
    ∀ t : ℕ, HasCircuitSize 6 f t → lb ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hsup0 : ∀ v ∈ rootsR, Avail mask256 rootsR v := fun v hv => Or.inr ⟨v, hv, rfl⟩
  obtain ⟨p, bank, hp, hr, hsup⟩ := execN_reach C.gates rootsR hfan 0 rootsR rootsR rfl hsup0
  set out := (execN C.gates rootsR).getD C.output 0
  have hout : out &&& domR = T &&& domR := by
    apply Nat.eq_of_testBit_eq; intro r
    rw [Nat.testBit_and, Nat.testBit_and]
    by_cases hlt : r < 64
    · rw [domR_lt ⟨r, hlt⟩, Bool.and_true, Bool.and_true]
      have h1 := execN_bit C.gates rootsR r (by omega) (fun g hg => (hfan g hg).1)
      have h2 := congrArg (fun l => l.getD C.output false) h1
      rw [rootsR_bits ⟨r, hlt⟩] at h2
      have hgd : ((execN C.gates rootsR).map (·.testBit r)).getD C.output false =
          out.testBit r := by
        simp only [out, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases (execN C.gates rootsR)[C.output]? with | none => simp | some v => rfl
      rw [hgd] at h2
      exact h2.trans ((hev (pt6 r)).trans (hT ⟨r, hlt⟩).symm)
    · have hd : domR.testBit r = false := by
        apply Nat.testBit_lt_two_pow
        have h64 : domR < 2 ^ 64 := by decide
        exact lt_of_lt_of_le h64 (Nat.pow_le_pow_right (by omega) (by omega))
      rw [hd, Bool.and_false, Bool.and_false]
  have hav_out : Avail mask256 bank out := by
    by_cases hi : C.output < (execN C.gates rootsR).length
    · exact hsup _ (getD_mem hi)
    · rw [show out = 0 from List.getD_eq_default _ _ (by omega)]; exact Or.inl (Or.inl (by simp))
  have hd63 : domR &&& mask256 = domR := by decide
  have hm256 : mask256 &&& mask256 = mask256 := by decide
  have houtm : (out &&& mask256) &&& domR = T &&& domR := by
    rw [Nat.and_assoc, Nat.and_comm mask256 domR, hd63, hout]
  have hnc_m : ¬ IsConst domR (out &&& mask256) := fun hc => hncT (by rcases hc with h0 | h1; exact Or.inl (houtm.symm.trans h0); exact Or.inr (houtm.symm.trans h1))
  have hnc_256 : ¬ IsConst mask256 out := fun hc => hnc_m (by
    rcases hc with h0 | h1
    · exact Or.inl (by rw [h0]; simp)
    · exact Or.inr (by rw [h1, Nat.and_comm, hd63]))
  obtain ⟨s, ws, hs, _, hws, hrun⟩ := reach_to_run hm256 hnc_256 hr hav_out
  have hws63 : ∀ w ∈ ws, Avail domR rootsR w := fun w hw => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hws w hw)
    exact Or.inr ⟨u, hu, by rw [Nat.and_assoc, Nat.and_comm mask256 domR, hd63]⟩
  obtain ⟨q, next, hq, hav_q, hqp⟩ := contraction hd63 hd63 hnc_m hrun (show NatReach domR rootsR 0 rootsR from rfl) hws63
  have hL := hlow q next hq (avail_of_eq houtm hav_q)
  show lb ≤ t
  have : C.gates.length ≤ t := hsz
  omega

def wit : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨PEqualNP.CircuitLowerBounds.GateOp.or, [3, 4]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [4, 3]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [1, 5]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [0, 1]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [2, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [2, 6]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [8, 11]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [7, 0]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [12, 13]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.or, [10, 14]⟩, ⟨PEqualNP.CircuitLowerBounds.GateOp.and, [9, 15]⟩], 16⟩

theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830502467496064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨wit, by simp [wit, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩

theorem hT6 : ∀ r : Fin 64, goalR.testBit r.val = (17215830502467496064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830502467496064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (17215830502467496064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goalR 11 hT6 (by unfold IsConst; decide) lowR

end PEqualNP.Outside.V_meta_79522__k11_aux

theorem PEqualNP.Outside.V_meta_79522__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830502467496064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215830502467496064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_79522__k11_aux.upper, PEqualNP.Outside.V_meta_79522__k11_aux.lower⟩

