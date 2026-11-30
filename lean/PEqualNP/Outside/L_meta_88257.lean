import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88257

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def fullMask : Nat := 0xffffffffffffffff

abbrev Masked (mask w : Nat) : Prop := w &&& mask = w

def bsel {α : Type} (c : Bool) (t f : α) : α := Bool.rec f t c

theorem bsel_true {α : Type} (t f : α) : bsel true t f = t := rfl
theorem bsel_false {α : Type} (t f : α) : bsel false t f = f := rfl

theorem beq_false_ne {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

theorem ne_of_beq_false {a b : Nat} (h : Nat.beq a b = false) : a ≠ b := by
  intro e; subst e; rw [Nat.beq_refl] at h; exact Bool.noConfusion h

theorem masked_zero (mask : Nat) : Masked mask 0 := by
  unfold Masked; simp

theorem masked_self (mask : Nat) : Masked mask mask := by
  unfold Masked; simp

theorem masked_land_right (mask w : Nat) : Masked mask (w &&& mask) := by
  unfold Masked; apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and]

theorem masked_xor {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    Masked mask (a ^^^ b) := by
  unfold Masked at ha hb ⊢
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and, Nat.testBit_xor] at ea eb ⊢
  cases hm : mask.testBit i <;> simp_all

theorem xor_cancel_left (mask v : Nat) : mask ^^^ (mask ^^^ v) = v := by
  apply Nat.eq_of_testBit_eq; intro i; simp

theorem masked_sub_and {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (w &&& mask) &&& cut = w &&& cut := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and] at es ⊢
  cases hc : cut.testBit i <;> simp_all

theorem masked_sub_xor {mask cut w : Nat} (sub : mask &&& cut = cut) :
    (mask ^^^ w) &&& cut = cut ^^^ (w &&& cut) := by
  apply Nat.eq_of_testBit_eq; intro i
  have es := congrArg (fun x => x.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at es ⊢
  cases hc : cut.testBit i <;> simp_all

def canon (mask w : Nat) : Nat :=
  let v := w &&& mask
  bsel (Nat.beq v 0 || Nat.beq v mask) 0
    (let iv := mask ^^^ v; bsel (Nat.blt v iv) v iv)

theorem canon_zero (mask : Nat) : canon mask 0 = 0 := by
  unfold canon; simp [bsel]

theorem canon_self (mask : Nat) : canon mask mask = 0 := by
  unfold canon; simp [bsel]

theorem canon_land (mask w : Nat) : canon mask (w &&& mask) = canon mask w := by
  unfold canon; dsimp only; rw [masked_land_right mask w]

theorem canon_cases (mask w : Nat) :
    (canon mask w = 0 ∧ (w &&& mask = 0 ∨ w &&& mask = mask)) ∨
    (canon mask w ≠ 0 ∧ (canon mask w = w &&& mask ∨ canon mask w = mask ^^^ (w &&& mask))) := by
  unfold canon; dsimp only
  set v := w &&& mask
  by_cases hv0 : v = 0
  · left; rw [hv0]; simp [bsel]
  · by_cases hvm : v = mask
    · left; rw [hvm]; simp [bsel]
    · right
      rw [beq_false_ne hv0, beq_false_ne hvm]
      simp only [Bool.or_false, bsel_false]
      cases hlt : Nat.blt v (mask ^^^ v)
      · rw [bsel_false]
        refine ⟨?_, Or.inr rfl⟩
        intro hz
        have e := congrArg (fun x => mask ^^^ x) hz
        rw [xor_cancel_left] at e
        exact hvm (by simpa using e)
      · rw [bsel_true]; exact ⟨hv0, Or.inl rfl⟩

theorem canon_masked (mask w : Nat) : Masked mask (canon mask w) := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · rw [h0]; exact masked_zero mask
  · rw [h1]; exact masked_land_right mask w
  · rw [h2]; exact masked_xor (masked_self mask) (masked_land_right mask w)

theorem canon_xor_mask (mask w : Nat) : canon mask (mask ^^^ w) = canon mask w := by
  have hsub : (mask ^^^ w) &&& mask = mask ^^^ (w &&& mask) := masked_sub_xor (masked_self mask)
  unfold canon; dsimp only
  rw [hsub]
  generalize hv : w &&& mask = v
  set iv := mask ^^^ v
  have hiv : mask ^^^ iv = v := xor_cancel_left mask v
  rw [hiv]
  by_cases hv0 : v = 0
  · have hivm : iv = mask := by simp [iv, hv0]
    rw [hv0, hivm]; simp [bsel]
  · by_cases hvm : v = mask
    · have hiv0 : iv = 0 := by simp [iv, hvm]
      rw [hvm, hiv0]; simp [bsel]
    · have hiv0 : iv ≠ 0 := by
        intro h; apply hvm
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
      have hivm : iv ≠ mask := by
        intro h; apply hv0
        have e := congrArg (fun x => mask ^^^ x) h
        rw [hiv] at e; simpa using e
      rw [beq_false_ne hv0, beq_false_ne hvm, beq_false_ne hiv0, beq_false_ne hivm]
      simp only [Bool.or_false, bsel_false]
      have hne : v ≠ iv := by
        intro h
        have hm0 : mask = 0 := by
          apply Nat.eq_of_testBit_eq; intro i
          have ei := congrArg (fun x => x.testBit i) h
          simp only [iv, Nat.testBit_xor] at ei
          cases hv' : v.testBit i <;> cases hm' : mask.testBit i <;> simp_all
        have : v = 0 := by rw [← hv, hm0]; simp
        exact hv0 this
      by_cases hlt : v < iv
      · have h1 : Nat.blt v iv = true := Nat.blt_eq.mpr hlt
        have h2 : Nat.blt iv v = false := by cases h : Nat.blt iv v; rfl; have := Nat.blt_eq.mp h; omega
        rw [h1, h2, bsel_true, bsel_false]
      · have hgt : iv < v := by omega
        have h1 : Nat.blt v iv = false := by cases h : Nat.blt v iv; rfl; have := Nat.blt_eq.mp h; omega
        have h2 : Nat.blt iv v = true := Nat.blt_eq.mpr hgt
        rw [h1, h2, bsel_false, bsel_true]

theorem canon_idem (mask w : Nat) : canon mask (canon mask w) = canon mask w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · rw [h0, canon_zero]
  · calc canon mask (canon mask w) = canon mask (w &&& mask) := by rw [h1]
      _ = canon mask w := canon_land mask w
  · calc canon mask (canon mask w) = canon mask (mask ^^^ (w &&& mask)) := by rw [h2]
      _ = canon mask (w &&& mask) := canon_xor_mask mask (w &&& mask)
      _ = canon mask w := canon_land mask w

theorem canon_submask {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w ≠ 0) :
    canon cut (canon mask w) = canon cut w := by
  rcases canon_cases mask w with ⟨h0, _⟩ | ⟨_, h1 | h2⟩
  · exact absurd h0 hc
  · rw [h1, ← canon_land cut (w &&& mask), masked_sub_and sub, canon_land]
  · rw [h2, ← canon_land cut (mask ^^^ (w &&& mask)), masked_sub_xor sub, masked_sub_and sub]
    rw [← masked_sub_xor (masked_self cut), canon_land, canon_xor_mask]

theorem canon_submask_zero {mask cut w : Nat} (sub : mask &&& cut = cut) (hc : canon mask w = 0) :
    canon cut w = 0 := by
  rcases canon_cases mask w with ⟨_, h0 | hm⟩ | ⟨hne, _⟩
  · rw [← canon_land cut w, ← masked_sub_and sub, h0]; simp [canon_zero]
  · rw [← canon_land cut w, ← masked_sub_and sub, hm, sub, canon_self]
  · exact absurd hc hne

theorem canon_testBit_eq {mask w p n : Nat} (hp : mask.testBit p = true) (hn : mask.testBit n = true) :
    ((canon mask w).testBit p = (canon mask w).testBit n) ↔ (w.testBit p = w.testBit n) := by
  rcases canon_cases mask w with ⟨h0, h1 | h2⟩ | ⟨_, h1 | h2⟩
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h1
    have e2 := congrArg (fun x => x.testBit n) h1
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h0]
    have e1 := congrArg (fun x => x.testBit p) h2
    have e2 := congrArg (fun x => x.testBit n) h2
    simp [Nat.testBit_and, hp, hn] at e1 e2 ⊢; simp [e1, e2]
  · rw [h1]; simp [Nat.testBit_and, hp, hn]
  · rw [h2]; simp [Nat.testBit_xor, Nat.testBit_and, hp, hn]

def binOp (mask op a b : Nat) : Nat :=
  bsel (Nat.beq op 0) (canon mask (a &&& b))
    (bsel (Nat.beq op 1) (canon mask (a ||| b))
      (bsel (Nat.beq op 2) (canon mask (a &&& (mask ^^^ b)))
        (canon mask ((mask ^^^ a) &&& b))))

theorem binOp_canon (mask op a b : Nat) : canon mask (binOp mask op a b) = binOp mask op a b := by
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false] <;> exact canon_idem mask _

theorem binOp_comm (mask op a b : Nat) (hop : op < 4) :
    ∃ op' < 4, binOp mask op a b = binOp mask op' b a := by
  have hland : a &&& b = b &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have hlor : a ||| b = b ||| a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_or, Bool.or_comm]
  have h23 : a &&& (mask ^^^ b) = (mask ^^^ b) &&& a := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  have h32 : (mask ^^^ a) &&& b = b &&& (mask ^^^ a) := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  rcases (show op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3 by omega) with rfl | rfl | rfl | rfl
  · exact ⟨0, by omega, by change canon mask (a &&& b) = canon mask (b &&& a); rw [hland]⟩
  · exact ⟨1, by omega, by change canon mask (a ||| b) = canon mask (b ||| a); rw [hlor]⟩
  · exact ⟨3, by omega, by change canon mask (a &&& (mask ^^^ b)) = canon mask ((mask ^^^ b) &&& a); rw [h23]⟩
  · exact ⟨2, by omega, by change canon mask ((mask ^^^ a) &&& b) = canon mask (b &&& (mask ^^^ a)); rw [h32]⟩

theorem binOp_zero_left (mask op b : Nat) : binOp mask op 0 b = 0 ∨ binOp mask op 0 b = canon mask b := by
  unfold binOp
  have hmb : (mask ^^^ 0) &&& b = b &&& mask := by
    apply Nat.eq_of_testBit_eq; intro i; simp [Nat.testBit_and, Bool.and_comm]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · right; rw [hmb, canon_land]
  · left; simp [canon_zero]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]

theorem binOp_zero_right (mask op a : Nat) : binOp mask op a 0 = 0 ∨ binOp mask op a 0 = canon mask a := by
  unfold binOp
  have hma : a &&& (mask ^^^ 0) = a &&& mask := by simp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; simp [canon_zero]
  · right; rw [hma, canon_land]
  · right; simp
  · right; simp
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]
  · left; simp [canon_zero]

theorem binOp_self (mask op a : Nat) : binOp mask op a a = 0 ∨ binOp mask op a a = canon mask a := by
  have h2 : canon mask (a &&& (mask ^^^ a)) = 0 := by
    rw [← canon_land]
    have : (a &&& (mask ^^^ a)) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  have h3 : canon mask ((mask ^^^ a) &&& a) = 0 := by
    rw [← canon_land]
    have : ((mask ^^^ a) &&& a) &&& mask = 0 := by
      apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
      cases a.testBit i <;> cases mask.testBit i <;> rfl
    rw [this, canon_zero]
  unfold binOp
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
  · left; exact h3
  · left; exact h2
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp
  · right; simp

theorem deMorgan_or_mask {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    mask ^^^ (a &&& b) = (mask ^^^ a) ||| (mask ^^^ b) := by
  unfold Masked at ha hb
  apply Nat.eq_of_testBit_eq; intro i
  have ea := congrArg (fun x => x.testBit i) ha
  have eb := congrArg (fun x => x.testBit i) hb
  simp only [Nat.testBit_and] at ea eb
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
  cases hm : mask.testBit i <;> cases ha' : a.testBit i <;> cases hb' : b.testBit i <;> simp_all

theorem canon_and_in_binOp (mask x y : Nat) :
    canon mask (x &&& y) = 0 ∨
    canon mask (x &&& y) = canon mask x ∨
    canon mask (x &&& y) = canon mask y ∨
    ∃ op < 4, canon mask (x &&& y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x &&& y) = canon mask ((x &&& mask) &&& (y &&& mask)) := by
    rw [← canon_land mask (x &&& y), ← canon_land mask ((x &&& mask) &&& (y &&& mask))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i; simp only [Nat.testBit_and]
    cases x.testBit i <;> cases y.testBit i <;> cases mask.testBit i <;> rfl
  rw [hxy]
  have hvxm : Masked mask (x &&& mask) := masked_land_right mask x
  have hvym : Masked mask (y &&& mask) := masked_land_right mask y
  rcases canon_cases mask x with ⟨hx0, hx1 | hx2⟩ | ⟨_, hx1 | hx2⟩
  · left; rw [hx1]; simp [canon_zero]
  · right; right; left; rw [hx2]
    have : mask &&& (y &&& mask) = y &&& mask := by
      apply Nat.eq_of_testBit_eq; intro i
      have e := congrArg (fun t => t.testBit i) hvym
      simp only [Nat.testBit_and] at e ⊢; rw [Bool.and_comm]; exact e
    rw [this, canon_land]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨0, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& canon mask y)
      rw [hx1, hy1]
    · right; right; right; refine ⟨2, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x &&& (mask ^^^ canon mask y))
      rw [hx1, hy2, xor_cancel_left]
  · rcases canon_cases mask y with ⟨hy0, hy1 | hy2⟩ | ⟨_, hy1 | hy2⟩
    · left; rw [hy1]; simp [canon_zero]
    · right; left; rw [hy2, hvxm, canon_land]
    · right; right; right; refine ⟨3, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask ((mask ^^^ canon mask x) &&& canon mask y)
      rw [hx2, hy1, xor_cancel_left]
    · right; right; right; refine ⟨1, by omega, ?_⟩
      change canon mask ((x &&& mask) &&& (y &&& mask)) = canon mask (canon mask x ||| canon mask y)
      rw [hx2, hy2, ← deMorgan_or_mask hvxm hvym, canon_xor_mask]

theorem canon_or_in_binOp (mask x y : Nat) :
    canon mask (x ||| y) = 0 ∨
    canon mask (x ||| y) = canon mask x ∨
    canon mask (x ||| y) = canon mask y ∨
    ∃ op < 4, canon mask (x ||| y) = binOp mask op (canon mask x) (canon mask y) := by
  have hxy : canon mask (x ||| y) = canon mask ((mask ^^^ x) &&& (mask ^^^ y)) := by
    rw [← canon_xor_mask mask (x ||| y), ← canon_land mask (mask ^^^ (x ||| y))]
    rw [← canon_land mask ((mask ^^^ x) &&& (mask ^^^ y))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor]
    cases mask.testBit i <;> cases x.testBit i <;> cases y.testBit i <;> rfl
  rw [hxy]
  have h := canon_and_in_binOp mask (mask ^^^ x) (mask ^^^ y)
  rwa [canon_xor_mask, canon_xor_mask] at h

theorem canon_sub_binOp {mask cut op a b : Nat} (sub : mask &&& cut = cut) :
    canon cut (binOp mask op a b) = 0 ∨
    canon cut (binOp mask op a b) = canon cut a ∨
    canon cut (binOp mask op a b) = canon cut b ∨
    ∃ op' < 4, canon cut (binOp mask op a b) = binOp cut op' (canon cut a) (canon cut b) := by
  have go (u : Nat) : canon cut (canon mask u) = canon cut u := by
    by_cases h : canon mask u = 0
    · rw [h, canon_zero, (canon_submask_zero sub h).symm]
    · exact canon_submask sub h
  have hmx1 : canon cut ((mask ^^^ a) &&& b) = canon cut ((cut ^^^ a) &&& b) := by
    rw [← canon_land cut ((mask ^^^ a) &&& b), ← canon_land cut ((cut ^^^ a) &&& b)]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hmx2 : canon cut (a &&& (mask ^^^ b)) = canon cut (a &&& (cut ^^^ b)) := by
    rw [← canon_land cut (a &&& (mask ^^^ b)), ← canon_land cut (a &&& (cut ^^^ b))]
    congr 1; apply Nat.eq_of_testBit_eq; intro i
    have es := congrArg (fun t => t.testBit i) sub
    simp only [Nat.testBit_and] at es
    simp only [Nat.testBit_and, Nat.testBit_xor]
    cases hc : cut.testBit i
    · simp
    · simp only [hc, Bool.and_true] at es ⊢; rw [es]
  have hsub_case1 : canon cut ((cut ^^^ a) &&& b) = 0 ∨ canon cut ((cut ^^^ a) &&& b) = canon cut a ∨
      canon cut ((cut ^^^ a) &&& b) = canon cut b ∨
      ∃ op' < 4, canon cut ((cut ^^^ a) &&& b) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut (cut ^^^ a) b
    rwa [canon_xor_mask] at h
  have hsub_case2 : canon cut (a &&& (cut ^^^ b)) = 0 ∨ canon cut (a &&& (cut ^^^ b)) = canon cut a ∨
      canon cut (a &&& (cut ^^^ b)) = canon cut b ∨
      ∃ op' < 4, canon cut (a &&& (cut ^^^ b)) = binOp cut op' (canon cut a) (canon cut b) := by
    have h := canon_and_in_binOp cut a (cut ^^^ b)
    rwa [canon_xor_mask] at h
  have hbin_eq : binOp mask op a b = canon mask (a &&& b) ∨ binOp mask op a b = canon mask (a ||| b) ∨
      binOp mask op a b = canon mask (a &&& (mask ^^^ b)) ∨ binOp mask op a b = canon mask ((mask ^^^ a) &&& b) := by
    unfold binOp
    cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp [bsel]
  rcases hbin_eq with h | h | h | h <;> rw [h, go]
  · exact canon_and_in_binOp cut a b
  · exact canon_or_in_binOp cut a b
  · rw [hmx2]; exact hsub_case2
  · rw [hmx1]; exact hsub_case1

def Avail (bank : List Nat) (w : Nat) : Prop := w = 0 ∨ w ∈ bank

def GateBin (mask : Nat) (bank : List Nat) (v : Nat) : Prop :=
  ∃ a b op, op < 4 ∧ Avail bank a ∧ Avail bank b ∧ v = binOp mask op a b

def BuildsBin (mask : Nat) (bank : List Nat) : List Nat → Prop
  | [] => True
  | v :: vs => GateBin mask bank v ∧ BuildsBin mask (v :: bank) vs

def LowerBin (mask : Nat) (stock : List Nat) (goal m : Nat) : Prop :=
  ∀ vs, BuildsBin mask stock vs → Avail (vs ++ stock) goal → m ≤ vs.length

theorem avail_weaken {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {w : Nat} (h : Avail b1 w) :
    Avail b2 w := by
  rcases h with rfl | h
  · exact Or.inl rfl
  · exact Or.inr (sub w h)

theorem gate_weaken {mask : Nat} {b1 b2 : List Nat} (sub : ∀ w ∈ b1, w ∈ b2) {v : Nat}
    (h : GateBin mask b1 v) : GateBin mask b2 v := by
  obtain ⟨a, b, op, hop, ha, hb, hv⟩ := h
  exact ⟨a, b, op, hop, avail_weaken sub ha, avail_weaken sub hb, hv⟩

theorem builds_weaken {mask : Nat} {b1 b2 vs : List Nat} (sub : ∀ w ∈ b1, w ∈ b2)
    (h : BuildsBin mask b1 vs) : BuildsBin mask b2 vs := by
  induction vs generalizing b1 b2 with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gate_weaken sub h.1, ih ?_ h.2⟩
    intro w hw; rcases List.mem_cons.mp hw with rfl | hw
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (sub w hw)

theorem builds_append {mask : Nat} {roots first second : List Nat}
    (h1 : BuildsBin mask roots first) (h2 : BuildsBin mask (first ++ roots) second) :
    BuildsBin mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact h2
  | cons v vs ih =>
    refine ⟨h1.1, ih h1.2 ?_⟩
    exact builds_weaken (fun w hw => by simp only [List.mem_append, List.mem_cons] at hw ⊢; tauto) h2

def dropIf (drop : Bool) (x : Nat) (S : Finset Nat) : Finset Nat :=
  if drop then S.erase x else S

theorem dropIf_subset (drop : Bool) (x : Nat) (S : Finset Nat) : dropIf drop x S ⊆ S := by
  unfold dropIf; split; exact Finset.erase_subset _ _; exact Finset.Subset.refl _

theorem dropIf_card_le (drop : Bool) (x : Nat) (S : Finset Nat) :
    S.card ≤ (dropIf drop x S).card + 1 := by
  unfold dropIf; split
  · by_cases hx : x ∈ S
    · have := Finset.card_erase_add_one hx; omega
    · rw [Finset.erase_eq_of_notMem hx]; omega
  · omega

inductive LiveBin (mask goal : Nat) : Nat → Finset Nat → Prop
  | done : LiveBin mask goal 0 {goal}
  | step {k : Nat} {S : Finset Nat} {a b op : Nat}
      (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hop : op < 4)
      (hz : binOp mask op a b ≠ 0) (hf : binOp mask op a b ∉ S)
      (keepA keepB : Bool) :
      LiveBin mask goal k (insert (binOp mask op a b) (dropIf (!keepA) a (dropIf (!keepB) b S))) →
      LiveBin mask goal (k + 1) S

theorem liveBin_zero_not_mem {mask goal k : Nat} {S : Finset Nat} (hg : goal ≠ 0)
    (h : LiveBin mask goal k S) : 0 ∉ S := by
  induction h with
  | done => simp [hg.symm]
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    intro h0; apply ih
    apply Finset.mem_insert_of_mem
    unfold dropIf
    split
    · apply Finset.mem_erase.mpr; refine ⟨ha0.symm, ?_⟩
      split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0
    · split
      · exact Finset.mem_erase.mpr ⟨hb0.symm, h0⟩
      · exact h0

theorem liveBin_card_le {mask goal k : Nat} {S : Finset Nat} (h : LiveBin mask goal k S) :
    S.card ≤ k + 1 := by
  induction h with
  | done => simp
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    set z := binOp mask op a b
    have h1 := dropIf_card_le (!keepB) b S
    have h2 := dropIf_card_le (!keepA) a (dropIf (!keepB) b S)
    have hz' : z ∉ dropIf (!keepA) a (dropIf (!keepB) b S) := fun hm =>
      hf (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm))
    have h3 : (insert z (dropIf (!keepA) a (dropIf (!keepB) b S))).card =
        (dropIf (!keepA) a (dropIf (!keepB) b S)).card + 1 := Finset.card_insert_of_notMem hz'
    omega

theorem extractLiveBin_aux {mask goal : Nat} (hg : goal ≠ 0) :
    ∀ (vs bank : List Nat) (k : Nat) (L : Finset Nat),
      BuildsBin mask bank vs → (∀ w ∈ bank, canon mask w = w) →
      L ⊆ (vs ++ bank).toFinset → LiveBin mask goal k L →
      ∃ k' S, k' ≤ k + vs.length ∧ S ⊆ bank.toFinset ∧ LiveBin mask goal k' S
  | [], bank, k, L, _, _, hsub, hlive => ⟨k, L, by simp, hsub, hlive⟩
  | v :: vs, bank, k, L, hbuild, hcb, hsub, hlive => by
    have hcv : canon mask v = v := by
      obtain ⟨a, b, op, _, _, _, rfl⟩ := hbuild.1; exact binOp_canon mask op a b
    have hcb' : ∀ w ∈ v :: bank, canon mask w = w := by
      intro w hw; rcases List.mem_cons.mp hw with rfl | hw; exact hcv; exact hcb w hw
    have hsub' : L ⊆ (vs ++ (v :: bank)).toFinset := by
      intro w hw
      have := hsub hw
      simp only [List.toFinset_append, List.toFinset_cons, Finset.mem_union, Finset.mem_insert] at this ⊢
      tauto
    obtain ⟨k1, L1, hk1, hL1sub, hlive1⟩ := extractLiveBin_aux hg vs (v :: bank) k L hbuild.2 hcb' hsub' hlive
    by_cases hv : v ∈ L1 ∧ v ∉ bank
    · obtain ⟨hvL, hvb⟩ := hv
      have hv0 : v ≠ 0 := fun h0 => liveBin_zero_not_mem hg hlive1 (h0 ▸ hvL)
      obtain ⟨a, b, op, hop, haA, hbA, hvEq⟩ := hbuild.1
      have ha0 : a ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_left mask op b with h | h
        · exact hv0 (hvEq.trans h)
        · rcases hbA with rfl | hbM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb b hbM] at h; exact hvb ((hvEq.trans h) ▸ hbM)
      have hb0 : b ≠ 0 := by
        intro h0; subst h0
        rcases binOp_zero_right mask op a with h | h
        · exact hv0 (hvEq.trans h)
        · rcases haA with rfl | haM
          · rw [canon_zero] at h; exact hv0 (hvEq.trans h)
          · rw [hcb a haM] at h; exact hvb ((hvEq.trans h) ▸ haM)
      have haM : a ∈ bank := haA.resolve_left ha0
      have hbM : b ∈ bank := hbA.resolve_left hb0
      have hab : a ≠ b := by
        intro h; subst h
        rcases binOp_self mask op a with h0 | ha'
        · exact hv0 (hvEq.trans h0)
        · rw [hcb a haM] at ha'; exact hvb ((hvEq.trans ha') ▸ haM)
      set R := L1.erase v
      set S := insert a (insert b R)
      have hSsub : S ⊆ bank.toFinset := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact List.mem_toFinset.mpr haM
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · exact List.mem_toFinset.mpr hbM
          · have h1 := hL1sub (Finset.mem_of_mem_erase hw)
            simp only [List.toFinset_cons, Finset.mem_insert] at h1
            exact h1.resolve_left (Finset.ne_of_mem_erase hw)
      have hvNotS : v ∉ S := by
        intro hm
        rcases Finset.mem_insert.mp hm with rfl | hm
        · exact hvb haM
        · rcases Finset.mem_insert.mp hm with rfl | hm
          · exact hvb hbM
          · exact (Finset.notMem_erase v L1) hm
      have hL1eq : insert v (dropIf (!(decide (a ∈ R))) a (dropIf (!(decide (b ∈ R))) b S)) = L1 := by
        ext w
        by_cases haR : a ∈ R <;> by_cases hbR : b ∈ R
        · simp only [haR, hbR, decide_true, Bool.not_true, Bool.false_eq_true, dropIf, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | rfl | rfl | ⟨_, hw⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h; exact Or.inr (Or.inr (Or.inr ⟨h, hw⟩))
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact (Finset.mem_erase.mp haR).2; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, dropIf, ite_true, ite_false, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact (Finset.mem_erase.mp hbR).2; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
        · simp only [haR, hbR, decide_false, Bool.not_false, dropIf, ite_true, S, R, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨hwa, hwb, rfl | rfl | ⟨_, hw⟩⟩); exact hvL; exact absurd rfl hwa; exact absurd rfl hwb; exact hw
          · intro hw; by_cases h : w = v; exact Or.inl h
            refine Or.inr ⟨?_, ?_, Or.inr (Or.inr ⟨h, hw⟩)⟩
            · intro hwa; subst hwa; exact haR (Finset.mem_erase.mpr ⟨h, hw⟩)
            · intro hwb; subst hwb; exact hbR (Finset.mem_erase.mpr ⟨h, hw⟩)
      refine ⟨k1 + 1, S, by simp only [List.length_cons]; omega, hSsub, ?_⟩
      apply LiveBin.step (a := a) (b := b) (op := op)
        (Finset.mem_insert_self a _) (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
        hab ha0 hb0 hop (hvEq ▸ hv0) (hvEq ▸ hvNotS) (decide (a ∈ R)) (decide (b ∈ R))
      rw [← hvEq, hL1eq]; exact hlive1
    · refine ⟨k1, L1, by simp only [List.length_cons]; omega, ?_, hlive1⟩
      intro w hw
      have h1 := hL1sub hw
      simp only [List.toFinset_cons, Finset.mem_insert] at h1
      rcases h1 with rfl | h1
      · have hvb : w ∈ bank := by by_contra hnb; exact hv ⟨hw, hnb⟩
        exact List.mem_toFinset.mpr hvb
      · exact h1

theorem extractLiveBin {mask goal : Nat} {stock vs : List Nat}
    (hg : goal ≠ 0) (hcs : ∀ w ∈ stock, canon mask w = w)
    (hbuild : BuildsBin mask stock vs) (hhit : Avail (vs ++ stock) goal) :
    ∃ k S, k ≤ vs.length ∧ S ⊆ stock.toFinset ∧ LiveBin mask goal k S := by
  have hmem : goal ∈ vs ++ stock := hhit.resolve_left hg
  have hsub : ({goal} : Finset Nat) ⊆ (vs ++ stock).toFinset := by
    intro w hw; rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hmem
  obtain ⟨k, S, hk, hS, hL⟩ := extractLiveBin_aux hg vs stock 0 {goal} hbuild hcs hsub LiveBin.done
  exact ⟨k, S, by omega, hS, hL⟩

theorem liveBin_agrees {mask goal k p n : Nat} {S : Finset Nat}
    (hp : mask.testBit p = true) (hn : mask.testBit n = true)
    (h : LiveBin mask goal k S) (hag : ∀ w ∈ S, w.testBit p = w.testBit n) :
    goal.testBit p = goal.testBit n := by
  induction h with
  | done => exact hag goal (Finset.mem_singleton_self goal)
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB _ ih =>
    apply ih; intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have ea := hag a ha
      have eb := hag b hb
      unfold binOp
      cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> simp only [bsel_true, bsel_false]
      all_goals rw [canon_testBit_eq hp hn]
      all_goals simp [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, hp, hn, ea, eb]
    · exact hag w (dropIf_subset _ _ _ (dropIf_subset _ _ _ hw))

def forceW {α : Type} (w : Nat) (k : Nat → α) : α :=
  Nat.rec (k 0) (fun m _ => k (m + 1)) w

theorem forceW_eq {α : Type} (w : Nat) (k : Nat → α) : forceW w k = k w := by
  cases w <;> rfl

def forceWs (ws : List Nat) (k : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => forceW w (fun v => next (fun rest => k (v :: rest)))) ws) k

theorem forceWs_eq (ws : List Nat) (k : List Nat → Bool) : forceWs ws k = k ws := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    change forceW w (fun v => forceWs ws (fun rest => k (v :: rest))) = _
    rw [forceW_eq, ih]

def dagPart (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      (Nat.beq p 0 || Nat.beq n 0) ||
        forceW (p &&& w) (fun up =>
          forceW (n &&& w) (fun down =>
            rest up down &&
              forceW (p ^^^ up) (fun offP =>
                forceW (n ^^^ down) (rest offP))))) ws

theorem offBits {v w i : Nat} (h : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at h
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at h ⊢

theorem dagPart_sound {ws : List Nat} {pos neg : Nat} (fail : dagPart ws pos neg = false) :
    ∃ p n, pos.testBit p = true ∧ neg.testBit n = true ∧ ∀ w ∈ ws, w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all; apply hn; apply Nat.eq_of_testBit_eq; intro i; simp [all i]
  induction ws generalizing pos neg with
  | nil =>
    change (Nat.beq pos 0 || Nat.beq neg 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p, hp⟩ := nonempty (ne_of_beq_false fail.1)
    obtain ⟨n, hn⟩ := nonempty (ne_of_beq_false fail.2)
    exact ⟨p, n, hp, hn, by simp⟩
  | cons w ws ih =>
    change ((Nat.beq pos 0 || Nat.beq neg 0) ||
      forceW (pos &&& w) (fun up =>
        forceW (neg &&& w) (fun down =>
          dagPart ws up down &&
            forceW (pos ^^^ up) (fun offP =>
              forceW (neg ^^^ down) (dagPart ws offP))))) = false at fail
    simp only [forceW_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p, n, hp, hn, ag⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p, n, hp.1, hn.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hp.2, hn.2]
      · exact ag a ha
    · obtain ⟨p, n, hp, hn, ag⟩ := ih off
      have hp' := offBits hp
      have hn' := offBits hn
      refine ⟨p, n, hp'.1, hn'.1, fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · rw [hp'.2, hn'.2]
      · exact ag a ha

theorem dagPart_live {mask goal k : Nat} {ws : List Nat}
    (hgm : Masked mask goal) (hlive : LiveBin mask goal k ws.toFinset) :
    dagPart ws goal (mask ^^^ goal) = true := by
  by_contra hf
  have hfalse : dagPart ws goal (mask ^^^ goal) = false := by
    cases h : dagPart ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p, n, hp, hn, ag⟩ := dagPart_sound hfalse
  have hpm : mask.testBit p = true := by
    have e := congrArg (fun x => x.testBit p) hgm
    simp only [Nat.testBit_and, hp, Bool.true_and] at e; exact e
  have hnm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have imp : goal.testBit n = true → mask.testBit n = true := by
      intro hg
      have e := congrArg (fun x => x.testBit n) hgm
      simp only [Nat.testBit_and, hg, Bool.true_and] at e; exact e
    cases hm : mask.testBit n <;> cases hg : goal.testBit n <;> simp_all
  have eq := liveBin_agrees hpm hnm.1 hlive (fun w hw => ag w (List.mem_toFinset.mp hw))
  rw [hp, hnm.2] at eq; exact Bool.noConfusion eq

def flatSet (cut : Nat) (S : Finset Nat) : Finset Nat :=
  S.filter (fun w => Nat.beq (canon cut w) 0)

theorem flatSet_insert_notMem {cut w : Nat} {S : Finset Nat} (hw : w ∉ S) :
    (flatSet cut (insert w S)).card =
      if canon cut w = 0 then (flatSet cut S).card + 1 else (flatSet cut S).card := by
  unfold flatSet
  rw [Finset.filter_insert]
  by_cases hc : canon cut w = 0
  · simp only [hc, Nat.beq_refl, ite_true]
    exact Finset.card_insert_of_notMem (fun h => hw (Finset.mem_filter.mp h).1)
  · simp only [beq_false_ne hc, Bool.false_eq_true, ite_false, hc]

theorem flatSet_erase {cut w : Nat} {S : Finset Nat} :
    (flatSet cut S).card ≤ (flatSet cut (S.erase w)).card + (if canon cut w = 0 then 1 else 0) := by
  unfold flatSet
  rw [Finset.filter_erase]
  by_cases hm : w ∈ S.filter (fun x => Nat.beq (canon cut x) 0)
  · have hcw : canon cut w = 0 := Nat.eq_of_beq_eq_true (Finset.mem_filter.mp hm).2
    have hcard := Finset.card_erase_add_one hm
    simp only [hcw, ite_true]; omega
  · rw [Finset.erase_eq_of_notMem hm]; omega

theorem maskedBuildBin {mask cut goal k : Nat} {S : Finset Nat}
    (sub : mask &&& cut = cut) (hgnf : canon cut goal ≠ 0)
    (h : LiveBin mask goal k S) :
    ∀ (bank : List Nat), (∀ w ∈ S, Avail bank (canon cut w)) →
      ∃ vs, vs.length + (flatSet cut S).card ≤ k ∧ BuildsBin cut bank vs ∧
        Avail (vs ++ bank) (canon cut goal) := by
  induction h with
  | done =>
    intro bank hsup
    have hfl : (flatSet cut {goal}).card = 0 := by
      unfold flatSet
      simp [hgnf]
    exact ⟨[], by simp [hfl], trivial, hsup goal (Finset.mem_singleton_self goal)⟩
  | @step k S a b op ha hb hab ha0 hb0 hop hz hf keepA keepB tail ih =>
    intro bank hsup
    set z := binOp mask op a b
    set S1 := dropIf (!keepB) b S
    set S2 := dropIf (!keepA) a S1
    set S' := insert z S2
    have hS2sub : S2 ⊆ S := Finset.Subset.trans (dropIf_subset _ _ _) (dropIf_subset _ _ _)
    have hzNotS2 : z ∉ S2 := fun hm => hf (hS2sub hm)
    have hfl1 : (flatSet cut S).card ≤ (flatSet cut S1).card + (if canon cut b = 0 then 1 else 0) := by
      unfold S1 dropIf; split; exact flatSet_erase; omega
    have hfl2 : (flatSet cut S1).card ≤ (flatSet cut S2).card + (if canon cut a = 0 then 1 else 0) := by
      unfold S2 dropIf; split; exact flatSet_erase; omega
    have hfl3 : (flatSet cut S').card =
        if canon cut z = 0 then (flatSet cut S2).card + 1 else (flatSet cut S2).card :=
      flatSet_insert_notMem hzNotS2
    have hcz : canon cut z = 0 ∨ canon cut z = canon cut a ∨ canon cut z = canon cut b ∨
        ∃ op' < 4, canon cut z = binOp cut op' (canon cut a) (canon cut b) :=
      canon_sub_binOp sub
    by_cases hfa : canon cut a = 0
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact h
          · exact h.trans hfa
          · exact h.trans hfb
          · rw [hfa, hfb] at h
            rcases binOp_zero_left cut op' 0 with h0 | h0
            · exact h.trans h0
            · exact h.trans (h0.trans (canon_zero cut))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · exact Or.inl hfz
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, hfz, ite_true] at hfl1 hfl2 hfl3
        exact ⟨vs, by omega, hbd, hhit⟩
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut b := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inl (h.trans hfa)
          · exact Or.inr h
          · rw [hfa] at h
            rcases binOp_zero_left cut op' (canon cut b) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut b)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | hb'
            · exact Or.inl h0
            · rw [hb']; exact hsup b hb
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit⟩
    · by_cases hfb : canon cut b = 0
      · have hfz : canon cut z = 0 ∨ canon cut z = canon cut a := by
          rcases hcz with h | h | h | ⟨op', _, h⟩
          · exact Or.inl h
          · exact Or.inr h
          · exact Or.inl (h.trans hfb)
          · rw [hfb] at h
            rcases binOp_zero_right cut op' (canon cut a) with h0 | h0
            · exact Or.inl (h.trans h0)
            · exact Or.inr (h.trans (h0.trans (canon_idem cut a)))
        have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
          intro w hw
          rcases Finset.mem_insert.mp hw with rfl | hw
          · rcases hfz with h0 | ha'
            · exact Or.inl h0
            · rw [ha']; exact hsup a ha
          · exact hsup w (hS2sub hw)
        obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
        simp only [hfa, hfb, ite_true, ite_false] at hfl1 hfl2
        have : (flatSet cut S2).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        exact ⟨vs, by omega, hbd, hhit⟩
      · simp only [hfa, hfb, ite_false] at hfl1 hfl2
        have hfl_le : (flatSet cut S).card ≤ (flatSet cut S').card := by split at hfl3 <;> omega
        rcases hcz with h0 | ha' | hb' | ⟨op', hop', hbin⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inl h0
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · rw [ha']; exact hsup a ha
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · have hsup' : ∀ w ∈ S', Avail bank (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · rw [hb']; exact hsup b hb
            · exact hsup w (hS2sub hw)
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih bank hsup'
          exact ⟨vs, by omega, hbd, hhit⟩
        · set cz := canon cut z
          have hgate : GateBin cut bank cz := ⟨canon cut a, canon cut b, op', hop', hsup a ha, hsup b hb, hbin⟩
          have hsup' : ∀ w ∈ S', Avail (cz :: bank) (canon cut w) := by
            intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
            · exact Or.inr List.mem_cons_self
            · exact avail_weaken (fun u hu => List.mem_cons_of_mem _ hu) (hsup w (hS2sub hw))
          obtain ⟨vs, hlen, hbd, hhit⟩ := ih (cz :: bank) hsup'
          refine ⟨cz :: vs, by simp only [List.length_cons]; omega, ⟨hgate, hbd⟩, ?_⟩
          exact avail_weaken (fun u hu => by simp only [List.mem_append, List.mem_cons] at hu ⊢; tauto) hhit

def flatCount (cut : Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ cnt => bsel (Nat.beq (canon cut w) 0) (cnt + 1) cnt) ws

theorem flatCount_card (cut : Nat) {ws : List Nat} (nd : ws.Nodup) :
    flatCount cut ws = (flatSet cut ws.toFinset).card := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hnd := List.nodup_cons.mp nd
    have fresh : w ∉ ws.toFinset := by simpa using hnd.1
    change bsel (Nat.beq (canon cut w) 0) (flatCount cut ws + 1) (flatCount cut ws) = _
    rw [List.toFinset_cons, flatSet_insert_notMem fresh, ih hnd.2]
    by_cases hc : canon cut w = 0
    · simp [hc, bsel]
    · rw [beq_false_ne hc, bsel_false]; simp [hc]

def availB (bank : List Nat) (w : Nat) : Bool :=
  Nat.beq w 0 || bank.contains w

theorem availB_spec {bank : List Nat} {w : Nat} : availB bank w = true ↔ Avail bank w := by
  unfold availB Avail; simp [Nat.beq_eq]

def recipeGateBin (cut : Nat) (bank : List Nat) (vc ac bc : Nat) : Bool :=
  availB bank ac && availB bank bc &&
    (Nat.beq vc (binOp cut 0 ac bc) || Nat.beq vc (binOp cut 1 ac bc) ||
     Nat.beq vc (binOp cut 2 ac bc) || Nat.beq vc (binOp cut 3 ac bc))

theorem recipeGateBin_spec {cut : Nat} {bank : List Nat} {vc ac bc : Nat}
    (h : recipeGateBin cut bank vc ac bc = true) : GateBin cut bank vc := by
  unfold recipeGateBin at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, availB_spec] at h
  obtain ⟨⟨ha, hb⟩, ((h0 | h1) | h2) | h3⟩ := h
  · exact ⟨ac, bc, 0, by omega, ha, hb, h0⟩
  · exact ⟨ac, bc, 1, by omega, ha, hb, h1⟩
  · exact ⟨ac, bc, 2, by omega, ha, hb, h2⟩
  · exact ⟨ac, bc, 3, by omega, ha, hb, h3⟩

def addUniq (w : Nat) (l : List Nat) : List Nat :=
  if l.contains w then l else w :: l

def recipeStart (cut : Nat) (stock ws : List Nat) : List Nat :=
  List.rec [] (fun w _ acc =>
    let v := canon cut w
    if availB stock v then acc else addUniq v acc) ws

def recipeClose (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      let v := canon cut w
      if acc.contains v then
        let va := canon cut a
        let vb := canon cut b
        let acc1 := if availB stock va then acc else addUniq va acc
        let acc2 := if availB stock vb then acc1 else addUniq vb acc1
        next acc2
      else next acc) hist needed

def replayRec (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := canon cut w
      if needed.contains v && !(availB bank v) && recipeGateBin cut bank v (canon cut a) (canon cut b) then
        v :: next (v :: bank)
      else next bank) hist bank

theorem replayRec_builds (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) :
    BuildsBin cut bank (replayRec cut needed hist bank) := by
  induction hist generalizing bank with
  | nil => trivial
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    change BuildsBin cut bank
      (if needed.contains (canon cut w) && !(availB bank (canon cut w)) &&
          recipeGateBin cut bank (canon cut w) (canon cut a) (canon cut b) then
        canon cut w :: replayRec cut needed hist (canon cut w :: bank)
      else replayRec cut needed hist bank)
    split
    · rename_i hyes
      exact ⟨recipeGateBin_spec (Bool.and_eq_true_iff.mp hyes).2, ih _⟩
    · exact ih _

def boundCloses (target : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat))
    (bound : Nat × List Nat × Nat × Nat) : Bool :=
  let (cut, stock, lower, goal) := bound
  let (fuel, ws, hist) := state
  Nat.beq (canon cut target) goal && !(Nat.beq goal 0) &&
    forceW (fuel - flatCount cut ws) (fun rem =>
      if Nat.blt rem lower then
        forceWs (recipeStart cut stock ws) (fun start =>
          if Nat.blt (start.length + rem) lower then
            forceWs (recipeClose cut stock hist start) (fun needed =>
              if Nat.blt (needed.length + rem) lower then
                forceWs (replayRec cut needed hist.reverse stock) (fun replay =>
                  Nat.blt (replay.length + rem) lower &&
                    ws.all (fun w => availB (replay ++ stock) (canon cut w)))
              else false)
          else false)
      else false)

def knownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  List.rec false (fun b _ rest => boundCloses target state b || rest) bounds

def KnownBin (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ b ∈ bounds, LowerBin b.1 b.2.1 b.2.2.2 b.2.2.1

theorem boundCloses_sound {mask goal : Nat} {state : Nat × List Nat × List (Nat × Nat × Nat)}
    {bound : Nat × List Nat × Nat × Nat}
    (hlow : LowerBin bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (sub : mask &&& bound.1 = bound.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    boundCloses goal state bound = false := by
  obtain ⟨fuel, ws, hist⟩ := state
  obtain ⟨cut, stock, lower, bgoal⟩ := bound
  dsimp only at hlow sub nd hk hlive
  apply Bool.eq_false_iff.mpr
  intro hc
  unfold boundCloses at hc
  simp only [forceW_eq, forceWs_eq, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hc
  obtain ⟨⟨hgeq, hgnz⟩, scan⟩ := hc
  have hgnz' : bgoal ≠ 0 := ne_of_beq_false hgnz
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  simp only [Bool.and_eq_true, Nat.blt_eq] at scan
  obtain ⟨hlen, hsrc⟩ := scan
  set replay := replayRec cut (recipeClose cut stock hist (recipeStart cut stock ws)) hist.reverse stock
  have hgnf : canon cut goal ≠ 0 := hgeq.symm ▸ hgnz'
  have hsup : ∀ w ∈ ws.toFinset, Avail (replay ++ stock) (canon cut w) := by
    intro w hw
    exact availB_spec.mp (List.all_eq_true.mp hsrc w (List.mem_toFinset.mp hw))
  obtain ⟨ys, hylen, hybd, hyhit⟩ := maskedBuildBin sub hgnf hlive (replay ++ stock) hsup
  rw [← flatCount_card cut nd] at hylen
  have hboth := builds_append (replayRec_builds cut _ hist.reverse stock) hybd
  have hfinal : Avail ((replay ++ ys) ++ stock) bgoal := by
    rw [← hgeq]
    exact avail_weaken (fun u hu => by simp only [List.mem_append] at hu ⊢; tauto) hyhit
  have heno := hlow (replay ++ ys) hboth hfinal
  simp only [List.length_append] at heno
  omega

theorem knownCloses_sound {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    knownCloses goal bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
    change (boundCloses goal state b || knownCloses goal bs state) = false
    rw [boundCloses_sound (hknown b List.mem_cons_self) (hsub b List.mem_cons_self) nd hk hlive]
    exact ih (fun x hx => hknown x (List.mem_cons_of_mem _ hx)) (fun x hx => hsub x (List.mem_cons_of_mem _ hx))

def insertSorted (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => bsel (Nat.ble x y) (x :: y :: ys) (y :: ih)) l

theorem insertSorted_mem {x w : Nat} {l : List Nat} :
    w ∈ insertSorted x l ↔ w = x ∨ w ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    change w ∈ bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys) ↔ _
    cases Nat.ble x y
    · rw [bsel_false]; simp only [List.mem_cons, ih]; tauto
    · rw [bsel_true]; simp only [List.mem_cons]

theorem insertSorted_nodup {x : Nat} {l : List Nat} (hx : x ∉ l) (nd : l.Nodup) :
    (insertSorted x l).Nodup := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    have hnd := List.nodup_cons.mp nd
    have hxy : x ≠ y := fun h => hx (h ▸ List.mem_cons_self)
    have hxs : x ∉ ys := fun h => hx (List.mem_cons_of_mem _ h)
    change (bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys)).Nodup
    cases Nat.ble x y
    · rw [bsel_false]
      apply List.nodup_cons.mpr
      refine ⟨fun hm => ?_, ih hxs hnd.2⟩
      rcases insertSorted_mem.mp hm with h | h
      · exact hxy h.symm
      · exact hnd.1 h
    · rw [bsel_true]; exact List.nodup_cons.mpr ⟨hx, nd⟩

def dropVal (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  bsel drop (List.rec [] (fun y _ ih => bsel (Nat.beq y x) ih (y :: ih)) l) l

theorem dropVal_mem {drop : Bool} {x w : Nat} {l : List Nat} :
    w ∈ dropVal drop x l ↔ w ∈ l ∧ (drop = true → w ≠ x) := by
  cases drop
  · simp [dropVal, bsel]
  · induction l with
    | nil => simp [dropVal, bsel]
    | cons y ys ih =>
      change w ∈ bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys) ↔ _
      cases hb : Nat.beq y x
      · rw [bsel_false]
        have hne : y ≠ x := ne_of_beq_false hb
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro (rfl | ⟨hw, hwx⟩); exact ⟨Or.inl rfl, hne⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact Or.inl rfl; exact Or.inr ⟨hw, hwx⟩
      · rw [bsel_true]
        have heq : y = x := Nat.eq_of_beq_eq_true hb
        subst heq
        simp only [List.mem_cons, ih, true_implies]
        constructor
        · rintro ⟨hw, hwx⟩; exact ⟨Or.inr hw, hwx⟩
        · rintro ⟨rfl | hw, hwx⟩; exact absurd rfl hwx; exact ⟨hw, hwx⟩

theorem dropVal_nodup {drop : Bool} {x : Nat} {l : List Nat} (nd : l.Nodup) :
    (dropVal drop x l).Nodup := by
  cases drop
  · exact nd
  · induction l with
    | nil => simp [dropVal, bsel]
    | cons y ys ih =>
      have hnd := List.nodup_cons.mp nd
      change (bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys)).Nodup
      cases Nat.beq y x
      · rw [bsel_false]
        exact List.nodup_cons.mpr ⟨fun hm => hnd.1 (dropVal_mem.mp hm).1, ih hnd.2⟩
      · rw [bsel_true]; exact ih hnd.2

theorem dropVal_toFinset (drop : Bool) (x : Nat) (l : List Nat) :
    (dropVal drop x l).toFinset = dropIf drop x l.toFinset := by
  ext w; simp only [List.mem_toFinset, dropVal_mem, dropIf]
  cases drop <;> simp [Finset.mem_erase, and_comm]

def subsetWords (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (b >>> 1)
      bsel (Nat.beq (b &&& 1) 1) (insertSorted w rest) rest) stock) bits

theorem subsetWords_subset (stock : List Nat) (bits : Nat) :
    ∀ w ∈ subsetWords stock bits, w ∈ stock := by
  induction stock generalizing bits with
  | nil => intro w hw; simp [subsetWords] at hw
  | cons x xs ih =>
    intro w hw
    change w ∈ bsel (Nat.beq (bits &&& 1) 1)
      (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1)) at hw
    cases hb : Nat.beq (bits &&& 1) 1
    · rw [hb, bsel_false] at hw; exact List.mem_cons_of_mem _ (ih _ w hw)
    · rw [hb, bsel_true] at hw
      rcases insertSorted_mem.mp hw with rfl | hm
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ w hm)

theorem subsetWords_nodup {stock : List Nat} (nd : stock.Nodup) (bits : Nat) :
    (subsetWords stock bits).Nodup := by
  induction stock generalizing bits with
  | nil => simp [subsetWords]
  | cons x xs ih =>
    have hnd := List.nodup_cons.mp nd
    change (bsel (Nat.beq (bits &&& 1) 1)
      (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1))).Nodup
    cases Nat.beq (bits &&& 1) 1
    · rw [bsel_false]; exact ih hnd.2 _
    · rw [bsel_true]; exact insertSorted_nodup (fun hm => hnd.1 (subsetWords_subset xs _ x hm)) (ih hnd.2 _)

theorem exists_subsetToken (stock : List Nat) (S : Finset Nat) :
    ∃ bits < 2 ^ stock.length, (subsetWords stock bits).toFinset = S ∩ stock.toFinset := by
  induction stock with
  | nil => exact ⟨0, by simp, by simp [subsetWords]⟩
  | cons x xs ih =>
    obtain ⟨b, hb, heq⟩ := ih
    by_cases hx : x ∈ S
    · refine ⟨2 * b + 1, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : (2 * b + 1) >>> 1 = b := by change (2 * b + 1) / 2 = b; omega
      have hmod : ((2 * b + 1) &&& 1) = 1 := by rw [Nat.and_one_is_mod]; omega
      change (bsel (Nat.beq ((2 * b + 1) &&& 1) 1)
        (insertSorted x (subsetWords xs ((2 * b + 1) >>> 1)))
        (subsetWords xs ((2 * b + 1) >>> 1))).toFinset = _
      rw [hdiv, hmod, Nat.beq_refl, bsel_true]
      ext w; simp only [List.mem_toFinset, insertSorted_mem, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWords xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro (rfl | ⟨hs, hxs⟩); exact ⟨hx, Or.inl rfl⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact Or.inl rfl; exact Or.inr ⟨hs, hxs⟩
    · refine ⟨2 * b, by simp only [List.length_cons, Nat.pow_succ]; omega, ?_⟩
      have hdiv : (2 * b) >>> 1 = b := by change (2 * b) / 2 = b; omega
      have hmod : ((2 * b) &&& 1) = 0 := by rw [Nat.and_one_is_mod]; omega
      change (bsel (Nat.beq ((2 * b) &&& 1) 1)
        (insertSorted x (subsetWords xs ((2 * b) >>> 1)))
        (subsetWords xs ((2 * b) >>> 1))).toFinset = _
      rw [hdiv, hmod]
      change (subsetWords xs b).toFinset = _
      ext w; simp only [List.mem_toFinset, Finset.mem_inter, List.toFinset_cons, Finset.mem_insert]
      have hw : w ∈ subsetWords xs b ↔ w ∈ S ∧ w ∈ xs := by
        have e := congrArg (fun t => w ∈ t) heq; simpa [List.mem_toFinset] using e
      rw [hw]; constructor
      · rintro ⟨hs, hxs⟩; exact ⟨hs, Or.inr hxs⟩
      · rintro ⟨hs, rfl | hxs⟩; exact absurd hs hx; exact ⟨hs, hxs⟩

def rootState (stock : List Nat) (fuel token : Nat) : Nat × List Nat × List (Nat × Nat × Nat) :=
  (fuel, subsetWords stock token, [])

def makeToken (a b op keep : Nat) : Nat := ((a * 16 + b) * 4 + op) * 4 + keep

def childState (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := token &&& 3
  let op := (token >>> 2) &&& 3
  let b := (token >>> 4) &&& 15
  let a := token >>> 8
  if Nat.beq fuel 0 || !(Nat.blt a b) || !(Nat.blt b ws.length) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let z := binOp mask op x y
    if Nat.beq z 0 || ws.contains z then none
    else
      let keepA := Nat.beq (keep &&& 1) 1
      let keepB := Nat.beq ((keep >>> 1) &&& 1) 1
      let rest := dropVal (!keepA) x (dropVal (!keepB) y ws)
      some (fuel - 1, insertSorted z rest, (z, x, y) :: hist)

theorem childState_wf {mask token : Nat} {st ch : Nat × List Nat × List (Nat × Nat × Nat)}
    (nd : st.2.1.Nodup) (h : childState mask token st = some ch) :
    ch.1 < st.1 ∧ ch.2.1.Nodup := by
  obtain ⟨fuel, ws, hist⟩ := st
  dsimp only at nd
  unfold childState at h; dsimp only at h
  split at h
  · contradiction
  · rename_i hok
    split at h
    · contradiction
    · rename_i hfresh
      have heq := Option.some.inj h
      subst ch
      simp only [Bool.or_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hok hfresh
      have hfpos : fuel ≠ 0 := fun hf => hok (Or.inl (Or.inl hf))
      have hznot : ¬(ws.contains (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0)
          (ws.getD ((token >>> 4) &&& 15) 0)) = true) := fun hm => hfresh (Or.inr hm)
      refine ⟨by dsimp; omega, ?_⟩
      apply insertSorted_nodup
      · intro hm
        have hmem := (dropVal_mem.mp (dropVal_mem.mp hm).1).1
        exact hznot (List.contains_iff_mem.mpr hmem)
      · exact dropVal_nodup (dropVal_nodup nd)

def dagTrace (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then
        if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
      else (prev (parent - 1)).bind (childState mask token)) (fuel + 1)) i

theorem dagTrace_nodup {mask fuel : Nat} {stock : List Nat} {forest : Nat → Nat × Nat}
    (nd : stock.Nodup) {i : Nat} {st : Nat × List Nat × List (Nat × Nat × Nat)}
    (h : dagTrace mask stock fuel forest i = some st) : st.2.1.Nodup := by
  unfold dagTrace at h
  suffices ∀ steps j s,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) steps) j = some s → s.2.1.Nodup from
    this (fuel + 1) i st h
  intro steps
  induction steps with
  | zero => intro j s h; contradiction
  | succ n ih =>
    intro j s h; dsimp only at h
    split at h
    · split at h
      · have e := Option.some.inj h; subst s; exact subsetWords_nodup nd _
      · contradiction
    · cases hp : (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) n) ((forest j).1 - 1) with
      | none => rw [hp] at h; contradiction
      | some p => rw [hp] at h; exact (childState_wf (ih _ _ hp) h).2

def dagLocal (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, _) := state
  Nat.blt (fuel + 1) ws.length ||
    !(dagPart ws goal (mask ^^^ goal)) ||
    knownCloses goal bounds state

theorem dagLocal_open {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (nd : state.2.1.Nodup) {k : Nat} (hk : k ≤ state.1)
    (hlive : LiveBin mask goal k state.2.1.toFinset) :
    dagLocal mask goal bounds state = false := by
  obtain ⟨fuel, ws, hist⟩ := state
  dsimp only at nd hk hlive
  unfold dagLocal
  have hcard : ws.length ≤ fuel + 1 := by
    have := liveBin_card_le hlive
    rw [List.toFinset_card_of_nodup nd] at this; omega
  have h1 : Nat.blt (fuel + 1) ws.length = false := by
    cases h : Nat.blt (fuel + 1) ws.length; rfl; have := Nat.blt_eq.mp h; omega
  have h2 : dagPart ws goal (mask ^^^ goal) = true := dagPart_live hgm hlive
  have h3 : knownCloses goal bounds (fuel, ws, hist) = false :=
    knownCloses_sound hknown hsub nd hk hlive
  simp [h1, h2, h3]

def treeBlock (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      if Nat.blt a b then
        let m := (a + b) / 2
        if Nat.beq a m then f a else next a m && next m b
      else true) (hi - lo + 1)) lo hi

theorem treeBlock_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlock lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  unfold treeBlock at h
  suffices ∀ steps a b, b - a ≤ steps →
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b = true →
      ∀ i, a ≤ i → i < b → f i = true by
    intro i h1 h2; exact this (hi - lo + 1) lo hi (by omega) h i h1 h2
  intro steps
  induction steps with
  | zero => intro a b hba _ i h1 h2; omega
  | succ s ih =>
    intro a b hba h i h1 h2
    dsimp only at h
    have hab : Nat.blt a b = true := Nat.blt_eq.mpr (by omega)
    simp only [hab, ite_true] at h
    set m := (a + b) / 2
    by_cases ham : a = m
    · have hbm : Nat.beq a m = true := Nat.beq_eq.mpr ham
      simp only [hbm, ite_true] at h
      have hia : i = a := by omega
      subst hia; exact h
    · have hbm : Nat.beq a m = false := beq_false_ne ham
      simp only [hbm, Bool.false_eq_true, ite_false] at h
      rcases Bool.and_eq_true_iff.mp h with ⟨hl, hr⟩
      by_cases him : i < m
      · exact ih a m (by omega) hl i h1 him
      · exact ih m b (by omega) hr i (by omega) h2

theorem block_join {a m b : Nat} {f : Nat → Bool}
    (h1 : ∀ i, a ≤ i → i < m → f i = true)
    (h2 : ∀ i, m ≤ i → i < b → f i = true) :
    ∀ i, a ≤ i → i < b → f i = true := by
  intro i hi1 hi2
  by_cases h : i < m
  · exact h1 i hi1 h
  · exact h2 i (by omega) hi2

def dagRef (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  match links parent token with
  | none => false
  | some dest =>
    Nat.blt dest count &&
      match states dest with
      | none => false
      | some saved => Nat.beq saved.1 state.1 && (saved.2.1 == state.2.1)

def dagCheckChildren (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  let (fuel, ws, hist) := state
  let n := ws.length
  !(ws.contains goal) &&
    (Nat.beq fuel 0 ||
      (Nat.blt n 17 &&
        treeBlock 0 n (fun a =>
          let x := ws.getD a 0
          treeBlock (a + 1) n (fun b =>
            let y := ws.getD b 0
            treeBlock 0 4 (fun op =>
              forceW (binOp mask op x y) (fun z =>
                Nat.beq z 0 || ws.contains z ||
                  treeBlock 0 4 (fun keep =>
                    let keepA := Nat.beq (keep &&& 1) 1
                    let keepB := Nat.beq ((keep >>> 1) &&& 1) 1
                    let newLen := n - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0)
                    Nat.blt fuel newLen ||
                      forceWs (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))) (fun ws' =>
                        let ch := (fuel - 1, ws', (z, x, y) :: hist)
                        dagLocal mask goal bounds ch || ref (makeToken a b op keep) ch))))))))

def dagCheckNode (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some st => dagCheckChildren mask goal bounds (dagRef count states links (i + 1)) st

def dagCheckRoots (mask goal : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) : Bool :=
  treeBlock 0 (2 ^ stock.length) (fun token =>
    forceWs (subsetWords stock token) (fun ws =>
      let st := (fuel, ws, [])
      dagLocal mask goal bounds st || ref token st))

theorem getElem_index_lt {l : List Nat} {x : Nat} (hx : x ∈ l) :
    ∃ i < l.length, l.getD i 0 = x := by
  obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hx
  refine ⟨i, hi, ?_⟩
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, heq]

theorem list_len_child {x y z : Nat} {ws : List Nat} {keepA keepB : Bool}
    (nd : ws.Nodup) (hx : x ∈ ws) (hy : y ∈ ws) (hxy : x ≠ y) (hz : z ∉ ws) :
    (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).length =
      ws.length - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0) := by
  have nd' : (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).Nodup :=
    insertSorted_nodup (fun hm => hz (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
  have h1 := List.toFinset_card_of_nodup nd'
  have h2 := List.toFinset_card_of_nodup nd
  have hset : (insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))).toFinset =
      insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
    ext w
    simp only [List.mem_toFinset, insertSorted_mem, Finset.mem_insert, ← dropVal_toFinset]
  rw [hset] at h1
  have hz' : z ∉ dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset) :=
    fun hm => hz (List.mem_toFinset.mp (dropIf_subset _ _ _ (dropIf_subset _ _ _ hm)))
  rw [Finset.card_insert_of_notMem hz'] at h1
  set T := dropIf (!keepB) y ws.toFinset
  have hxb : x ∈ T := by
    unfold T dropIf; split
    · exact Finset.mem_erase.mpr ⟨hxy, List.mem_toFinset.mpr hx⟩
    · exact List.mem_toFinset.mpr hx
  have hcb : T.card = ws.toFinset.card - (if keepB then 0 else 1) := by
    unfold T dropIf; cases keepB
    · have := Finset.card_erase_add_one (List.mem_toFinset.mpr hy); simp; omega
    · simp
  have hca : (dropIf (!keepA) x T).card = T.card - (if keepA then 0 else 1) := by
    unfold dropIf; cases keepA
    · have := Finset.card_erase_add_one hxb; simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false]; omega
    · simp
  have hlen2 : 2 ≤ ws.toFinset.card := by
    have hsub : ({x, y} : Finset Nat) ⊆ ws.toFinset := by
      intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
      · exact List.mem_toFinset.mpr hx
      · rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hy
    have hpair : ({x, y} : Finset Nat).card = 2 := Finset.card_pair hxy
    have := Finset.card_le_card hsub; omega
  rw [← h1, hca, hcb, h2]
  cases keepA <;> cases keepB <;> simp <;> omega

theorem dagAllNodes {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1) (snd : stock.Nodup)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count
      (dagTrace mask stock fuel forest) links i = true) :
    ∀ cap i st, i < count → dagTrace mask stock fuel forest i = some st →
      st.1 = cap → ∀ k, k ≤ cap → ¬LiveBin mask goal k st.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i st hi htr hcap k hk hlive
    obtain ⟨rem, ws, hist⟩ := st
    dsimp only at hcap hlive
    have nd : ws.Nodup := dagTrace_nodup snd htr
    have hchk := hnodes i (Nat.zero_le i) hi
    unfold dagCheckNode at hchk
    rw [htr] at hchk
    unfold dagCheckChildren at hchk
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq] at hchk
    obtain ⟨hnohit, hstep⟩ := hchk
    generalize hS : ws.toFinset = S at hlive
    cases hlive with
    | done =>
      have hgm' : goal ∈ ws := List.mem_toFinset.mp (hS.symm ▸ Finset.mem_singleton_self goal)
      have hc : ws.contains goal = true := List.contains_iff_mem.mpr hgm'
      rw [hc] at hnohit; exact Bool.noConfusion hnohit
    | @step k' _ a0 b0 op0 ha0 hb0 hab0 _ _ hop0 hz0 hf0 keepA0 keepB0 tail0 =>
      rw [← hS] at ha0 hb0 hf0 tail0
      have hrem_pos : rem ≠ 0 := by omega
      rcases hstep with hrem0 | ⟨hn17, hblock⟩
      · exact hrem_pos hrem0
      · have haM : a0 ∈ ws := List.mem_toFinset.mp ha0
        have hbM : b0 ∈ ws := List.mem_toFinset.mp hb0
        obtain ⟨ia0, hia0, hea0⟩ := getElem_index_lt haM
        obtain ⟨ib0, hib0, heb0⟩ := getElem_index_lt hbM
        have hiab_ne : ia0 ≠ ib0 := fun heq => hab0 (hea0.symm.trans (heq ▸ heb0))
        have ⟨a, b, op, keepA, keepB, ha_lt, hab_lt, hb_lt, hop_lt, hax, hby, hzeq, htail⟩ :
            ∃ a b op keepA keepB, a < ws.length ∧ a < b ∧ b < ws.length ∧ op < 4 ∧
              ws.getD a 0 = (if ia0 < ib0 then a0 else b0) ∧
              ws.getD b 0 = (if ia0 < ib0 then b0 else a0) ∧
              binOp mask op (ws.getD a 0) (ws.getD b 0) = binOp mask op0 a0 b0 ∧
              LiveBin mask goal k' (insert (binOp mask op (ws.getD a 0) (ws.getD b 0))
                (dropIf (!keepA) (ws.getD a 0) (dropIf (!keepB) (ws.getD b 0) ws.toFinset))) := by
          by_cases hlt : ia0 < ib0
          · exact ⟨ia0, ib0, op0, keepA0, keepB0, hia0, hlt, hib0, hop0,
              by simp only [hlt, ite_true]; exact hea0,
              by simp only [hlt, ite_true]; exact heb0,
              by rw [hea0, heb0], by rw [hea0, heb0]; exact tail0⟩
          · obtain ⟨op1, hop1, hopEq⟩ := binOp_comm mask op0 a0 b0 hop0
            have hswap : dropIf (!keepB0) b0 (dropIf (!keepA0) a0 ws.toFinset) =
                dropIf (!keepA0) a0 (dropIf (!keepB0) b0 ws.toFinset) := by
              ext w; simp only [dropIf]; cases keepA0 <;> cases keepB0 <;> simp [Finset.mem_erase, and_left_comm]
            exact ⟨ib0, ia0, op1, keepB0, keepA0, hib0, by omega, hia0, hop1,
              by simp only [hlt, ite_false]; exact heb0,
              by simp only [hlt, ite_false]; exact hea0,
              by rw [hea0, heb0, hopEq],
              by rw [hea0, heb0, ← hopEq, hswap]; exact tail0⟩
        set x := ws.getD a 0
        set y := ws.getD b 0
        set z := binOp mask op x y
        set keep := (if keepA then 1 else 0) + (if keepB then 2 else 0)
        have hkeep_lt : keep < 4 := by cases keepA <;> cases keepB <;> simp [keep]
        have hkA : Nat.beq (keep &&& 1) 1 = keepA := by cases keepA <;> cases keepB <;> decide
        have hkB : Nat.beq ((keep >>> 1) &&& 1) 1 = keepB := by cases keepA <;> cases keepB <;> decide
        have hkA' : (keep &&& 1 = 1) ↔ keepA = true := by cases keepA <;> cases keepB <;> decide
        have hkB' : ((keep >>> 1) &&& 1 = 1) ↔ keepB = true := by cases keepA <;> cases keepB <;> decide
        have hA := treeBlock_at hblock (Nat.zero_le a) ha_lt
        have hB := treeBlock_at hA (by omega : a + 1 ≤ b) hb_lt
        have hO := treeBlock_at hB (Nat.zero_le op) hop_lt
        simp only [forceW_eq, Bool.or_eq_true, Nat.beq_eq] at hO
        have hznz : z ≠ 0 := hzeq.symm ▸ hz0
        have hznm : ws.contains z = false := by
          cases h : ws.contains z
          · rfl
          · exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)) (hzeq.symm ▸ hf0)
        rcases hO with (hz' | hcm) | hK
        · exact hznz hz'
        · rw [hznm] at hcm; exact Bool.noConfusion hcm
        · have hKe := treeBlock_at hK (Nat.zero_le keep) hkeep_lt
          simp only [hkA, hkB, hkA', hkB', forceWs_eq, Bool.or_eq_true, Nat.blt_eq] at hKe
          set ws' := insertSorted z (dropVal (!keepA) x (dropVal (!keepB) y ws))
          have hxM : x ∈ ws := by simp only [x, hax]; split; exact haM; exact hbM
          have hyM : y ∈ ws := by simp only [y, hby]; split; exact hbM; exact haM
          have hxy : x ≠ y := by simp only [x, y, hax, hby]; split; exact hab0; exact hab0.symm
          have hzNotW : z ∉ ws := fun hm => by
            have := List.contains_iff_mem.mpr hm; rw [hznm] at this; exact Bool.noConfusion this
          have hnd' : ws'.Nodup :=
            insertSorted_nodup (fun hm => hzNotW (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
          have hset' : ws'.toFinset = insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
            ext w; simp only [ws', List.mem_toFinset, insertSorted_mem, Finset.mem_insert, ← dropVal_toFinset]
          have hlive' : LiveBin mask goal k' ws'.toFinset := by rwa [hset']
          have hlen' := list_len_child (z := z) (keepA := keepA) (keepB := keepB) nd hxM hyM hxy hzNotW
          have hcard' : ws'.length ≤ rem := by
            have := liveBin_card_le hlive'
            rw [List.toFinset_card_of_nodup hnd'] at this; omega
          rcases hKe with hwide | hloc | href
          · change ws'.length = _ at hlen'; rw [← hlen'] at hwide; omega
          · have hopen := dagLocal_open (state := (rem - 1, ws', (z, x, y) :: hist)) hgm hknown hsub hnd' (k := k') (by omega) hlive'
            rw [hopen] at hloc; exact Bool.noConfusion hloc
          · unfold dagRef at href
            split at href
            · contradiction
            · rename_i dest _
              simp only [Bool.and_eq_true, Nat.blt_eq] at href
              obtain ⟨hdest, hst⟩ := href
              cases htr2 : dagTrace mask stock fuel forest dest with
              | none => rw [htr2] at hst; contradiction
              | some saved =>
                rw [htr2] at hst
                simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hst
                obtain ⟨hfEq, hwEq⟩ := hst
                have hbelow : rem - 1 < cap := by omega
                exact ih (rem - 1) hbelow dest saved hdest htr2 hfEq k' (by omega) (hwEq ▸ hlive')

theorem lowerDag {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {links : Nat → Nat → Option Nat}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hroots : dagCheckRoots mask goal bounds
      (dagRef count (dagTrace mask stock fuel forest) links 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNode mask goal bounds count
      (dagTrace mask stock fuel forest) links i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  intro vs hbuild hhit
  by_contra! hlt
  have hcs' : ∀ w ∈ stock, canon mask w = w := fun w hw =>
    Nat.beq_eq.mp (List.all_eq_true.mp hcs w hw)
  obtain ⟨k, S, hk, hSsub, hlive⟩ := extractLiveBin hgnz hcs' hbuild hhit
  obtain ⟨tok, htok, hteq⟩ := exists_subsetToken stock S
  rw [Finset.inter_eq_left.mpr hSsub] at hteq
  have hchk := treeBlock_at hroots (Nat.zero_le tok) htok
  simp only [forceWs_eq, Bool.or_eq_true] at hchk
  have hnd : (subsetWords stock tok).Nodup := subsetWords_nodup snd tok
  have hlive' : LiveBin mask goal k (subsetWords stock tok).toFinset := by rwa [hteq]
  rcases hchk with hloc | href
  · have hopen := dagLocal_open (state := (fuel, subsetWords stock tok, [])) hgm hknown hsub hnd (k := k) (by omega) hlive'
    rw [hopen] at hloc; exact Bool.noConfusion hloc
  · unfold dagRef at href
    split at href
    · contradiction
    · rename_i dest _
      simp only [Bool.and_eq_true, Nat.blt_eq] at href
      obtain ⟨hdest, hst⟩ := href
      cases htr : dagTrace mask stock fuel forest dest with
      | none => rw [htr] at hst; contradiction
      | some saved =>
        rw [htr] at hst
        simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at hst
        obtain ⟨hfEq, hwEq⟩ := hst
        exact dagAllNodes hgm hknown hsub snd hnodes fuel dest saved hdest htr hfEq k (by omega) (hwEq ▸ hlive')

def unpack (data width idx : Nat) : Nat :=
  (data >>> (idx * width)) &&& ((1 <<< width) - 1)

def unpackForest (data pBits tBits : Nat) : Nat → Nat × Nat := fun i =>
  let w := pBits + tBits
  let code := unpack data w i
  (code >>> tBits, code &&& ((1 <<< tBits) - 1))

def unpackLinks (index data idxW sizeBits tokBits destBits steps : Nat) : Nat → Nat → Option Nat :=
  fun parent tok =>
    let entry := unpack index idxW parent
    let sz := entry &&& ((1 <<< sizeBits) - 1)
    let off := entry >>> sizeBits
    let w := tokBits + destBits
    (Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ _ => none)
      (fun _ next lo hi =>
        if Nat.blt lo hi then
          let mid := (lo + hi) / 2
          let code := unpack data w mid
          let key := code &&& ((1 <<< tokBits) - 1)
          if Nat.beq tok key then some (code >>> tokBits)
          else if Nat.blt tok key then next lo mid else next (mid + 1) hi
        else none) steps) off (off + sz)

def isBinary (g : Gate) : Bool := match g.op with
  | .not => false
  | _ => true

def binaryCost (gs : List Gate) : Nat := (gs.filter isBinary).length

def legal (g : Gate) : Prop :=
  (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2

def evalBit (k : Nat) (w : Nat) : Bool := w.testBit k

def stepBool (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def actionWord (w : List Nat) (g : Gate) : Nat := match g.op with
  | .not => fullMask ^^^ ((g.inputs.head?.map (fun i => w.getD i 0)).getD 0)
  | .and => (g.inputs.map fun i => w.getD i 0).foldr (· &&& ·) fullMask
  | .or => (g.inputs.map fun i => w.getD i 0).foldr (· ||| ·) 0
  | _ => 0

theorem fullMask_eq : fullMask = 2 ^ 64 - 1 := by decide

theorem fullMask_bit {k : Nat} (hk : k < 64) : fullMask.testBit k = true := by
  rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]

theorem readBit (w : List Nat) (i k : Nat) :
    (w.map (evalBit k)).getD i false = evalBit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), evalBit]

theorem actionWord_spec (w : List Nat) (g : Gate) (hg : legal g) {k : Nat} (hk : k < 64) :
    stepBool (w.map (evalBit k)) g = (w ++ [actionWord w g]).map (evalBit k) := by
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hcap⟩ := hg
  change op = .and ∨ op = .or ∨ op = .not at hop
  change args.length ≤ 2 at hcap
  have hfm := fullMask_bit hk
  rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
  all_goals rcases hop with rfl | rfl | rfl <;>
    simp only [stepBool, List.map_cons, List.map_nil, readBit, List.map_append, actionWord,
      GateOp.eval, List.foldr_cons, List.foldr_nil, List.head?_cons, List.head?_nil,
      List.headD_cons, List.headD_nil, Option.map_some, Option.map_none, Option.getD_some,
      Option.getD_none, List.all_cons, List.all_nil, List.any_cons, List.any_nil, id_eq,
      Bool.and_true, Bool.or_false, evalBit, Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor,
      Nat.zero_testBit, hfm, Bool.true_xor]

def rawVars : List Nat :=
  [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]

def rootStock : List Nat :=
  [0x5555555555555555, 0x3333333333333333, 0x0f0f0f0f0f0f0f0f,
   0x00ff00ff00ff00ff, 0x0000ffff0000ffff, 0x00000000ffffffff]

theorem rawVars_avail : ∀ u ∈ rawVars, Avail rootStock (canon fullMask u) := by
  intro u hu
  simp only [rawVars, List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inr (by decide)

theorem compileBin_aux (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w bank : List Nat)
    (hw : ∀ u ∈ w, Avail bank (canon fullMask u)) :
    ∃ vs, vs.length ≤ binaryCost gs ∧ BuildsBin fullMask bank vs ∧
      ∀ u ∈ gs.foldl (fun acc g => acc ++ [actionWord acc g]) w, Avail (vs ++ bank) (canon fullMask u) := by
  induction gs generalizing w bank with
  | nil => exact ⟨[], Nat.le_refl _, trivial, by simpa using hw⟩
  | cons g gs ih =>
    have hg0 := hg g List.mem_cons_self
    have hgs := fun x hx => hg x (List.mem_cons_of_mem _ hx)
    set z := actionWord w g
    have hread (i : Nat) : Avail bank (canon fullMask (w.getD i 0)) := by
      by_cases hi : i < w.length
      · exact hw _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
    have hstep : Avail bank (canon fullMask z) ∨ (isBinary g = true ∧ GateBin fullMask bank (canon fullMask z)) := by
      obtain ⟨op, args⟩ := g
      obtain ⟨hop, hcap⟩ := hg0
      change op = .and ∨ op = .or ∨ op = .not at hop
      change args.length ≤ 2 at hcap
      rcases args with _ | ⟨i, _ | ⟨j, _ | ⟨u, tail⟩⟩⟩ <;> simp at hcap
      · rcases hop with rfl | rfl | rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_zero]; exact Or.inl rfl
        · left; simp [z, actionWord, canon_self]; exact Or.inl rfl
      · rcases hop with rfl | rfl | rfl
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          rw [canon_land]; exact hread i
        · left; simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
          exact hread i
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]
          rw [canon_xor_mask]; exact hread i
      · rcases hop with rfl | rfl | rfl
        · simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
          have h1 : canon fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask)) =
              canon fullMask (w.getD i 0 &&& w.getD j 0) := by
            rw [← canon_land fullMask (w.getD i 0 &&& (w.getD j 0 &&& fullMask))]
            rw [← canon_land fullMask (w.getD i 0 &&& w.getD j 0)]
            congr 1; apply Nat.eq_of_testBit_eq; intro k; simp only [Nat.testBit_and]
            cases (w.getD i 0).testBit k <;> cases (w.getD j 0).testBit k <;> cases fullMask.testBit k <;> rfl
          rw [h1]
          rcases canon_and_in_binOp fullMask (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fullMask (w.getD i 0), canon fullMask (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · simp only [z, actionWord, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, Nat.or_zero]
          rcases canon_or_in_binOp fullMask (w.getD i 0) (w.getD j 0) with h0 | hi' | hj' | ⟨op', hop', hbin⟩
          · left; exact Or.inl h0
          · left; rw [hi']; exact hread i
          · left; rw [hj']; exact hread j
          · right; exact ⟨rfl, canon fullMask (w.getD i 0), canon fullMask (w.getD j 0), op', hop', hread i, hread j, hbin⟩
        · left; simp only [z, actionWord, List.head?_cons, Option.map_some, Option.getD_some]
          rw [canon_xor_mask]; exact hread i
    rcases hstep with hav | ⟨hbin, hgate⟩
    · have hw' : ∀ u ∈ w ++ [z], Avail bank (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact hw u hu
        · rw [List.mem_singleton.mp hu]; exact hav
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) bank hw'
      have hbc : binaryCost gs ≤ binaryCost (g :: gs) := by
        unfold binaryCost; simp only [List.filter]; cases isBinary g <;> simp
      exact ⟨vs, Nat.le_trans hlen hbc, hbd, hall⟩
    · set cz := canon fullMask z
      have hw' : ∀ u ∈ w ++ [z], Avail (cz :: bank) (canon fullMask u) := by
        intro u hu; rcases List.mem_append.mp hu with hu | hu
        · exact avail_weaken (fun a ha => List.mem_cons_of_mem _ ha) (hw u hu)
        · rw [List.mem_singleton.mp hu]; exact Or.inr List.mem_cons_self
      obtain ⟨vs, hlen, hbd, hall⟩ := ih hgs (w ++ [z]) (cz :: bank) hw'
      have hbc : binaryCost (g :: gs) = binaryCost gs + 1 := by
        unfold binaryCost; simp [hbin]
      refine ⟨cz :: vs, by simp only [List.length_cons, hbc]; omega, ⟨hgate, hbd⟩, ?_⟩
      intro u hu
      exact avail_weaken (fun a ha => by simp only [List.mem_append, List.mem_cons] at ha ⊢; tauto) (hall u hu)

theorem foldl_evalBit (gs : List Gate) (hg : ∀ g ∈ gs, legal g) (w : List Nat) {k : Nat} (hk : k < 64) :
    gs.foldl stepBool (w.map (evalBit k)) =
      (gs.foldl (fun acc g => acc ++ [actionWord acc g]) w).map (evalBit k) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    rw [actionWord_spec w g (hg g List.mem_cons_self) hk]
    exact ih (fun x hx => hg x (List.mem_cons_of_mem _ hx)) (w ++ [actionWord w g])

theorem rawVars_ofFn (x : Fin 6 → Bool) :
    List.ofFn x = rawVars.map (evalBit (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) := by
  have hx : ∀ (b0 b1 b2 b3 b4 b5 : Bool),
      [b0, b1, b2, b3, b4, b5] =
      rawVars.map (evalBit ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
        (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0))) := by
    decide +kernel
  have hsum : (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) =
      (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
      (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) := by
    simp [Fin.sum_univ_six]
  rw [hsum, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
  exact hx (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

theorem sum_bits_6 (n : Nat) (hn : n < 64) :
    (∑ i : Fin 6, if n.testBit i.val then 2 ^ (i : Nat) else 0) = n := by
  simp only [Fin.sum_univ_six, Fin.val_zero, Fin.val_one, Fin.val_two]
  change (if n.testBit 0 then 1 else 0) + (if n.testBit 1 then 2 else 0) +
    (if n.testBit 2 then 4 else 0) + (if n.testBit 3 then 8 else 0) +
    (if n.testBit 4 then 16 else 0) + (if n.testBit 5 then 32 else 0) = n
  revert n; decide +kernel

theorem table2_from_lowerBin (target m : Nat)
    (hlow : LowerBin fullMask rootStock (canon fullMask target) (m - 1))
    (wg : List Gate) (wout : Nat) (hsz : wg.length = m)
    (hmono : Monotone2 ⟨wg, wout⟩)
    (heval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, wout⟩ (List.ofFn x) =
      Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) :
    ∀ s : Nat, HasCircuitSize 6 (fun x : Fin 6 → Bool =>
      Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0)) s →
    ∃ C : Circuit, Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool,
      C.eval (List.ofFn x) = Nat.testBit target (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) := by
  intro s ⟨C, hfan, hsize, hC⟩
  by_cases hasNot : ∃ g ∈ C.gates, g.op = GateOp.not
  · obtain ⟨g, hgm, hgop⟩ := hasNot
    have hshort : binaryCost C.gates < C.gates.length :=
      (List.length_filter_lt_length_iff_exists (p := isBinary)).mpr ⟨g, hgm, by simp [isBinary, hgop]⟩
    have hleg : ∀ g ∈ C.gates, legal g := by
      intro g hg
      obtain ⟨hop, hlen⟩ := hfan g hg
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
      exact ⟨hop, hlen⟩
    obtain ⟨vs, hvlen, hvbd, hvhit⟩ := compileBin_aux C.gates hleg rawVars rootStock rawVars_avail
    set finalW := C.gates.foldl (fun acc g => acc ++ [actionWord acc g]) rawVars
    have hout_eq : finalW.getD C.output 0 &&& fullMask = target &&& fullMask := by
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 64
      · have hfm := fullMask_bit hk
        simp only [Nat.testBit_and, hfm, Bool.and_true]
        let x : Fin 6 → Bool := fun i => k.testBit i.val
        have hxidx : (∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0) = k := sum_bits_6 k hk
        have h1 := hC x
        dsimp only at h1
        rw [hxidx, rawVars_ofFn x, hxidx] at h1
        change (C.gates.foldl stepBool (rawVars.map (evalBit k))).getD C.output false = target.testBit k at h1
        rw [foldl_evalBit C.gates hleg rawVars hk, readBit] at h1
        exact h1
      · have hfm0 : fullMask.testBit k = false := by
          rw [fullMask_eq, Nat.testBit_two_pow_sub_one]; simp [hk]
        simp [Nat.testBit_and, hfm0]
    have hout_avail : Avail (vs ++ rootStock) (canon fullMask target) := by
      rw [← canon_land fullMask target, ← hout_eq, canon_land]
      by_cases hi : C.output < finalW.length
      · exact hvhit _ (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_gt hi), canon_zero]; exact Or.inl rfl
    have hge := hlow vs hvbd hout_avail
    have hcsz : C.size = C.gates.length := rfl
    have hwsz : (⟨wg, wout⟩ : Circuit).size = m := hsz
    exact ⟨⟨wg, wout⟩, hmono, by omega, heval⟩
  · refine ⟨C, ?_, hsize, hC⟩
    intro g hg
    obtain ⟨hop, hlen⟩ := hfan g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop ⊢
    refine ⟨?_, hlen⟩
    rcases hop with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact (hasNot ⟨g, hg, h⟩).elim

def memN (z : Nat) (l : List Nat) : Bool :=
  List.rec false (fun w _ ih => Bool.rec ih true (Nat.beq z w)) l

theorem memN_eq (z : Nat) (l : List Nat) : memN z l = l.contains z := by
  apply Bool.eq_iff_iff.mpr
  rw [List.contains_iff_mem]
  induction l with
  | nil => simp [memN]
  | cons w ws ih =>
    change Bool.rec (memN z ws) true (Nat.beq z w) = true ↔ z ∈ w :: ws
    cases h : Nat.beq z w
    · have hne : z ≠ w := ne_of_beq_false h
      simp [ih, hne]
    · have heq : z = w := Nat.eq_of_beq_eq_true h
      simp [heq]

def allN (p : Nat → Bool) (l : List Nat) : Bool :=
  List.rec true (fun w _ ih => Bool.rec false ih (p w)) l

theorem allN_eq (p : Nat → Bool) (l : List Nat) : allN p l = l.all p := by
  induction l with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec false (allN p ws) (p w) = (p w && ws.all p)
    rw [ih]; cases p w <;> rfl

def lenN (l : List Nat) : Nat :=
  List.rec 0 (fun _ _ ih => Nat.add ih 1) l

theorem lenN_eq (l : List Nat) : lenN l = l.length := by
  induction l with
  | nil => rfl
  | cons _ ws ih => change Nat.add (lenN ws) 1 = ws.length + 1; rw [ih]

def appN (l r : List Nat) : List Nat :=
  List.rec r (fun w _ ih => w :: ih) l

theorem appN_eq (l r : List Nat) : appN l r = l ++ r := by
  induction l with
  | nil => rfl
  | cons w ws ih => change w :: appN ws r = w :: (ws ++ r); rw [ih]

def revAccN {α : Type} (l acc : List α) : List α :=
  (List.rec (motive := fun _ => List α → List α) (fun a => a) (fun w _ ih a => ih (w :: a)) l) acc

theorem revAccN_eq {α : Type} (l acc : List α) : revAccN l acc = l.reverse ++ acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons w ws ih =>
    change revAccN ws (w :: acc) = (w :: ws).reverse ++ acc
    rw [ih, List.reverse_cons, List.append_assoc]; rfl

def getDN (l : List Nat) (i : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun w _ ih k => Nat.rec w (fun m _ => ih m) k) l) i

theorem getDN_eq (l : List Nat) (i : Nat) : getDN l i = l.getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons w ws ih =>
    cases i with
    | zero => rfl
    | succ m => change getDN ws m = (w :: ws).getD (m + 1) 0; rw [ih]; rfl

def eqListN (l1 : List Nat) : List Nat → Bool :=
  List.rec
    (fun l2 => List.rec true (fun _ _ _ => false) l2)
    (fun x _ ih l2 => List.rec false (fun y ys _ => Bool.rec false (ih ys) (Nat.beq x y)) l2) l1

theorem eqListN_eq (l1 l2 : List Nat) : eqListN l1 l2 = (l1 == l2) := by
  induction l1 generalizing l2 with
  | nil => cases l2 <;> rfl
  | cons x xs ih =>
    cases l2 with
    | nil => rfl
    | cons y ys =>
      change Bool.rec false (eqListN xs ys) (Nat.beq x y) = ((x :: xs) == (y :: ys))
      rw [ih]
      by_cases h : x = y
      · subst h; simp [Nat.beq_refl]
      · have h1 : Nat.beq x y = false := beq_false_ne h
        have h2 : (x == y) = false := beq_false_of_ne h
        simp [h1, h2]

def canonF (mask w : Nat) : Nat :=
  let v := Nat.land w mask
  Bool.rec
    (Bool.rec
      (let iv := Nat.xor mask v
       Bool.rec iv v (Nat.blt v iv))
      0 (Nat.beq v mask))
    0 (Nat.beq v 0)

theorem canonF_eq (mask w : Nat) : canonF mask w = canon mask w := by
  unfold canonF canon bsel; dsimp only
  change (Bool.rec (Bool.rec (Bool.rec (mask ^^^ (w &&& mask)) (w &&& mask) ((w &&& mask).blt (mask ^^^ (w &&& mask)))) 0 ((w &&& mask).beq mask)) 0 ((w &&& mask).beq 0) : Nat) = _
  cases Nat.beq (w &&& mask) 0 <;> cases Nat.beq (w &&& mask) mask <;> rfl

def binOpF (mask op a b : Nat) : Nat :=
  Bool.rec
    (Bool.rec
      (Bool.rec (canonF mask (Nat.land (Nat.xor mask a) b))
        (canonF mask (Nat.land a (Nat.xor mask b))) (Nat.beq op 2))
      (canonF mask (Nat.lor a b)) (Nat.beq op 1))
    (canonF mask (Nat.land a b)) (Nat.beq op 0)

theorem binOpF_eq (mask op a b : Nat) : binOpF mask op a b = binOp mask op a b := by
  unfold binOpF binOp bsel
  simp only [canonF_eq]
  cases Nat.beq op 0 <;> cases Nat.beq op 1 <;> cases Nat.beq op 2 <;> rfl

def dagPartF (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Bool.rec (Nat.beq n 0) true (Nat.beq p 0))
    (fun w _ rest p n =>
      Bool.rec
        (Bool.rec
          (forceW (Nat.land p w) (fun up =>
            forceW (Nat.land n w) (fun down =>
              Bool.rec false
                (forceW (Nat.xor p up) (fun offP =>
                  forceW (Nat.xor n down) (rest offP)))
                (rest up down))))
          true (Nat.beq n 0))
        true (Nat.beq p 0)) ws

theorem dagPartF_eq (ws : List Nat) (p n : Nat) : dagPartF ws p n = dagPart ws p n := by
  induction ws generalizing p n with
  | nil =>
    change Bool.rec (Nat.beq n 0) true (Nat.beq p 0) = (Nat.beq p 0 || Nat.beq n 0)
    cases Nat.beq p 0 <;> rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (forceW (Nat.land p w) (fun up =>
      forceW (Nat.land n w) (fun down =>
        Bool.rec false (forceW (Nat.xor p up) (fun offP => forceW (Nat.xor n down) (dagPartF ws offP)))
          (dagPartF ws up down)))) true (Nat.beq n 0)) true (Nat.beq p 0) =
      ((Nat.beq p 0 || Nat.beq n 0) || forceW (p &&& w) (fun up =>
        forceW (n &&& w) (fun down => dagPart ws up down &&
          forceW (p ^^^ up) (fun offP => forceW (n ^^^ down) (dagPart ws offP)))))
    simp only [forceW_eq]
    cases Nat.beq p 0
    · cases Nat.beq n 0
      · change Bool.rec false (dagPartF ws _ _) (dagPartF ws _ _) = (dagPart ws _ _ && dagPart ws _ _)
        rw [ih, ih]; cases dagPart ws (p &&& w) (n &&& w) <;> rfl
      · rfl
    · rfl

def flatCountF (cut : Nat) (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ cnt =>
    let v := Nat.land w cut
    Bool.rec (Bool.rec cnt (Nat.add cnt 1) (Nat.beq v cut)) (Nat.add cnt 1) (Nat.beq v 0)) ws

theorem flatCountF_eq (cut : Nat) (ws : List Nat) : flatCountF cut ws = flatCount cut ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (flatCountF cut ws) (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) cut))
      (Nat.add (flatCountF cut ws) 1) (Nat.beq (Nat.land w cut) 0) =
      bsel (Nat.beq (canon cut w) 0) (flatCount cut ws + 1) (flatCount cut ws)
    rw [ih]
    rcases canon_cases cut w with ⟨h0, h1 | h2⟩ | ⟨hne, _⟩
    · have hb : Nat.beq (Nat.land w cut) 0 = true := Nat.beq_eq.mpr h1
      rw [h0, hb, Nat.beq_refl]; rfl
    · have hb : Nat.beq (Nat.land w cut) cut = true := Nat.beq_eq.mpr h2
      rw [h0, hb, Nat.beq_refl]; cases Nat.beq (Nat.land w cut) 0 <;> rfl
    · have h1 : Nat.beq (Nat.land w cut) 0 = false := beq_false_ne (fun e => by
        change w &&& cut = 0 at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      have h2 : Nat.beq (Nat.land w cut) cut = false := beq_false_ne (fun e => by
        change w &&& cut = cut at e; exact hne (by unfold canon; dsimp only; rw [e]; simp [bsel]))
      rw [h1, h2, beq_false_ne hne]; rfl

def availBF (bank : List Nat) (w : Nat) : Bool :=
  Bool.rec (memN w bank) true (Nat.beq w 0)

theorem availBF_eq (bank : List Nat) (w : Nat) : availBF bank w = availB bank w := by
  unfold availBF availB; rw [memN_eq]; cases Nat.beq w 0 <;> rfl

def recipeGateBinF (cut : Nat) (bank : List Nat) (vc ac bc : Nat) : Bool :=
  Bool.rec false
    (Bool.rec false
      (Bool.rec
        (Bool.rec
          (Bool.rec (Nat.beq vc (binOpF cut 3 ac bc)) true (Nat.beq vc (binOpF cut 2 ac bc)))
          true (Nat.beq vc (binOpF cut 1 ac bc)))
        true (Nat.beq vc (binOpF cut 0 ac bc)))
      (availBF bank bc))
    (availBF bank ac)

theorem recipeGateBinF_eq (cut : Nat) (bank : List Nat) (vc ac bc : Nat) :
    recipeGateBinF cut bank vc ac bc = recipeGateBin cut bank vc ac bc := by
  unfold recipeGateBinF recipeGateBin
  simp only [availBF_eq, binOpF_eq]
  cases availB bank ac <;> cases availB bank bc <;>
    cases Nat.beq vc (binOp cut 0 ac bc) <;> cases Nat.beq vc (binOp cut 1 ac bc) <;>
    cases Nat.beq vc (binOp cut 2 ac bc) <;> cases Nat.beq vc (binOp cut 3 ac bc) <;> rfl

def addUniqF (w : Nat) (l : List Nat) : List Nat :=
  Bool.rec (w :: l) l (memN w l)

theorem addUniqF_eq (w : Nat) (l : List Nat) : addUniqF w l = addUniq w l := by
  unfold addUniqF addUniq; rw [memN_eq]; cases l.contains w <;> rfl

def recipeStartF (cut : Nat) (stock ws : List Nat) : List Nat :=
  List.rec [] (fun w _ acc =>
    let v := canonF cut w
    Bool.rec (addUniqF v acc) acc (availBF stock v)) ws

theorem recipeStartF_eq (cut : Nat) (stock ws : List Nat) : recipeStartF cut stock ws = recipeStart cut stock ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (addUniqF (canonF cut w) (recipeStartF cut stock ws)) (recipeStartF cut stock ws) (availBF stock (canonF cut w)) =
      (if availB stock (canon cut w) then recipeStart cut stock ws else addUniq (canon cut w) (recipeStart cut stock ws))
    rw [ih, canonF_eq, availBF_eq, addUniqF_eq]; cases availB stock (canon cut w) <;> rfl

def recipeCloseF (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc)
    (fun (w, a, b) _ next acc =>
      let v := canonF cut w
      Bool.rec (next acc)
        (let va := canonF cut a
         let vb := canonF cut b
         let acc1 := Bool.rec (addUniqF va acc) acc (availBF stock va)
         let acc2 := Bool.rec (addUniqF vb acc1) acc1 (availBF stock vb)
         next acc2)
        (memN v acc)) hist needed

theorem recipeCloseF_eq (cut : Nat) (stock : List Nat) (hist : List (Nat × Nat × Nat)) (needed : List Nat) :
    recipeCloseF cut stock hist needed = recipeClose cut stock hist needed := by
  induction hist generalizing needed with
  | nil => rfl
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    have hL : recipeCloseF cut stock ((w, a, b) :: hist) needed =
        Bool.rec (recipeCloseF cut stock hist needed)
          (let va := canonF cut a; let vb := canonF cut b
           let acc1 := Bool.rec (addUniqF va needed) needed (availBF stock va)
           let acc2 := Bool.rec (addUniqF vb acc1) acc1 (availBF stock vb)
           recipeCloseF cut stock hist acc2)
          (memN (canonF cut w) needed) := rfl
    have hR : recipeClose cut stock ((w, a, b) :: hist) needed =
        (if needed.contains (canon cut w) then
          let va := canon cut a; let vb := canon cut b
          let acc1 := if availB stock va then needed else addUniq va needed
          let acc2 := if availB stock vb then acc1 else addUniq vb acc1
          recipeClose cut stock hist acc2
        else recipeClose cut stock hist needed) := rfl
    rw [hL, hR]; dsimp only
    simp only [canonF_eq, memN_eq, availBF_eq, addUniqF_eq]
    cases needed.contains (canon cut w)
    · exact ih needed
    · dsimp only; rw [ih]
      cases availB stock (canon cut a) <;> cases availB stock (canon cut b) <;> rfl

def replayRecF (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := canonF cut w
      Bool.rec (next bank)
        (Bool.rec
          (Bool.rec (next bank) (v :: next (v :: bank))
            (recipeGateBinF cut bank v (canonF cut a) (canonF cut b)))
          (next bank) (availBF bank v))
        (memN v needed)) hist bank

theorem replayRecF_eq (cut : Nat) (needed : List Nat) (hist : List (Nat × Nat × Nat)) (bank : List Nat) :
    replayRecF cut needed hist bank = replayRec cut needed hist bank := by
  induction hist generalizing bank with
  | nil => rfl
  | cons rec hist ih =>
    obtain ⟨w, a, b⟩ := rec
    have hL : replayRecF cut needed ((w, a, b) :: hist) bank =
        let v := canonF cut w
        Bool.rec (replayRecF cut needed hist bank)
          (Bool.rec
            (Bool.rec (replayRecF cut needed hist bank) (v :: replayRecF cut needed hist (v :: bank))
              (recipeGateBinF cut bank v (canonF cut a) (canonF cut b)))
            (replayRecF cut needed hist bank) (availBF bank v))
          (memN v needed) := rfl
    have hR : replayRec cut needed ((w, a, b) :: hist) bank =
        (let v := canon cut w
         if needed.contains v && !(availB bank v) && recipeGateBin cut bank v (canon cut a) (canon cut b) then
           v :: replayRec cut needed hist (v :: bank)
         else replayRec cut needed hist bank) := rfl
    rw [hL, hR]; dsimp only
    simp only [canonF_eq, memN_eq, availBF_eq, recipeGateBinF_eq]
    rw [ih bank, ih (canon cut w :: bank)]
    cases needed.contains (canon cut w) <;> cases availB bank (canon cut w) <;>
      cases recipeGateBin cut bank (canon cut w) (canon cut a) (canon cut b) <;> rfl

def boundClosesF (state : Nat × List Nat × List (Nat × Nat × Nat))
    (bound : Nat × List Nat × Nat × Nat) : Bool :=
  let (cut, stock, lower, _) := bound
  let (fuel, ws, hist) := state
  forceW (Nat.sub fuel (flatCountF cut ws)) (fun rem =>
    Bool.rec false
      (forceWs (recipeStartF cut stock ws) (fun start =>
        Bool.rec false
          (forceWs (recipeCloseF cut stock hist start) (fun needed =>
            Bool.rec false
              (forceWs (replayRecF cut needed (revAccN hist []) stock) (fun replay =>
                Bool.rec false
                  (allN (fun w => availBF (appN replay stock) (canonF cut w)) ws)
                  (Nat.blt (Nat.add (lenN replay) rem) lower)))
              (Nat.blt (Nat.add (lenN needed) rem) lower)))
          (Nat.blt (Nat.add (lenN start) rem) lower)))
      (Nat.blt rem lower))

theorem boundClosesF_eq {target : Nat} {state : Nat × List Nat × List (Nat × Nat × Nat)}
    {bound : Nat × List Nat × Nat × Nat}
    (hg : canon bound.1 target = bound.2.2.2) (hnz : bound.2.2.2 ≠ 0) :
    boundClosesF state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, hist⟩ := state
  obtain ⟨cut, stock, lower, bgoal⟩ := bound
  dsimp only at hg hnz
  unfold boundClosesF boundCloses
  simp only [forceW_eq, forceWs_eq, flatCountF_eq, recipeStartF_eq, recipeCloseF_eq,
    replayRecF_eq, revAccN_eq, List.append_nil, lenN_eq, allN_eq, appN_eq, availBF_eq, canonF_eq,
    hg, Nat.beq_refl, beq_false_ne hnz, Bool.not_false, Bool.and_true, Bool.true_and]
  cases Nat.blt (fuel - flatCount cut ws) lower
  · rfl
  · cases Nat.blt ((recipeStart cut stock ws).length + (fuel - flatCount cut ws)) lower
    · rfl
    · cases Nat.blt ((recipeClose cut stock hist (recipeStart cut stock ws)).length + (fuel - flatCount cut ws)) lower
      · rfl
      · cases Nat.blt ((replayRec cut (recipeClose cut stock hist (recipeStart cut stock ws)) hist.reverse stock).length + (fuel - flatCount cut ws)) lower <;> rfl

def knownClosesF (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  List.rec false (fun b _ rest => Bool.rec rest true (boundClosesF state b)) bounds

theorem knownClosesF_eq {target : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 target = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    knownClosesF bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons b bs ih =>
    change Bool.rec (knownClosesF bs state) true (boundClosesF state b) =
      (boundCloses target state b || knownCloses target bs state)
    have h0 := hgoals b List.mem_cons_self
    rw [boundClosesF_eq h0.1 h0.2, ih (fun x hx => hgoals x (List.mem_cons_of_mem _ hx))]
    cases boundCloses target state b <;> rfl

def insertSortedF (x : Nat) (l : List Nat) : List Nat :=
  List.rec [x] (fun y ys ih => Bool.rec (y :: ih) (x :: y :: ys) (Nat.ble x y)) l

theorem insertSortedF_eq (x : Nat) (l : List Nat) : insertSortedF x l = insertSorted x l := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    change Bool.rec (y :: insertSortedF x ys) (x :: y :: ys) (Nat.ble x y) =
      bsel (Nat.ble x y) (x :: y :: ys) (y :: insertSorted x ys)
    rw [ih]; cases Nat.ble x y <;> rfl

def dropValF (drop : Bool) (x : Nat) (l : List Nat) : List Nat :=
  Bool.rec l (List.rec [] (fun y _ ih => Bool.rec (y :: ih) ih (Nat.beq y x)) l) drop

theorem dropValF_eq (drop : Bool) (x : Nat) (l : List Nat) : dropValF drop x l = dropVal drop x l := by
  cases drop
  · rfl
  · induction l with
    | nil => rfl
    | cons y ys ih =>
      change Bool.rec (y :: dropValF true x ys) (dropValF true x ys) (Nat.beq y x) =
        bsel (Nat.beq y x) (dropVal true x ys) (y :: dropVal true x ys)
      rw [ih]; cases Nat.beq y x <;> rfl

def subsetWordsF (stock : List Nat) (bits : Nat) : List Nat :=
  (List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun w _ ih b =>
      let rest := ih (Nat.shiftRight b 1)
      Bool.rec rest (insertSortedF w rest) (Nat.beq (Nat.land b 1) 1)) stock) bits

theorem subsetWordsF_eq (stock : List Nat) (bits : Nat) : subsetWordsF stock bits = subsetWords stock bits := by
  induction stock generalizing bits with
  | nil => rfl
  | cons x xs ih =>
    change Bool.rec (subsetWordsF xs (Nat.shiftRight bits 1))
      (insertSortedF x (subsetWordsF xs (Nat.shiftRight bits 1))) (Nat.beq (Nat.land bits 1) 1) =
      bsel (Nat.beq (bits &&& 1) 1) (insertSorted x (subsetWords xs (bits >>> 1))) (subsetWords xs (bits >>> 1))
    rw [ih, insertSortedF_eq]; cases Nat.beq (bits &&& 1) 1 <;> rfl

def childStateF (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, hist) := state
  let keep := Nat.land token 3
  let op := Nat.land (Nat.shiftRight token 2) 3
  let b := Nat.land (Nat.shiftRight token 4) 15
  let a := Nat.shiftRight token 8
  Bool.rec
    (Bool.rec none
      (Bool.rec none
        (let x := getDN ws a
         let y := getDN ws b
         let z := binOpF mask op x y
         Bool.rec
           (Bool.rec
             (let keepA := Nat.beq (Nat.land keep 1) 1
              let keepB := Nat.beq (Nat.land (Nat.shiftRight keep 1) 1) 1
              let rest := dropValF (Bool.rec true false keepA) x (dropValF (Bool.rec true false keepB) y ws)
              some (Nat.sub fuel 1, insertSortedF z rest, (z, x, y) :: hist))
             none (memN z ws))
           none (Nat.beq z 0))
        (Nat.blt b (lenN ws)))
      (Nat.blt a b))
    none (Nat.beq fuel 0)

theorem childStateF_eq (mask token : Nat) (state : Nat × List Nat × List (Nat × Nat × Nat)) :
    childStateF mask token state = childState mask token state := by
  obtain ⟨fuel, ws, hist⟩ := state
  unfold childStateF childState
  simp only [lenN_eq, getDN_eq, binOpF_eq, memN_eq, dropValF_eq, insertSortedF_eq]
  cases Nat.beq fuel 0
  · cases Nat.blt (token >>> 8) ((token >>> 4) &&& 15)
    · rfl
    · cases Nat.blt ((token >>> 4) &&& 15) ws.length
      · rfl
      · cases Nat.beq (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0) (ws.getD ((token >>> 4) &&& 15) 0)) 0
        · cases ws.contains (binOp mask ((token >>> 2) &&& 3) (ws.getD (token >>> 8) 0) (ws.getD ((token >>> 4) &&& 15) 0))
          · cases Nat.beq ((token &&& 3) &&& 1) 1 <;> cases Nat.beq (((token &&& 3) >>> 1) &&& 1) 1 <;> rfl
          · rfl
        · rfl
  · rfl

def dagTraceF (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ prev j =>
      let (parent, token) := forest j
      Bool.rec
        (match prev (Nat.sub parent 1) with
         | none => none
         | some st => childStateF mask token st)
        (Bool.rec none (some (fuel, subsetWordsF stock token, []))
          (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
        (Nat.beq parent 0)) (Nat.add fuel 1)) i

theorem dagTraceF_eq (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : Nat → Nat × Nat) (i : Nat) :
    dagTraceF mask stock fuel forest i = dagTrace mask stock fuel forest i := by
  unfold dagTraceF dagTrace
  suffices ∀ steps j,
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          Bool.rec
            (match prev (Nat.sub parent 1) with
             | none => none
             | some st => childStateF mask token st)
            (Bool.rec none (some (fuel, subsetWordsF stock token, []))
              (Nat.blt token (Nat.shiftLeft 1 (lenN stock))))
            (Nat.beq parent 0)) steps) j =
      (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          let (parent, token) := forest k
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (prev (parent - 1)).bind (childState mask token)) steps) j from
    this (fuel + 1) i
  intro steps
  induction steps with
  | zero => intro j; rfl
  | succ n ih =>
    intro j
    dsimp only
    have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
      rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
    cases Nat.beq (forest j).1 0
    · dsimp only
      rw [ih]
      cases (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
        (fun _ prev k =>
          if Nat.beq (forest k).1 0 then
            if Nat.blt (forest k).2 (2 ^ stock.length) then some (rootState stock fuel (forest k).2) else none
          else (prev ((forest k).1 - 1)).bind (childState mask (forest k).2)) n) ((forest j).1 - 1)
      · rfl
      · exact childStateF_eq mask (forest j).2 _
    · dsimp only
      rw [hpow, subsetWordsF_eq]
      cases Nat.blt (forest j).2 (2 ^ stock.length) <;> rfl

theorem knownCloses_of_mem {target : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {state : Nat × List Nat × List (Nat × Nat × Nat)} {b : Nat × List Nat × Nat × Nat}
    (hmem : b ∈ bounds) (hb : boundCloses target state b = true) :
    knownCloses target bounds state = true := by
  induction bounds with
  | nil => cases hmem
  | cons x xs ih =>
    change (boundCloses target state x || knownCloses target xs state) = true
    rcases List.mem_cons.mp hmem with rfl | htl
    · rw [hb]; rfl
    · rw [ih htl]; cases boundCloses target state x <;> rfl

theorem treeBlock_mono {lo hi : Nat} {f g : Nat → Bool}
    (hf : treeBlock lo hi f = true)
    (himp : ∀ i, lo ≤ i → i < hi → f i = true → g i = true) :
    treeBlock lo hi g = true := by
  unfold treeBlock at hf ⊢
  suffices ∀ steps a b,
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b = true →
      (∀ i, a ≤ i → i < b → f i = true → g i = true) →
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then g x else next x m && next m y
          else true) steps) a b = true from
    this (hi - lo + 1) lo hi hf himp
  intro steps
  induction steps with
  | zero => intro a b _ _; rfl
  | succ s ih =>
    intro a b h hfg
    dsimp only at h ⊢
    cases hlt : Nat.blt a b
    · rfl
    · simp only [hlt, ite_true] at h ⊢
      have hab : a < b := Nat.blt_eq.mp hlt
      cases heq : Nat.beq a ((a + b) / 2)
      · simp only [heq, Bool.false_eq_true, ite_false, Bool.and_eq_true] at h ⊢
        exact ⟨ih a ((a + b) / 2) h.1 (fun i h1 h2 => hfg i h1 (by omega)),
               ih ((a + b) / 2) b h.2 (fun i h1 h2 => hfg i (by omega) h2)⟩
      · simp only [heq, ite_true] at h ⊢
        exact hfg a (Nat.le_refl a) hab h

def nthBound (bounds : List (Nat × List Nat × Nat × Nat)) (i : Nat) :
    Option (Nat × List Nat × Nat × Nat) :=
  (List.rec (motive := fun _ => Nat → Option (Nat × List Nat × Nat × Nat))
    (fun _ => none)
    (fun b _ ih k => Nat.rec (some b) (fun m _ => ih m) k) bounds) i

theorem nthBound_mem {bounds : List (Nat × List Nat × Nat × Nat)} {i : Nat} {b : Nat × List Nat × Nat × Nat}
    (h : nthBound bounds i = some b) : b ∈ bounds := by
  induction bounds generalizing i with
  | nil => simp [nthBound] at h
  | cons x xs ih =>
    cases i with
    | zero => cases h; exact List.mem_cons_self
    | succ m => exact List.mem_cons_of_mem _ (ih h)

def knownClosesTopF (bounds : List (Nat × List Nat × Nat × Nat))
    (state : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  match bounds with
  | [] => false
  | b0 :: rest =>
    Bool.rec
      (match rest with
       | [] => false
       | b1 :: rest1 =>
         Bool.rec
           (match rest1 with
            | [] => false
            | b2 :: _ => boundClosesF state b2)
           true (boundClosesF state b1))
      true (boundClosesF state b0)

theorem knownClosesTopF_imp {target : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (hgoals : ∀ b ∈ bounds, canon b.1 target = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    {state : Nat × List Nat × List (Nat × Nat × Nat)}
    (h : knownClosesTopF bounds state = true) :
    knownCloses target bounds state = true := by
  cases bounds with
  | nil => exact Bool.noConfusion h
  | cons b0 rest =>
    unfold knownClosesTopF at h; dsimp only at h
    have h0 := hgoals b0 List.mem_cons_self
    cases hb0 : boundClosesF state b0
    · rw [hb0] at h; dsimp only at h
      cases rest with
      | nil => exact Bool.noConfusion h
      | cons b1 rest1 =>
        dsimp only at h
        have h1 := hgoals b1 (List.mem_cons_of_mem _ List.mem_cons_self)
        cases hb1 : boundClosesF state b1
        · rw [hb1] at h; dsimp only at h
          cases rest1 with
          | nil => exact Bool.noConfusion h
          | cons b2 rest2 =>
            dsimp only at h
            have h2 := hgoals b2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            rw [boundClosesF_eq h2.1 h2.2] at h
            exact knownCloses_of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) h
        · rw [boundClosesF_eq h1.1 h1.2] at hb1
          exact knownCloses_of_mem (List.mem_cons_of_mem _ List.mem_cons_self) hb1
    · rw [boundClosesF_eq h0.1 h0.2] at hb0
      exact knownCloses_of_mem List.mem_cons_self hb0

def edgeAxis (mask goal stride lm : Nat) : Nat :=
  let neg := Nat.xor mask goal
  Nat.land (Nat.lor (Nat.land (Nat.shiftRight goal stride) neg)
    (Nat.land goal (Nat.shiftRight neg stride))) lm

def edgePack (mask goal : Nat) : Nat :=
  Nat.lor (edgeAxis mask goal 1 0x5555555555555555)
    (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 2 0x3333333333333333) 64)
      (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 4 0x0f0f0f0f0f0f0f0f) 128)
        (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 8 0x00ff00ff00ff00ff) 192)
          (Nat.lor (Nat.shiftLeft (edgeAxis mask goal 16 0x0000ffff0000ffff) 256)
            (Nat.shiftLeft (edgeAxis mask goal 32 0x00000000ffffffff) 320)))))

def sepAxis (stride lm w : Nat) : Nat :=
  Nat.land (Nat.xor (Nat.shiftRight w stride) w) lm

def sepPack (w : Nat) : Nat :=
  Nat.lor (sepAxis 1 0x5555555555555555 w)
    (Nat.lor (Nat.shiftLeft (sepAxis 2 0x3333333333333333 w) 64)
      (Nat.lor (Nat.shiftLeft (sepAxis 4 0x0f0f0f0f0f0f0f0f w) 128)
        (Nat.lor (Nat.shiftLeft (sepAxis 8 0x00ff00ff00ff00ff w) 192)
          (Nat.lor (Nat.shiftLeft (sepAxis 16 0x0000ffff0000ffff w) 256)
            (Nat.shiftLeft (sepAxis 32 0x00000000ffffffff w) 320)))))

def orSep (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ ih => Nat.lor (sepPack w) ih) ws

theorem edgeAxis_live {mask goal stride lm k : Nat} {ws : List Nat}
    (hgm : Masked mask goal) (hlive : LiveBin mask goal k ws.toFinset)
    {n : Nat} (he : (edgeAxis mask goal stride lm).testBit n = true) :
    ∃ w ∈ ws, (sepAxis stride lm w).testBit n = true := by
  unfold edgeAxis at he
  change (((goal >>> stride &&& (mask ^^^ goal)) ||| (goal &&& ((mask ^^^ goal) >>> stride))) &&& lm).testBit n = true at he
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, Bool.and_eq_true, Bool.or_eq_true] at he
  obtain ⟨hcases, hlm⟩ := he
  have hpm : ∀ j, goal.testBit j = true → mask.testBit j = true := fun j hg => by
    have e := congrArg (fun x => x.testBit j) hgm
    simp only [Nat.testBit_and, hg, Bool.true_and] at e; exact e
  have hnm : ∀ j, (mask ^^^ goal).testBit j = true → mask.testBit j = true ∧ goal.testBit j = false := fun j hn => by
    rw [Nat.testBit_xor] at hn
    cases hm : mask.testBit j <;> cases hg : goal.testBit j <;> simp_all
  have hsep : ∃ w ∈ ws, w.testBit (stride + n) ≠ w.testBit n := by
    by_contra! hall
    rcases hcases with ⟨hg1, hn0⟩ | ⟨hg0, hn1⟩
    · have h1 := hpm (stride + n) hg1
      have h0 := hnm n hn0
      have eq := liveBin_agrees h1 h0.1 hlive (fun w hw => hall w (List.mem_toFinset.mp hw))
      rw [hg1, h0.2] at eq; exact Bool.noConfusion eq
    · have h0 := hpm n hg0
      have h1 := hnm (stride + n) hn1
      have eq := liveBin_agrees h0 h1.1 hlive (fun w hw => (hall w (List.mem_toFinset.mp hw)).symm)
      rw [hg0, h1.2] at eq; exact Bool.noConfusion eq
  obtain ⟨w, hw, hne⟩ := hsep
  refine ⟨w, hw, ?_⟩
  unfold sepAxis
  change (((w >>> stride) ^^^ w) &&& lm).testBit n = true
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, hlm, Bool.and_true]
  cases hb1 : w.testBit (stride + n) <;> cases hb2 : w.testBit n <;> simp_all

theorem orSep_testBit {ws : List Nat} {w j : Nat}
    (hw : w ∈ ws) (hb : (sepPack w).testBit j = true) : (orSep ws).testBit j = true := by
  induction ws with
  | nil => cases hw
  | cons x xs ih =>
    change (sepPack x ||| orSep xs).testBit j = true
    rw [Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp hw with rfl | htl
    · exact Or.inl hb
    · exact Or.inr (ih htl)

theorem sepPack_live {mask goal k : Nat} {ws : List Nat}
    (hgm : Masked mask goal) (hlive : LiveBin mask goal k ws.toFinset) :
    Nat.beq (Nat.land (edgePack mask goal) (orSep ws)) (edgePack mask goal) = true := by
  apply Nat.beq_eq.mpr
  apply Nat.eq_of_testBit_eq; intro j
  change ((edgePack mask goal) &&& (orSep ws)).testBit j = (edgePack mask goal).testBit j
  rw [Nat.testBit_and]
  cases he : (edgePack mask goal).testBit j
  · rfl
  · simp only [Bool.true_and]
    have hlane (stride lm shift : Nat)
        (hl : (edgeAxis mask goal stride lm <<< shift).testBit j = true)
        (hs : ∀ w, (sepAxis stride lm w <<< shift).testBit j = true → (sepPack w).testBit j = true) :
        (orSep ws).testBit j = true := by
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hl
      obtain ⟨w, hw, hsw⟩ := edgeAxis_live hgm hlive hl.2
      apply orSep_testBit hw
      apply hs w
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hl.1, hsw⟩
    unfold edgePack at he
    change (edgeAxis mask goal 1 0x5555555555555555 |||
      ((edgeAxis mask goal 2 0x3333333333333333 <<< 64) |||
        ((edgeAxis mask goal 4 0x0f0f0f0f0f0f0f0f <<< 128) |||
          ((edgeAxis mask goal 8 0x00ff00ff00ff00ff <<< 192) |||
            ((edgeAxis mask goal 16 0x0000ffff0000ffff <<< 256) |||
              (edgeAxis mask goal 32 0x00000000ffffffff <<< 320)))))).testBit j = true at he
    simp only [Nat.testBit_or, Bool.or_eq_true] at he
    rcases he with h0 | h1 | h2 | h3 | h4 | h5
    · obtain ⟨w, hw, hsw⟩ := edgeAxis_live hgm hlive h0
      exact orSep_testBit hw (by
        unfold sepPack
        change (sepAxis 1 0x5555555555555555 w ||| _).testBit j = true
        simp [Nat.testBit_or, hsw])
    · exact hlane 2 0x3333333333333333 64 h1 (fun w hw => by
        unfold sepPack
        change (_ ||| ((sepAxis 2 0x3333333333333333 w <<< 64) ||| _)).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 4 0x0f0f0f0f0f0f0f0f 128 h2 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| ((sepAxis 4 0x0f0f0f0f0f0f0f0f w <<< 128) ||| _))).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 8 0x00ff00ff00ff00ff 192 h3 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| (_ ||| ((sepAxis 8 0x00ff00ff00ff00ff w <<< 192) ||| _)))).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 16 0x0000ffff0000ffff 256 h4 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| (_ ||| (_ ||| ((sepAxis 16 0x0000ffff0000ffff w <<< 256) ||| _))))).testBit j = true
        simp [Nat.testBit_or, hw])
    · exact hlane 32 0x00000000ffffffff 320 h5 (fun w hw => by
        unfold sepPack
        change (_ ||| (_ ||| (_ ||| (_ ||| (_ ||| (sepAxis 32 0x00000000ffffffff w <<< 320)))))).testBit j = true
        simp [Nat.testBit_or, hw])

def mapSep (ws : List Nat) : List (Nat × Nat) :=
  List.rec [] (fun w _ ih => (w, sepPack w) :: ih) ws

def forceSepPairs : List Nat → (List (Nat × Nat) → Bool) → Bool
  | [], k => k []
  | w :: ws, k => forceW (sepPack w) (fun sp => forceSepPairs ws (fun rest => k ((w, sp) :: rest)))

theorem forceSepPairs_eq (ws : List Nat) (k : List (Nat × Nat) → Bool) :
    forceSepPairs ws k = k (mapSep ws) := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    change forceW (sepPack w) (fun sp => forceSepPairs ws (fun rest => k ((w, sp) :: rest))) = _
    rw [forceW_eq, ih]; rfl

def orSepAll (ps : List (Nat × Nat)) : Nat :=
  List.rec 0 (fun p _ ih => Nat.lor p.2 ih) ps

def orSepSkip (x : Nat) (ps : List (Nat × Nat)) : Nat :=
  List.rec 0 (fun p _ ih => Bool.rec (Nat.lor p.2 ih) ih (Nat.beq p.1 x)) ps

def orSepSkip2 (x y : Nat) (ps : List (Nat × Nat)) : Nat :=
  List.rec 0 (fun p _ ih => Bool.rec (Bool.rec (Nat.lor p.2 ih) ih (Nat.beq p.1 y)) ih (Nat.beq p.1 x)) ps

theorem orSepAll_mapSep (ws : List Nat) : orSepAll (mapSep ws) = orSep ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih => change Nat.lor (sepPack w) (orSepAll (mapSep ws)) = Nat.lor (sepPack w) (orSep ws); rw [ih]

theorem orSepSkip_mapSep (x : Nat) (ws : List Nat) :
    orSepSkip x (mapSep ws) = orSep (dropVal true x ws) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (Nat.lor (sepPack w) (orSepSkip x (mapSep ws))) (orSepSkip x (mapSep ws)) (Nat.beq w x) =
      orSep (bsel (Nat.beq w x) (dropVal true x ws) (w :: dropVal true x ws))
    rw [ih]
    cases Nat.beq w x <;> rfl

theorem dropVal_comm (x y : Nat) (l : List Nat) :
    dropVal true y (dropVal true x l) = dropVal true x (dropVal true y l) := by
  induction l with
  | nil => rfl
  | cons u us ih =>
    change dropVal true y (bsel (Nat.beq u x) (dropVal true x us) (u :: dropVal true x us)) =
      dropVal true x (bsel (Nat.beq u y) (dropVal true y us) (u :: dropVal true y us))
    cases hux : Nat.beq u x <;> cases huy : Nat.beq u y
    · simp only [bsel_false]
      change bsel (Nat.beq u y) (dropVal true y (dropVal true x us)) (u :: dropVal true y (dropVal true x us)) =
        bsel (Nat.beq u x) (dropVal true x (dropVal true y us)) (u :: dropVal true x (dropVal true y us))
      rw [huy, hux, bsel_false, bsel_false, ih]
    · simp only [bsel_false, bsel_true]
      change bsel (Nat.beq u y) (dropVal true y (dropVal true x us)) (u :: dropVal true y (dropVal true x us)) = _
      rw [huy, bsel_true, ih]
    · simp only [bsel_true, bsel_false]
      change _ = bsel (Nat.beq u x) (dropVal true x (dropVal true y us)) (u :: dropVal true x (dropVal true y us))
      rw [hux, bsel_true, ih]
    · simp only [bsel_true]; exact ih

theorem orSepSkip2_mapSep (x y : Nat) (ws : List Nat) :
    orSepSkip2 x y (mapSep ws) = orSep (dropVal true y (dropVal true x ws)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change Bool.rec (Bool.rec (Nat.lor (sepPack w) (orSepSkip2 x y (mapSep ws))) (orSepSkip2 x y (mapSep ws)) (Nat.beq w y))
      (orSepSkip2 x y (mapSep ws)) (Nat.beq w x) =
      orSep (dropVal true y (bsel (Nat.beq w x) (dropVal true x ws) (w :: dropVal true x ws)))
    rw [ih]
    cases hx : Nat.beq w x
    · rw [bsel_false]
      change Bool.rec (Nat.lor (sepPack w) (orSep (dropVal true y (dropVal true x ws))))
        (orSep (dropVal true y (dropVal true x ws))) (Nat.beq w y) =
        orSep (bsel (Nat.beq w y) (dropVal true y (dropVal true x ws)) (w :: dropVal true y (dropVal true x ws)))
      cases Nat.beq w y <;> rfl
    · rw [bsel_true]

def treeBlockF (lo hi : Nat) (f : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
    (fun _ next a b =>
      Bool.rec true
        (let m := Nat.shiftRight (Nat.add a b) 1
         Bool.rec (Bool.rec false (next m b) (next a m)) (f a) (Nat.beq a m))
        (Nat.blt a b)) (Nat.add (Nat.sub hi lo) 1)) lo hi

theorem treeBlockF_eq (lo hi : Nat) (f : Nat → Bool) : treeBlockF lo hi f = treeBlock lo hi f := by
  unfold treeBlockF treeBlock
  suffices ∀ steps a b,
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          Bool.rec true
            (let m := Nat.shiftRight (Nat.add x y) 1
             Bool.rec (Bool.rec false (next m y) (next x m)) (f x) (Nat.beq x m))
            (Nat.blt x y)) steps) a b =
      (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true)
        (fun _ next x y =>
          if Nat.blt x y then
            let m := (x + y) / 2
            if Nat.beq x m then f x else next x m && next m y
          else true) steps) a b from
    this (hi - lo + 1) lo hi
  intro steps
  induction steps with
  | zero => intro a b; rfl
  | succ s ih =>
    intro a b
    dsimp only
    have hdiv : Nat.shiftRight (Nat.add a b) 1 = (a + b) / 2 := by
      change (a + b) >>> 1 = (a + b) / 2; rw [Nat.shiftRight_eq_div_pow]
    rw [hdiv]
    cases Nat.blt a b
    · rfl
    · cases Nat.beq a ((a + b) / 2)
      · rw [ih, ih]
        change Bool.rec false _ _ = (_ && _)
        cases (Nat.rec (motive := fun _ => Nat → Nat → Bool) (fun _ _ => true) _ s) a ((a + b) / 2) <;> rfl
      · rfl

theorem treeBlockF_at {lo hi : Nat} {f : Nat → Bool} (h : treeBlockF lo hi f = true) :
    ∀ {i : Nat}, lo ≤ i → i < hi → f i = true := by
  rw [treeBlockF_eq] at h; exact treeBlock_at h

def forceWC (w : Nat) (k : Nat → Bool × List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  match w with
  | 0 => k 0
  | m + 1 => k (m + 1)

theorem forceWC_eq (w : Nat) (k : Nat → Bool × List (Nat × Nat)) : forceWC w k = k w := by
  cases w <;> rfl

def closeFallbackV4 (mask goal ep : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (st : Nat × List Nat × List (Nat × Nat × Nat)) (sp : Nat) : Bool :=
  Bool.rec true
    (Bool.rec
      (Bool.rec true false (dagPartF st.2.1 goal (Nat.xor mask goal)))
      true (knownClosesTopF bounds st))
    (Nat.beq (Nat.land ep sp) ep)

theorem closeFallbackV4_open {mask goal : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {st : Nat × List Nat × List (Nat × Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (nd : st.2.1.Nodup) {k : Nat} (hk : k ≤ st.1)
    (hlive : LiveBin mask goal k st.2.1.toFinset) :
    closeFallbackV4 mask goal (edgePack mask goal) bounds st (orSep st.2.1) = false := by
  unfold closeFallbackV4
  have hsp : Nat.beq (Nat.land (edgePack mask goal) (orSep st.2.1)) (edgePack mask goal) = true :=
    sepPack_live hgm hlive
  have hkt : knownClosesTopF bounds st = false := by
    cases h : knownClosesTopF bounds st
    · rfl
    · have hk1 := knownClosesTopF_imp hgoals h
      have hk0 := knownCloses_sound hknown hsub nd hk hlive
      rw [hk0] at hk1; exact Bool.noConfusion hk1
  have hdp : dagPartF st.2.1 goal (Nat.xor mask goal) = true := by
    have heq : dagPartF st.2.1 goal (Nat.xor mask goal) = dagPart st.2.1 goal (mask ^^^ goal) :=
      dagPartF_eq st.2.1 goal (mask ^^^ goal)
    rw [heq]; exact dagPart_live hgm hlive
  rw [hsp, hkt, hdp]

def stepLeafV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel1 z spZ baseSp : Nat) (rest : List Nat) (hist1 : List (Nat × Nat × Nat))
    (tok : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  match cur with
  | (t, code) :: tl =>
    Bool.rec
      (closeFallbackV4 mask goal ep bounds (fuel1, z :: rest, hist1) (Nat.lor spZ baseSp), cur)
      (Bool.rec
        (match nthBound bounds (Nat.shiftRight code 1) with
         | none => (false, tl)
         | some b => (boundClosesF (fuel1, z :: rest, hist1) b, tl))
        (let dest := Nat.shiftRight code 1
         let ok := Bool.rec false
           (match states dest with
            | none => false
            | some saved => Bool.rec false (eqListN saved.2.1 (insertSortedF z rest)) (Nat.beq saved.1 fuel1))
           (Nat.blt dest count)
         (ok, tl))
        (Nat.beq (Nat.land code 1) 0))
      (Nat.beq tok t)
  | [] =>
    (closeFallbackV4 mask goal ep bounds (fuel1, z :: rest, hist1) (Nat.lor spZ baseSp), [])

theorem stepLeafV4_ref {mask goal count fuel1 z tok : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {rest : List Nat} {hist1 : List (Nat × Nat × Nat)} {cur : List (Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (nd : (z :: rest).Nodup) {k : Nat} (hk : k ≤ fuel1)
    (hlive : LiveBin mask goal k (z :: rest).toFinset)
    (h : (stepLeafV4 mask goal (edgePack mask goal) count bounds states fuel1 z (sepPack z) (orSep rest) rest hist1 tok cur).1 = true) :
    ∃ dest < count, ∃ saved, states dest = some saved ∧ saved.1 = fuel1 ∧ saved.2.1 = insertSorted z rest := by
  have hfb : closeFallbackV4 mask goal (edgePack mask goal) bounds (fuel1, z :: rest, hist1) (Nat.lor (sepPack z) (orSep rest)) = false :=
    closeFallbackV4_open (st := (fuel1, z :: rest, hist1)) hgm hknown hsub hgoals nd hk hlive
  unfold stepLeafV4 at h
  cases cur with
  | nil => dsimp only at h; rw [hfb] at h; exact Bool.noConfusion h
  | cons hd tl =>
    obtain ⟨t, code⟩ := hd
    dsimp only at h
    cases ht : Nat.beq tok t
    · rw [ht] at h; dsimp only at h; rw [hfb] at h; exact Bool.noConfusion h
    · rw [ht] at h; dsimp only at h
      cases hev : Nat.beq (Nat.land code 1) 0
      · rw [hev] at h; dsimp only at h
        cases hb : nthBound bounds (Nat.shiftRight code 1) with
        | none => rw [hb] at h; exact Bool.noConfusion h
        | some b =>
          rw [hb] at h; dsimp only at h
          have hmem := nthBound_mem hb
          have hg := hgoals b hmem
          rw [boundClosesF_eq hg.1 hg.2] at h
          have h0 := boundCloses_sound (state := (fuel1, z :: rest, hist1)) (hknown b hmem) (hsub b hmem) nd hk hlive
          rw [h0] at h; exact Bool.noConfusion h
      · rw [hev] at h; dsimp only at h
        cases hlt : Nat.blt (Nat.shiftRight code 1) count
        · rw [hlt] at h; exact Bool.noConfusion h
        · rw [hlt] at h; dsimp only at h
          cases hst : states (Nat.shiftRight code 1) with
          | none => rw [hst] at h; exact Bool.noConfusion h
          | some saved =>
            rw [hst] at h; dsimp only at h
            cases hf : Nat.beq saved.1 fuel1
            · rw [hf] at h; exact Bool.noConfusion h
            · rw [hf] at h; dsimp only at h
              rw [eqListN_eq, insertSortedF_eq, beq_iff_eq] at h
              exact ⟨Nat.shiftRight code 1, Nat.blt_eq.mp hlt, saved, hst, Nat.beq_eq.mp hf, h⟩

def checkKeepsV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n z spZ spAll spNoA spNoB spNoAB : Nat)
    (ws0 wsNoA wsNoB wsNoAB : List Nat) (hist1 : List (Nat × Nat × Nat))
    (tokBase : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  let (ok0, c1) : Bool × List (Nat × Nat) := Bool.rec
    (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoAB wsNoAB hist1 tokBase cur)
    (true, cur) (Nat.blt fuel (Nat.sub n 1))
  Bool.rec (false, c1)
    (let (ok1, c2) : Bool × List (Nat × Nat) := Bool.rec
       (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoB wsNoB hist1 (Nat.add tokBase 1) c1)
       (true, c1) (Nat.blt fuel n)
     Bool.rec (false, c2)
       (let (ok2, c3) : Bool × List (Nat × Nat) := Bool.rec
          (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoA wsNoA hist1 (Nat.add tokBase 2) c2)
          (true, c2) (Nat.blt fuel n)
        Bool.rec (false, c3)
          (Bool.rec
            (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spAll ws0 hist1 (Nat.add tokBase 3) c3)
            (true, c3) (Nat.blt fuel (Nat.add n 1)))
          ok2)
       ok1)
    ok0

theorem checkKeepsV4_at {mask goal ep count fuel fuel1 n z spZ spAll spNoA spNoB spNoAB tokBase : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 wsNoA wsNoB wsNoAB : List Nat} {hist1 : List (Nat × Nat × Nat)} {cur : List (Nat × Nat)}
    (h : (checkKeepsV4 mask goal ep count bounds states fuel fuel1 n z spZ spAll spNoA spNoB spNoAB
      ws0 wsNoA wsNoB wsNoAB hist1 tokBase cur).1 = true)
    (keepA keepB : Bool) :
    match keepA, keepB with
    | false, false => Nat.blt fuel (n - 1) = true ∨ ∃ c, (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoAB wsNoAB hist1 tokBase c).1 = true
    | true, false => Nat.blt fuel n = true ∨ ∃ c, (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoB wsNoB hist1 (tokBase + 1) c).1 = true
    | false, true => Nat.blt fuel n = true ∨ ∃ c, (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoA wsNoA hist1 (tokBase + 2) c).1 = true
    | true, true => Nat.blt fuel (n + 1) = true ∨ ∃ c, (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spAll ws0 hist1 (tokBase + 3) c).1 = true := by
  unfold checkKeepsV4 at h
  generalize hp0 : (Bool.rec (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoAB wsNoAB hist1 tokBase cur)
    (true, cur) (Nat.blt fuel (Nat.sub n 1)) : Bool × List (Nat × Nat)) = p0 at h
  obtain ⟨ok0, c1⟩ := p0
  dsimp only at h
  cases ok0
  · exact Bool.noConfusion h
  · dsimp only at h
    generalize hp1 : (Bool.rec (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoB wsNoB hist1 (Nat.add tokBase 1) c1)
      (true, c1) (Nat.blt fuel n) : Bool × List (Nat × Nat)) = p1 at h
    obtain ⟨ok1, c2⟩ := p1
    dsimp only at h
    cases ok1
    · exact Bool.noConfusion h
    · dsimp only at h
      generalize hp2 : (Bool.rec (stepLeafV4 mask goal ep count bounds states fuel1 z spZ spNoA wsNoA hist1 (Nat.add tokBase 2) c2)
        (true, c2) (Nat.blt fuel n) : Bool × List (Nat × Nat)) = p2 at h
      obtain ⟨ok2, c3⟩ := p2
      dsimp only at h
      cases ok2
      · exact Bool.noConfusion h
      · dsimp only at h
        cases keepA <;> cases keepB
        · cases hw : Nat.blt fuel (n - 1)
          · have hw' : Nat.blt fuel (Nat.sub n 1) = false := hw
            rw [hw'] at hp0; exact Or.inr ⟨cur, congrArg Prod.fst hp0⟩
          · exact Or.inl rfl
        · cases hw : Nat.blt fuel n
          · rw [hw] at hp2; exact Or.inr ⟨c2, congrArg Prod.fst hp2⟩
          · exact Or.inl rfl
        · cases hw : Nat.blt fuel n
          · rw [hw] at hp1; exact Or.inr ⟨c1, congrArg Prod.fst hp1⟩
          · exact Or.inl rfl
        · cases hw : Nat.blt fuel (n + 1)
          · have hw' : Nat.blt fuel (Nat.add n 1) = false := hw
            rw [hw'] at h; exact Or.inr ⟨c3, h⟩
          · exact Or.inl rfl

def checkOpV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n x y rawZ op : Nat) (spAll spNoA spNoB spNoAB : Nat)
    (ws0 wsNoA wsNoB wsNoAB : List Nat) (hist : List (Nat × Nat × Nat))
    (tokAB : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  forceWC (canonF mask rawZ) (fun z =>
    Bool.rec
      (Bool.rec
        (forceWC (sepPack z) (fun spZ =>
          checkKeepsV4 mask goal ep count bounds states fuel fuel1 n z spZ spAll spNoA spNoB spNoAB
            ws0 wsNoA wsNoB wsNoAB ((z, x, y) :: hist) (Nat.shiftLeft (Nat.add tokAB op) 2) cur))
        (true, cur) (memN z ws0))
      (true, cur) (Nat.beq z 0))

def check4OpsV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n x nx y : Nat) (spAll spNoA spNoB spNoAB : Nat)
    (ws0 wsNoA wsNoB wsNoAB : List Nat) (hist : List (Nat × Nat × Nat))
    (tokAB : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  let (o0, c1) := checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land x y) 0 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur
  Bool.rec (false, c1)
    (let (o1, c2) := checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.lor x y) 1 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c1
     Bool.rec (false, c2)
       (let (o2, c3) := checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land x (Nat.xor mask y)) 2 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c2
        Bool.rec (false, c3)
          (checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land nx y) 3 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c3) o2) o1) o0

theorem check4OpsV4_at {mask goal ep count fuel fuel1 n x y spAll spNoA spNoB spNoAB tokAB op : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 wsNoA wsNoB wsNoAB : List Nat} {hist : List (Nat × Nat × Nat)} {cur : List (Nat × Nat)}
    (hop : op < 4)
    (h : (check4OpsV4 mask goal ep count bounds states fuel fuel1 n x (Nat.xor mask x) y
      spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur).1 = true) :
    let z := binOp mask op x y
    z = 0 ∨ ws0.contains z = true ∨
      ∃ c, (checkKeepsV4 mask goal ep count bounds states fuel fuel1 n z (sepPack z) spAll spNoA spNoB spNoAB
        ws0 wsNoA wsNoB wsNoAB ((z, x, y) :: hist) (Nat.shiftLeft (Nat.add tokAB op) 2) c).1 = true := by
  unfold check4OpsV4 at h
  generalize hp0 : checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land x y) 0 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur = p0 at h
  obtain ⟨o0, c1⟩ := p0; dsimp only at h
  cases o0
  · exact Bool.noConfusion h
  · dsimp only at h
    generalize hp1 : checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.lor x y) 1 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c1 = p1 at h
    obtain ⟨o1, c2⟩ := p1; dsimp only at h
    cases o1
    · exact Bool.noConfusion h
    · dsimp only at h
      generalize hp2 : checkOpV4 mask goal ep count bounds states fuel fuel1 n x y (Nat.land x (Nat.xor mask y)) 2 spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c2 = p2 at h
      obtain ⟨o2, c3⟩ := p2; dsimp only at h
      cases o2
      · exact Bool.noConfusion h
      · dsimp only at h
        have extract (rawZ op' : Nat) (c0 : List (Nat × Nat))
            (hz : canon mask rawZ = binOp mask op' x y)
            (hok : (checkOpV4 mask goal ep count bounds states fuel fuel1 n x y rawZ op' spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB c0).1 = true) :
            binOp mask op' x y = 0 ∨ ws0.contains (binOp mask op' x y) = true ∨
              ∃ c, (checkKeepsV4 mask goal ep count bounds states fuel fuel1 n (binOp mask op' x y) (sepPack (binOp mask op' x y))
                spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB ((binOp mask op' x y, x, y) :: hist) (Nat.shiftLeft (Nat.add tokAB op') 2) c).1 = true := by
          unfold checkOpV4 at hok
          rw [forceWC_eq, canonF_eq, hz] at hok
          cases h0 : Nat.beq (binOp mask op' x y) 0
          · rw [h0] at hok; dsimp only at hok
            cases hm : memN (binOp mask op' x y) ws0
            · rw [hm] at hok; dsimp only at hok
              rw [forceWC_eq] at hok
              exact Or.inr (Or.inr ⟨c0, hok⟩)
            · rw [memN_eq] at hm; exact Or.inr (Or.inl hm)
          · exact Or.inl (Nat.beq_eq.mp h0)
        rcases (by omega : op = 0 ∨ op = 1 ∨ op = 2 ∨ op = 3) with rfl | rfl | rfl | rfl
        · exact extract _ 0 cur rfl (congrArg Prod.fst hp0)
        · exact extract _ 1 c1 rfl (congrArg Prod.fst hp1)
        · exact extract _ 2 c2 rfl (congrArg Prod.fst hp2)
        · exact extract _ 3 c3 rfl h

def loopB_V4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n a x nx spAll spNoA : Nat) (ws0 wsNoA : List Nat) (ps : List (Nat × Nat)) (hist : List (Nat × Nat × Nat)) :
    Nat → Nat → List (Nat × Nat) → Bool × List (Nat × Nat)
  | 0, _, c => (true, c)
  | rem + 1, b, cur =>
    let y := getDN ws0 b
    let wsNoB := dropValF true y ws0
    let wsNoAB := dropValF true y wsNoA
    forceWC (orSepSkip y ps) (fun spNoB =>
      forceWC (orSepSkip2 x y ps) (fun spNoAB =>
        let tokAB := Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2
        let (ok, cur1) := check4OpsV4 mask goal ep count bounds states fuel fuel1 n x nx y spAll spNoA spNoB spNoAB ws0 wsNoA wsNoB wsNoAB hist tokAB cur
        Bool.rec (false, cur1) (loopB_V4 mask goal ep count bounds states fuel fuel1 n a x nx spAll spNoA ws0 wsNoA ps hist rem (Nat.add b 1) cur1) ok))

theorem loopB_V4_at {mask goal ep count fuel fuel1 n a x nx spAll spNoA : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 wsNoA : List Nat} {ps : List (Nat × Nat)} {hist : List (Nat × Nat × Nat)}
    {rem b0 b : Nat} {cur : List (Nat × Nat)}
    (hb1 : b0 ≤ b) (hb2 : b < b0 + rem)
    (h : (loopB_V4 mask goal ep count bounds states fuel fuel1 n a x nx spAll spNoA ws0 wsNoA ps hist rem b0 cur).1 = true) :
    let y := getDN ws0 b
    ∃ c, (check4OpsV4 mask goal ep count bounds states fuel fuel1 n x nx y spAll spNoA
      (orSepSkip y ps) (orSepSkip2 x y ps) ws0 wsNoA (dropValF true y ws0) (dropValF true y wsNoA)
      hist (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b) 2) c).1 = true := by
  induction rem generalizing b0 cur with
  | zero => omega
  | succ r ih =>
    unfold loopB_V4 at h; dsimp only at h
    rw [forceWC_eq, forceWC_eq] at h
    cases hp : check4OpsV4 mask goal ep count bounds states fuel fuel1 n x nx (getDN ws0 b0) spAll spNoA
      (orSepSkip (getDN ws0 b0) ps) (orSepSkip2 x (getDN ws0 b0) ps) ws0 wsNoA
      (dropValF true (getDN ws0 b0) ws0) (dropValF true (getDN ws0 b0) wsNoA)
      hist (Nat.shiftLeft (Nat.add (Nat.shiftLeft a 4) b0) 2) cur with
    | mk ok cur1 =>
      rw [hp] at h; dsimp only at h
      cases ok
      · exact Bool.noConfusion h
      · dsimp only at h
        by_cases heq : b = b0
        · subst heq; exact ⟨cur, by rw [hp]⟩
        · exact ih (by change b0 + 1 ≤ b; omega) (by change b < (b0 + 1) + r; omega) h

def loopA_V4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (fuel fuel1 n spAll : Nat) (ws0 : List Nat) (ps : List (Nat × Nat)) (hist : List (Nat × Nat × Nat)) :
    Nat → Nat → List (Nat × Nat) → Bool × List (Nat × Nat)
  | 0, _, c => (true, c)
  | rem + 1, a, cur =>
    let x := getDN ws0 a
    let wsNoA := dropValF true x ws0
    forceWC (Nat.xor mask x) (fun nx =>
      forceWC (orSepSkip x ps) (fun spNoA =>
        let (ok, cur1) := loopB_V4 mask goal ep count bounds states fuel fuel1 n a x nx spAll spNoA ws0 wsNoA ps hist (Nat.sub n (Nat.add a 1)) (Nat.add a 1) cur
        Bool.rec (false, cur1) (loopA_V4 mask goal ep count bounds states fuel fuel1 n spAll ws0 ps hist rem (Nat.add a 1) cur1) ok))

theorem loopA_V4_at {mask goal ep count fuel fuel1 n spAll : Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {ws0 : List Nat} {ps : List (Nat × Nat)} {hist : List (Nat × Nat × Nat)}
    {rem a0 a : Nat} {cur : List (Nat × Nat)}
    (ha1 : a0 ≤ a) (ha2 : a < a0 + rem)
    (h : (loopA_V4 mask goal ep count bounds states fuel fuel1 n spAll ws0 ps hist rem a0 cur).1 = true) :
    let x := getDN ws0 a
    ∃ c, (loopB_V4 mask goal ep count bounds states fuel fuel1 n a x (Nat.xor mask x) spAll
      (orSepSkip x ps) ws0 (dropValF true x ws0) ps hist (Nat.sub n (Nat.add a 1)) (Nat.add a 1) c).1 = true := by
  induction rem generalizing a0 cur with
  | zero => omega
  | succ r ih =>
    unfold loopA_V4 at h; dsimp only at h
    rw [forceWC_eq, forceWC_eq] at h
    cases hp : loopB_V4 mask goal ep count bounds states fuel fuel1 n a0 (getDN ws0 a0) (Nat.xor mask (getDN ws0 a0)) spAll
      (orSepSkip (getDN ws0 a0) ps) ws0 (dropValF true (getDN ws0 a0) ws0) ps hist (Nat.sub n (Nat.add a0 1)) (Nat.add a0 1) cur with
    | mk ok cur1 =>
      rw [hp] at h; dsimp only at h
      cases ok
      · exact Bool.noConfusion h
      · dsimp only at h
        by_cases heq : a = a0
        · subst heq; exact ⟨cur, by rw [hp]⟩
        · exact ih (by change a0 + 1 ≤ a; omega) (by change a < (a0 + 1) + r; omega) h

def dagCheckNodeV4 (mask goal ep : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (cursors : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, hist) =>
    forceWs ws (fun ws0 =>
      let n := lenN ws0
      Bool.rec
        (Bool.rec
          (Bool.rec false
            (forceSepPairs ws0 (fun ps =>
              forceW (orSepAll ps) (fun spAll =>
                (loopA_V4 mask goal ep count bounds states fuel (Nat.sub fuel 1) n spAll ws0 ps hist n 0 (cursors (Nat.add i 1))).1)))
            (Nat.blt n 17))
          true (Nat.beq fuel 0))
        false (memN goal ws0))

def stepRootV4 (mask goal ep count fuel : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (ws : List Nat) (tok : Nat) (cur : List (Nat × Nat)) : Bool × List (Nat × Nat) :=
  Bool.rec
    (match cur with
     | (t, code) :: tl =>
       Bool.rec
         (closeFallbackV4 mask goal ep bounds (fuel, ws, []) (orSep ws), cur)
         (Bool.rec
           (match nthBound bounds (Nat.shiftRight code 1) with
            | none => (false, tl)
            | some b => (boundClosesF (fuel, ws, []) b, tl))
           (let dest := Nat.shiftRight code 1
            let ok := Bool.rec false
              (match states dest with
               | none => false
               | some saved => Bool.rec false (eqListN saved.2.1 ws) (Nat.beq saved.1 fuel))
              (Nat.blt dest count)
            (ok, tl))
           (Nat.beq (Nat.land code 1) 0))
         (Nat.beq tok t)
     | [] =>
       (closeFallbackV4 mask goal ep bounds (fuel, ws, []) (orSep ws), []))
    (true, cur) (Nat.blt (Nat.add fuel 1) (lenN ws))

def loopRootsV4 (mask goal ep count fuel : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (stock : List Nat) : Nat → Nat → List (Nat × Nat) → Bool × List (Nat × Nat)
  | 0, _, c => (true, c)
  | rem + 1, tok, cur =>
    let ws := subsetWordsF stock tok
    let (ok, cur1) := stepRootV4 mask goal ep count fuel bounds states ws tok cur
    Bool.rec (false, cur1) (loopRootsV4 mask goal ep count fuel bounds states stock rem (Nat.add tok 1) cur1) ok

def dagCheckRootsV4 (mask goal ep count : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (rootCur : List (Nat × Nat)) (stock : List Nat) (fuel : Nat) : Bool :=
  (loopRootsV4 mask goal ep count fuel bounds states stock (Nat.shiftLeft 1 (lenN stock)) 0 rootCur).1

theorem loopRootsV4_at {mask goal ep count fuel : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {stock : List Nat} {rem t0 tok : Nat} {cur : List (Nat × Nat)}
    (ht1 : t0 ≤ tok) (ht2 : tok < t0 + rem)
    (h : (loopRootsV4 mask goal ep count fuel bounds states stock rem t0 cur).1 = true) :
    ∃ c, (stepRootV4 mask goal ep count fuel bounds states (subsetWordsF stock tok) tok c).1 = true := by
  induction rem generalizing t0 cur with
  | zero => omega
  | succ r ih =>
    unfold loopRootsV4 at h; dsimp only at h
    cases hp : stepRootV4 mask goal ep count fuel bounds states (subsetWordsF stock t0) t0 cur with
    | mk ok cur1 =>
      rw [hp] at h; dsimp only at h
      cases ok
      · exact Bool.noConfusion h
      · dsimp only at h
        by_cases heq : tok = t0
        · subst heq; exact ⟨cur, by rw [hp]⟩
        · exact ih (by change t0 + 1 ≤ tok; omega) (by change tok < (t0 + 1) + r; omega) h

theorem dagAllNodesV4 {mask goal fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {cursors : Nat → List (Nat × Nat)}
    (hgm : Masked mask goal) (hknown : KnownBin bounds)
    (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (snd : stock.Nodup)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeV4 mask goal (edgePack mask goal) bounds count
      (dagTrace mask stock fuel forest) cursors i = true) :
    ∀ cap i st, i < count → dagTrace mask stock fuel forest i = some st →
      st.1 = cap → ∀ k, k ≤ cap → ¬LiveBin mask goal k st.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i st hi htr hcap k hk hlive
    obtain ⟨rem, ws, hist⟩ := st
    dsimp only at hcap hlive
    have nd : ws.Nodup := dagTrace_nodup snd htr
    have hchk := hnodes i (Nat.zero_le i) hi
    unfold dagCheckNodeV4 at hchk
    rw [htr] at hchk; dsimp only at hchk
    rw [forceWs_eq, lenN_eq, memN_eq] at hchk
    generalize hS : ws.toFinset = S at hlive
    cases hlive with
    | done =>
      have hgm' : goal ∈ ws := List.mem_toFinset.mp (hS.symm ▸ Finset.mem_singleton_self goal)
      have hc : ws.contains goal = true := List.contains_iff_mem.mpr hgm'
      rw [hc] at hchk; exact Bool.noConfusion hchk
    | @step k' _ a0 b0 op0 ha0 hb0 hab0 _ _ hop0 hz0 hf0 keepA0 keepB0 tail0 =>
      rw [← hS] at ha0 hb0 hf0 tail0
      have hrem_pos : rem ≠ 0 := by omega
      cases hcg : ws.contains goal
      · rw [hcg] at hchk; dsimp only at hchk
        have hrem0 : Nat.beq rem 0 = false := beq_false_ne hrem_pos
        rw [hrem0] at hchk; dsimp only at hchk
        cases h17 : Nat.blt ws.length 17
        · rw [h17] at hchk; exact Bool.noConfusion hchk
        · rw [h17] at hchk; dsimp only at hchk
          rw [forceSepPairs_eq, forceW_eq] at hchk
          have haM : a0 ∈ ws := List.mem_toFinset.mp ha0
          have hbM : b0 ∈ ws := List.mem_toFinset.mp hb0
          obtain ⟨ia0, hia0, hea0⟩ := getElem_index_lt haM
          obtain ⟨ib0, hib0, heb0⟩ := getElem_index_lt hbM
          have hiab_ne : ia0 ≠ ib0 := fun heq => hab0 (hea0.symm.trans (heq ▸ heb0))
          have ⟨a, b, op, keepA, keepB, ha_lt, hab_lt, hb_lt, hop_lt, hax, hby, hzeq, htail⟩ :
              ∃ a b op keepA keepB, a < ws.length ∧ a < b ∧ b < ws.length ∧ op < 4 ∧
                ws.getD a 0 = (if ia0 < ib0 then a0 else b0) ∧
                ws.getD b 0 = (if ia0 < ib0 then b0 else a0) ∧
                binOp mask op (ws.getD a 0) (ws.getD b 0) = binOp mask op0 a0 b0 ∧
                LiveBin mask goal k' (insert (binOp mask op (ws.getD a 0) (ws.getD b 0))
                  (dropIf (!keepA) (ws.getD a 0) (dropIf (!keepB) (ws.getD b 0) ws.toFinset))) := by
            by_cases hlt : ia0 < ib0
            · exact ⟨ia0, ib0, op0, keepA0, keepB0, hia0, hlt, hib0, hop0,
                by simp only [hlt, ite_true]; exact hea0,
                by simp only [hlt, ite_true]; exact heb0,
                by rw [hea0, heb0], by rw [hea0, heb0]; exact tail0⟩
            · obtain ⟨op1, hop1, hopEq⟩ := binOp_comm mask op0 a0 b0 hop0
              have hswap : dropIf (!keepB0) b0 (dropIf (!keepA0) a0 ws.toFinset) =
                  dropIf (!keepA0) a0 (dropIf (!keepB0) b0 ws.toFinset) := by
                ext w; simp only [dropIf]; cases keepA0 <;> cases keepB0 <;> simp [Finset.mem_erase, and_left_comm]
              exact ⟨ib0, ia0, op1, keepB0, keepA0, hib0, by omega, hia0, hop1,
                by simp only [hlt, ite_false]; exact heb0,
                by simp only [hlt, ite_false]; exact hea0,
                by rw [hea0, heb0, hopEq],
                by rw [hea0, heb0, ← hopEq, hswap]; exact tail0⟩
          obtain ⟨cA, hB⟩ := loopA_V4_at (a := a) (Nat.zero_le a) (by omega) hchk
          obtain ⟨cB, hO⟩ := loopB_V4_at (b := b) (by change a + 1 ≤ b; omega) (by change b < (a + 1) + (ws.length - (a + 1)); omega) hB
          simp only [getDN_eq, dropValF_eq, orSepAll_mapSep, orSepSkip_mapSep, orSepSkip2_mapSep] at hO
          set x := ws.getD a 0
          set y := ws.getD b 0
          set z := binOp mask op x y
          have hznz : z ≠ 0 := hzeq.symm ▸ hz0
          have hznm : ws.contains z = false := by
            cases h : ws.contains z
            · rfl
            · exact absurd (List.mem_toFinset.mpr (List.contains_iff_mem.mp h)) (hzeq.symm ▸ hf0)
          rcases check4OpsV4_at hop_lt hO with hz' | hcm | ⟨cK, hK⟩
          · exact hznz hz'
          · rw [hznm] at hcm; exact Bool.noConfusion hcm
          · have hxM : x ∈ ws := by simp only [x, hax]; split; exact haM; exact hbM
            have hyM : y ∈ ws := by simp only [y, hby]; split; exact hbM; exact haM
            have hxy : x ≠ y := by simp only [x, y, hax, hby]; split; exact hab0; exact hab0.symm
            have hzNotW : z ∉ ws := fun hm => by
              have := List.contains_iff_mem.mpr hm; rw [hznm] at this; exact Bool.noConfusion this
            have hdropComm : dropVal true y (dropVal true x ws) = dropVal true x (dropVal true y ws) :=
              dropVal_comm x y ws
            set rest := dropVal (!keepA) x (dropVal (!keepB) y ws)
            have hnd_u : (z :: rest).Nodup :=
              List.nodup_cons.mpr ⟨fun hm => hzNotW (dropVal_mem.mp (dropVal_mem.mp hm).1).1,
                dropVal_nodup (dropVal_nodup nd)⟩
            have hset_u : (z :: rest).toFinset = insert z (dropIf (!keepA) x (dropIf (!keepB) y ws.toFinset)) := by
              ext w; simp only [rest, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, ← dropVal_toFinset]
            have hlive_u : LiveBin mask goal k' (z :: rest).toFinset := by rwa [hset_u]
            have hset_s : (insertSorted z rest).toFinset = (z :: rest).toFinset := by
              ext w; simp only [List.mem_toFinset, insertSorted_mem, List.mem_cons]
            have hlive_s : LiveBin mask goal k' (insertSorted z rest).toFinset := by rwa [hset_s]
            have hlen' : (insertSorted z rest).length =
                ws.length - 1 + (if keepA then 1 else 0) + (if keepB then 1 else 0) :=
              list_len_child (z := z) (keepA := keepA) (keepB := keepB) nd hxM hyM hxy hzNotW
            have hcard' : (insertSorted z rest).length ≤ rem := by
              have hnd_s : (insertSorted z rest).Nodup :=
                insertSorted_nodup (fun hm => hzNotW (dropVal_mem.mp (dropVal_mem.mp hm).1).1) (dropVal_nodup (dropVal_nodup nd))
              have := liveBin_card_le hlive_s
              rw [List.toFinset_card_of_nodup hnd_s] at this; omega
            have h2len : 2 ≤ ws.length := by
              have hsub2 : ({x, y} : Finset Nat) ⊆ ws.toFinset := by
                intro w hw; rcases Finset.mem_insert.mp hw with rfl | hw
                · exact List.mem_toFinset.mpr hxM
                · rw [Finset.mem_singleton.mp hw]; exact List.mem_toFinset.mpr hyM
              have hpair : ({x, y} : Finset Nat).card = 2 := Finset.card_pair hxy
              have hc := Finset.card_le_card hsub2
              rw [List.toFinset_card_of_nodup nd] at hc; omega
            have hka := checkKeepsV4_at hK keepA keepB
            have finish {tok' : Nat} {c' : List (Nat × Nat)}
                (hstep : (stepLeafV4 mask goal (edgePack mask goal) count bounds (dagTrace mask stock fuel forest)
                  (Nat.sub rem 1) z (sepPack z) (orSep rest) rest ((z, x, y) :: hist) tok' c').1 = true) : False := by
              obtain ⟨dest, hdest, saved, htr2, hfEq, hwEq⟩ :=
                stepLeafV4_ref hgm hknown hsub hgoals hnd_u (k := k') (by change k' ≤ rem - 1; omega) hlive_u hstep
              exact ih (rem - 1) (by omega) dest saved hdest htr2 hfEq k' (by omega) (hwEq ▸ hlive_s)
            cases keepA <;> cases keepB
            · rcases hka with hwide | ⟨c', hst⟩
              · have := Nat.blt_eq.mp hwide; simp only [Bool.false_eq_true, ite_false] at hlen'; omega
              · rw [hdropComm] at hst
                exact finish hst
            · rcases hka with hwide | ⟨c', hst⟩
              · have := Nat.blt_eq.mp hwide; simp only [Bool.false_eq_true, ite_false, ite_true] at hlen'; omega
              · exact finish hst
            · rcases hka with hwide | ⟨c', hst⟩
              · have := Nat.blt_eq.mp hwide; simp only [Bool.false_eq_true, ite_false, ite_true] at hlen'; omega
              · exact finish hst
            · rcases hka with hwide | ⟨c', hst⟩
              · have := Nat.blt_eq.mp hwide; simp only [ite_true] at hlen'; omega
              · exact finish hst
      · rw [hcg] at hchk; exact Bool.noConfusion hchk

theorem lowerDagV4 {mask goal ep fuel count : Nat} {stock : List Nat}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    {forest : Nat → Nat × Nat} {cursors : Nat → List (Nat × Nat)}
    (hgm : Masked mask goal) (hgnz : goal ≠ 0)
    (hcs : stock.all (fun w => Nat.beq (canon mask w) w) = true)
    (snd : stock.Nodup)
    (hep : ep = edgePack mask goal)
    (hknown : KnownBin bounds) (hsub : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (hgoals : ∀ b ∈ bounds, canon b.1 goal = b.2.2.2 ∧ b.2.2.2 ≠ 0)
    (hroots : dagCheckRootsV4 mask goal ep count bounds
      (dagTraceF mask stock fuel forest) (cursors 0) stock fuel = true)
    (hnodes : ∀ i, 0 ≤ i → i < count → dagCheckNodeV4 mask goal ep bounds count
      (dagTraceF mask stock fuel forest) cursors i = true) :
    LowerBin mask stock goal (fuel + 1) := by
  subst hep
  have htr : dagTraceF mask stock fuel forest = dagTrace mask stock fuel forest := by
    funext i; exact dagTraceF_eq mask stock fuel forest i
  rw [htr] at hroots hnodes
  intro vs hbuild hhit
  by_contra! hlt
  have hcs' : ∀ w ∈ stock, canon mask w = w := fun w hw =>
    Nat.beq_eq.mp (List.all_eq_true.mp hcs w hw)
  obtain ⟨k, S, hk, hSsub, hlive⟩ := extractLiveBin hgnz hcs' hbuild hhit
  obtain ⟨tok, htok, hteq⟩ := exists_subsetToken stock S
  rw [Finset.inter_eq_left.mpr hSsub] at hteq
  unfold dagCheckRootsV4 at hroots
  have hpow : Nat.shiftLeft 1 (lenN stock) = 2 ^ stock.length := by
    rw [lenN_eq]; change 1 <<< stock.length = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
  rw [hpow] at hroots
  obtain ⟨c, hsr⟩ := loopRootsV4_at (tok := tok) (Nat.zero_le tok) (by omega) hroots
  rw [subsetWordsF_eq] at hsr
  have hnd : (subsetWords stock tok).Nodup := subsetWords_nodup snd tok
  have hlive' : LiveBin mask goal k (subsetWords stock tok).toFinset := by rwa [hteq]
  have hcard : (subsetWords stock tok).length ≤ fuel + 1 := by
    have := liveBin_card_le hlive'
    rw [List.toFinset_card_of_nodup hnd] at this; omega
  have hnw : Nat.blt (Nat.add fuel 1) (lenN (subsetWords stock tok)) = false := by
    rw [lenN_eq]
    cases h : Nat.blt (Nat.add fuel 1) (subsetWords stock tok).length
    · rfl
    · have hlt' : fuel + 1 < (subsetWords stock tok).length := Nat.blt_eq.mp h
      omega
  have hfb := closeFallbackV4_open (st := (fuel, subsetWords stock tok, [])) hgm hknown hsub hgoals hnd (k := k) (by omega) hlive'
  unfold stepRootV4 at hsr
  rw [hnw] at hsr; dsimp only at hsr
  cases c with
  | nil => dsimp only at hsr; rw [hfb] at hsr; exact Bool.noConfusion hsr
  | cons hd tl =>
    obtain ⟨t, code⟩ := hd
    dsimp only at hsr
    cases ht : Nat.beq tok t
    · rw [ht] at hsr; dsimp only at hsr; rw [hfb] at hsr; exact Bool.noConfusion hsr
    · rw [ht] at hsr; dsimp only at hsr
      cases hev : Nat.beq (Nat.land code 1) 0
      · rw [hev] at hsr; dsimp only at hsr
        cases hb : nthBound bounds (Nat.shiftRight code 1) with
        | none => rw [hb] at hsr; exact Bool.noConfusion hsr
        | some b =>
          rw [hb] at hsr; dsimp only at hsr
          have hmem := nthBound_mem hb
          have hg := hgoals b hmem
          rw [boundClosesF_eq hg.1 hg.2] at hsr
          have h0 := boundCloses_sound (state := (fuel, subsetWords stock tok, [])) (hknown b hmem) (hsub b hmem) hnd (k := k) (by omega) hlive'
          rw [h0] at hsr; exact Bool.noConfusion hsr
      · rw [hev] at hsr; dsimp only at hsr
        cases hltc : Nat.blt (Nat.shiftRight code 1) count
        · rw [hltc] at hsr; exact Bool.noConfusion hsr
        · rw [hltc] at hsr; dsimp only at hsr
          cases htr2 : dagTrace mask stock fuel forest (Nat.shiftRight code 1) with
          | none => rw [htr2] at hsr; exact Bool.noConfusion hsr
          | some saved =>
            rw [htr2] at hsr; dsimp only at hsr
            cases hf : Nat.beq saved.1 fuel
            · rw [hf] at hsr; exact Bool.noConfusion hsr
            · rw [hf] at hsr; dsimp only at hsr
              rw [eqListN_eq, beq_iff_eq] at hsr
              exact dagAllNodesV4 hgm hknown hsub hgoals snd hnodes fuel (Nat.shiftRight code 1) saved
                (Nat.blt_eq.mp hltc) htr2 (Nat.beq_eq.mp hf) k (by omega) (hsr ▸ hlive')

def unpackF (data width idx : Nat) : Nat :=
  Nat.land (Nat.shiftRight data (Nat.mul idx width)) (Nat.sub (Nat.shiftLeft 1 width) 1)

def unpackForestF (data pBits tBits : Nat) : Nat → Nat × Nat := fun i =>
  let w := Nat.add pBits tBits
  let code := unpackF data w i
  (Nat.shiftRight code tBits, Nat.land code (Nat.sub (Nat.shiftLeft 1 tBits) 1))

def unpackListAux (data off w wMask tokBits tokMask : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, acc => acc
  | k + 1, acc =>
    let code := Nat.land (Nat.shiftRight data (Nat.mul (Nat.add off k) w)) wMask
    unpackListAux data off w wMask tokBits tokMask k ((Nat.land code tokMask, Nat.shiftRight code tokBits) :: acc)

def unpackCursorV4 (index data idxW idxMask sizeBits sizeMask tokBits tokMask w wMask : Nat) :
    Nat → List (Nat × Nat) :=
  fun parent =>
    let entry := Nat.land (Nat.shiftRight index (Nat.mul parent idxW)) idxMask
    let sz := Nat.land entry sizeMask
    let off := Nat.shiftRight entry sizeBits
    unpackListAux data off w wMask tokBits tokMask sz []

def m_0 : Nat := 0x4400440044004400
def s_0 : List Nat := [0x400040004000400, 0x440000004400, 0x44004400]
def g_0 : Nat := 0x40004004400
def ep_0 : Nat := 0x400400000000400000040000000000000000000000004000400000000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x4400440044004400 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x4400440044004400 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
theorem gl_0 : ∀ b ∈ bds_0, canon b.1 g_0 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_0] at hb
def cur_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_0 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_0 : dagCheckRootsV4 m_0 g_0 ep_0 1 bds_0 (dagTraceF m_0 s_0 3 f_0) (cur_0 0) s_0 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_0 : treeBlockF 0 1 (dagCheckNodeV4 m_0 g_0 ep_0 bds_0 1 (dagTraceF m_0 s_0 3 f_0) cur_0) = true := by decide +kernel
theorem nc_0 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_0 g_0 ep_0 bds_0 1 (dagTraceF m_0 s_0 3 f_0) cur_0) i = true := fun _ h1 h2 => treeBlockF_at nb_0 h1 h2
theorem lb_0 : LowerBin m_0 s_0 g_0 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_0 kn_0 sub_0 gl_0 rc_0 nc_0

def m_1 : Nat := 0xc0c00000c0c0
def s_1 : List Nat := [0x404000004040, 0xc0000000c0, 0xc0c0]
def g_1 : Nat := 0x40000040c0
def ep_1 : Nat := 0x408000000000000000000000004000000080000000000000000000000000000000000000004000004000
theorem epk_1 : ep_1 = edgePack 0xc0c00000c0c0 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xc0c00000c0c0 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
theorem gl_1 : ∀ b ∈ bds_1, canon b.1 g_1 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_1] at hb
def cur_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_1 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_1 : dagCheckRootsV4 m_1 g_1 ep_1 1 bds_1 (dagTraceF m_1 s_1 3 f_1) (cur_1 0) s_1 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_1 : treeBlockF 0 1 (dagCheckNodeV4 m_1 g_1 ep_1 bds_1 1 (dagTraceF m_1 s_1 3 f_1) cur_1) = true := by decide +kernel
theorem nc_1 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_1 g_1 ep_1 bds_1 1 (dagTraceF m_1 s_1 3 f_1) cur_1) i = true := fun _ h1 h2 => treeBlockF_at nb_1 h1 h2
theorem lb_1 : LowerBin m_1 s_1 g_1 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_1 kn_1 sub_1 gl_1 rc_1 nc_1

def m_2 : Nat := 0x4444444400000000
def s_2 : List Nat := [0x404040400000000, 0x44004400000000, 0x444400000000]
def g_2 : Nat := 0x4044400000000
def ep_2 : Nat := 0x440000000000004004000000000000404000000000000000000000000000000000000000000
theorem epk_2 : ep_2 = edgePack 0x4444444400000000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0x4444444400000000 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
theorem gl_2 : ∀ b ∈ bds_2, canon b.1 g_2 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_2] at hb
def cur_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_2 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_2 : dagCheckRootsV4 m_2 g_2 ep_2 1 bds_2 (dagTraceF m_2 s_2 3 f_2) (cur_2 0) s_2 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2 : treeBlockF 0 1 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 1 (dagTraceF m_2 s_2 3 f_2) cur_2) = true := by decide +kernel
theorem nc_2 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 1 (dagTraceF m_2 s_2 3 f_2) cur_2) i = true := fun _ h1 h2 => treeBlockF_at nb_2 h1 h2
theorem lb_2 : LowerBin m_2 s_2 g_2 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_2 kn_2 sub_2 gl_2 rc_2 nc_2

def m_3 : Nat := 0xf0f000000000000
def s_3 : List Nat := [0x505000000000000, 0x303000000000000, 0xf000000000000]
def g_3 : Nat := 0x107000000000000
def ep_3 : Nat := 0x6000000000000000000000000000001020000000000000104000000000000
theorem epk_3 : ep_3 = edgePack 0xf0f000000000000 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xf0f000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
theorem gl_3 : ∀ b ∈ bds_3, canon b.1 g_3 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_3] at hb
def cur_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_3 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_3 : dagCheckRootsV4 m_3 g_3 ep_3 1 bds_3 (dagTraceF m_3 s_3 3 f_3) (cur_3 0) s_3 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_3 : treeBlockF 0 1 (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 1 (dagTraceF m_3 s_3 3 f_3) cur_3) = true := by decide +kernel
theorem nc_3 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_3 g_3 ep_3 bds_3 1 (dagTraceF m_3 s_3 3 f_3) cur_3) i = true := fun _ h1 h2 => treeBlockF_at nb_3 h1 h2
theorem lb_3 : LowerBin m_3 s_3 g_3 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_3 kn_3 sub_3 gl_3 rc_3 nc_3

def m_4 : Nat := 0xff000000000000
def s_4 : List Nat := [0x55000000000000, 0x33000000000000, 0xf000000000000]
def g_4 : Nat := 0x17000000000000
def ep_4 : Nat := 0x600000000000000120000000000000014000000000000
theorem epk_4 : ep_4 = edgePack 0xff000000000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
theorem gl_4 : ∀ b ∈ bds_4, canon b.1 g_4 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_4] at hb
def cur_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_4 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_4 : dagCheckRootsV4 m_4 g_4 ep_4 1 bds_4 (dagTraceF m_4 s_4 3 f_4) (cur_4 0) s_4 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_4 : treeBlockF 0 1 (dagCheckNodeV4 m_4 g_4 ep_4 bds_4 1 (dagTraceF m_4 s_4 3 f_4) cur_4) = true := by decide +kernel
theorem nc_4 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_4 g_4 ep_4 bds_4 1 (dagTraceF m_4 s_4 3 f_4) cur_4) i = true := fun _ h1 h2 => treeBlockF_at nb_4 h1 h2
theorem lb_4 : LowerBin m_4 s_4 g_4 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_4 kn_4 sub_4 gl_4 rc_4 nc_4

def m_5 : Nat := 0x4444444444444444
def s_5 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_5 : Nat := 0x4044404044444
def ep_5 : Nat := 0x400400000000440000040400004004000000000000404000404000000000000000000000000000000000000
theorem epk_5 : ep_5 = edgePack 0x4444444444444444 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_2, s_2, 4, g_2)]
theorem kn_5 : KnownBin bds_5 := by
  intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_2
theorem sub_5 : ∀ b ∈ bds_5, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_5 : ∀ b ∈ bds_5, canon b.1 g_5 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_5 : Nat → List (Nat × Nat) := fun _ => []
def f_5 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_5 : dagCheckRootsV4 m_5 g_5 ep_5 0 bds_5 (dagTraceF m_5 s_5 4 f_5) (cur_5 0) s_5 4 = true := by decide +kernel
theorem nc_5 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_5 g_5 ep_5 bds_5 0 (dagTraceF m_5 s_5 4 f_5) cur_5 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_5 : LowerBin m_5 s_5 g_5 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_5 kn_5 sub_5 gl_5 rc_5 nc_5

def m_6 : Nat := 0xc0c0c0c0c0c0c0c
def s_6 : List Nat := [0x404040404040404, 0xc000c000c000c, 0xc0c00000c0c, 0xc0c0c0c]
def g_6 : Nat := 0x404040404040c
def ep_6 : Nat := 0x400000800000400000000080004000000000008000000000000000000000000000000000004040404040400
theorem epk_6 : ep_6 = edgePack 0xc0c0c0c0c0c0c0c g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xc0c0c0c0c0c0c0c &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_6] at hb
def cc_6_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_6_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_6_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_6 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_6_2 (Nat.sub p 64)) (cc_6_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_6_0 p) (Nat.blt p 32)
def f_6 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 m_6 g_6 ep_6 64 bds_6 (dagTraceF m_6 s_6 5 f_6) (cur_6 0) s_6 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_0 : treeBlockF 0 32 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 64 (dagTraceF m_6 s_6 5 f_6) cur_6) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6_1 : treeBlockF 32 64 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 64 (dagTraceF m_6 s_6 5 f_6) cur_6) = true := by decide +kernel
theorem nj_6_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 64 (dagTraceF m_6 s_6 5 f_6) cur_6) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_6_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_6_1 h1 h2)
theorem nc_6 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 64 (dagTraceF m_6 s_6 5 f_6) cur_6) i = true := nj_6_1
theorem lb_6 : LowerBin m_6 s_6 g_6 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def m_7 : Nat := 0xc0c0c0c0c0c0c0c0
def s_7 : List Nat := [0x4040404040404040, 0xc000c000c000c0, 0xc0c00000c0c0, 0xc0c0c0c0]
def g_7 : Nat := 0x40000040c0
def ep_7 : Nat := 0x408000000040000040c00000004000000080000000000000000000000000000000000000004000004000
theorem epk_7 : ep_7 = edgePack 0xc0c0c0c0c0c0c0c0 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_7 : ∀ b ∈ bds_7, 0xc0c0c0c0c0c0c0c0 &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_7 : Nat → List (Nat × Nat) := fun _ => []
def f_7 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 0 bds_7 (dagTraceF m_7 s_7 4 f_7) (cur_7 0) s_7 4 = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_7 g_7 ep_7 bds_7 0 (dagTraceF m_7 s_7 4 f_7) cur_7 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_7 : LowerBin m_7 s_7 g_7 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0x5500550055005500
def s_8 : List Nat := [0x1100110011001100, 0x500050005000500, 0x550000005500, 0x55005500]
def g_8 : Nat := 0x1100150015005500
def ep_8 : Nat := 0x400400000000400000040000000000000000000000004000400000011001000100000000000000000000000
theorem epk_8 : ep_8 = edgePack 0x5500550055005500 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_8 : ∀ b ∈ bds_8, 0x5500550055005500 &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := fun _ => []
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xcc00cc00cc00cc00
def s_9 : List Nat := [0x4400440044004400, 0xc000c000c000c00, 0xcc000000cc00, 0xcc00cc00]
def g_9 : Nat := 0x40004004400
def ep_9 : Nat := 0x400400000000400000040000000000000000000000004000400000000000000000000000000040004004400
theorem epk_9 : ep_9 = edgePack 0xcc00cc00cc00cc00 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_9 : ∀ b ∈ bds_9, 0xcc00cc00cc00cc00 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := fun _ => []
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xcccc0000cccc
def s_10 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_10 : Nat := 0x444000044cc
def ep_10 : Nat := 0x408800000000000000000000004000000088000004000000000000000000000000000000044400004400
theorem epk_10 : ep_10 = edgePack 0xcccc0000cccc g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_10 : ∀ b ∈ bds_10, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xf0f00000f0f0
def s_11 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_11 : Nat := 0x1050000050f0
def ep_11 : Nat := 0x40a0000000000000000000000040000000a0000000000000000000001000000000000000105000005000
theorem epk_11 : ep_11 = edgePack 0xf0f00000f0f0 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_11 : ∀ b ∈ bds_11, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := fun _ => []
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xf0f00000f0f0000
def s_12 : List Nat := [0x505000005050000, 0x303000003030000, 0xf0000000f0000, 0xf0f0000]
def g_12 : Nat := 0x107000005070000
def ep_12 : Nat := 0x400000000000000000000000006000000020000000000000000000001020000000200000104000005040000
theorem epk_12 : ep_12 = edgePack 0xf0f00000f0f0000 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_12 : ∀ b ∈ bds_12, 0xf0f00000f0f0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xff000000ff0000
def s_13 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_13 : Nat := 0x17000000370000
def ep_13 : Nat := 0x20000000000000000000000000000000000000000600000004000000120000003200000014000000040000
theorem epk_13 : ep_13 = edgePack 0xff000000ff0000 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_13 : ∀ b ∈ bds_13, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0x5555555500000000
def s_14 : List Nat := [0x1111111100000000, 0x505050500000000, 0x55005500000000, 0x555500000000]
def g_14 : Nat := 0x1115155500000000
def ep_14 : Nat := 0x440000000000004004000000000000404000000000011101000000000000000000000000000
theorem epk_14 : ep_14 = edgePack 0x5555555500000000 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_14 : ∀ b ∈ bds_14, 0x5555555500000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xcccccccc00000000
def s_15 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_15 : Nat := 0x4044400000000
def ep_15 : Nat := 0x440000000000004004000000000000404000000000000000000000000000004044400000000
theorem epk_15 : ep_15 = edgePack 0xcccccccc00000000 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_15 : ∀ b ∈ bds_15, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xf0f0f0f00000000
def s_16 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_16 : Nat := 0x107050700000000
def ep_16 : Nat := 0x400000000000006000200000000000000000000000001020002000000000104050400000000
theorem epk_16 : ep_16 = edgePack 0xf0f0f0f00000000 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_16 : ∀ b ∈ bds_16, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xff00ff00000000
def s_17 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_17 : Nat := 0x17005700000000
def ep_17 : Nat := 0x40000000000000000000000000000600020000000000120002000000000014005400000000
theorem epk_17 : ep_17 = edgePack 0xff00ff00000000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_17 : ∀ b ∈ bds_17, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xffff00000000
def s_18 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_18 : Nat := 0x155700000000
def ep_18 : Nat := 0x4200000000000004020000000000001002000000000000155400000000
theorem epk_18 : ep_18 = edgePack 0xffff00000000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_18 : KnownBin bds_18 := by intro b hb; simp [bds_18] at hb
theorem sub_18 : ∀ b ∈ bds_18, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_18] at hb
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_18] at hb
def cc_18_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_18_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_18_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_18 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_18_2 (Nat.sub p 64)) (cc_18_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_18_0 p) (Nat.blt p 32)
def f_18 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 64 bds_18 (dagTraceF m_18 s_18 5 f_18) (cur_18 0) s_18 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_0 : treeBlockF 0 32 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 64 (dagTraceF m_18 s_18 5 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_1 : treeBlockF 32 64 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 64 (dagTraceF m_18 s_18 5 f_18) cur_18) = true := by decide +kernel
theorem nj_18_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 64 (dagTraceF m_18 s_18 5 f_18) cur_18) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_18_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_18_1 h1 h2)
theorem nc_18 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 64 (dagTraceF m_18 s_18 5 f_18) cur_18) i = true := nj_18_1
theorem lb_18 : LowerBin m_18 s_18 g_18 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xffff000000000000
def s_19 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_19 : Nat := 0x1117000000000000
def ep_19 : Nat := 0x6000000000000000600000000000011120000000000001114000000000000
theorem epk_19 : ep_19 = edgePack 0xffff000000000000 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_4, s_4, 4, g_4)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
  · exact lb_4
theorem sub_19 : ∀ b ∈ bds_19, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := fun _ => []
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0x5555555555555555
def s_20 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_20 : Nat := 0x1115155515155555
def ep_20 : Nat := 0x400400000000440000040400004004000000000000404000404000011101000101000000000000000000000
theorem epk_20 : ep_20 = edgePack 0x5555555555555555 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 5, g_5), (m_8, s_8, 5, g_8), (m_14, s_14, 5, g_14)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_5
  · exact lb_8
  · exact lb_14
theorem sub_20 : ∀ b ∈ bds_20, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 5 f_20) (cur_20 0) s_20 5 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 5 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xcccccccccccccccc
def s_21 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_21 : Nat := 0x40444040444cc
def ep_21 : Nat := 0x400408800000440000040c80004004000000088000404000404000000000000000000000004044404044400
theorem epk_21 : ep_21 = edgePack 0xcccccccccccccccc g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 6, g_6), (m_5, s_5, 5, g_5), (m_9, s_9, 5, g_9), (m_10, s_10, 5, g_10), (m_0, s_0, 4, g_0), (m_15, s_15, 5, g_15), (m_7, s_7, 5, g_7), (m_2, s_2, 4, g_2), (m_1, s_1, 4, g_1)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_6
  · exact lb_5
  · exact lb_9
  · exact lb_10
  · exact lb_0
  · exact lb_15
  · exact lb_7
  · exact lb_2
  · exact lb_1
theorem sub_21 : ∀ b ∈ bds_21, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_21_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa201a200a20097169700970097009406940094009087733b73006f876f806a8a6a01698169805d9849a84901488148803f923f803f803f80349611c600a20001 0x1f03408517808c52080d781e352022d3808b4200e8f403a350745781c15201a5380694200e4d80393500e4a8039260680f41603500e0b803822014074190150689201923800e8d01813800e4d00581001492003a440588e00394c0545000583000c0b02a45e01f16c08c530231482935f01ed6c07b57094d4c08b4f022d0c03a5f00e97803a5b00e95c03a5308894803a4f00e93803a4301a90803a3f00e8ec1b23a00e8dc03a3600e8cc0395f00e56c0395700e54c0394f00e50c0393f00e4ec0393700e4cc0392f00e4b80392d01e17c0585b01e15c0585302213c0584305c0fc0583b0500dc0583300e0bc0382e0080b40381f00e0780381b00e0640381300e04805811038510059280484900885c0201100502c01608003b440229700d14400e4d0059280404900885c01c110058280240900393c00e8d007c5e01f14807b5e01ed4806b4e01ad0807a5a01e95805a3e0168f40795e01e5480393d00e4d40e1290344840584d0161140c03e0160f4058290160840301e01607406b4f01ed3806b4b01ad1c06b4301ad0807a4f01e92c07a4701e90c06a3f01a8ec06a3701a8cc0394f01e52c0394701e50c0393f01a4ec0693300e4bc0892b00e49c0892301613c0584b01611c058430160fc0583b00e0cc0582f0160ac0582701608c0581f00e06c0381701604c0694c01606007c5e01f14807b5e01ed4806b4e01ad0807a5a01e95805a3e0168f4051390244c40812901c4840383900e0c40582901608407c5e01f1480795e01e5480694e01a5080513a0104d80392e0164b40785e0161480884e0161080583a00c0d80382a00e0a4038260160840381600e05407c5e01f16c07c5301f14807b5f01ed6c07b5701ed4c08b4f022d0c03a5f01e97807a5b00e95c07a5301e94803a4f02290c03a3f0448ec03a3703c8cc0595f01e5780595b01655c059530165480594f022538059430165080593f0164ec0593a0164dc0b1360164cc0592f0164b40392b00e4a80392700e4980592501617c0785e01616c0585701614c0585201613c0684e0161340a04c016114058430161080583f0160ec0583a0160dc060360160cc0582f0080b80582d00e07c0381e00e0765134e93cd2e4a343914d0a4424f90492e3724789090e1f23f8748ce1714f84c52e0d1477f450de313f7104cdc012f67c4ad9812765048d8504f5f412d660474dc10d2a03f4a00cd1c02f42c0aca30271f808c2f01f0ac06c1301700404c0001f 16 65535 7 127 11 2047 22 4194303
def cc_21_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x99009881948894809401938193809282928092809201920092009200871666c15b964d9c3ba41b41148d12051200120011020e060d810c820019000000000000 0x1f09003a4c7e480145201ca23d1340b070160c02c103835007088e11402d1a0383c768bce9149c9af373520d69c1ad083d2d07a560b47c168f5b09f0393d0726ad44c9a094b31210707a0e0d59016b10250b03c16077ea2f07c5b118a7f114bd9af87b5b0f6afdcd4c45a788b43074be1e96c1d2bf62530749e2290c1d1ff523b0746fd08cf98aff015e0f2b61e55f70a9ea1521129e1a53844a186942d227f984eee89d5c137a226d344cc2c978592e0b25a1e17e582f0585b0f0ae1614e28290884f1109c1610c44214203f0b077000e9e01bb00360b0660e0ac1c15058290704e0e0982c11858210702e0e0581c0a84b4e0969612d0c25a10394f0729c0e52c1ca383943092840e4fc1c998484f090961211c24218583f0b0660e07c1c0d83817070261f1783e2907b5e0f6a41ad3835a107a5e0f4b41e9583d2908a4e114840e8f81d1e8393d0726a0e4b41c948392507242160e42c188582d0b052160942c108381e070241ed383da587b430f6841e93c3d2587a470f486228fc45198394f072960e51c1ca18393f072660e4bc1c9583927072461613c2c25858470b086160fc2c198582f0b0561609c2c118381f0703c0e06c1c0b83813070241f1783e2d87c530f8a41ed7c3dad87b570f6a622d3c45a183a5f074bc0e96c1d2b83a530f4a40e93c1d2183a3f074760e8dc1d198595f0b2b61655c2ca98594f0b286164fc2c9d859370b2660e4bc1c970592d0724e0e4941c9183922070be1e1781c2d83857070a60e1481c278684e070860e1081c1f8383d5c0780e0ec1c1d038375a06c0e0d5601a038330704e0e0981c128381f0b03c0e0743e2f03a5e0f4a4848e81d1b0392e0725a0e0b83c168381e070320e0482c0883a5c094b00e950e128202383e2709c08121301e248504700e8d02c1c26034072680ed4035a007c5e0f8b21f148462888c500f6b290d441d2e83a55072bc0e57434a706942382748c4d81c95039260f0ba1e1541c170382907044160843c0e87815 16 65535 7 127 11 2047 19 524287
def cc_21_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xde1c6cbc5bc0bc0bc0bc0bc0bc0ba1b81b80b80952940921920885861632601600600527520311300300246221030001 0xbe0599517b22296215ec22a41a53834a104136a826a244bb0096de0163202b504e278980584807088c40d2b0123e12cb68bd6914ac9af583520d69c1ad0ab92f55252a847c148f42c9c85931a6253484841c1e838358605af4096809e4f244112b9104f028964e0140b038171782e2e87b5e0f6a41ad2435a0b924d0f48a0e5343ca5079460728b301743c2a8384d0708a160782c0e8483c0f69c1ed0a4897481220905c160782c0e87c5e0f8a4164b82c968785e0b0ba1a1382c210583d0b075280d82c1ac7034070540e09a300b05815884700e8d218a205138072680c0d02c0e07c5e0f8a41ed783da90592e0b25a1e1782c290684e0b0840c0d82c1a8382a0704d040582c0abe234 12 4095 5 31 11 2047 19 524287
def cc_21_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x87f3b45734a885402a014c29a6463a018e4e66633019808644201c28e007003800e7049420210004202000c20600208100004000 0x4c5e04c5b04c5304c5204b5e04a5f04a5b04a5704a53a124f9d2430495f0495e0495b0495704953049520594f0594305935851340592f0592b05927059230485e0684e7f02e038260581e07c5e0795e079526513a5b1360592e0592d0785e078520783a3b0360382a058290382605821038160381507a5908a5108a4a08a460795e079520694e0894a08946069426413a5a1360592e0592d0785e078520684e068420783a3a0360382a05829038260582103816038155915c049580495461150571343905c058500783856034551447a1387913407848058387803408d607126c05a3c0592807920058186f014532440592805120340440581867014522440895c0512c0592433044058184e014079686d1600592c4c06c0385c0585007c5e6d45d07b5e07b5206b4906b415924d72245079597115105949059410785d078550384d0384505819058116d26c07a6405a3c0793c6f01407c5e07c520795e6d15d0694e069426113a6c1360792e0792d05829058216b016078156814804134320440583803834501346824c542443f13c670146315c633503e2345f024 13 8191 5 31 11 2047 20 1048575
def cc_21_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xa009469409219209209019009008e18a28628608418218018007657607607227206a46a0624338320320320320228011 0xa024494144059289f1240682c9e0249c03499034962409713c95134820248401c920148c1308b13004b58903508f3408a1208e03c8c2408b2308a2348914c8302c8101c04b4e04b42870198101104b4e04b4b04b4304b4204a4f04a4e04a4b04a4704a4304a429b23f9a2330494f0494b04947049439813f941339312f9112b8d127881238602e8001e04b4e04b4204a4e04a428412e831228202e8102204c5e04c5204b5e0495e049520694e069420485e04852058358003405829058210381d058190381505811 12 4095 5 31 11 2047 20 1048575
def cc_21_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa029c3a7029c0a50a3978d0630184220827f0df427c05e827a01e807a01e416161840610160958015824545101410c1fa06040840104001 0x17c8a00694c02c9a2ed1400d298c945e63a29318979844a4c124e601212e08e95646cbf15e5e8a901a5397829a0694c5d0a281a5080b27405936028971804b47e05a1502501c0c80e044be0485f13001d262e0900072980514801ca20165000b030b701401c9e016061646a00393c02c0c00e5100b03005818592280160600b038b545e5a2292ccd79626a406b4e035a12c08f80747a03a35579190164f80727a0393c01c9a8164c8090b4048561a0170380895c0340581902c0c2b40580b0220534c01da400ed100b680a724c01c9e2ac4c1540980584001c9e016060098bc04c52025af012d480d69c06b420252f0129480747a03a355409f29c4b8090b404856198170340880b03206a30035a82949100b0410a45e0262dc1114dfc8a4fd35f7d9af012d6c096aef9353789a93c0d3c0d69cef343035a101297c0f4b404a5703d2b3b493c0b47e05a3e02d1eba057c092b604957700a9b6c53dae286d613f01c9eb504ecba272d113701c9ab2c4cd72262b612b56094aa449d4c2420785f0242d812168090ae0485602c29a9013c0b0860582b02c148160850a0403c01f1800f01606c2802e0581305809264091302680685c01c262881112a26895134 14 16383 6 63 11 2047 21 2097151
def cc_21_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xa213ca7844b863085f9b785f0b8543253446664c09712e04d090899120204400440801002004002604008001 0x3a400584006b5c03b4cdf348de34403b40dd2440393cc113005848dc044980209703096030d935003b409502006c5003a4cc0240da14c06948d814406940940300924c05a34d514803944b013893030058283601cce124d524c60240039443d13491030b70140394cd0140900300394ccf1408f03004c68d3460d24500534c1624c0393ccd130aa04c8d0208c0308b030d0350cf340ce13c8a0208902060248cd244af238cc15c0394c05938880303502c05810ca144c5250be1500694cc8144c5450c4234c302406b40 11 2047 4 15 11 2047 20 1048575
def cc_21_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x93e469a302ef575136a1b02d616b02e3d6c2b605a09dfcdc86a23409810bc25e02d116808583471620b00542262101878405c001 0x12d78096b204b527d1a8bd4d400d69d0334a809a301ad08094950024602d1f0128f4092b2e715101c9e9904e40726ac71315a0948124840f094ff04602c14812084090403a01e03c09012da1e86c007a5402d1e012150090400694c0262f3d1174096bc04b52035a481ad040f48c04a4501ca6bf05240728a61141598948124840908c0484502c14812084090403901e03c09016d3009060fa5607a2360131900f6c805b4c02d1a012190090600483002c20012d29ee68c07a355909c8124c5e6252be12103c253d81180b07204831024180120987003c07812024183cd140098bc04c59026293e1145ea8a004b5d025aa812979e84ba06a4e035210128e80946c07a3502d1a012565cc2a2b11390249880e4b5e4252039255e89081e174090aa05839024188120c00904c3701e03c0901ad414a488ee0444d81001b1713406006a40035a8016d000b090ee0440352600e9400b0a003b5c761ac3acd50076a0ea25401c9e3184c009240058587482a0120800f02003a4c629200128c1ca298be1400241801e08009480039340242001e081ca8a003b50035a00168c188240058306189839d581cc8c003a4c611200128c1c829861148718a22f4501c42680483003c10016061c202806a4c 13 8191 5 31 11 2047 21 2097151
def cc_21_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xcb03203aa7aa80a612980a6027c79e06780991664090264008821d927601d806058a77194064019005c2140c4c1082c20008001820210002 0x478d100d4b806a4c0262f01316c098a604c52025ab0129780d49c0495f024ad81255c092a72514f910a1c804e63e252039250242f812178090b6048570242981214a3a09e0584302c1cc3c0948403e0581b0b80b81604c0b2911b1440342e01a1300b291191440342e00e1300b0911804401c2001a0f22c4880682c02c144540900b040059288989229c1121c078038340281600e0a00704805820888a6016500080980384801c220161021a058038240262f013148096bc04b52035a701ad08094ac05a3e01c9e8144e40726a0913153894812168090ac058290180f0160480f8bc07c5203daf01ed480f4bc07a528711d4348d80f2bc07952034a701a5080a2740413602c970164b40b07a0583502c148160840703a0381503e2f01316c0f8a607c52025af81ed78096ae07b528d1a781e97c094b604a5703d29c5c93e284871223b8811b81657c092b60495a024ab8125580b2a60594f02ca18164f40b26e0593502c979004b80b2560592702c918164880b0be0785e0242d81215c0b0a60585202c2781a1380b0860584202c1bc3c0d80b06a0582f860170160ac070540582701c1301608c0b04404c5e025af012d480b47c04a3d01c9e9944e40726ac91315a8948124840b05204821024100ec0780f0240393c8409801a9000b46005830035203e0d800d6b806b50035a6424d220e68806b40831220161220a0880482001ca6408501ee4a005a4003518016101ec4a006a30 14 16383 6 63 11 2047 21 2097151
def cc_21_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x990532025c2441e8801100200831f96380b645622ac405802ab155602ac05580ab01540a6123364554449889001200201040007c10d881b002058010 0xa01204fc8c27c4693d14c240160160400f69c07b4303da101e93c0f4874c23fa591981e53c0f2874913fa4099d1c4be8a257411279e09181613c0b0860583f02c198120bc0905c0582702c118160880b03e4701e02c0d81605c0b0260581203e2f01f1480f4bc07a5203caf01e5480d29c069429d09d4e44d80b25c0592d02c148160840703a0381503e2f01f14c0f8a404b5f025a9d8cd3c0968607a5f03d29d8093ebc48604a3fad91dd5c8dc094660595f02cae8165540b29e059430249f8124f80b27605937024998124c80b25e4512e02c9581649c0b2460592202c2f81e1780b0ba0584f0342701610c0b0840483f02c1ed500f00b0760583a02c1bd380d80b06b3b034024198160be7005c0582b01c1501609c0704c0582302c1101b1780d8ba06b52035a8016d0a6049b3624501ca68225240728a089410349e81e1740f0aa058310440f01e04a606b804b58025aa01ad425c4692d234961a201a9326648805828990124b4092608bd2f452035a94b897a584a406a4e0352680e5341129203945044a081a4f41125a089258f016a940941103c088120362901ad7e6a6bc06b5b035ab81ad4c0d6a405b4d9a12f81e96c0f4af312530351f81a8f40d47606a379591a81a8cc112be0795b03cab82254c0d29a0693f01c9e81a4ec112720693701c9a81a4cc0d2620892f0449582249c112460785f02c2d81e15c0b0a6058418e8178160ad4804e058230440f8220780b0360881702c098220480d8a407b5e03da901e9680f4ac05a3e02d1e80e4f41127203935044988224a4112420582902c108220780b02406c5203daf81ed6c0f6ae07b5303d2f81e96c0f4ae07a530451f8228ec1146e08a3302caf81656c0b2ae0595302ca68164fc0b2760593702c998164bc1125c0592b02c9381648c0b2440585f03c2f01616c0b0ae0585302c290161340b07e0583b02c1d0160de5206c0583302c178220b80b0560382a02c1380e0980b04605822939a201a97007499262440341401a4e248268058189180a013178098a404b5e035a700e8d64226a0485e0242929c0d40b032058110262f013148094bc04a52024af0125480d29c069420242f0121488805a180250280e80e0643202a03811 15 32767 6 63 11 2047 21 2097151
def cc_21_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xb06ae1ae09e89c19a19a08a88a08a06cf6826235c35c05441bd1a01811801801421400e30e00c10a1081080004000000 0x2aa09948044034160160a2be04805820a301a0125300b2515d124a88224e80b00b0515c02402c1000e0d2840495a460ac8a6016502b00980384801c220161029e06804b4e025a1812d080929e04943ab09fd544cc0909e0484302c1f8160cc0b03e0581b02c0b81604c0b0714d034a811a01a5300b2680393c02c0c5180500b46150120a101e0160c0098bc04c52025af012d480d69c06b420252f01294aa649c04a4202d1f0128f40727b3a13901c9ad484c40925b51129a7892812484090640482d024160160a40b04a04821024101280780b0254d03402c1c5280d00b050048242480e518052802613f130a21a850cd027c2414203c 12 4095 5 31 11 2047 21 2097151
def cc_21_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xd075aee7af19284439497a8bc05e02e0922890048024012008274101f88f447a03d01e80e8662912f88844401470908480012000 0x947c04a32034a701a50809274049360241d0120d80b0520582101c0e8160640702a05811025a7812d0f0649f802430251f8128ec0946e04a3302cae81653c0b2860493f0249d8124e80926e04936024998164bc0b2560592702c9181a13afe09804836bf01700e0980b03c04a3f0251d8128dc094660693f0349d81a4dc0d2660492f0249581249c092460683f0341b8160cc0905e0482b0241381208c0f03e0581b03c0b81604c0947604a330249f8124ec0926e04933b9097db848c0907e0483b0241b8120cc0f05e0582303c0f81606c0f02e05813b889fdb44cc0f07e0583303c0f81606c0f02e0581301d1d80e8cc0727e0393b01c9b80e4cc0925e0492301c1f80e0ec0706e0383303c1781608c0903e0481b0240b81204ee049d6c2420251f0128e80946c04a32034a701a50809274049360241d0120d80f05a0582903c128160840f03a0381903c0a80e0440b031760140251f8128ceee27f75133024978124ac0924e0492303c1f8160cc0905e0482b0241501209c0904c0482303c0f81606c0f02e05813036305ccdb0076c17226cb893000e5b2e02c005818b500a016062d20296a250b48a801a1400d8c16e36cb69b000e9b2d84c16b16c034b0016062d002806b51be1a8012976f64b97a2500251f8128cc072bb7915cbc0a8dd0542de27f67133024978124ac0924e0492303c2e8161040f07e05833024178120ac09054048270241301208c0f03e0581b03c0b81604e9a04805948b28a201a1300b0916404402c2054c0d29404805948b10a201a1700709805848b082200e102ac07949034 13 8191 5 31 11 2047 21 2097151
def cc_21_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x9517280a22bc4408880fb59958ac59511e9438e901d003a006e18dc01b80338e6700c6218c031805b20b6016c02a8c20d440007430e021c002e28017 0x4c5e01daf012d480747c04a3d01c9480e4873607a0383901c1a8160c4074a006a400262f013164098a408c5104628012d74096aa03a5e01d2e81a9380d48404a3a0251b00e574072aa0393901c98812166b40a38802d02c14e740940b0439b45e04629668d7b106a406b4e035a10148f40846a0393901c9880e4a4072438705eac829022138110840383601c1ac440a95404c0381a01c0b679178098b608c530462900ed7c076bc03b5b01dab80ed4f386a403b4f01da700ed0c0d68404a5f0252b82293c0747e03a3ecb11e80e57c072b60395701ca980e53c072860392b01c9480e4870c0be0485b0242bd5c14c1109e0884301c1fe640f4070760383901c1b80e0d4070660583188015aa409c0703e0381b01c0b80e04c0969e04b4e025a5812d1c0968604b4201ca781252c0728e0494301c9f81a4ec0d2660484f0242581211c090860683f0341d81a0dc0d0660881f01c0d80e05c1102604c5e02629012d781169c03a35024af0125480d29c0694201c9aa9c0d40a03a058190c80a816044098bc04c52024af0125480d29c069420289700e4a80724c091220242d0121589c05c100220262f01316c098a604c52025af022d38074be04a5e0252d80e95c094a604a5201d2782290c0746a0495e034a765c5332c25c0485f0242d81215c090a60884f04421a980d4e805e0382b01c1383c08c0b03395015c99ae01ad600f6a806b5002c1c6480d00d8a19035c01dac01ed50076a005838c781a6345700d2b007954034a82ccd73162b80795803caa1845400907805818c500a00ed700f6b003b54c41a861c0f00b06005c5f02e2f0171740f6bc07b5303da901ed2c0d69207b43035a081297c094a607a4f7d92681292c0f48e07a4502521e448fc094660795f03ca981e53c0729a0794b03ca481e51c0728a07943350a0e384ff182660492fc4895e1849c092460585902c298161440f07e05833024178120b80b05607827024118120880f03e4b01e02c0d81e05c0b026078120342e00e133080880684c02c946084900d0b80682cc08120128fc0947604a370251981a4fc0d27606937034998124bc0925604927024918160fc0b07605833024178120ac0904e0482302c0f81606c0b02e05813 15 32767 6 63 11 2047 21 2097151
def cc_21_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xad627509d026839a02680941a28a861218082120808201c907201b846e01b806e0180e5b15681551540550014005000f923e00f413718037 0x4b5e025a901ad380968404a59045288229281148c03a3d01d1a812578092a40694e044a50225180d2840393601c9a8120f56806a6401d02c0ce940540b02204b5e025a9012d240d68203a4d025250129180748bb515d024aa80e5340728ab304d024228160640b0220793c02c0c0160400969c04b42dd0976e44880f05c058220262f013148096bc06b4e01d1aef04d77606bb803402c0c81604411ac1b326cd80a20124836a6d803b5c024b46b8580098bdae45d025af012d480d69206b410252e8129540749a03a45024acecc5471609a05849d90228161075c4d804a64d80a20124f0098bc04c52024af6b85740d29c069420249b6b44d40925c0492d3080e8160675802a05811298a22e04f00b259a90282f0126880515c289a912c02c9000e1103204803a4402c962b4110bc039a1010d322f69514b162bda4152034a701a508072740393601c9500e49b140bd5d0528981d2dc0d8ce05c120222f00f0140774403805928d0892022170100890e03c028166fd178098b608c53df229012d7f7a6bc04b57db9a9022d3c1169c08b4201d2f81296c074afb625301d2782290c0747a03a3701d1aed057f622bc0495b024abebc54f562a40894f034a702250c0d2840393701c9b00e4d7120be0485b0242bd6c14c1109e088439001ec480ed6c06eac0353a81780e0ac0704e11023d500f9740775003605819d380be8c0574002605811 14 16383 6 63 11 2047 21 2097151
def cc_21_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xe403900e3076c8db036c0db035c4d703542d503501c63b180c6030c3c207080c202fc3be06b90ae02b02ab0670f6dbd5d64254b550f7800f 0xe609a01b180074d9df260ef0b601a58396269dd06cee03001a4e3b4269d9038ec01a7581700b0a1d424c0362f01b1740d6a406b5001da1744937aa48a08959044a880e4f71a09a05849e98228161040d46805828e801201a9300d4a1cd150e602801a8d00d8a5d135ee79a973896b964ac06a3e0351e80e5341125208921e501e8160e5b006a058318b014a8008790268068140340a01b1480749b8d15ee38a97184e9b026c0392ac102d5a015a4607c9f032044170220880d03c0681d03629788d7fc06b7db357eb9a980e97c114b603a570452980e9340747e08a3b01d1b8228cc0d2bfd215e034ad81a55c0d2a60695201ca681a4fc0d2760693a0349bf244d80d2678c05fc002dd9c15ebc0a72203f8a01db5c0dd3a0660882f01c1580e09c110460681f0340e81a06c0b03206817e280a81a04c0b02204b4e025a5812d0c096840394f01ca700e52c0728e03943024a100e4fc072660484f0242581211c090860583f02c1980e07c070360381701c09813178098a404a5e0252901a9380d4840393901c9680e4a40724a039210242f012168090ac04852044270221080703c0381a01c0b00e0480969c04b4b025a1812d080929e0494b024a381250c1127e0893301c2780e12c0708e0384301c1f80e0cc070520381f01c0d80e05c0702604c5e0262d81314c098a404a5e0352700e57c072bc0395b01cab80e54c092a40394f01ca180e4e40724a0485f0242d81215c090a60884f044218160a786051c2025e081200e07c070360381701c09813178096bc04b5201d1e80e8d4092bc0495201c9b00e4d40907ab50353280e8160674c02a05811 14 16383 6 63 11 2047 21 2097151
def cc_21_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xb759ff87f01fc06f41a466901983660198066019805f1d7c05f017815819600580160058015c1570120f48012003a3827105101400110001 0x7c5e01f1480395e00e5480694e01a509ff13a38c4d80392a0164a40392601e4840785e01e1480783a3840d86f02e0160a4078220160846b01e01e0760c45e02316408c5382d14808c5182914004b5f012d4c08b4f012d0c03a5f00e97403a5500e93c08a4300e8fc04a3e6d88ec03a370128cc04a3200e57c0395e00e5740894f01a5380894301a5080493f8204edab13a8184de041360124cc0785f01e14c0884f01e10c0483f01e0ece00370120cc7602f00e0ac0782900e09c0782301e0860201f1a80740781b016066000177f80540781301604403c5e00f17406b5201ad4006b427b4935fc24501a8f40395d00e55403931640134058497ec1140584101a0f406c507b4d7003b58012d5003b507ac8d006a5c00e931f824401b181f636c00ed800396c7d4581f406c7cc181ea2347a4d1006a5c00e931f12447c00a1ef0247a8091ed45e7b114806b527ac979e925200e93803a4d00e4b4039257a0134058493781140584149c0b4dd02501b1499035e798d49e523d3788d40393163c1796205200e0f80383d4640a8dc02600e0680381601b14803b5f7e8d7803b5b00ed5c03b5300ed4803b4d7e497df725b7c895dee25301a93403a3f00e8f403a3b00e8dde723500e8cc0395f00e56c0395700e54c0394100e4bc0392b00e49c0392363817d8305b5bc15d6005301a1340383f00e0f40383b0160e4038377900d40383300e0c52502f45c0acdb02728408c0381f00e06c0381700e04dd115c0125600495401a54006b5c738510069387844d1cd134 14 16383 6 63 11 2047 22 4194303
def cc_21_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xe499b64f5466a80caab9502fac52359735175e0e83b1b6a30c2497442a124b247974d86961417d22e0452289c21188230020983c1048c060c0030000 0x4c5201297804a520224e40392d0224a4039250224840485a0121580881e02204804c520129780495f01256c0495701254c089390224a40392501217c0485b01215c048530160a61e02502207c0881b02205c0881300f17403a4d0129140395100e4b80492200e1340584901e1140384100e0640781101316404c5101ad6406b51012d3804b4200e97803a5d01293804a420228f804a3200e5780392d00e4961b05d016164eb0550161440482d3a809407c5e01f14807b5e01ed4806b4901ad061924d3ac9140394e00e5240594200e5040785e01e1480384e00e1340883e01e0c80782a3a40980381a00e0640381601604403c5f85117803c5d870d7808b53022d4803b4b01ad2403b4300ed0404a5f01294c03a4f00e93403a4b00e91e1a24500e90c08a3f0128cc0395900e54c0395100e4fc0393300e4bc0392e00e4ac0392700e48c0492201e17c0785300e13c0384d00e12c0584900e11e1804500e10c038410220fc078330120bc0782b3a009c0482300e07c0381b00e0640381700e04c07811012d3c04b4b012d1c04b4300e93c08a4b00e91c06a4300e8fc04a3b00e8dc04a330225180892e01a13c0784b01e11c068430120fc0483b0120dc0483301e0bc0382b00e09c078230128fc04a3b0128dc04a3300e4fc0693b01a4cc0392f0124ac0392701248c0683f01a0ec0683701a0cc0482f0120ac0482701208c0781f00e06c0381701e04c08c5102314003a5d00e8f804a3200e5740694e01a5080493a0124d80382901e0840781d0160640781501604408c5185914004b4f012d0c03a5d00e93c08a4300e8fc04a3b00e8dc04a3301a53a1514c0124da1412e01e13c078430120fc0483b0120dc0483301e0bc0382b00e09c07823016064078150128fc04a3b0128dc04a3300e5040393f00e4dc0393300e4bc0392b00e49c0392301a0fc0683b01a0dc068330120bc0482b01209c0482300e07c0381b00e05c038130128ec04a3300e4fc0393b00e4dc0393300e4bc039230120fc0483b0120dc0483301e0bc0782300e07c0381b00e05c0381300e4fc0393301e0fc0783300e07c0381b00e05c0381301e92c07a4301253c0494b01251c049430124bc0492300e13c0384b00e11c0384300e0bc0382300e07c0381b00e05c038130128fc04a3300e4fc0393300e4bc0392b00e49c039230160fc058330120bc0482b01209c0482300e07c0381b00e05c0381301ad46123500129761125c84094004a3f0128cc0395d00e5040393f00e4cc0392f00e4ac0392700e48c0785d83c170058518381400783f01e0cc0482f0120ac0482701208c0381f00e06c0381700e04c08c5c00e97404a3e0128c80395d0124e80493601e0a40782101e0740581901e05405811012d7404b5100e97408a4a02291804a3e0128c80395d00e538069420124e80493601e1740785101e0a40782101e0740581901e0540581101ad3c04b4b022d1c04b4300e93c08a4b02292803a4702291806a4300e8fc04a3e0228ec03a370128cc04a3200e53c0894701a50c0493f8244ee071370124cc0684f01e12c0884701a10c0483f01e0ece70370120cc0882f00e0ac0782900e09c0782301e0860301f01e06e0101701e04c0493c82558004a4c6b4911b316c0124f004a300124c2075600128c1ad1380124c004c5e01314803b5e00ed4806b4e01ad0804a5e012949ad23e0128f4049326c04a4049218140f40583938c0d4058310120b4e202501e4f2035601c45b00793c0164b0078281ac09003a3801e0c00781080558003a380164b0078301ac07007810 15 32767 6 63 11 2047 22 4194303
def cc_21_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x812502020404041791ee535ac7af1a5e00b031427a7c244ac88051002182428284050609fc43f807f00fa11f403c8868449ec93c01f223e00589002c 0x7d4939df2420128e804a3601a538069420124e8049360120f40783501e0b40782901e0940782101e0740581901e054058118f04d004a3f8f44fe3b1330124ac0492701e0fc078330120b40482b01209c0782501e07c0781b01e05c0781301e92c07a4301253c049470124bc0784f01e12c0784701e10df402f77408c0481b01205c04a3f7cc4fddc1330124ac049270160fc058330120b40482b01209c0582501607c0581b01605c0581301ad464035001297404a3f00e5763f15c8f85463a1507c84fddb1330124ac0492701e1763905c0161463805001e0fc078330120b40482b01209c0782501e07c0781b01e05c0781301317804c5201297804a520125780495201a538069421e8074058198d805405811012d3804b43012d080494f01250df013f7644cc0484f01210c0583f0160cc0581f01606c0581701604c0694c09c09004c5e01314804a5e01294806a4e01a90805a396ec4e40392d1e84a4039258cc4840485e0121493204e01e1080583901e0e07801e01e0682601601e0492d23401e4d1ba0381580d22a0108a40822d2508b09001f2388a00422a1408a44c1b91388a04922704c0160e004b4e012d0c04b4201253c049438c44fe3013301e4a40484f01210def03f7600cdb80298bc07e2e01b8ac05e2601301317804c5301314804a5e01a9380495f01254dee14f75c50db71398d44a40392501217c048534c413c0784301e0e4058298d00a2320258940907701f01e06c2501701e04c04c5e01b17404b5201ad4004a5d0129540394d022524039450225040693d0224a40492164c1340584988c1140584101b1499335e884d480694d00e4f40893900e4d4089310224a4089216481796505201a0f80683d46c0a8ee0260220680881601b14806b5f888d7804b5b012d5c06b5301ad4804a5f01295c0895f01256c0495702254c0694d01a4fc0393d01a4ec0893901a4dc0393501a4cc069310224ac0892902249c0892164417c0485b01215d6305301a0fc0683d01a0ec0583901a0de2003501a0cc058314680aced02702207c0881b02205c08813 15 32767 6 63 11 2047 22 4194303
def cc_21_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x13e4e4acc4938900ff4dfe03b525ee0bd014eb29c047b06f808760dcc17121f3c1a9000d 0x25034e01293c04a4387053e0c1430124bdbf12b67849c0492301e13c078430120bc0782b42809c048231f407c0781b0a805c078130128fc04a3b0128dc04a330225040693f01a4ec0693701a4cc0492f0124ac0492701248c0683f01a0ec0683701a0cc0482f0120ac0482701208c0781f01e06c0781701e04e5034c0128d4089510224e4039350124bc0492b01249c049230160e4078350120bc0482b01209c0482301e07c0781b01e05c0781301314804b4101297804a5201a8f804a3d01a5340393d0224e4039350224c40492d0224964e03d0160e5070350160c40482d41809406c5201ad064c23d41c8d40694d00e4f40893900e4d40893101e178078520161040683e01a0f40782a4140980781a02205804a5f01294c06a4d01290406a3f01a8f404a3b01a8de4d2350128cc0895f022564089530225440694d01a5040693f00e4f40693b0224e40693700e4d40693301a4c40492f0224ac0892701248c0785f01e14c0684d01a1040683f01a0f40683b0160e40683792c0d4068330160c40482f01e0ad0402701208c0881f01e06c0881701e04c04a5e01294806a4e01293406a3e0128c8049590225440394d022524039450225040693d0224d40492d0224964904d016125010450161040482d40009405b4e016d364724d404914079590225440394d022524039450225040693d0224d40785e01e1480684e01a1340683e0160e4068320160c40782a3fc0980781a02205804a4f01290c06a3f0128ee482370128cc0894f8585260b1438285040693f0224ec0893701a4cc0492f6f84ac0892701248c0784f01e10c0683f01e0ee4603701a0cc0482f01e0acfe02701208c7c01f01e06c0881701e04c04b5e012d4c04b52012d2c04b49012d0c06b410128fc0495f01254c0494f00e5340494b0125240494700e514049436ac505f913f7884cc0492b6f44a4049270124840485f01214c0484f3ec1340484b01212404847012114048430161053403f01e0cc0482b01e0a4048270120847b01f01e06c2901701e04c0693f01a4ec0693701a4cc0683f01a0ec0683701a0cc0781f01e06c0781701e04c0694e01a5080783501e0a40782101e0740581901e0540581101a93a4324c7dc53de01439084a40392501e13c0784301e0d40582901e0940781f01e06c0781701e04c04a3f0128dc0693f01a4ec0693701a4cc0492b01249c0683f01a0ec0683701a0cc0482b01209c0781f01e06c0781701e04c03a4b00e90c0394f00e51c0492f00e13c0384b00e11c0384301e0bc0782301206c04817 15 32767 6 63 11 2047 22 4194303
def cur_21 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_21_18 (Nat.sub p 576)) (cc_21_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_21_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_21_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_21_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_21_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_21_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_21_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_21_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_21_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_21_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_21_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_21_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_21_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_21_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_21_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_21_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_21_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_21_0 p) (Nat.blt p 32)
def f_21 : Nat → Nat × Nat := unpackForestF 0x169d2834c005a5c9c0f64b46b2623d92c1a802d0e4909b2323791d26c8c0dc0168400a4f909264844a4014971c3508e0ae4705463b27f1e1348ec99c70542380b91c05000523c6c05625253128288cc90c4a0962627f131338980fc4c06e2c4a1162408980bc52502292611392489c2644c04e2504800a4388c22c40d7a216a5100350051fc3c094014670c35e86c2ec309161949b0c045004a7c29142142990a12e004a5c1cd420e4b9072508382e41c1400128eff45e7fa293fd14209ac0ff13b81eb03fc4de0507aff13680eb03fc07e01ac0ff0177fc9d3fc05401286fda457ec22bc8d79e44befc2447912dbe6db1f32c0f986c7cc303c895def488f78287bc123c894de88bcf44527a12f3d4091e84a4f404d7911abcad49e547af20350049fb8ad7de1268e2b5b771303b85b1dc0d8ee060715abbb04d1d8070ec034715a9bac171d348aea24c74c22b8a579ca6bce8024729a9394969cc2a0e60507292b3940f5c526ce4134718a938c4e9c502a0093370414382095c10480092f6822f341149a06bcdc1356e01ab724b9b9244dc034681a934094db56d8d015f6c8a8b64115a02bcd8144680a9b58575ac26ad6015680a934007da9258d001b6800bb49179a48a4d21526800ab44071a1248d001300495b331799d04accb5266a2f334d799907a00927654a632a4b99502a00923649ae3240d18647ec7b5c63c1a30c4fd8d2b8c3133628ae31405186256c3b5061c1e30c49c0109ec20445f927b0249181048bf2435f8262fc0b801096b3b5059d2e2ce941672b8b39515d49faec05175266b39505c1b62e09b1704c0b816059c9fad0db1686c0b42605a0b62d2941692a0b401459c9980211d64288b20444e1a7ac2511610889c24f57c1227090d5c248ae0244e11dab118158298ac04c4e11baaa4fd552669c03c53d2729e4c54f252a812053c92a700d94d0689e23f4f119a940d13c27e9e1334f097a8c0513c256a1350509a02840f13c24e9fa404fd1827a8d13d2989e1234e01a2724e93926c9c02e00421a6c9152b6bc95a5f4c9222640912b4a69645e4b2292589792d048962524ad1a8020fd2906c00833499a224c9111d29e9193448c0a23a50d2126a8e93947494a3cd111d09e0082f46ca2218d3d182888c04443127a2a911150488624344c922188ed11298862374301b21a8e90d46c8602e004159491790569084130415a220a91105088524533fda5204500ff68c7fa463fc23149148a46be7e149291af1f5580a46a6794513d9a31ec118f28a07925d3ce281e44a4a46a45234f291a19dc110a449e74b583a5aa1d2950e90a85215f386b01c3180e58a07094c384a21c24d0e102852153371a41b8d10dc4886e044290a79b0530d96a06c144290a19484fcd54985213b34a301a5140a426e67350339a019c4f0cc4886615c29099994510ba8bc641442ea29174978c38a061a3430c12174948ba49c5d2422e8af17d140ba2a45d14d2ee28174514a42625ba402dc0a1484acad8bc56c522b5af165140ad6a456a3e2b51915a068ad02c521292a898154130a424e5393e29c97148484a54885204f004139441107f49e4f2442789213c0907f4864e0342191f90c8cc990684313f2549e12c9009526843133218979240508625647350239a011c0f08624e45a4022d181128d0892984312321c0c90c0b87f2684092e204911020b881044400341fc1700208c308bc184520c1af8f04e0782683c0340c1a986094c30476182330c0af8e2914712a21815e1bc0a06054c6b2ba359361ac0b0605483027e33a4c19c0a0604ec5e8bc2f45218da80bc5785e2a42f12d17c160bc058302741813714a2f0a5148526bc293521492f0ac090524a42923e148948a44843026c2813c1392209c050302662605d0c02f08c0d84825c241221181a08c058300a421a3810ca20600fc4102c1803a0f52007c4803d268180370c62f063148316bc1c4500c5a90624f831264189290c4908620b43104a180360040f8580f02c06c160340040d829178146be1323809c1004c0d0146a611b5108c9b0289481c8bc0e35e07c1a038d481c2bc0e1520511d030920184700c1380501f82a8e0152800a0370040b8244900247608124009198184a40c2420603e0089b004130072620392901c908040d8032740193600c1b0040b8010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 594 bds_21 (dagTraceF m_21 s_21 8 f_21) (cur_21 0) s_21 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_0 : treeBlockF 0 32 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_1 : treeBlockF 32 64 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_2 : treeBlockF 64 96 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_3 : treeBlockF 96 128 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_4 : treeBlockF 128 160 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_5 : treeBlockF 160 192 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_6 : treeBlockF 192 224 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_7 : treeBlockF 224 256 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_8 : treeBlockF 256 288 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_9 : treeBlockF 288 320 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_10 : treeBlockF 320 352 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_11 : treeBlockF 352 384 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_12 : treeBlockF 384 416 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_13 : treeBlockF 416 448 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_14 : treeBlockF 448 480 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_15 : treeBlockF 480 512 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_16 : treeBlockF 512 544 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_17 : treeBlockF 544 576 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_18 : treeBlockF 576 594 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) = true := by decide +kernel
theorem nj_21_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_21_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_21_1 h1 h2)
theorem nj_21_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) i = true := block_join nj_21_1 (fun _ h1 h2 => treeBlockF_at nb_21_2 h1 h2)
theorem nj_21_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) i = true := block_join nj_21_2 (fun _ h1 h2 => treeBlockF_at nb_21_3 h1 h2)
theorem nj_21_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) i = true := block_join nj_21_3 (fun _ h1 h2 => treeBlockF_at nb_21_4 h1 h2)
theorem nj_21_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) i = true := block_join nj_21_4 (fun _ h1 h2 => treeBlockF_at nb_21_5 h1 h2)
theorem nj_21_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) i = true := block_join nj_21_5 (fun _ h1 h2 => treeBlockF_at nb_21_6 h1 h2)
theorem nj_21_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) i = true := block_join nj_21_6 (fun _ h1 h2 => treeBlockF_at nb_21_7 h1 h2)
theorem nj_21_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) i = true := block_join nj_21_7 (fun _ h1 h2 => treeBlockF_at nb_21_8 h1 h2)
theorem nj_21_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) i = true := block_join nj_21_8 (fun _ h1 h2 => treeBlockF_at nb_21_9 h1 h2)
theorem nj_21_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) i = true := block_join nj_21_9 (fun _ h1 h2 => treeBlockF_at nb_21_10 h1 h2)
theorem nj_21_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) i = true := block_join nj_21_10 (fun _ h1 h2 => treeBlockF_at nb_21_11 h1 h2)
theorem nj_21_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) i = true := block_join nj_21_11 (fun _ h1 h2 => treeBlockF_at nb_21_12 h1 h2)
theorem nj_21_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) i = true := block_join nj_21_12 (fun _ h1 h2 => treeBlockF_at nb_21_13 h1 h2)
theorem nj_21_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) i = true := block_join nj_21_13 (fun _ h1 h2 => treeBlockF_at nb_21_14 h1 h2)
theorem nj_21_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) i = true := block_join nj_21_14 (fun _ h1 h2 => treeBlockF_at nb_21_15 h1 h2)
theorem nj_21_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) i = true := block_join nj_21_15 (fun _ h1 h2 => treeBlockF_at nb_21_16 h1 h2)
theorem nj_21_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) i = true := block_join nj_21_16 (fun _ h1 h2 => treeBlockF_at nb_21_17 h1 h2)
theorem nj_21_18 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) i = true := block_join nj_21_17 (fun _ h1 h2 => treeBlockF_at nb_21_18 h1 h2)
theorem nc_21 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 594 (dagTraceF m_21 s_21 8 f_21) cur_21) i = true := nj_21_18
theorem lb_21 : LowerBin m_21 s_21 g_21 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xf0f0f0f0f0f0f0f
def s_22 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_22 : Nat := 0x10705070507050f
def ep_22 : Nat := 0x40000080000040000000008000600020002000a000000000000000001020002000200000104050405040500
theorem epk_22 : ep_22 = edgePack 0xf0f0f0f0f0f0f0f g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 6, g_6), (m_12, s_12, 5, g_12), (m_16, s_16, 5, g_16), (m_3, s_3, 4, g_3)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_6
  · exact lb_12
  · exact lb_16
  · exact lb_3
theorem sub_22 : ∀ b ∈ bds_22, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_22_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0771dc370d8751d4350c8f20c8320c0af183e00802008020074dd0741a3681a068191640eb07401 0xa13413248364902c2e0c244172480809050a5099460b2883cd6875ab0e25e1a4b432958592901d2d03a542a4980e9289124110bc040d8081301c160d6b8185702c2e04a440824808090112807b5e0e6b414d581da90325a054ac074f40e9a818560207c040ba7127c9a4b7a48ea690d38a7a41473925e5449c94278f8471005e0209c0e0b8001f 10 1023 4 15 10 1023 19 524287
def cc_22_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xf47d0f43d0ecacfb02c0b02c0b0293a429098e6098260946506ada0681a05cce9380d1340d03400d 0x6a511e24a7691a3b5a8cd5a2a5e8696a12567e949f15e564d95926070b41c2a7a0981c25740901c156cd71a95c6817192445a49188245a941c35e6ed699b5660d497a5a5c9596156564f9592e070f41c3550d71395c161707a4d5292532452c9041d4d07515005640118882e08091225d34964525546945115e07575095c075541d5240179004e060981c16 10 1023 4 15 10 1023 18 262143
def cc_22_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f83b2760ec1d83726e0dc1b8351434841082103c3552a8140a80500a00768c1142280500810c218030003 0x2f244074a2e92408092d944ac4f2d018b2052b24aaa91ba35dced6bc356ecd57aa5ee89779a45d49134a3ece8f5f92dca4ab1926c4496f9242c0b6e02ab009ab825a80928b5c6a572805c7093692499e915fa419655a59467c4b81c4d0711569249a9761a596695662519657a594e5849a505e07176485c071541c5207055e0347609220246a5720a445a4920024 11 2047 5 31 10 1023 18 262143
def cc_22_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8008008007844984804044003c23c03a12e62e02e02e02e02c12c02c02a11a81a01a01431400c40c0044040040040002 0x7d35c7c15c039500b05c8a45e6945d9235e8c35c8b25e7525d8b24e8a24978242762418815e8715d8615c33155841524612d2e1258005e7f05d7e05c0a0557b0521d02d050257925c7123460124550247725c70244722447225c6823c66128641245e0285b0246c0246c0247224d6824a71246702456f13a6e1366d03a6b036682446112456024662442d124038285a024641446113c5d018590146124a60246 12 4095 5 31 11 2047 20 1048575
def cc_22_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xe41c06c6561a8350271ce090720240290408784f01e0382700a2140280500718e01c0380320600c018001800 0x9e14c9645e7445d9b25a9a2598b256742518b246982453814d9f1450f04d9d04579244772549935c3515c0b05c972442d124040249b35e9a35d8a35567352982568a2559623e6723d4713d2f1354312d951251e03d060351a02d940258915c851508305c7d0508f03c8f03c9113e901328e03e8d0328925c8205c7c0508535c3515c8105c038508325c8205c81050 11 2047 5 31 11 2047 20 1048575
def cc_22_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0xa04c 2 3 1 1 7 127 16 65535
def cur_22 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_22_5 (Nat.sub p 160)) (cc_22_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_22_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_22_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_22_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_22_0 p) (Nat.blt p 32)
def f_22 : Nat → Nat × Nat := unpackForestF 0x2804c9d516794c9d114064f94d7a535d99d72525697912523e9449650250192def5e8d4fa35328f0f2343e8d0c9ef5c7b939ee4989971ed5e7b575ed5c85d71ed5281972045c81141ec5e7b175ec5c7cd71f15c7b148064779971535677971535554979525d54915ae4d6b919ae456b4e9ad366b0e9b0246b0d95244548f9a244548f59a44544a991445449951256092982465449176445d491502a59511641859051502654095564a5591950240190d3e4950d71405c4f914054f49975265149539245e4917005473ad68eb563a97910243a968ea564091100243a948e95e3a098ee4a3b918e824014bcaf5e2bd68d35c34570d05c2bd58c64431090af522b968ae562d940ad562b4b80527269249f5c275709a450113c825d20944815e20570804e0111c475a11d58465e1b490465a119585e44174904652114984d4a13518452411178042f02d780b5a0bd702d5c0b1700b5608910212402d480a5a02958125002158082e0109c001f 8 10
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 161 bds_22 (dagTraceF m_22 s_22 7 f_22) (cur_22 0) s_22 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_0 : treeBlockF 0 32 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 161 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_1 : treeBlockF 32 64 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 161 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_2 : treeBlockF 64 96 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 161 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_3 : treeBlockF 96 128 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 161 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_4 : treeBlockF 128 160 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 161 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_5 : treeBlockF 160 161 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 161 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
theorem nj_22_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 161 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_22_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_22_1 h1 h2)
theorem nj_22_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 161 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_1 (fun _ h1 h2 => treeBlockF_at nb_22_2 h1 h2)
theorem nj_22_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 161 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_2 (fun _ h1 h2 => treeBlockF_at nb_22_3 h1 h2)
theorem nj_22_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 161 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_3 (fun _ h1 h2 => treeBlockF_at nb_22_4 h1 h2)
theorem nj_22_5 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 161 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_4 (fun _ h1 h2 => treeBlockF_at nb_22_5 h1 h2)
theorem nc_22 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 161 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := nj_22_5
theorem lb_22 : LowerBin m_22 s_22 g_22 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xf0f0f0f0f0f0f0f0
def s_23 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_23 : Nat := 0x10101050103050f0
def ep_23 : Nat := 0x2040a000000040000040c000000040002000a0000000000000000010101000103000001010105010005000
theorem epk_23 : ep_23 = edgePack 0xf0f0f0f0f0f0f0f0 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 5, g_7), (m_11, s_11, 5, g_11), (m_1, s_1, 4, g_1)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_7
  · exact lb_11
  · exact lb_1
theorem sub_23 : ∀ b ∈ bds_23, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := fun _ => []
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 5 f_23) (cur_23 0) s_23 5 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 5 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xff00ff00ff00ff
def s_24 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_24 : Nat := 0x170057003700ff
def ep_24 : Nat := 0x2000a800000040000000c80000000000000000000600020004000000120002003200000014005400040000
theorem epk_24 : ep_24 = edgePack 0xff00ff00ff00ff g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 5, g_13), (m_17, s_17, 5, g_17), (m_4, s_4, 4, g_4)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_13
  · exact lb_17
  · exact lb_4
theorem sub_24 : ∀ b ∈ bds_24, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := fun _ => []
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 5 f_24) (cur_24 0) s_24 5 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 5 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xff00ff00ff00ff00
def s_25 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_25 : Nat := 0x1100150015005500
def ep_25 : Nat := 0x400400000000400000040000000000000000000000004000400000011001000100000001100150015005500
theorem epk_25 : ep_25 = edgePack 0xff00ff00ff00ff00 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_9, s_9, 5, g_9), (m_0, s_0, 4, g_0)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_8
  · exact lb_9
  · exact lb_0
theorem sub_25 : ∀ b ∈ bds_25, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := fun _ => []
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 5 f_25) (cur_25 0) s_25 5 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 5 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xffff0000ffff
def s_26 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_26 : Nat := 0x1557000055ff
def ep_26 : Nat := 0x40a8000000000000000000000042000000aa000004020000000000001002000000000000155400005500
theorem epk_26 : ep_26 = edgePack 0xffff0000ffff g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 6, g_18), (m_11, s_11, 5, g_11), (m_10, s_10, 5, g_10), (m_1, s_1, 4, g_1)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_18
  · exact lb_11
  · exact lb_10
  · exact lb_1
theorem sub_26 : ∀ b ∈ bds_26, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_26_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0771d8760d8351d0740d0313c4310c42f283e00802008020074dd0741a36819164190640eb07401 0x614413488244d068a20625c172880c4d0580a0994a1228c3cd780fa30ea5a1c4ac048d46caf0c95a182ac2a5480ea681d4a03a8c2851444a2011350d6b8189702c2e04a440646810090192807b5e0e6b414d581da901f4a03e8c0a958091f0215a032ac044a671a7cb3479149f1691c0f1bc314f7d296c851cf4a19713b1f26e204ac04938001f 10 1023 4 15 10 1023 19 524287
def cc_26_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xfd15d2a0d21a03402804e1983302604638c11823042249e90120240480900f19e03c060cc01612c0580b000b 0x11c53630a5451468828b0c0f6101ac102d7e04b78976692d62256c04ab7c57af0aedd14d662957051ad8a2d9144ae27a544eab09b53135a2269404ba6896c80167c028ac511891a3012470268acd7120a23513468028c452980a33c45e0768aec969d12b20245722bcdc569b0ab331524028a0e4f41c9d039366426abc4d159ae2a25c520b890d11391a26034486a0b5179622d284564a8a48cd5901a703a4d0748a8856908ab20139 11 2047 5 31 11 2047 19 524287
def cc_26_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xf9dcd8bcb8aaa88c8888886c685a585858434040404016101010101009080801 0x8e0a245101e795534980a584f2a2693d2c960a4f52ad28c0f4cb0a2064d25029554ca8a24e4b24829394aa4a34f512726918148e2e4c1325889283c921a460b200490034 8 255 3 7 9 511 17 131071
def cc_26_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c36d06636606605e45e05e05835805805805045005005005005005004844614604604414403c40d80c0044040002000 0x24144061347f0148525e8425d702554d2523b24a222461d23a0423682156701553714a811461913a801367e12e4d12d7825c732506f05c2b35c7725c03a506e05c7825c772506d05c7335c03b500c25c6c05c6f25c6e2506d15c6c1506814c6814c6a24e692426714e661427045e5045d7c35e7b35d7a35c28355793527625e7525d7425c0a255722527115e5f15d7114e7014962142601413a13a211361c12a031266b05e6505c6315c5a13452124450146115c44014 12 4095 5 31 11 2047 20 1048575
def cc_26_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e110ddcbb0760ec1d83a15bab41682d0546865082104208410093d260484901110b81041883000600000000 0x2b34c9f24c9e04c9b3569b34603a4d03a452d14da01499d145331413c139241449b35e9b34e9a25e03a5d9925c03a5503a5203a359815d371592815597151231359434c0c24c9304c03b4d03b458e2568e2460f14d9514992145151411e129061349035e03b5d8f35c03b5503b528e25e8e24e03a368d15d191590a1558c151051258a25c8835c7e45e5e45d2d34d893450f24d872458515a84159711565e151711468214563144611542b35c0c25c8305c 11 2047 4 15 11 2047 20 1048575
def cc_26_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_26 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_26_5 (Nat.sub p 160)) (cc_26_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_26_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_26_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_26_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_26_0 p) (Nat.blt p 32)
def f_26 : Nat → Nat × Nat := unpackForestF 0x4e9499e4993c13274a280b4f9769d2e97a5d2e4b95d972a202d1e48a4c9b4c93099245140527c635e8c6b91893a30aec61510148f149721da2c435c8748a0253df92f3f25d830b8fc559f8a33f1367f028fc4b804a5b2b5e656bacad7195a93ba5c774a0ca979952eb2a5c736b8ca94994a7329496c4b8d8941b0ae36150650bccc93999213414c6629ccc509942e00947632b87c95984ae1f2553e2bc7c574f8a69f1463e28ab4518f8a22c1443e27a7c4d950a62a1443e26aa4518f89a1f12e4e2889c4d0f896a484c49088920f1241a1f0163f29a7e528fca31f9453f07a7e0d4fc16a00343f04a7c05004a197c5e2f4b45e958bcaf1c1342f2b45e558d09a1a0142f2a45e4d4c0a5181462f268024ec822f1045a296b852970a42e10456264684c0d0822912350206ac4056880ab101390126e22d78452d08a56112bc3451044ad08956162882c05044a908945122942451844a20092b026bc04d682dae05a5c0b0b804d58212204024026a40c940092b0115a022ac044a404938001f 8 11
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 161 bds_26 (dagTraceF m_26 s_26 7 f_26) (cur_26 0) s_26 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_0 : treeBlockF 0 32 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 161 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_1 : treeBlockF 32 64 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 161 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_2 : treeBlockF 64 96 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 161 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_3 : treeBlockF 96 128 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 161 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_4 : treeBlockF 128 160 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 161 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_5 : treeBlockF 160 161 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 161 (dagTraceF m_26 s_26 7 f_26) cur_26) = true := by decide +kernel
theorem nj_26_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 161 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_26_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_26_1 h1 h2)
theorem nj_26_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 161 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_1 (fun _ h1 h2 => treeBlockF_at nb_26_2 h1 h2)
theorem nj_26_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 161 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_2 (fun _ h1 h2 => treeBlockF_at nb_26_3 h1 h2)
theorem nj_26_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 161 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_3 (fun _ h1 h2 => treeBlockF_at nb_26_4 h1 h2)
theorem nj_26_5 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 161 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := block_join nj_26_4 (fun _ h1 h2 => treeBlockF_at nb_26_5 h1 h2)
theorem nc_26 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 161 (dagTraceF m_26 s_26 7 f_26) cur_26) i = true := nj_26_5
theorem lb_26 : LowerBin m_26 s_26 g_26 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xffff0000ffff0000
def s_27 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_27 : Nat := 0x1117000015370000
def ep_27 : Nat := 0x420000000000000000000000006000000220000000600000404000011120000103200001114000015040000
theorem epk_27 : ep_27 = edgePack 0xffff0000ffff0000 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_13, s_13, 5, g_13), (m_19, s_19, 5, g_19), (m_4, s_4, 4, g_4), (m_3, s_3, 4, g_3)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_12
  · exact lb_13
  · exact lb_19
  · exact lb_4
  · exact lb_3
theorem sub_27 : ∀ b ∈ bds_27, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_27_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa80a80a428cc8c08c088288070c7007007006c26c06c06636414cc4c04c04c04c04c046346042242040140028c033001 0x1d1500805c0c34d1e3491c3450f34104a4904a41039490394117056170460e03e0381e19238040341a35d14359073551835104a5904a5103959039511705e1704e030360482e132500805c112381013804034082441535e1435a123560f35204a3904a3103939039310e05e02046020360482e0a250091500805c0613804034043500c45e0b45a074560545204a4904a410394903941030560204e0203e0381edf34fd634bbb3479a3439224b882437c23b6b2336514b5d1434e13b3c1331f1231b04f160470d03f010370482f0381f0001f 12 4095 5 31 11 2047 20 1048575
def cc_27_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd41a0657c62883085f13e07c0f05e03a1740e81d0343680d0190b20602c0180300546a81502a0540a8112011 0x3e0249a8bd3114a51293d24a704652457a40ad44156802a4fc4f930993d12d0705a0e0741c0ab4154480288c051100a2b14442028d8051a1203214c62288c0051680a2b130522b8a0551380a24242464748852908993b35274694e4969c1213715e6a2b4cc55978a92e14e58294a851930a10381d07034940581c0aa0014 11 2047 5 31 11 2047 19 524287
def cc_27_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0513a20440804f85f03e0706e01c03616c0d05a030222040080100184300600c0180300318600c018001800 0x2f8a54b132c24b52890b20a75314ac628d0050b109f2f132c225a0e0741c0d600160702b7805210925002484291604f2309657014a8028f80b280a53e132b88bd6d14ad12d3d242b22bd5856aa8ab53152a427cb04c9e8968381d07035440581c0acf0148c2492c0923928461508a0b90c4f2109641014 11 2047 5 31 11 2047 19 524287
def cc_27_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4390b36a2a82a0a4690a0680a028094e41902318c2308493e4c13040d004003d0c0210801100400 0x4335a716850697a012d3fa567e4a4e28f4e898be9292c242090f412168242577468dc091e4123ba5075478e84a1cc12368246d278dc909b51d3db5271694f4979e12d3b256724a4e28f5c094931210485a090a9bc13024256c048d48e1089c34834614a4b4928e5193414e56294ce51920a13313e35264c24b40e1681c1d0382a8c5017c0a2f82c 10 1023 4 15 10 1023 19 524287
def cc_27_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c09449409405fb5e05e05c15c05c05a15623703603603603603603033002e12e010f1000c20c00c0063060060003000 0xa1128a01249f0289e024b345db145ab8456b5455b435eb335db234eb134d9825990251b023aaf239ae238ad236722315b1494c141aa13aa9139a8138a5136401310f03da203a9d0369c0359b034752388b13c8b2428723a99459984518a3528634a9724e8024a96246782428a23d95129351210482d0482a940260482593024772408e1408d04c8b03491459904518a35a7b3428f24e7e24a8c246722428a23d3b131891292f1210483d0482d0482575234870247524885148840447723c8212881024 12 4095 5 31 11 2047 20 1048575
def cc_27_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1b8322b776c0d8191320640b89702e05c0b81322604c0714e01c0288500a0140280294500a000a00000000 0x4a5cbe2500395cbd1500805cd445eb245dd535eb435dd534ed4349b8342b5341d325e80259d2252d1251cf250cc15e56159c9152c8151c6150c105ec005dbf05c07055bc052ba35cb9150b735cb6250ac138a7134a4038a10347523cab128a612404828a0024ac238ab234a30389f0344223ca7128a6124038289e024a423804a34a31380393404034 11 2047 5 31 11 2047 20 1048575
def cc_27_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xd83a8721de3bc1782e0dc07a0e85c0ae548a90120202400800b29602c0314600c01042004008010001000000 0xba344b735477250461500805c752384213804034d9014de45edd45dd4455b1452dc356d4355db34eb134d9925991251da23978231d8139481311403dd7035c7150d02507745cce15ccb150c505c04850d045ccd15cca150c405cbe050d0349b63414645cce15ccd150c305c03850c735ccb25cca250c205cbd050c734eb9342c515cc4150c305cc2050 11 2047 5 31 11 2047 20 1048575
def cc_27_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x2208060080010 0xe3024db45eb345dde35add359d5356b3351d5346dc345e22497e241e1149531415c1394d1310c04de0045 10 1023 5 31 11 2047 20 1048575
def cur_27 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_27_7 (Nat.sub p 224)) (cc_27_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_27_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_27_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_27_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_27_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_27_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_27_0 p) (Nat.blt p 32)
def f_27 : Nat → Nat × Nat := unpackForestF 0xe3049c092780a4f00450169faf17b5e2eebb56d769dae8e7640a6b939d706a02d2ef1a75e349bc4bd7894af128e8349bc4a19a57334a85e15eca4b994942f0a95e151c769d7854308ae61150c20b984142f02f5e05dbc0b97a942f4a85e0520168f72d72e4a84dc56b66b96c9426e2acdb5e9b6bb36d3a6da6cda3a9b473368e26d1b55a38ab469364ea6c9ccd938a62514c4926c9b51a38a3271360ea78944f1249e0513c0926c1b4d8359b06802d0e4e2cc9c519349d2691a4c94c9826930480292e262cc4c518949d1a502342644a468b069128f6249480a4387048fad6a10a4420447d4bd024a204123ea5a7d4acfa949f49480a3b6c6a4d8979e4123625a774a0d8959cd1e3992873048d8949b11eb61296c04cda909b51d3602401466d28e1a41a3314e6628ccc4f804a5af14e5e28cbc4f97896af0165f294bc05004a1a7c5e4f8a49e9693caf2b93c570289e5693cab2a0144f2a49e4f93c0b2814a4f028024ecf62f1ec524b0487a948f4af1e95a454a08a541142e1e95641278824b1040a1e9523d27c7c090f49680933206a440d28812d10242202bc6c05080ad1a240202ac60530c0a218014202a440538b40a1014a2b260405189cae139542702840508800b10a4221474425288499100140124638d2474a80e3450109e2ed74651c0bb511709c0211c39af0735a134a01cd58411c081380e6a41c178041f8145e028b41094020a80405c028ac0c4e00a2902350020ac040f8041b8001f 8 11
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 228 bds_27 (dagTraceF m_27 s_27 7 f_27) (cur_27 0) s_27 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_0 : treeBlockF 0 32 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_1 : treeBlockF 32 64 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_2 : treeBlockF 64 96 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_3 : treeBlockF 96 128 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_4 : treeBlockF 128 160 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_5 : treeBlockF 160 192 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_6 : treeBlockF 192 224 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_7 : treeBlockF 224 228 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
theorem nj_27_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_27_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_27_1 h1 h2)
theorem nj_27_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_1 (fun _ h1 h2 => treeBlockF_at nb_27_2 h1 h2)
theorem nj_27_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_2 (fun _ h1 h2 => treeBlockF_at nb_27_3 h1 h2)
theorem nj_27_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_3 (fun _ h1 h2 => treeBlockF_at nb_27_4 h1 h2)
theorem nj_27_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_4 (fun _ h1 h2 => treeBlockF_at nb_27_5 h1 h2)
theorem nj_27_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_5 (fun _ h1 h2 => treeBlockF_at nb_27_6 h1 h2)
theorem nj_27_7 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_6 (fun _ h1 h2 => treeBlockF_at nb_27_7 h1 h2)
theorem nc_27 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := nj_27_7
theorem lb_27 : LowerBin m_27 s_27 g_27 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xffffffff00000000
def s_28 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_28 : Nat := 0x1117155700000000
def ep_28 : Nat := 0x440000000000006004200000000000604020000000011121002000000001114155400000000
theorem epk_28 : ep_28 = edgePack 0xffffffff00000000 g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 6, g_18), (m_15, s_15, 5, g_15), (m_16, s_16, 5, g_16), (m_17, s_17, 5, g_17), (m_14, s_14, 5, g_14), (m_2, s_2, 4, g_2), (m_19, s_19, 5, g_19), (m_3, s_3, 4, g_3)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_18
  · exact lb_15
  · exact lb_16
  · exact lb_17
  · exact lb_14
  · exact lb_2
  · exact lb_19
  · exact lb_3
theorem sub_28 : ∀ b ∈ bds_28, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x2280feb7f039b1cc0c706302ab94c4a415202901442a204f1270534277224b885005e001 0x96b45a4a2d23128f58262392da0948e494c24248522c251717896b45a5e252d12958b4a4b1311c96c84a4724a51212c290e97494b43a561d2a8e8f94464395e1cae96528b28d013e30990e4b8925a48522c251717894b43a561d228e8f92464595e24ad12558b2a43945709f144c8b0a43a341c9a0e8d0d0807144340c1a060d090c35259a50e97944a4924a1d230e8f502bc495a24ab18548a29441461c9e9e148f094781a340c12d3c968e4a4b2521968ec729e494b1ca39250cb27639371c979e48cb076583a2c1b960d8d05e6823340f8e06c702e681325259690c729e494b1ca39650c725e79232c2796138909648472c2196108d05e6823340f8e06c702e68132da792d1c94973243891d8e53c9296394778a1b44ec726e392f1891881082074001f 13 8191 5 31 11 2047 17 131071
def f_28 : Nat → Nat × Nat := unpackForestF 0x51290c8724a431dc13e0a86e4f829d935226944948925115e3a8845488a511460a46110821d001f 5 10
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 21 bds_28 (dagTraceF m_28 s_28 7 f_28) (cur_28 0) s_28 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28 : treeBlockF 0 21 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 21 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 21 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 21 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := fun _ h1 h2 => treeBlockF_at nb_28 h1 h2
theorem lb_28 : LowerBin m_28 s_28 g_28 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def g_29 : Nat := 0x11171557153755ff
def ep_29 : Nat := 0x42040a800000440000040c800060042002200aa000604020404000011121002103200001114155415045500
theorem epk_29 : ep_29 = edgePack fullMask g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_21, s_21, 9, g_21), (m_22, s_22, 8, g_22), (m_28, s_28, 8, g_28), (m_26, s_26, 8, g_26), (m_27, s_27, 8, g_27), (m_20, s_20, 6, g_20), (m_25, s_25, 6, g_25), (m_24, s_24, 6, g_24), (m_8, s_8, 5, g_8), (m_23, s_23, 6, g_23), (m_17, s_17, 5, g_17), (m_14, s_14, 5, g_14), (m_5, s_5, 5, g_5), (m_16, s_16, 5, g_16), (m_2, s_2, 4, g_2), (m_7, s_7, 5, g_7), (m_11, s_11, 5, g_11), (m_4, s_4, 4, g_4), (m_18, s_18, 6, g_18), (m_6, s_6, 6, g_6)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_21
  · exact lb_22
  · exact lb_28
  · exact lb_26
  · exact lb_27
  · exact lb_20
  · exact lb_25
  · exact lb_24
  · exact lb_8
  · exact lb_23
  · exact lb_17
  · exact lb_14
  · exact lb_5
  · exact lb_16
  · exact lb_2
  · exact lb_7
  · exact lb_11
  · exact lb_4
  · exact lb_18
  · exact lb_6
theorem sub_29 : ∀ b ∈ bds_29, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_29_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xfb81f11bacdf3c7d7c1ad0b5616a03cc2170a2de0dbc0b781691a8f147e88e071a09f5037db689cd101a202d9b5692ad015809c7b22d81aac02c8001 0x7c9903c49806a3c0249400e4900d0482557203e3f0911e80f8ec2347203e2e81f170286f407b7603dae8809f8114f408a760e93901e974092a20394d024a480e514092820392d0249480e494092420407603c2701e0f813adc09d6d03d2a80e574092b203955024a88271880f6de1936b03db3838d8c0f69a09a6f0d9370269ac0b4d409a6702d3302698c134c407a4d01cb78125ac072ce04963024a080e4fc09276039370249980e4bc0725a0492b0249480e49c0724a0492302490826d701347009a4003518026d401368018044035b6816d980d6ca07b4e035a101e9b81349c09a4201c968124a40724a0492102c3301a0f80d04c0682403e3f0171d8118e407c5e0ca2901edf80d6fa05b76035ba81edd00d6e407b5e035a901e9d80d4ea1725e0352901e9380d49a1624c0351f01a8f40729a0494901ca28125040727a0493901c9a8124c40725a0492901c928124840b0ec0684e0341f01a0f00b05c0682c099a6016d980f69c1334202c3301a0f82404c05c6b05e3181edbc176dc05b6705db182ed880f69e1434302d3381e9980f4ca0ba4f02d2182e8fc2247c0ba3d01cb78125ac072ce0496301ca781250c0727e0493b01c9b8124cc0725e0492b01c9381248c0b0cc0683e02c170175bc0fadc0bd6d03e3701edb80b6d607b6303db1016d6c176a607a6f03d3701e97c0f4bc05a5b03d2c81e94c174a407a5103d1f81e8cc072de0796e024b580e59c092c60796201caf81256c072ae0495301c9f8124cc0725e0492b01c9381248c0f0dc0585603c17026d70134700503404da8026d000f8fc05c7a02e3b01f1781c8a406b7d035bd01edd80d6ea07a7e0353e8349780d4a407a4e0352682e9300d47c06a3d05d1e00e5340929203945024a080e4b40925203925024908221d80d09c0683e0341302809011ae407c7e0463d01f1d8118e406b7a03dbb01ad74114fc06a7a0453b01a9c80d4ba07a4e035268369300729a0494901ca28125040725a0492901c92812484110ec0684e0341f01edb80b6d405b6603da7014d080b4d405a6602c9f0164f40b25c0383d0241c80e0d40906205b5b045a981a97c0b4b605a5a02d2b8169580d47e06a3303caf8244fc102660592f01c2f81216c070ae0485301c1f8120cc0705e0482b01c1381208c0703e0481b01c0b81204c0f6dc07a6e044b702a5b40b27c0593d02c968221b8110c40537002db5822d8c0b6b608b5303d378229b80b4d606a6902d3382298c114c40a2610393001e97c114bc05a5b0452c81695c114a608a520312881e8fc084660796f044b70165ac0d2d205967044b18225880d2c20795f02cad8165680b2ae05956044a981e4fc112660386f044370121ac070ce048630443100e17c090b6038570242980e0fc090660382f0241580e09c090460381f0240d80e05c0902608c6b0463181edbc0f6dc07b6b03db381ed8c116c407b4f03da181a9bc0d4d606a6a0353381e9980d4c606a4f0352181a5bc0d2d60696a034b38225980d2c60694f034a180e1bc090d6038670243180e13c090860383f0241d80e0dc090660382f0241580e09c090460381f0240d80e05c090265046b20a3181edbc7c6dc3b36b1d1b501ed9c6c6cc33363149b101ed3c4e69c1c3430d1a101e9bc2a4d61026a03d3383c998184c607a4f0592180e5bc092d603967024b180e53c092860393f01c9e8124ec092720393701c9a8124cc092620392f0249580e49c09246030660101f0080bad66b753353a612fcf896e1c4aed92536211facc8cc072be0495b01cab81254c0727e0493301c978124ac0724e049234882fa1015cc607e5302f0081381207c0702e0003f 15 32767 6 63 11 2047 21 2097151
def cc_29_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc9d18e16fe7d7239c491d6e10abbd960dcbf0972324a749008c191412202401080010001f0435a240ac68604e109800e141420145028005000028000 0x7d6ff15b87d6d22daff3631ed6c9b591ed4c7b511e9acba6a1e99c7a661e98c7a571e9587a551e8fc7a330e5bc496b0e59c49630e57c395d1256c49590e55c39551254c49510e4fc49330e4bc492b0e49c49232219878561e0b89b5026d006a481e91180441edb45b661ed947a6e1e9b49a4e26908392d124a439251248458661e0f888261a0907c7e1f1f47c7c171d87c75171d08c721f17a44521edf45b761edd47b741e9d87a75f49788a521e9388a4df09306a3e0e53449490e51449410e4b449290e4944921161d888741e138783e160b8682c171ac5c6316dbc7b6d16d9c5b6516d8c7b4f22d0c5a67169985a651693c9a4e1690c5a42168fc6a3e0e5bc496b0e59c49630e53c49430e4fc493b0e4dc49330e4bc392d124ac49290e49c39251248c49211716c5b5b16d4ccb4b32d0c5a5f1696c5a531e93c7a3f1e8cc395f1256c39571254c394f32538494b0e51c494332508393f124cc392f124ac39271248c5b5b16d5c5b531697c5a5b1694c7a3f1e8dc7a330e57c495b0e55c49530e4fc493b0e4dc49330e4bc492b0e49c49231717caa5b2a94c5a4b1690c795f1653c594b1650c792f1e48c385f1216c38571214c384f1212c38471210c382f1208c381f1206c38171204c5d6f175b85d6d171bb946c16db85b6b16da45b6316d889b61e0d805b5b16d4c5a6f169b87a6d1697c5a5b1694c7a3f1e8cc396f165b8396d0e5b0496b125a439670e594496316588496112580395f1256c39571254c393f124cc392f124ac39271248c586edc1b09b5016d007c7c1f1d07b7416930594c164f07c7e1f1f47c7c231e87c761f1d47c741f17a34521edf4bb7a1edd87b751edd07a7e1e9f7525e749487a4e229345a4c1a8f8ba3d2e8f0394d12524394512504392d124a43925124848876181d0784e22130783ed0098a02422d207b44269707a4cc8110882426942d02426932c02426d72127cbc9908a4c124a03924ac0d08824b0550693c1206038141edb45b6a16d987b651e9b45a3e1e5b8796db453ab142164f8593d164f0381d120643815120448c6bc518c7b6f1edb48b6b2eda87b672ed987b651ed3c8b431e9bc7a6e1e9b7024f2693ae243269088a3f168f8ba3d0e5bc496b0e59c49630e53c49430e4fc493b0e4dc49330e4bc392d124ac49290e49c39251248c492122198883ea809870241f5b87d6d1e9b47a651e9745a591e9545a510e57449590e55449511edbe836e1edac5b6a1ed9c5b661ed8c7b621ed347a6f1e9ac7a671e98c7a371e8d87a350e5bc496b0e59c49630e4fc393d124ec49390e4dc3935124cc49310e4bc492b0e49c49231e0d87c5c1f1507b541e952605426d72227c169d09a3826d72127c229d05a38140d2237884dc05b641e9908864 15 32767 6 63 11 2047 18 262143
def cc_29_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x83e77a276faa6a165f6b55a753884c1e42a6410632f9282b278224cb1c231b821b02198618841745174014ca1385130212821106110011000cd101ec01420005 0x2eb786d6e0dada231b845b705b6b116c622d882dad88b53114de229b8453688a5f114bc1696c352988a521147e1a8cc1cb78896e092d60e59c24b188962072be1256c1cab849530727e124cc1c978492b0724e1248c44370885e0f04c1b5bc36b706d6d116d622d8c45ad88b59116a626d44353588a6a0d4d22299c453306a630d4c22295c452b05a551147e1a8cc1cb78496b072ce1258c1caf8395d092b6125641cab83955092a6125441c9f849330725e124ac1c93849230b8d61718c2db785b670b6c61ad3c35a185a670b4cc169942d2789a4e0b486169082d1f86a3e0b47a0e5bc24b583967092c60e53c24a18393f092760e4dc24998392f0725a124ac2c9504929092500e49c2c9303925072481248c24908586e0d06c160982dad85b570b6a61697c2d2d85a531147e1a8ec451b86a33072be1256c1cab849530727e124ec1c9b849330725e124ac1c93849230bade175b82eb685b6e0b6d616da42db185b62136c36cd802dad85b530b4de1e9b42d2f85a5b0b4b21694c352888a3f0d4660e5bc1cb68496b092d20e59c1cb284963092c20e57c24ad83957092a60e4fc24998392f092560e49c24918586e6e0d816178441308c6b118c61adbc35b586b6a0d6ce22d9835a786b430d4de229b8353686a4f1349c1a90c352106a3f0d47c1a8f41cb78496b072ce1258c1ca7849430727e124ec1c9b849330725e0e4b42495849290724e0e4942491849210d04c1c09046b709d6d0d4b21a8c41cae84959072aa125444db7d836e116d616da845b385b66136c626d8835a688a6f0d4d62299c353186a41072de125ac1cb3849630727e0e4f4249d849390726e0e4d42499849310725e124ac1c9384923118c41adbc35b586b670d6c61a9bc453706a6b0b4d41a99c2d3306a630d4c41a934351f86a3e0d47a0e5bc24b583967092c60e4fc249d83937092660e4bc1c968492b0d254124a42494039270d24c0e4941c9204923092421a0986dbe06a38154682e590349c0a934116d622d8c5dadd5353114de1a9ac453508a67114cc1a98c452f87a5d0d4b622968452b8ba560f4aa1a94c451f86a33112de225b434b58596a112ce1659844b286963112be1e57434ad8595a112ae2e55844aab71540d2a6224fc34998386f090d60e19c24318385f090b60e15c24298383f090660e0bc241583827090460e07c240d8381709026231af023188b6f0d6d77cda845b3de3660d6c62ad3c35a188a6fba4dc1a9aee13508a67b44cc1a98ec9310aa4fae49c1a90eb1210396f092d60e59c24b18394f092860e4fc249d83937092660e4bc1c968492b092520e49c1c928492309243501b8101b020260b49822130463105b6a0b6cc1e9b82d1f0392d092520e4942490858661107c235c8462e88b7e0b6f416dd845b905b4e0f69a16d3045a552349a269022d183da287b440b68422d042da005a7a0b4ec1e934352487a450d4820e53424a483945092820e4f4249c8393509262161d8441f0882e0b4a01e9104d260682c0b4cc1a8f81c96849290724a124842e281e34c07298125004da809b4c136801e912382208b6e116c41699a511f06a3d0727a0e4d444330683e0d05c1ad304d2807a3c13461180d04d2006a3013280224804d2808a4013478268c2389c46134804dcc8989312089a401347c1a8e44d1906a310d4602e5a85cb34413e0d2730c4c834988382d0704a235e8462ebf37e0b6f416dd989b925351136a026d383da687b4c9e69538d2669a44c3460f68a1ed104da11d341136802e9e85d3b08a510f49b2c9283524c92489048c1e9143d2206a410729a125241ca2849410727a124e41c9a84931110ed1411a10220883e1105c26d60352c09c68136d0228e03d1a40034 16 65535 6 63 11 2047 19 524287
def cc_29_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xe785c91b8636766ce819816e1456d5a5a11bc2301c447850f09060e141c0818903020213fc27f80ed498b4296052809834f2f94e627884d084750023 0x8c6808c6407d6c06d6806d6407d6006a5807a5407b6c06b6806b6407b6006a3807a347967e0ae7d7e4727d37e05b7a05b767c37207b6e0ab6d07b6c08b6a09b6908b6808b660db6508b6407b6209b6107b600ba7a0aa790aa760aa710aa660aa6507a3d06a3907a3506a310396d0496903965049610394d0393d04939039350493109a4c06a480da4406a407a0240bd720bc7e05c7a05c760bc720bb7e0ab7d0ab750bb7207b4d06b4907b4506b410aa760aa750ba5d09a5c09a4e0ba4d09a4c0ba4a05a4905a480da460ba450da4409a4205a4105a407923e0ba3d0395d0394d0494903945049410392d0492903925049210bc620ec520bb6e05b6a05b660bb620eb5e0cb5a0cb560eb5207a3d06a3907a3506a310e95e0e9520394d0393d0493903935049310ab6a0bb5205a6a0ba5e05a5a05a560ba520792d0692907925069210383d0382d0482903825048210ae7e0be7d0ad7e7757c0ac7209c700bc620ab7e0db7d0db7c05b7a09b7905b7805b760ab7505b740ab7209b7109b700bb6e05b6a05b660bb620aa7e0aa7d0aa6e0aa690ba620aa6107a3d06a3907a3506a310a97e0397d0397c04979039750a97204971049700394d0393d0493903935049310a87e7607c09a5c0da546d02406b6807b6407a6c06a6807a6406a606c02406b4807b4407a4c06a4807a4406a406b0240da4409a5c6f024069486f144069400b93c06a5807a5406a3807a346d4626c36e05b6a05b666b3620ba6a0ba6607a3d06a3907a3506a316a141069310384d0383d048390383504831745727347e05c7a05c76724720ab7d0bb7a0bb760ab7507b4d06b4907b4506b410aa7e0aa7d09a4e7124d09a4c0da4a06a4906a480da46702450da4409a4206a4106a400ba3e0ba3d0395d0394d0494903945049410392d0492903925049216e0266902408c6206b6f06b6b06b6706b6306a6f08a6e06a6b05a6a06a6705a6606a6306a6206a3f06a3e06a3d0396f0496b03967049630393f0493b03937049330392f0392d0492b049290392703925049230492107b6e07b6d07a6d07a6507a3d05a3907a3505a310393d0493903935049316603607c6f07c6e07c6b05c6a07c6705c6607c636546207a6f07a6b07a6707a6307a4f07a4e07a4d0396f0496b03967049630394f0394d0494b04949039470394504943049410392f0492b0392704923834620db6f8236e09b6b8136a0db678036609b637f3627b26f7826b752676826309a3f2723d0da3b672390da376423509a33562310396f0496b03967049630394d0393f0393d0493b04939039370393504933049310392f0492b039270492306b4c08a5009a3c08a3005c5006b4c08d7a08c5d08b7a08b7606b5107b4d08b4a06b4906b486234607b450ab4406b4108a7e05a7a05a7608a7206a5108a5009a4e08a4d09a4c08a4a06a4906a486124608a450aa4408a4206a4106a400394d0494903945049410392d0492903925049210887e088360882605c6b08c6306b6f08b6e06b6d05b6706b6506b6306b6206b4f06b4305a6708a6606a6506a4f05a4306a3f06a3d0396f0496b03967049630394f049430393f0493b03937049330392f0492b03927049230886e0683606826 15 32767 6 63 11 2047 20 1048575
def cc_29_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xb462b3c2b3c0b303b300b108adcda523a500a404a400a18a99228ee987dc801f77e16e6663ea61895fc755a94d224ac94262376c2c2d21aa19df106608600021 0xbc69a146108b7a08b7608b6d08b6a06b6906b680bb6608b650bb6408a7e08a7d0aa7c0aa6e08a6d07a6ca024e08a4208a3e08a3d0396d0496903965049610392d04929039250492108876088660683e088269f02407d6c9c0540ad7c07d6c9c0540ad6e0ad6d06a590395d0495903955049519a05605a6a0aa6905a660aa6105a5a07a5905a5805a5607a510795d079550385d038559d37e05b7a05b760ab729b36e0ab6d9936c0ab6a07b6907b680bb660ab650bb640ab6207b6107b6008b4d07a6d06a6907a6506a6108a410396d0496903965049610393d04939039350493108876088660a836980340882e9657c06d6c088640885408d6e9456d07a550395d04959039550495108866088560682e08c7207b6d06b6907b6506b6108b4d08a7e05a7a05a7608a729526e08a6d9326c08a6a06a6906a680ba6608a650ba6408a6206a6106a6008a4d0396d0496903965049610392d04929039250492108876088660683e0bb6bb13630bb5bb0359ad3537f351ab26f0ba6b0ba67a9263a425f3e25d0ba5ba32590ba57a22559e253592519723f922330396f0496b03967049630395f0395d0495b04959039570395504953049510393f049330392f0492b039270492385066850565402e05c7a05c7805c6a05b4d08a7d05a7905a7508a7108a4108a3d08a3908a3508a310597e0397d1097c04979039750597204971871700393d0493903935049310587e0586e0882605c6a05b4d08a6f05a6b05a6708a6308a4109a3f07a3d08a3b06a3909a3707a3508a3306a310396f0496b03967049630393f0393d0493b04939039370393504933049310392f0492b039270492305c7a05c7805c6a05b7e0db7d0db7c05b4d08a7d05a7905a7508a7108a6d05a6508a4108a3d08a3908a3508a310597e0397d0397c04979039750597204971049700393d0493903935049310587e0586e0882607d6f06d6e05b6b08b6307b5b08b5907b5307b5105a6b05a6a05a6705a6607a6305a5705a5605a5507a3f07a3e07a3308a320396f0496b03967049630395f0395d0495b04959039570395504953049510393f049330392f0492b039270492305c6b08c6306b6f05b6b05b6a05b6705b6606b4f8a34e06b4306b4206a6f07a6e06a4f09a4e06a4306a4205a3f05a3e05a3d0396f0496b03967049630394f049430393f0493b03937049330392f0392d0492b04929039270392504923049210886e06836068260702407d6e05a5908a310395d0495903955049510886e0782605b6a05b6606b4d0aa3606a350886e0682608b7e0ab7d8b37c05b7a07b7905b7805b7608b7505b7408b7207b7107b7008b6e05b6a05b6608b6208b4d08a7e07a7d07a7c06a7907a7508a7206a718a27008a410897e0397d0397c04979039750897204971049700393d0493903935049310887e0886e0782603c6f04c6e03c6d04c6c03c5f05a6b05a6905a6310a6105a5b05a5303a4b03a430596f0896d0596b05969059670596505963089610595f0595b05957059530394f0394b03947039430892f089230586e0585e0881605c6a05b4d08a4108a3d08a3908a3508a310494d0393d05b6b05b6905b638736105b5b05b5305a6f08a6d05a6b05a6905a6705a6505a6308a6105a5f05a5b05a5705a5308a3f08a330396f0396e0396d0396c0395f0493f049330492f0492b04927049230586e0585e0882605a6b05a6305a5b05a530ba4b0ba430596f0596b059690596705963089610595f0595b05957059530894f0894d0894b0894708945089430892f089230386f0586e0486b0386704863058620385f0485b03857048530384f0484b03847048430382f048230381f0481b038170481305b6b81369903638f36105b5b8e35308a6f8d26d05a6b5c26905a673626508a638c26108a5f05a5b05a5708a538923f08a330396f8816e0396d0396c0496b049690396703965049638616204961049600395f0495b03957049530393f049330392f0492b03927049238506e8505e0302609c6f09c6d09c6b05c6a09c6705c6609c6509b4f05b4d7e26f0ba6b0ba677426309a4f09a4b08a4909a4709a4308a4109a3f09a3b09a3709a330396f0496b03967049630394f0494b03947049430393f0393d0493b0393703935049330392f0492b03927049230983609d6f09d6e09d6d7d26f0ba6b0ba67732630da5f07a5d0da5b06a590da5707a550da5306a510396f0496b03967049630395f0395d0495b04959039570395504953049510392f0492b039270492305c6205b6705b6605b6505b4d05a6f05a6b05a6705a6305a3f05a3d05a3b06a3905a3707a3505a3305a310396f0496b03967049630393f0393d0493b0593a04939049380393705936039350393404933049310392f0492b03927049230583605d6f05d6e05d6d05b5205a6f07a6d05a6b05a6905a6705a6505a6306a6105a5f05a5b05a5705a530396f0396d0496b04969039670396504963049610395f0495b03957049530392f0492b039270492309b6f0db6e09b6d09b4d7c26f0ba6b0ba677226309a3f07a3d09a3b06a3909a3707a3509a3306a310396f0496b03967049630393f0393d0493b04939039370393504933049310392f0492b039270492309836 16 65535 6 63 11 2047 20 1048575
def cc_29_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f9b8c4d87157bed71e86b9968cb67c46646634c5b2150e95081499c421e41433f8738db38c02f272e04256325402387224521c219231024062804c504420011 0x8c5f06a5f06a5b06a5706a4b0395f0495b03957049530394f0494b0f94a039470f946049430392f0492b03927049230885f088570f84f0f8470682f068270481f0381708a6e06a3e0392d0492903925049210886e088660683e068360682e0481e0381606a5f06a5b06a570895f08957089530692f06927069230385f0485b03857048530382f0482b03827048230381f0481b038170481306b6f06b6b06b6706a6f08a6e06a6d06a55be25406a4d06a3f06a3e06a3d0396f0496b03967049630393f0493b03937049330392f0392d0492b0692a04929049280392706926039250392404923049210886f088670683f068370682f0682d0682a0682706826bd025bc0240481f0381707c6f08c6e07c6b07c6707c6307c6206b6f06b6b06b6706b6306a6f06a6b06a6706a630396f0496b03967049630394f0494b03947049430393f0493b03937049330392f0492b03927049230886f088670784f078470683f068370682f068270481f0381708d7206c5d08b7e08b7a08b7608b7208a7e06a7a08a7606a7206a5d0393d0493903935049310392d049290392504921088760684e0683e0682e0682c0481e08b4a09b4605a6a05a6609a4a09a4608866098460683e0682e0481e08a789427005a64088649437c08b7406a4c05a3c088740682408a6e9426d06a3e08a3d0392d049290392504921088660683e0882606824b846208b6f06b6b08b6706b63b726f9326e08a6b05a6a08a6705a66b6263b52620396f0496b03967049630393f0493b03937049330392f0392d0492b0492903927039250492304921088660683e0682e0481ec346208b6f06b6b08b6706b63ba34d08a6fc226e06a6bc126a08a67bf26606a63bb262ba24d0396f0496b03967049630393f0493b03937049330392f0392d0492b04929039270392504923049219206f088670683f0b0370682f5602db9027b40250481f0381709c6805c7a0bc6a09c6805b4dac27d0ba753f26d08a690ba6508a6108a410aa3d08a390aa3508a310396d0496903965049610393d0493903935049310587605866b2036ae0340882e09c6209b4d0ba6f0ba6b0ba670ba6309a3f07a3d09a3b06a3909a3707a3509a3306a310396f0496b03967049630393f0393d0493b04939039370393504933049310392f0492b039270492309c680da7c0ba4c0bb5a4015d0b95506929069210385d038550bc6a09c680bb7e0db7d0db7c0bb4da626d0ba690ba65a12610aa3d08a390aa3508a310396d0496903965049610393d0493903935049310b8760b866af036ae0345502e08d7e08d7d08d6e06d6d06d6c08b79ac3710bb697c36108b590ab5105a7a08a7905a7608a7108a6a06a6908a680aa6607a6507a6406a6105a5605a550397d039750396d0496903965049610395d049590395504951058760586608856088540882e0ab6c09b680bb6407b600bc697246108b7d05b7a05b7608b7507b6d08b6a06b6906b680bb6607b650bb6408a7e08a7d0aa6e07a6d07a6caa24e08a4205a3e05a3d0396d0496903965049610392d04929039250492105876058660683e088269f0240bb6a0ab6607b650ba3d088660883ea802609c6806b6808a3807a344003409c6006b600bd7e0ad7da757c08d6e08d6d06d6c0bb69a6361a53590ab510ba7a0aa760ba6a08a690ba680aa6607a6507a6408a610aa560aa550396d0496903965049610395d04959039550495108876088660886408856088540882e08c6b08c6306b6f08b6e06b6706b6306b6206b4f06b4306a6705a6606a4f09a4e06a4306a4206a3f06a3e06a3d0396f0496b03967049630394f049430393f0493b03937049330392f0392d0492b049290392703925049230492107d6f05d6d07b6b07b6907b6309b6108b5b0bb5307a6f07a6e07a6d07a5f07a5e07a5b07a530ba5207a3f07a330396f0396d0496b04969039670396504963049610395f0495b03957049530393f049330392f0492b03927049230786e3706c088560782e06b480ab4409a5c07a4c6b02409c6007b600bb596b35108a6a08a6608a5d08a5a06a5906a580ba5608a550ba540895d0592e0385d048590385504851 16 65535 6 63 11 2047 20 1048575
def cc_29_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xbbc0bb81bb80b88cb0dfa3b59c1e9b829b41980d8ee5881b82d5776e701d672464c95ba5590a51204e8a4e804e024a4f429f3aa030a822791964102509d90027 0x1e951be6d4de3666e126b745b8562c4dc14d0349f01a4c80703a0481901c0a812044116b6e93530452f81a96dd04b408a577392b31c8fc0d466e515f044ab8a854dc027edb1330349782849c0d2460385f0242d80e15c090a60383f0241980e0bc09056038270241180e07c0903603817024098231ae148c608b6f821b681adadfc6d408b67841b3418d958c69e06b4304537c149ba084db0224f8012701a90d7648406a3f7f91f3f88f4072de0496b01cb381258c0729e0494301c9f8124ec0726e0493301c9780e4b4092560492901c9380e49409246049215483782219cd009e0683f0601b81a0bcb205afc02a7c813bd0099dc04ada0240240f80e05c0fcfc07e7d03dbd01ede40f6f008b7603db901edc40f6e008b6603db2816d900f69a08b4c03d3e81e9d40d4d207a4101cb68125a4072ca0496101c9e8124e40726a049310543682a1940f07a0a835056be268191340b807d6e03d2e8169640f4aa05a5101cae812564072aa049514e0372681780f04c0481e03eb781f5b80fada07a6f03d368229ac0f4ce07a650452d816964114620396f024b580e59c092c60395f01cae81256c092b20395701caa81254c092a20392f0249580e49c092469d06f04433b5c17d320bad60576a82a8220bc0f04e0481f01c0b81715c0b4be05a5b02d2981e91c072be0495b01cab81254c0729e0494b064a500e51c1928c0494301c978124ac0724e0492302c2f81615c1509e0a84703c1781e09c0903e0381702d2f81696c0b4ae0595f02cad81654c0f25e0792b03c9380e17c090b6038570242980e0bc09056038270241180e07c090360381702409816d9c0b6cc05b6502daab4cd500b69ac034c02d378169ac0b4c605a3702d1b01e8d4072de0496b01cb381258c0727e0393d0249d8164e8092720493801c9b8164d80726a03934024998124c40725e0492b01c9381248c0b0de0586702c1f8160f40b0740583702c1b02a0d5a40680782f03c1381207c0702e07e7e03f3e822df80f6face37c045b7016da80f6d205b6803db101ed840f6c007b4d0353881e9b40f4ca07a4101cbe8125e4072ea0497101c9e8124e40726a049310543e8221d40f07a0a83502eb78175b80bada05a630353081697c0f4ba05a5702d2a81694c072de0396d024b58125a4072ce03965024b1812584072be0495b01cab81254c0725e0492b01c9381248c0b0de0b86d02c338161940b0be058570441781e09c0903e0381703d328169640f4620395d024ac80e554092a20a85d0542a81edbd9c6dc07b6d03da681e9ac0f4ce07a6303d2081e8dc0f46c07a3501cb78125ac072ce0496301c9f80e4f4092760493901c9b80e4d4092660493101c978124ac0724e049230543782219c0f07e0783d03c1b82a0d40f05e078270240f80e05c0f8c406a6d0353281a8c40729a0494901ca28125041509a0a8450463f0171e80f8e406c5d03dbf01adf40d6ea06b72035a881e9d80d4ea07a4603522b309100d47c06a3d01ca68125240728a049410249c8124c40725a0492901c928124840f09a0a8450341e81e0d40d05a0a82502e3501a9b40d4ca06a3101ca68125240728a049410542682a114070980484002db5016d980f6c406b4d0353501e9980d4820793d6489cb204d40d2420383d0241c80e0d40906205c7a02e3b01f1c80d8ba06b7d035bd01edd80d6ea06b5103d3f01a9f40f48c06a456512201a8f80d47a0394d024a480e514092820392d0249480e494092420784d0542281a0b40d0540682605412b1c090156de9936e055b5816da8156ce05b66055b182ad880f4de0aa6b03d3382a98c072de0496b01cb381258c0727e0393d0249d8124e40726e03935024998124c40725e0492b01c9381248d300dc0783e03c1300e059b06ded436e03db5b44da9a06cecf36603db1b34d897469a07a6f6593581e99d8c4c6ba24101cb78125ac072ce0496301c9f80e4f4092760493901c9b80e4d4092660493101c978124ac0724e049234b837a2419c0f07e2703d0541bb140d41505e078270240f80e05c116de06b6b045b381ad8c1169e07b4d035a5822d281168e09b4603da281ad0c114de08a6d035358169a8114ce05a660453281a98c1149e07a4d035258169281148e09a4604522b009100d4860396f024b580e59c092c60394f024a580e51c092860393f0249d80e4dc092660392f0249580e49c092460886f0443382613c1308e0683f0441b81a0bc1105a088275c01281207c0702e06d6f036b701b5b40d4d606a690453381a98c0d4c208a5702d2a80e5bc092d603967024b180e57c072ba0495b024ac80e55c072aa04953024a880e4bc0925603927024918221bc110ce0885f4982e82215c110aa0682f0441381207c0702e05c6202db7816d9c0b6c605a6702d330169940b49a05a3f0351f0168f4072de0496b01cb381258c0727e0493b01c9b8124cc0725e0392d024958124a40724e03925024918124840b0de058670341f81a0dc0b05e0582d02c1382e0940903e0381702dad81697c0b4b605a5303d1f80e57c092b603957024a980e4fc09276039370249980e4bc09256039270249181617c0b0ae0983f04c1b81a0bc0f04e0481f01c0b8175bc0badc05d6d02db1300d800b6a405a6f03d3681697c0b4b605a5902d2981a944072de0396d024b58125a4072ce03965024b1812584072be0495b01cab81254c0725e0492b01c9381248c0b0de0b86d02c338161940b0be058570341782209c0903e03817 16 65535 6 63 11 2047 21 2097151
def cc_29_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xae51522a534ca019305058606140428080f23d7da2f805a14b3056212b8341d6820500120003f04675c94e89a4130014482800482090012000090000 0x5c6b05c6305b6705b6605b6505b4f05b4305a6f05a6e06a6d06a4f06a430396f0496b03967049630394f049430393f0493b03937049330392f0492b03927049230586f058670b84f0583f058370682f0682d0682a06827068260b825e80240481f0381708c6207b6206b4d06a4105a310394d0393d04939039350493108c6b08c6306b6f06b6d06b6b06b6a06b6708b6606b6506b4f06b4306a6f08a6e06a6d06a4ffd24e06a4306a4206a3f06a3e06a3d0396f0496b03967049630394f049430393f0493b03937049330392f0392d0492b0492903927039250492304921068260702409b5c09a50f104406c7d06c7a08c7606c7507b7e7135efb35205b4e08a7e06a7dfa25e06a5206a4e06a4d0ba4c0393d0493903935049310392d0492903925049210887e088766e05e0684e068460683e0682e0682c0481e038166f144e213cf625cdf24c08c6207b6206b4d06a6d06a6a08a6606a6506a4105a31f61410384d0383d04839038350483108c6b08c6306b6f06b6d06b6b06b6a06b6708b6606b6506b4f06b4308a6f08a6708a63f824ff724306a3f06a3706a330696f0896e0696d0694ff514e06943069420693f0693e0693de813c0386f0486b03867048630384f048430383f0483b03837048330382f0482b03827048230381f0381d0481b048190381703815048130481106b480ab4409a5c07a4c0da480aa4409a406d05c6b04cf304406a3009a50f104409b5c6a05c0682c08c6bf246308b6f06b6b0bb6a08b670bb660ab4f06b430aa6f07a6ef024f09a4eef24309a4206a3f05a3e0396f0496b03967049630394f049430393f0493b03937049330392f0392d0492b04929039270392504923049219f06e088666904e0683e0a0360682e0481e0381606a3c05a5a07a310383c0483005c6a05b4d08a6d05a6a05a6608a6506a4107a3d08a3a06a3906a38ed23607a35ec234e414d0793deb139ea1352b1310383d04839038350483105b5b05b5305a5705a5605a5505a3f05a330595f0595705953e213fdf1330592f0592b059270385f0485b03857048530383f048330382f0482b03827048230381f0481b038170481305c5f05c5e05c5d05b5e05a5e05a5b05a5305a5205a4b05a430595f0595e0595705953059520594f0594705943e112fde1230385f0585e0485b0385704853058520384f0484b03847048430382f048230381f0481b038170481308d6e07d6de635907b5105a6a05a6607a5607a550ba540596607961059560592e069220385d04859038550485105a5807a54e4462e336e05b6a05b6607b62dc34de226ae126607a3d06a3907a3505a31dc1410384d0383d048390383504831 15 32767 6 63 11 2047 20 1048575
def cc_29_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xdecaed83f4b43979cc4ce5a8feab534d90a3474e0765537250b8ec7c485e1322f0336820338118f1ac6825993a9a651a6680993458148b47f4a3e8217500a8242f4a002f 0x2e2f81715c0b8a60795f03cab81e54c0b29e0594b02ca180e17c090b6038570242980e13c09096038470242180e07c09036038170240982ada8156c405b5a02da90169680b47a0793d03c9881e4b40707a0483101c168120a40704a0482102e2f81715c0b8a60aa570552981692c0b48e05a4303caf81e55c0f2a60594f02ca581650c0f25e0792703c9180e17c090b6038570242980e13c09096038470242180e0bc09056038270241180e07c09036038170240980f17c078ae03c5302daf816d5c0b6a603b4f01da580ed1c076860a95b054a980e52c072860593b02c9981e17c0f0ae0785301c2780e12c0708e0384302c1f8160ec0b0660781f03c0981717c0b8ae05c530552d82a94c0b49605a4303caf81e55c0f2a60594f02ca581650c0f25e0792301c2f81215c090a60384f0242581211c090860482f0241180e07c0903604817024098171bc0b8dc05c6d02e2f81715c0b8a605b6e8f9b60169ba3c4d805a6b02d3481698c0b4c51d2618e13002a96c154a605a4b02d218165bc0b2dc0796d03caf81e5780f2ae07953044a901653c0b29c0594b02ca481650c0b2840794103c9781e48c070de0586e01c36c6c1b0090d60486901c3380e194090c60586202430c68180070be0485b01c2b81214c0709e0484b01c2381210c0705e0482301c0f81206c0702e0481302eb78175b4156d609b69055b1826d840b6b60bb5303d3781e9b40f4be05a5b0452981e8fc114660396f01cb68125ac092d20396701cb281258c092c20395f024ad80e55c092a60393f0249980e4bc092560392702491816198170bc058563b01f0220b80f04c0481e01c0b02ada8176a40ba5e02d2d016958174a40aa3d03c9681a4a40f24a0692101c1e80e0b409052038250241082ed880b6b40ba6e0553302e9880b47a0893103c9681a4a40d2420382d0241480e0940904205c5f02e2b82f14c154b71725302d25c5890c0f2be07957044a981e53c0b2960894303c9782248c070be0485b01c2b81214c0709e0484b01c2381210c0705e0482301c0f81206c0702e0481302e2d816d6c0b6a60cb4b065a181697c0b4b605a5303d2781e8fc0f4660395f024ad80e55c092a60394f064a701252c0728e04943064a100e4fc092660392f0249580e49c0924605a5f02d2d81694c072be0495b01cab81254c0725e0492b01c9381248c0b8d405c6202db5016d340b4dc05a6203d2681e9040f47a0394d024a080e4f4092720393502498816d6c0b6ae05b5302d2f8169780b4b605a5302d2901e8fc0f46e07a3301caf81256c072ae0495301c9f8124ec0726e0493301c978124ac0724e0492302dad816d4c0b4be05a5b02d2981e8fc0f4660395f024ad81255c092a60493f0249980e4bc0925604927024918175bc0badc05d6d02e374511b00b6dd1336c02db5816da40b6c605b62891b0c44d800b6b605b5302d378169b80f4da05a5f02d2f01696c0b4b205a5302d2901e9440f47e07a3301cb78165b8072da1296c024b58125a4072ce03965024b1816588092c31016001caf81256c072ae0495301c9f8124cc0725e0492b01c9381248c0b0dc3706c02eb7ca55b9feadb3d46e9ca364dcdb80b6d6d13699a9b1cccd8a626c32f36002dadcacd4c0f4df2a26e8293681e97e544bc05a5b9492c82294e104a50625103d1f8228cc072df2516e01cb680e5b0092d60496901cb380e594092c720162024b0812580072be0495b01cab81254c0727e0493301c978124ac0724e0492305437c641ba300db1506c02c338d81961e0c40b85f02c2b9d40fc1105e5e02d03c1383c0940903e03817035a60269700f478ed02402db501ed040f4dc07a6d03d1f0228f40725a03925044168220a81104c0a8257601202a931e604805d7a02e2e822df40b6f405b76045ba81ad440f69a08b4a035a481ad221a68c07b45861a20229f8114fa08a5d04d2e0269380f49a07a4c02d1f0168f40729a0494901ca28125040725a0492901c92812484e80ba7204d858228220b4110540882679012ba40900b8be05c530452d82294c0b49605a4301caf81256c072ae0495301ca781252c0728e0494301c9781248c110be0885e0442b8221480b09e0584705c1781207c0702e05d6f02eb70175b40b8dc05b6e02db5816d8c0b6c405b5b02da98169bc0b4dc08a6d8493601697c0b4bc07a5d0451f81a8cc072de0596e024b580e59c092c60596201caf81256c072ae0495301c9f8124cc0725e0492b01c9381248c0b0de0586e02c338161880b0be0585705c1f81a0bc1105a0882a044138220981704ae70240240f80e05c116b608b530352f81694c0d47e06a3301caf81256c072ae0495301c9f8124cc0725e0492b01c9381248c110be0885e0442b8221481507e0682f0341381207c0702e07d6e03e370171ac0f8c607c62035b781edb80d6da06b4f035a181a9bc0f4dc06a6d8393601a93c0d48605a3f02d1f0168f4072de0796e024b580e59c092c60796201ca781250c0727e0493b01c9b8124cc0725e0492b01c9381248c0f0de0786e02c3381e1881509e0683f0341b81a0bc0d054068270341301207c0702e05b6b045b181ed6c116b207b5303da88169ac0b4d406a6902d338169980b4ae05a5602d2a81e8fc0d4660396f024b580e59c092c60395f01cae81256c092b20395701caa81254c092a20393f0249980e4bc0925603927024918221bc0b0ce0785f03c2e81e15c110aa0a83f0341781e09c0903e0381703e3581f18c0d6ce07b66035b281ad3c0d68606a4f0352181a8fc0d47c06a3d01cb78125ac072ce0496301ca781250c0727e0493b01c9b8124cc0725e0492b01c9381248c0f0de078670542781a0fc0d06e0682f0341501a09c0d04c0481f01c0b81ad01e204808d7203e3901b1740d6fa06b7a045bb01add40d6a205b410453f01a9f40d4a206a500351f01a8f4072ba0394d024a480e514092820392d0249480e494092427104d8182281a0b40d054fd028034133e8095ea04809c62055b101a8c40729a0393d0249c80e4d4092620983e04e31026d8c0f6c406b4d0453781a9ac114ce06a41035198168c4072de0496b01cb381258c0729a0393f01c9e8124ec092720393701c9a8124cc092620392f0249580e49c09246aa06f044338260fc1307a098378081a81a0bc1a04e0481f01c0b8171ac0b8c605b6f02db701adb40b6ce05b65035a781ad0c0b4ce05a6602d3281693c1349c05a4302d2100e5bc092d603967024b180e53c092860393f0249d80e4dc092660392f01c968124ac092520392701c9281248c092420586f02c3382e13c0d07e0683d0341b82e0d40b05e0582d02c1382e0940903e03817 17 131071 7 127 11 2047 21 2097151
def cc_29_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x808d1dbcd74455bfa36bc859d2463e6d75355ae4d55ac5089d22bf4782509a940c34f49d3b044eb0238e3ccd2d2dcb0a12c2448088911ea705dba1368045110fa34309c04ee80027 0x2e35d2518c116df4836ea39b6816d9e526ca06b637f1b132cd3c0d68605a67a29334a49968849f4224e02d21b049080d47f4023e7f11e80e5bc092d603967024b180e53c092860393f0249d80e4dc092660392f01c968124ac092520392701c9281248c092420b86f02c339e013c0d07e5f03d0a81b8400d40b05e5c02d05c13cfc0940903e0381702eb78175b80bada05c5b02db74e0db00b6d605b6902db1816d8a6c6c33436002dad816d4c196960cb4302d378169b80f4da05a5f02d2f01696c0b4b205a5302d2901e9440f49e07a4e03d1f81e8cc072de0596e01cb6ca05b0092d60496901cb380e594092c605962024b0c90580072be0495b01cab81254c0729e0c94e024a580e51c092860c94201c9f8124cc0725e0492b01c9381248c0b0de0586e05436c7c1b00b0ce0586502c314501800b0be058570542782a11c1507e0782f0441681e09c0f04a0481f01c0b8171a8198b40cb6e02db5016d98196c40cb4d0452081e8f40d47207a3503518832578192a40393d0249c80e4d4092620e84d0741e83a0d40b8b603b5f01dad80ed5c076a603b4f025a700ed340b4b60ca530652583290c0747603a3303caf81656c112a60794f01c9f80e4ec0726e0393303c9782248c170be058570642783a1341908e0c84501c1f80e0dc1d05e0881f03c0b81716c0b6b60cb53065a5832d0c0f4be05a5b0452981e93c0f47e08a33024af81256c092ae0495301ca780e5380729a0493f024998124bc09256049270249182e17c0b0ae0c84f0642383a0fc1105e078270240f81205c0b8b605b5b971a9832d2e7868607a5f02d2d82294c0f49e07a3f0451980e57c092b603957024a980e53e7629c0494b01ca381250e742840393f0249980e4bc09256039270249182e17c0b0ae0e84f064239dc0fc1105e078270240f80e05c0b6b605a5f02d2d81694c0f47e0395f024ad80e55c092a60393f0649f0124ec0726e049330649900e4bc09256039270249181617c0b0ae0a83f0541b81e0bc0f04e0481f01c0b8175bc0badc05d6d02e373011b00b6dd3836c02d378169b80f4da05a5f02d2f01696c0b4b205a5302d2901e944072de0596e01cb6c9c5b0092d60496901cb380e594092c605962024b0c8c580072be0495b01cab81254c0725e0492b01c9381248c0b0de0586e05436c781b00b0ce0586502c3144c1800b0be0585703c178220b40f04e078250240f80e05c0b8d405c620662d016da80b69a07a4d03d2081e8f4192bc0c95201ca68125040727a0493901c9a8124c41509a0a83d0541a8179f80bcfa05d7e9b2be0171e80b8f005c6a02e31016da80b69a05a7e03d3e8169b80b4d205a6203d3081e9340f48207a3d02cbf00e5f4212f80497901cba8165c8092e32217001ca68125040727a0493901c9a8124c40b0fc0a87d8e83e0161d40b0e5120700542682a0f41506a0882d03c1281716c0b6b605b5702da981697c0b4b605a5303d2781e8fc0f46e07a3301caf81256c072ae0495301ca78325380929603947024a18325080727e0493b01c9b8124cc0725e0492b01c9381248c0b0be058570542782a11c1507e0a83703c1781e09c0903e0381702eb78175b80bada05c6e9a236016d6c0b6ae05b5302d378169b80f4da05a5f02d2f01696c0b4b205a5302d2901e9440f47e07a3703d1980e5bc0b2dc0396d930b60125ac092d20396701cb281258c0b2c404961908b000e57c092b603957024a980e4fc09276039370249980e4bc0925603927024918161bc0b0dc0a86d8e03601619c0b0ca058628883001617c0b0ae0a83f0541b81e0bc1105a0782703c1281207c0702e09c6202db501e8f40729a0393d0249c80e4d4092620983e02e350271880b6d605b6a02da681e9bc0b4d608a6303d268229040f47e07a3d01cb78125ac072ce0496301ca68125040727e0393d0249d8124e40726e03935024998124c40725e0492b01c9381248c170de0586704c268260fc1307a098379901a8220bc0f04e0481f01c0b8171a80b8cc09b6203d2681e9140729a0494901ca28125040727a0393504c270260f80b6b605b5704da981e97c0b4b608a5303d1f81e8dc114660395f024ad80e55c092a60393f0249d80e4dc092660392f0249580e49c092460b85f02c2b8260fe6006e0882f03c1381207c0702e05c6a0662d032d780b69a08a4103d1e81a8e40d4620c95e064a900e4f409272039350249882e1341707a0b83502e30016d300b6d405b5202d370169880d4b208a3101cae812564072aa0495105c2e82e1541707a0882d05c128179f80bcfa05d7e972be0171c8138e005c6a02dbf4b4df6586f805b4d02d3f0229f40b4dc05a6902d310229841148207a3d0351c81a8c40b2fc0397d01cbe0125e4072ea05972024b88125c00727a0493901c9a8124c40b0fc0b87d8b03e0161d40b0e40b86d02c3282e1341707a0b8350441682e0940bade05d6e02eb681717c0b8bc07c5d02db70169b80b4d605a6302d3101696c0b4a607a4b03d2180e5bc0b2dc0496b01cb381258c0b2c40395f024ad80e55c092a60394f024a580e51c092860392f024918161bc0b0dc0586702c3101617c0b0ae0784f03c2681e11c1108a0a82f0240f80e05c0badc05c6e02e3581718c0b8c405b6f02db701adb40d69e06b4302d2781690c0b47e06a3e02d1e80e5bc0b2dc0496b01cb381258c0b2c40394f024a180e4fc09276039370249980e4bc0925603927024918161bc0b0dc0586702c3102a13c0d07e0683d0341b81e0d40b05e058270240f80e05c078be03c5b01e2b80f14c076b604b5902da580e96c074a605a4b02d218328ec194660395f01cad80e55c072a60594f02ca581650c0f27e0792f03c9180e17c070ae0584f02c2382a0fc1506e0a82f03c0f81e05c078be03c5b01e2b80f14c072be0395b01cab80e54c0b29e0594b02ca180e17c070ae0584f02c2381e07c0f02e03c5f01e2d80f15c078a603a5b01d2b80e94c0b49605a4702d2180e57c072b60395701ca981653c0b2960594303c9781e49c0f2460385f01c2b81613c0b08e0a82f0541381e07c0f02e03d6f026b700f5b409ad805c6f02e370171b4078be03c5b01e2b80f14c0b6dd2836c02d3749c9b00b4d605a6902d31816988214c32626001d2d80e94c0b49605a4302cb78165b80f2da0395f01cad80e55c072a60594f02ca701652c0b2920594302ca101e5040f25e0792302c378161b8150db1b06c02c338161940b0c41286001c2f80e15c0b09e058470541781e07c1103a0781703c0a81716c0b6b605b53065a5832d0c0b4be05a5b02d2981e93c0f47e07a3301caf81256c092ae0495301ca780e5380927e0493301c978124ac0924e0492302c2f81615c1509e0a8470541f81e0bc0f04e0481f0240b81697c0b4b605a5301caf81256c092ae0495301c978124ac0924e0492302c2f81615c0f05e078270240f81205c0b8d405c6202db5016d340f49a07a4103d1e812534092820393d0542682a0f41506a05b5b02dab816d4c0b4be05a5b02d2981e8fc0f46e07a3301caf81256c092ae0495301c9f8124dc092660392f0249581249c092460585f02c2b82a0fc1506e0782f03c1381207c0902e05d6f02eb70175b40b8dd2446c02db748cdb00b6d605b6902db1816d8a446c32136002dad816d4c0b4de05a6e03d3681697c0b4bc05a5b02d2c81694c0b4a407a5103d1f81e8cc072de0396e01cb680e5b0072be0495b024ab81254c0927e0493301c978124ac0924e0492302c378161b8150db1a06c02c338161940b0c51006002c2f81615c1507e0782f0441681e09c0f04a0481f0240b81717c0b8ae05c5302da582a96c154a605a4b02d218328ec194660795f03cab81e54c0b29e0594b02ca181e4fc0f25e0792301c2f81216c070ae0485301c2781212c0708e0484301c1f8320f80907603837024198320c80705e0482301c0f81206c0702e04813 18 262143 7 127 11 2047 21 2097151
def cc_29_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xa95ca805a7c1a7c0a6c4a6c0a507a500a4c1a3859ba0912a90438fc28666838b7aa4712664b26402601057a24d6943a73b222c7b24de224a1925151009300024 0x9d7a04e2e817170136ba09a51b11268229249848a08a4104d1ed808e6be46a09a3101ca68125240728a0494101c9e8124e40726a049315903f0261701309c0983e04c1e1140980702c06b4cae12401e9101307844024ab91a570d300d68007a44ad8120271400d69807a3cab11800e530092815904cab91e01ad22ac68807a4c2181a026092a24de0ba6b05d33c2c98eba47e07a3dad11d81a8e6b046e07a35aa91981a8c4072de0496b01cb381258c0727e0393d0249d8124e40726e03935024998124c40725e0492b01c9381248d5c0dc0983e2101300e05ad48d56a34da8137d249ae564cf0a263619208268fd9a47b6823bb311cd908dec646a09a335d91880e5bc092d603967024b180e4fc0727a0493b0249c80e4dc0726a049330249880e4bc092560392702491ac41bd1c0ce8304d04c1f9fc0f6bc06f540353001790409c0903e03817046340229a00d47808b68200360239f811cfa05c7a046350231a00d6d408b69035b4016d340b4f408a7902d3b0229c40b4cc05a65045208228e80d47208a38a911b01e8d40f46806a3101cb68125a4072ca0496101c9e8124e40726a049315603e8221d47e0da088653f0269f00f6a206a08c62045b101e8f40727a0493901c9a8124c4110cc0883e04417012078118c408b63035b101ed34114d607a670453181e9340f47e05a3d01cb78125ac072ce0496301c9f80e4f4092760493901c9b80e4d4092660493101c978124ac0724e049230443782219c1107e0883d0441bd3c0d41105e078270240f80e05c11ade06d6e045b5822d8c116b608b59045a9826d44114d608a6a03d33822998114c607a5702d2a81e8fc114660396f024b580e59c092c60395f01cae81256c092b20395701caa81254c092a20393f0249980e4bc0925603927024918221b80f0bc07826046b7d015ba08ada08b6ba81b1822d6e9c6b207b53669a88229ae904d54726903d33ca8998114c70426103d2bca895a8a4aa07a3f0451980e5bc092d603967024b180e57c072ba0495b024ac80e55c072aa04953024a880e4fc092660392f0249580e49c09246ab06f0443381e17c7c0ba08857a682a9ec0fc1105e078270240f80e05c0b8a005b5c02e35016d040b68005a6e02d3101a9040f47a0393d0249c80e4d4092620b84d05c1e82e0d41105a0b82502ebd0171740b6fc08b7d02dba816dc80d6a207b4d03da281ad040b4ec05a7502d288169429648c05a45a51220228f80b47a0394d024a480e514092820392d0249480e494092420b85d05c2682e1141107a0b83502c1682e0940bade05d6e036b6816dac0b6c608b5b03da981699c0b4cc05a6502d2b8229580b4ab0925402d1f8168cc072de0496b01cb381258c072be0495b01cab81254c0727e0493301c978124ac0724e0492302c3781619c0f0be0b85d0442b8221541707e0582f02c1381207c0702e07c6b03e31816d9c0b6cc05b65035a781ad0c0d4ce07a6603532c1c9900d49e05a430351f81a8f80d47a0396f024b580e59c092c60394f024a180e4fc09276039370249980e4bc09256039270249181e1bc0f0ce0a84f0341f81a0dc0b05e068270240f80e05c0b6b605b53065a5832d0c0b4be05a5303d2781e8fc0d4660395f024ad80e55c092a60394f064a701252c0728e04943064a100e4fc092660392f0249580e49c092460585f02c2b82a13c1508e0a83f0341781e09c0903e0381702e375191b00b6dc05b6b02db4816d8c0b6c409b61601b0016d6c0b6a605a6f02d3701e9b40b4be05a5e02d298169480d4a207a3f0351980e5bc0b2dc0396d01cb60125ac092d20396701cb281258c0b2c404961024b000e57c092b603957024a980e4fc092660392f0249580e49c092460586f02c3702a1b46e0d80586702c328161880b0be058570541f81a0bc1105a0782703c1281207c0702e05d7a02e3d0171740b6fc06b7d02dba816dc80d6a206b4102d3b0169d40b4a205a500351f0168f40729a0494901ca28125040725a0492901c92812484170ba0b84d05c2281a0f41706a0582d05c12816da80d4620393d0249c80e4d4092620b86e04c1f0600980702c05c6a02db5816da80b69a08a6f02d3381a98c0d48206a330351880e5bc092d603967024b180e4fc0727a0493b0249c80e4dc0726a049330249880e4bc09256039270249182e1bc0b0ce0984d04c1f8260f41306f430350341785c09c0903e0381702db301e9b81349c09a4201c968124a40724a0492104437016198f409c0683e0341b01a0b80903c0381602e3582318c0d6de06b6d02db3816d980d6ca06b4f035a181a9bc0f4dc06a6d035278269380d48606a4201cb78125ac072ce0496301ca781250c0727e0493b01c9b8124cc0725e0392d024958124a40724e0392502491812484110de058673c82781a0fc0d06e0682f0341681a0a80d04e06826a081281c0900903e0381702e3582f18c116de05b67035b182ad3c0d68605a6702d3302e93c1349c0ba4304d2101a8fc0d47c0396f024b580e59c092c60394f024a180e4fc09276039370249980e4bc0725a0492b0249480e49c0724a04923024908161980d07c0582e 16 65535 6 63 11 2047 21 2097151
def cc_29_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x5f0fabcb3392250baa86054bd0d2f322cc31d0600c75303eb05880b000c28006 0x231880b6d405b6603d370169a80b4cc07a6202d1f00e4b40925203925024908161980d07c0682e0463101adbc0b6d605b6a02db3816d980d4de07a6e02d1f8168f80b47a0396f024b580e59c092c60393f0249d80e4dc092660392f01c968124ac092520392701c9281248c092420886f02c3381a0fc0d06e0682f0341681a09ede04a0481f01c0b81ed8c0d6c405a6b02d3501699c0b4cc07a6302d1f8168f80b47a0396f024b580e59c092c60393f01c9e8124ec092720393701c9a8124cc092620392f0249580e49c092460886f02c3381e0fc1107a0783703c1a81e0bc0f04e0481f01c0b82f188114de05a6b02d3382298c1747e07a3d0451d81a8e41746e07a350451981a8c4072de0496b01cb381258c0727e0393d0249d8124e40726e03935024998124c40725e0492b01c9381248c0b0cc0583e0441701207ad48c56a34d045378169ac0b4ce08a6302d1fb448f4114776e2390451bdb48d40b466c123101cb78125ac072ce0496301c9f80e4f4092760493901c9b80e4d4092660493101c978124ac0724e0492305c3781619c0b07e8103d05c1bdb00d41105e500270240f80e05c0b4de05a6b02d3381698c0b49e05a4b0452481691c0b48605a410451f8228ec1146e08a3301cb78125ac072ce0496301ca781252c0728e0494301c9f8124ec0726e0493301c978124ac0724e0492302c3781619c0b09e0584d02c2382e1141307e098370441782209c0903e0381704d2801e912b608808d7a0462e822df8116e406b51045a8026d381169a09b4c045a2822d080d68206b4002d3b01a9440b4a009a460452281e9101147c08a3d01ca68125240728a0494101c9e80e4d40725a0492901c92812484130ba0984db00228220f49606a0882db48128229b80b4d405a660453101a8f80725a0492901c92812484110cc0683e0341701adbc116dc06b67035b181ad880d4ce05a660351f81a8f80d47a0396f024b580e59c092c60393f01c9e8124ec0726e039350249980e4bc0725a0492b0249480e49c0724a04923024908221bc110ce0683f0341e81a0dc9206a0682f0341681a09ece04a0481f01c0b8271400d69959034046bd0171e8138a209c50045ae822d381169a06b4ca913f4349c8114a209a5004d270269341347c07a3d03d1e0228e41346408a3104d1800e5340929203945024a080e4f409272039350249880e4b40724a0985db28269301141307b5f035310169200940f6d605b6a03da0b00d000f4de07a6e03d3581e98e184c407a4103d1f81e8f80f47a0396f024b580e59c092c60393f01c9e8124ec092720393701c9a8124cc092620392f01c968124ac0724e039250249182a1bc110ce0783f0541e81e0dc0f06a0782f0541681e09c0f04a0481f01c0b822d700d6996124803d22584d300d68007a442381a56c090138a006b4c03d1e0228c2b209846024 15 32767 6 63 11 2047 21 2097151
def cur_29 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_29_11 (Nat.sub p 352)) (cc_29_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_29_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_29_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_29_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_29_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_29_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_29_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_29_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_29_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_29_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_29_0 p) (Nat.blt p 32)
def f_29 : Nat → Nat × Nat := unpackForestF 0xb7825b6239b6235b603500b5baa34db4825aa23bb3825aa239b284daa237aa235afa4db0b4cafa39afa35aa037aaa3fadb4cad824aaa3bac84caaa37aba3cab344aaa33aa03500b53a8a36a8835a6b63a7835a6b59a685500a5fa5246a52449fc639fb6e9fb6da346c9fa669fa4fa18359fa4ea08259fa3e9f82500a5b87c6e9d3439d14e9d14287c6c9c36c87b6e9b57c87b639a46c87b629903587b619803787b609657c9637d9637c87b5387a5e87a599336c9326c932608796e90c6c90b6c90b6190b60879628d36c8d26c8d2618d2608d06c8d0608786e8786d8b2538b2438786c8846c8836c8836188360881608786200a5785b4685b44858456d46384a6c6d36683a6c6d3656d26e6d26d818456d24f808356d24e6d23e6d23d7ea4e6d02a7d3527d25e6d0277aa4f7aa437b1417a94e6d0267984477c637884477a4f77a436d025752367523475139751356db536da5a6da56733596d95f70c6270b6e70a6a70a666d93f6e36a6e3666e16e6e14d6d9336d02400a5362b6f6a85f6a8576a85562b6e693546903462b6a62b6762b666736e62b626624462a6b63a4464139641356382462a636283500a3f5a4625a26e5a26a603605a2665e2545e0255e0245a2625a24d5a0275ac625aa6f5aa635aa625a02500a33590364936349359570365703449353563714926f5524e492635402652d7c52b6152b594925f49259492554fc614fa4e4f824492534c37e4e0544c36e4d0564c36c4c0344923f4b57c49a6e4a56d49a6c492330085f42b6342b6142b5342a6d42a614537c4527042a3f4296e43b61429624285e00857324623236e3236a32366323623e4723e37e3e3723226f3d0243ca3e3226b3b57c3b07c3226734d7234c7e34c7234a4d34a453794434826354623536e35362351413482432263322393303632c62322350083f30b4630a462a4632a36a2a3662a26e2a26a2db602a2662a2622c36e2a24e2a2422ab532a06e0082f28b4928b480146b2134a2134921348213462124a2523e21248212462313823134210462193e219322104401463200341fb630136e1e25e1e24c0136b0136a1bc6c1bb601b86c013661a25e1a0260136319044154631524f17a64152431594e161541594215026013621436e0134e130540ed720ec7a0ec7210b7810b700ea7e0f2640f24c0ea72013430da6e013420b4520c0440b25e0b24c0126b08b43093420902608a3e0126a0126606c5206a5e0126301243022610413f04133022600225102b7002233010660102e008270003f 9 11
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 fullMask g_29 ep_29 368 bds_29 (dagTraceF fullMask rootStock 10 f_29) (cur_29 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 368 (dagTraceF fullMask rootStock 10 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 368 (dagTraceF fullMask rootStock 10 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 368 (dagTraceF fullMask rootStock 10 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 368 (dagTraceF fullMask rootStock 10 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 368 (dagTraceF fullMask rootStock 10 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 368 (dagTraceF fullMask rootStock 10 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 368 (dagTraceF fullMask rootStock 10 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 368 (dagTraceF fullMask rootStock 10 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 368 (dagTraceF fullMask rootStock 10 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 368 (dagTraceF fullMask rootStock 10 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 368 (dagTraceF fullMask rootStock 10 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_11 : treeBlockF 352 368 (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 368 (dagTraceF fullMask rootStock 10 f_29) cur_29) = true := by decide +kernel
theorem nj_29_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 368 (dagTraceF fullMask rootStock 10 f_29) cur_29) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_29_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_29_1 h1 h2)
theorem nj_29_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 368 (dagTraceF fullMask rootStock 10 f_29) cur_29) i = true := block_join nj_29_1 (fun _ h1 h2 => treeBlockF_at nb_29_2 h1 h2)
theorem nj_29_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 368 (dagTraceF fullMask rootStock 10 f_29) cur_29) i = true := block_join nj_29_2 (fun _ h1 h2 => treeBlockF_at nb_29_3 h1 h2)
theorem nj_29_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 368 (dagTraceF fullMask rootStock 10 f_29) cur_29) i = true := block_join nj_29_3 (fun _ h1 h2 => treeBlockF_at nb_29_4 h1 h2)
theorem nj_29_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 368 (dagTraceF fullMask rootStock 10 f_29) cur_29) i = true := block_join nj_29_4 (fun _ h1 h2 => treeBlockF_at nb_29_5 h1 h2)
theorem nj_29_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 368 (dagTraceF fullMask rootStock 10 f_29) cur_29) i = true := block_join nj_29_5 (fun _ h1 h2 => treeBlockF_at nb_29_6 h1 h2)
theorem nj_29_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 368 (dagTraceF fullMask rootStock 10 f_29) cur_29) i = true := block_join nj_29_6 (fun _ h1 h2 => treeBlockF_at nb_29_7 h1 h2)
theorem nj_29_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 368 (dagTraceF fullMask rootStock 10 f_29) cur_29) i = true := block_join nj_29_7 (fun _ h1 h2 => treeBlockF_at nb_29_8 h1 h2)
theorem nj_29_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 368 (dagTraceF fullMask rootStock 10 f_29) cur_29) i = true := block_join nj_29_8 (fun _ h1 h2 => treeBlockF_at nb_29_9 h1 h2)
theorem nj_29_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 368 (dagTraceF fullMask rootStock 10 f_29) cur_29) i = true := block_join nj_29_9 (fun _ h1 h2 => treeBlockF_at nb_29_10 h1 h2)
theorem nj_29_11 : ∀ i, 0 ≤ i → i < 368 → (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 368 (dagTraceF fullMask rootStock 10 f_29) cur_29) i = true := block_join nj_29_10 (fun _ h1 h2 => treeBlockF_at nb_29_11 h1 h2)
theorem nc_29 : ∀ i, 0 ≤ i → i < 368 → (dagCheckNodeV4 fullMask g_29 ep_29 bds_29 368 (dagTraceF fullMask rootStock 10 f_29) cur_29) i = true := nj_29_11
theorem lb_29 : LowerBin fullMask rootStock g_29 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def wg : List Gate := [⟨GateOp.and, [3, 5]⟩, ⟨GateOp.or, [2, 0]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [5, 9]⟩, ⟨GateOp.or, [7, 6]⟩, ⟨GateOp.and, [1, 11]⟩, ⟨GateOp.or, [4, 8]⟩, ⟨GateOp.or, [3, 10]⟩, ⟨GateOp.and, [0, 14]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.or, [16, 15]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4008241832 * 2 ^ 32 + 3939019264) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4008241832 * 2 ^ 32 + 3939019264)) (12 - 1) := by
  rw [show canon fullMask (4008241832 * 2 ^ 32 + 3939019264) = g_29 by decide]
  exact lb_29

end PEqualNP.Outside.L_meta_88257

theorem PEqualNP.Outside.L_meta_88257 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241832 * 2 ^ 32 + 3939019264) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241832 * 2 ^ 32 + 3939019264) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_88257.table2_from_lowerBin (4008241832 * 2 ^ 32 + 3939019264) 12 PEqualNP.Outside.L_meta_88257.root_lb PEqualNP.Outside.L_meta_88257.wg 17 rfl PEqualNP.Outside.L_meta_88257.wfits PEqualNP.Outside.L_meta_88257.weval
