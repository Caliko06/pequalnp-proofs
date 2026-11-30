import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88015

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

def m_0 : Nat := 0x22222222
def s_0 : List Nat := [0x2020202, 0x220022, 0x2222]
def g_0 : Nat := 0x20222
def ep_0 : Nat := 0x2200000000000020020000000000002020000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x22222222 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x22222222 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0x4444444400000000
def s_1 : List Nat := [0x404040400000000, 0x44004400000000, 0x444400000000]
def g_1 : Nat := 0x4044400000000
def ep_1 : Nat := 0x440000000000004004000000000000404000000000000000000000000000000000000000000
theorem epk_1 : ep_1 = edgePack 0x4444444400000000 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0x4444444400000000 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xf000f0
def s_2 : List Nat := [0x500050, 0x300030, 0xf0]
def g_2 : Nat := 0x100070
def ep_2 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040
theorem epk_2 : ep_2 = edgePack 0xf000f0 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xf000f0 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xf000f0000000000
def s_3 : List Nat := [0x500050000000000, 0x300030000000000, 0xf0000000000]
def g_3 : Nat := 0x100070000000000
def ep_3 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040000000000
theorem epk_3 : ep_3 = edgePack 0xf000f0000000000 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xf000f0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xaaaa
def s_4 : List Nat := [0x2222, 0xa0a, 0xaa]
def g_4 : Nat := 0x22a
def ep_4 : Nat := 0x28000000000000020800000000000002200000000000000000
theorem epk_4 : ep_4 = edgePack 0xaaaa g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xaaaa &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xcccc
def s_5 : List Nat := [0x4444, 0xc0c, 0xcc]
def g_5 : Nat := 0x44c
def ep_5 : Nat := 0x48000000000000040800000000000000000000000000000440
theorem epk_5 : ep_5 = edgePack 0xcccc g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xcccc &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
theorem gl_5 : ∀ b ∈ bds_5, canon b.1 g_5 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_5] at hb
def cur_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_5 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_5 : dagCheckRootsV4 m_5 g_5 ep_5 1 bds_5 (dagTraceF m_5 s_5 3 f_5) (cur_5 0) s_5 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5 : treeBlockF 0 1 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 1 (dagTraceF m_5 s_5 3 f_5) cur_5) = true := by decide +kernel
theorem nc_5 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 1 (dagTraceF m_5 s_5 3 f_5) cur_5) i = true := fun _ h1 h2 => treeBlockF_at nb_5 h1 h2
theorem lb_5 : LowerBin m_5 s_5 g_5 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_5 kn_5 sub_5 gl_5 rc_5 nc_5

def m_6 : Nat := 0xcccc00000000
def s_6 : List Nat := [0x444400000000, 0xc0c00000000, 0xcc00000000]
def g_6 : Nat := 0x44c00000000
def ep_6 : Nat := 0x4800000000000004080000000000000000000000000000044000000000
theorem epk_6 : ep_6 = edgePack 0xcccc00000000 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xcccc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_6] at hb
def cur_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_6 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 m_6 g_6 ep_6 1 bds_6 (dagTraceF m_6 s_6 3 f_6) (cur_6 0) s_6 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_6 : treeBlockF 0 1 (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 1 (dagTraceF m_6 s_6 3 f_6) cur_6) = true := by decide +kernel
theorem nc_6 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_6 g_6 ep_6 bds_6 1 (dagTraceF m_6 s_6 3 f_6) cur_6) i = true := fun _ h1 h2 => treeBlockF_at nb_6 h1 h2
theorem lb_6 : LowerBin m_6 s_6 g_6 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def m_7 : Nat := 0xf0f0
def s_7 : List Nat := [0x5050, 0x3030, 0xf0]
def g_7 : Nat := 0x1070
def ep_7 : Nat := 0x60000000000000000000000000000010200000000000001040
theorem epk_7 : ep_7 = edgePack 0xf0f0 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xf0f0 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_7] at hb
def cur_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_7 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 1 bds_7 (dagTraceF m_7 s_7 3 f_7) (cur_7 0) s_7 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_7 : treeBlockF 0 1 (dagCheckNodeV4 m_7 g_7 ep_7 bds_7 1 (dagTraceF m_7 s_7 3 f_7) cur_7) = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_7 g_7 ep_7 bds_7 1 (dagTraceF m_7 s_7 3 f_7) cur_7) i = true := fun _ h1 h2 => treeBlockF_at nb_7 h1 h2
theorem lb_7 : LowerBin m_7 s_7 g_7 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xff00
def s_8 : List Nat := [0x5500, 0x3300, 0xf00]
def g_8 : Nat := 0x1700
def ep_8 : Nat := 0x60000000000000012000000000000001400
theorem epk_8 : ep_8 = edgePack 0xff00 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xff00 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_8] at hb
def cur_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_8 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 1 bds_8 (dagTraceF m_8 s_8 3 f_8) (cur_8 0) s_8 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8 : treeBlockF 0 1 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1 (dagTraceF m_8 s_8 3 f_8) cur_8) = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 1 (dagTraceF m_8 s_8 3 f_8) cur_8) i = true := fun _ h1 h2 => treeBlockF_at nb_8 h1 h2
theorem lb_8 : LowerBin m_8 s_8 g_8 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xff0000000000
def s_9 : List Nat := [0x550000000000, 0x330000000000, 0xf0000000000]
def g_9 : Nat := 0x170000000000
def ep_9 : Nat := 0x6000000000000001200000000000000140000000000
theorem epk_9 : ep_9 = edgePack 0xff0000000000 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0xff0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_9] at hb
def cur_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_9 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 1 bds_9 (dagTraceF m_9 s_9 3 f_9) (cur_9 0) s_9 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9 : treeBlockF 0 1 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1 (dagTraceF m_9 s_9 3 f_9) cur_9) = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1 (dagTraceF m_9 s_9 3 f_9) cur_9) i = true := fun _ h1 h2 => treeBlockF_at nb_9 h1 h2
theorem lb_9 : LowerBin m_9 s_9 g_9 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0x2222222222222222
def s_10 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_10 : Nat := 0x2020200020222
def ep_10 : Nat := 0x2000000200000002200002000000020020000202020002020000000000000000000000000000000000
theorem epk_10 : ep_10 = edgePack 0x2222222222222222 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_10 : ∀ b ∈ bds_10, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0x4444444444444444
def s_11 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_11 : Nat := 0x4044404040444
def ep_11 : Nat := 0x400000000000440000000400004004000000040000404000404040000000000000000000000000000000000
theorem epk_11 : ep_11 = edgePack 0x4444444444444444 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_11 : ∀ b ∈ bds_11, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := fun _ => []
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xf000f000f000f0
def s_12 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_12 : Nat := 0x10005000100070
def ep_12 : Nat := 0x2000000040000000600000000000000000000000000000000000100000001000200010005000100040
theorem epk_12 : ep_12 = edgePack 0xf000f000f000f0 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_12 : ∀ b ∈ bds_12, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xf000f000f000f00
def s_13 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_13 : Nat := 0x100070005000700
def ep_13 : Nat := 0x400000000000600000002000000000000000000000000000000000001000200000002000100040005000400
theorem epk_13 : ep_13 = edgePack 0xf000f000f000f00 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_13 : ∀ b ∈ bds_13, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xaaaa0000aaaa
def s_14 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_14 : Nat := 0x20a0000022a
def ep_14 : Nat := 0x20000000000000000000000008000000280000020a0000020800000200000002200000000000000000
theorem epk_14 : ep_14 = edgePack 0xaaaa0000aaaa g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_14 : ∀ b ∈ bds_14, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xf0f00000f0f0
def s_15 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_15 : Nat := 0x105000001070
def ep_15 : Nat := 0x2000000000000000000000004000000060000000000000000000001000000010200000105000001040
theorem epk_15 : ep_15 = edgePack 0xf0f00000f0f0 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_15 : ∀ b ∈ bds_15, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xaaaaaaaa
def s_16 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_16 : Nat := 0xa022a
def ep_16 : Nat := 0x22000000000000a002800000000000a020800000000000002200000000000000000
theorem epk_16 : ep_16 = edgePack 0xaaaaaaaa g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_4, s_4, 4, g_4)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_4
theorem sub_16 : ∀ b ∈ bds_16, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0x5555555500000000
def s_17 : List Nat := [0x1111111100000000, 0x505050500000000, 0x55005500000000, 0x555500000000]
def g_17 : Nat := 0x1115155500000000
def ep_17 : Nat := 0x440000000000004004000000000000404000000000011101000000000000000000000000000
theorem epk_17 : ep_17 = edgePack 0x5555555500000000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_17 : ∀ b ∈ bds_17, 0x5555555500000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0x33333333
def s_18 : List Nat := [0x11111111, 0x3030303, 0x330033, 0x3333]
def g_18 : Nat := 0x11131333
def ep_18 : Nat := 0x2200000000000020020000000000002020000000000000000000000000011101000
theorem epk_18 : ep_18 = edgePack 0x33333333 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_18 : ∀ b ∈ bds_18, 0x33333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xcccccccc
def s_19 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_19 : Nat := 0x40c044c
def ep_19 : Nat := 0x40000000000008004800000000040c040800000000000000000000000004000440
theorem epk_19 : ep_19 = edgePack 0xcccccccc g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_19 : ∀ b ∈ bds_19, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := fun _ => []
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xcccccccc00000000
def s_20 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_20 : Nat := 0xc044c00000000
def ep_20 : Nat := 0x44000000000000c004800000000000c04080000000000000000000000000000044000000000
theorem epk_20 : ep_20 = edgePack 0xcccccccc00000000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_6, s_6, 4, g_6)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_6
theorem sub_20 : ∀ b ∈ bds_20, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xf0f0f0f0
def s_21 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_21 : Nat := 0x10101070
def ep_21 : Nat := 0x600000000000000060000000000000000000000000101010200000000010101040
theorem epk_21 : ep_21 = edgePack 0xf0f0f0f0 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_7, s_7, 4, g_7)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
  · exact lb_7
theorem sub_21 : ∀ b ∈ bds_21, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := fun _ => []
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xf0f0f0f00000000
def s_22 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_22 : Nat := 0x10f070f00000000
def ep_22 : Nat := 0x60000000000000e000800000000000000000000000001000200000000000100040000000000
theorem epk_22 : ep_22 = edgePack 0xf0f0f0f00000000 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_22 : ∀ b ∈ bds_22, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xff00ff
def s_23 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_23 : Nat := 0x1f007f
def ep_23 : Nat := 0x60000000000000000000000000000e000800000000001000200000000000100040
theorem epk_23 : ep_23 = edgePack 0xff00ff g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_23 : ∀ b ∈ bds_23, 0xff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := fun _ => []
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xff00ff00
def s_24 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_24 : Nat := 0x15001700
def ep_24 : Nat := 0x2000000000000000000000000000400060000000000100012000000000015001400
theorem epk_24 : ep_24 = edgePack 0xff00ff00 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_24 : ∀ b ∈ bds_24, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := fun _ => []
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 4 f_24) (cur_24 0) s_24 4 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 4 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xff00ff0000000000
def s_25 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_25 : Nat := 0x1100170000000000
def ep_25 : Nat := 0x600000000000000000000000000000006000000000011001200000000001100140000000000
theorem epk_25 : ep_25 = edgePack 0xff00ff0000000000 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_9, s_9, 4, g_9)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
  · exact lb_9
theorem sub_25 : ∀ b ∈ bds_25, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := fun _ => []
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 4 f_25) (cur_25 0) s_25 4 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 4 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xffff
def s_26 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_26 : Nat := 0x177f
def ep_26 : Nat := 0x68000000000000060800000000000012200000000000001440
theorem epk_26 : ep_26 = edgePack 0xffff g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_5, s_5, 4, g_5), (m_7, s_7, 4, g_7), (m_8, s_8, 4, g_8)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_4
  · exact lb_5
  · exact lb_7
  · exact lb_8
theorem sub_26 : ∀ b ∈ bds_26, 0xffff &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_26_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x943282054007c4f81e130c600c0178ad25a0ac9582a13d8780f01d13a0740e09a2304600b89702c22b00c801 0x3e4d236950b4681233c519d07a1c39201a870c5104a30150e2020090388028140fa736935448ad23564a696515826a1c390e151e0983834201654a60710100681c300c0a204d16694a3464d23078f9227a4135449287128f08c1c290e0d04058c4984b480e200a0d038601824141a06090d4945a46291d108d8728c31360e9707128408c1c3a081b07066846f21377093870ed706e1c2b38138706c102e000f 11 2047 4 15 10 1023 17 131071
def cc_26_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0601d4e068b407430180480200 0xa8a6c2516626b0125a42687125408a1c41681aa6095f2493a4d8522cc8d5e24d284d0e24961143882c0351c0ac41303880f934 9 511 4 15 10 1023 17 131071
def cur_26 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_26_1 (Nat.sub p 32)) (cc_26_0 p) (Nat.blt p 32)
def f_26 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 43 bds_26 (dagTraceF m_26 s_26 6 f_26) (cur_26 0) s_26 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_0 : treeBlockF 0 32 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 43 (dagTraceF m_26 s_26 6 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_1 : treeBlockF 32 43 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 43 (dagTraceF m_26 s_26 6 f_26) cur_26) = true := by decide +kernel
theorem nj_26_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 43 (dagTraceF m_26 s_26 6 f_26) cur_26) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_26_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_26_1 h1 h2)
theorem nc_26 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 43 (dagTraceF m_26 s_26 6 f_26) cur_26) i = true := nj_26_1
theorem lb_26 : LowerBin m_26 s_26 g_26 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xffff00000000
def s_27 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_27 : Nat := 0x175f00000000
def ep_27 : Nat := 0x48000000000000060a0000000000001200000000000000145000000000
theorem epk_27 : ep_27 = edgePack 0xffff00000000 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6), (m_9, s_9, 4, g_9)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_6
  · exact lb_9
theorem sub_27 : ∀ b ∈ bds_27, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := fun _ => []
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 4 f_27) (cur_27 0) s_27 4 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 4 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0x5555555555555555
def s_28 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_28 : Nat := 0x1115155515151555
def ep_28 : Nat := 0x400000000000440000000400004004000000040000404000404040011101000101010000000000000000000
theorem epk_28 : ep_28 = edgePack 0x5555555555555555 g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 5, g_11), (m_17, s_17, 5, g_17), (m_1, s_1, 4, g_1)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_11
  · exact lb_17
  · exact lb_1
theorem sub_28 : ∀ b ∈ bds_28, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := fun _ => []
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 5 f_28) (cur_28 0) s_28 5 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 5 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xaaaaaaaaaaaaaaaa
def s_29 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_29 : Nat := 0xa020a000a022a
def ep_29 : Nat := 0x200000020000000220000a0008000a0028000a020a000a020800000200000002200000000000000000
theorem epk_29 : ep_29 = edgePack 0xaaaaaaaaaaaaaaaa g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_14, s_14, 5, g_14), (m_16, s_16, 5, g_16)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_10
  · exact lb_14
  · exact lb_16
theorem sub_29 : ∀ b ∈ bds_29, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := fun _ => []
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 5 f_29) (cur_29 0) s_29 5 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 5 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0x3333333333333333
def s_30 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_30 : Nat := 0x1113131311131333
def ep_30 : Nat := 0x2000000200000002200002000000020020000202020002020000000000000000001110101011101000
theorem epk_30 : ep_30 = edgePack 0x3333333333333333 g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_18, s_18, 5, g_18), (m_0, s_0, 4, g_0)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_10
  · exact lb_18
  · exact lb_0
theorem sub_30 : ∀ b ∈ bds_30, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := fun _ => []
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 5 f_30) (cur_30 0) s_30 5 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 5 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xcccccccccccccccc
def s_31 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_31 : Nat := 0xc044c040c044c
def ep_31 : Nat := 0x40000000000044000000040000c004800080048000c0408040c040800000000000000000000044004000440
theorem epk_31 : ep_31 = edgePack 0xcccccccccccccccc g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 5, g_11), (m_19, s_19, 5, g_19), (m_5, s_5, 4, g_5), (m_20, s_20, 5, g_20)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_11
  · exact lb_19
  · exact lb_5
  · exact lb_20
theorem sub_31 : ∀ b ∈ bds_31, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x38e9d1a29d0a0ec701 0x38303828645051403840325c21283828823f723b423712333832382a001f 7 127 3 7 11 2047 16 65535
def f_31 : Nat → Nat × Nat := unpackForestF 0xa3f28eec50a500a37497112828cc01f 3 11
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 9 bds_31 (dagTraceF m_31 s_31 6 f_31) (cur_31 0) s_31 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31 : treeBlockF 0 9 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 9 (dagTraceF m_31 s_31 6 f_31) cur_31) = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 9 (dagTraceF m_31 s_31 6 f_31) cur_31) i = true := fun _ h1 h2 => treeBlockF_at nb_31 h1 h2
theorem lb_31 : LowerBin m_31 s_31 g_31 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xf0f0f0f0f0f0f0f
def s_32 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_32 : Nat := 0x10f070f050f070f
def ep_32 : Nat := 0x40000000000060000000200000e0008000a0008000000000000000001000200000002000100040005000400
theorem epk_32 : ep_32 = edgePack 0xf0f0f0f0f0f0f0f g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 5, g_13), (m_22, s_22, 5, g_22), (m_3, s_3, 4, g_3)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_13
  · exact lb_22
  · exact lb_3
theorem sub_32 : ∀ b ∈ bds_32, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := fun _ => []
def f_32 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 0 bds_32 (dagTraceF m_32 s_32 5 f_32) (cur_32 0) s_32 5 = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_32 g_32 ep_32 bds_32 0 (dagTraceF m_32 s_32 5 f_32) cur_32 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_32 : LowerBin m_32 s_32 g_32 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xf0f0f0f0f0f0f0f0
def s_33 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_33 : Nat := 0x1010105010101070
def ep_33 : Nat := 0x2000000040000000600000004000000060000000000000000010101000101010201010105010101040
theorem epk_33 : ep_33 = edgePack 0xf0f0f0f0f0f0f0f0 g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_15, s_15, 5, g_15), (m_21, s_21, 5, g_21)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_12
  · exact lb_15
  · exact lb_21
theorem sub_33 : ∀ b ∈ bds_33, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := fun _ => []
def f_33 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 0 bds_33 (dagTraceF m_33 s_33 5 f_33) (cur_33 0) s_33 5 = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_33 g_33 ep_33 bds_33 0 (dagTraceF m_33 s_33 5 f_33) cur_33 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_33 : LowerBin m_33 s_33 g_33 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0xff00ff00ff00ff
def s_34 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_34 : Nat := 0x1f005f001f007f
def ep_34 : Nat := 0x2000000040000000600000000000000000000e000a000e000800100000001000200010005000100040
theorem epk_34 : ep_34 = edgePack 0xff00ff00ff00ff g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_23, s_23, 5, g_23), (m_2, s_2, 4, g_2)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_12
  · exact lb_23
  · exact lb_2
theorem sub_34 : ∀ b ∈ bds_34, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_34 : Nat → List (Nat × Nat) := fun _ => []
def f_34 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 0 bds_34 (dagTraceF m_34 s_34 5 f_34) (cur_34 0) s_34 5 = true := by decide +kernel
theorem nc_34 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_34 g_34 ep_34 bds_34 0 (dagTraceF m_34 s_34 5 f_34) cur_34 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_34 : LowerBin m_34 s_34 g_34 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0xff00ff00ff00ff00
def s_35 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_35 : Nat := 0x1100170015001700
def ep_35 : Nat := 0x400000000000600000002000000000000000000000006000400060011001200100012001100140015001400
theorem epk_35 : ep_35 = edgePack 0xff00ff00ff00ff00 g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 5, g_13), (m_24, s_24, 5, g_24), (m_8, s_8, 4, g_8), (m_25, s_25, 5, g_25)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_13
  · exact lb_24
  · exact lb_8
  · exact lb_25
theorem sub_35 : ∀ b ∈ bds_35, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x38e9d1a29d0a0ec701 0x7100e1c325052a07140d1c113838710d3dda5a34716867108e1d001f 7 127 3 7 10 1023 15 32767
def f_35 : Nat → Nat × Nat := unpackForestF 0x74f3a5d942aa074751c24e0e8601f 3 10
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 9 bds_35 (dagTraceF m_35 s_35 6 f_35) (cur_35 0) s_35 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35 : treeBlockF 0 9 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 9 (dagTraceF m_35 s_35 6 f_35) cur_35) = true := by decide +kernel
theorem nc_35 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 9 (dagTraceF m_35 s_35 6 f_35) cur_35) i = true := fun _ h1 h2 => treeBlockF_at nb_35 h1 h2
theorem lb_35 : LowerBin m_35 s_35 g_35 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def m_36 : Nat := 0xffff0000ffff
def s_36 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_36 : Nat := 0x175f0000177f
def ep_36 : Nat := 0x20000000000000000000000048000000680000060a0000060800001200000012200000145000001440
theorem epk_36 : ep_36 = edgePack 0xffff0000ffff g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_26, s_26, 7, g_26), (m_15, s_15, 5, g_15), (m_14, s_14, 5, g_14)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_26
  · exact lb_15
  · exact lb_14
theorem sub_36 : ∀ b ∈ bds_36, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_36 : Nat → List (Nat × Nat) := fun _ => []
def f_36 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 m_36 g_36 ep_36 0 bds_36 (dagTraceF m_36 s_36 7 f_36) (cur_36 0) s_36 7 = true := by decide +kernel
theorem nc_36 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_36 g_36 ep_36 bds_36 0 (dagTraceF m_36 s_36 7 f_36) cur_36 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_36 : LowerBin m_36 s_36 g_36 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def m_37 : Nat := 0xffffffff
def s_37 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_37 : Nat := 0x151f177f
def ep_37 : Nat := 0x26000000000000a006800000000040e060800000000101012200000000015101440
theorem epk_37 : ep_37 = edgePack 0xffffffff g_37 := by decide +kernel
def bds_37 : List (Nat × List Nat × Nat × Nat) := [(m_26, s_26, 7, g_26), (m_18, s_18, 5, g_18), (m_21, s_21, 5, g_21), (m_19, s_19, 5, g_19), (m_23, s_23, 5, g_23), (m_16, s_16, 5, g_16), (m_24, s_24, 5, g_24), (m_2, s_2, 4, g_2), (m_0, s_0, 4, g_0), (m_4, s_4, 4, g_4), (m_7, s_7, 4, g_7)]
theorem kn_37 : KnownBin bds_37 := by
  intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_26
  · exact lb_18
  · exact lb_21
  · exact lb_19
  · exact lb_23
  · exact lb_16
  · exact lb_24
  · exact lb_2
  · exact lb_0
  · exact lb_4
  · exact lb_7
theorem sub_37 : ∀ b ∈ bds_37, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_37 : ∀ b ∈ bds_37, canon b.1 g_37 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_37_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9b2c8aa1590a085042820490207d237b9bc0de06f03781ac8d606b033916d89ec4b225812c096049124812408852fa8cd8070001 0x595c171540394c04018098142034406a4804a440596c161640395c0394c1f1441e0480301805b4f05b4b05b4705b430494f0594b04947059430493f0693b04937069331225c0495c06950190500f23406938049341703803b5903b511b34d1a34918345163410495d0695904955069510494d0694904945069411225c0495c06950110500f23406938049340e0381434f1334b103470d3430494f0694b04947069430493f0693b049370693303b4f03b4b03b4703b430494f0694b04947069430393f0393b03937039330494f0694b04947069430a85c07050052340693804934040380a8340934f0834b06347033430494f0694b04947069430493f0693b04937069330a84f0a84b0a8470a8430a83f0a83b0a8370a833068132745f2645b214571d45304a5f06a5b04a5706a5304a4f06a4b04a4706a4304a350595e1c15c151560c1540394e0b14c0a1440692e02018c034fbf34bac3479f3439e24f9c24b97247912438b23f8923b88237862338414f7e14b7d1477b1437913f7713b751376a1335e12f5512b29127011230001f 13 8191 5 31 11 2047 20 1048575
def cc_37_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xf807c03b8bd42e80f403a01d00e417203901b84dc06e03683b01d806c0358398594e22a11007452e31604a825402028724188003 0x7e4681a4e0249a3e0387a0681251824a284944706b8dcd41a826340440d0681a0b178182d0445a068bc511702e2c0540d0681a0b221a7c334b8068ef0d0c3d2787a470f47e1e8dc24a78494b762941251c24a3049430927e124ec249b8493309256e813dc825b604766086c80fd881db0037560661a0ae9a2fd245b9c8af2914c25af84b5e096b718d6825ab84b56096a616d4825a783b4e0969612d1c25a183b420f4be1e95c3d2787a470947e128f8351e8495f092b71456824ab84956092a61253c24a58494709286124ac24948492109064a80c02cb61b164502a80e530480c0596c342c80e5701ca608944100304851038280595c322a80e530380c230144a6d8129b035302416c0b2b8605501ca6220600c0301657078aa0394c0a0300e8d01c9a04038 13 8191 6 63 11 2047 19 524287
def cc_37_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8145f447911e407901d447405d006c211a64601006391ce013800d823210c022c10a821e307801e007020e3810a020808002000800008000 0x3422fe745bc88af8114c2d2f5f2560749c1257c24ad84957092a61253c24a58494709286124e4249286a58094a81a5603caa0394c0d2901e5101ca05b36c0f2d81a582d0300393cb06881a92025220394c0d2901e5101ca057048ba8bf7116eca2bd64530f6be1ed5c3da787b47094be1a96c352d04a570f4ac1a94c252786a4b0948e1a90c251e84a370946a1a57c2caf0695b0d2b41a55c3cab069530b2a41a53c1ca70694b0d28e1a50c1ca1049370926c124d6a1ac04b54076801a56024aa44030926d016d801da608b48096880ed02181841020a0079040c025b6513609e0c1000c01c903e020904b00e9001d183f02013078f80c239b405b60076a00ed3269a404b44076813091034a40494496090f00c241a204944928b31d1443dae87b55094ac129541d2703a420d4741a8d824ae84955092521248425af05b520947c1a8f424ab049550927c1a4f424193b0300d29012512102e41050 14 16383 6 63 11 2047 19 524287
def cc_37_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xae6329ce2e93aad6e1cb699565a61340306b54d60184a30806004a471480290050089c10f900d481a0032085830b001504202840007040e001030008 0x5c5f08c5b08c5705c5305b5f07b5b8335705b538134f07b4b08b4707b4304a5f05a5e04a5d04a5704a5505a5305a5204a4f06a4b06a4a04a4708a4606a4304a3f06a3b06a3a04a374523606a330495704956049550694f0394e0694b0694706943039420693f0693b0693a069377f136069330592f0592e0592d04c5f04c5e06c5d04b5f04b5b03b5904b5704b5303b5105b4f08b4b08b4705b4304a5f07a5d04a5b04a5704a5504a5305a4f07a4d07a4b07a4707a4505a4307a3f07a3b07a3707a330495f0495e0495d0494f0494e0494b049490494305942049410493f0493b0893a0493704936049330492f0492b0792a04927049260492304b5e04b5203b4e03b4205a5e05a5207a4a08a4605a3e05a3d0495d0595a05956049550693906931069290692105c5f05c5b05c5705c5305b5f05b5b05b5705b5308b4f07b4b08b4707b4304a5f04a5d05a5b05a5a04a5705a5604a5504a4f06a4b04a4706a4304a3f06a3b04a3706a330495f0495e0495d0594f0394e0594b0594705943039420593f0593b0593a059377c136059330592f0692e0592d03c5e03c5d03b5903b5103b4903b4107a5d07a5503a3d07a3504959049510494d0494503c5b03c5303b5f05b5e03b5b03b5a03b577a35603b5303b5203b4f03b4e03b4d07a5f07a5b07a5707a5303a4f03a4d07a4503a4303a3f03a3d03a3b03a3707a3503a330495f0495b04957049530494903943039410492f0492b049270492305b5e08b5a08b5605b520695a079560494d0393903931069290692108b5f07b5b08b5707b5304a5f06a5b06a5a04a5708a5606a5304a4d04a3f06a3b04a3706a330595e08956781360392e07a4f07a4b07a4707a4307a3d0494f0494b0894a0494704946049430492f0492b04927049230884f0884b08847088430782f0782b07827078230381b08c5a05c5207a5f07a5b07a5707a5307a4d07a3d0495f0495b0895a0495704956049530394d049310492f0492b04927049237604003c6004a6c06a607416c039686d164039600595c711546c13403b5003c5e03c5d03b5903b5103b4903b417225d6d25508a4d712450495d04955069490694103b506e05003a500695005b5e6f35a6d35605b5203b4e03b4207a5a6c25603a4e03a4203a3e03a3d0394d04945069290692103c5b03c5308b5f07b5b7335707b5303b4f03b4304a5f06a5b04a5706a5303a4f03a4d04a4504a3f06a3b04a3706a330395f0595e0395b0395a039577015603953039520394f0394e0394d0393f0393b0393a039376b136039336925403a5c03a4c08a4403a4c6626c03a4c0496c069606506003a34039386334403a4c6224406948049446104803b5903b510495d0495904955049510494d04945 15 32767 6 63 11 2047 20 1048575
def cc_37_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xc94d872eea95c44b6896816c62cee897992a163c6448c7eaae759ca137c66a94d4059e2abe0519899291089f8a389a4e8c3b885c60b800f201c0800e 0x5b5f05b5b05b5705b5305b4f05b4b03b4905b4705b4303b4105a5a05a5705a5605a4705a469d24508a3f08a370595f0595d0595b0595707955059530594f0494d0594b06949059470494505943059410793f0893b07937089330792b0792703b5903b5105a5e05a4e08a360495d0695904955069510594d0794505c5f08c5b08c5705c5305b5e08b469d25603a4e0595f0795b07957059530794f0794b0794707943069290492508c6c03c608d35408a3403c6808c6408a4405a3407a6c06a6004964079548013406a6807a6407a540496c0495c08b5f9b35b03b5908b579a35303b5105b4f08b4b08b4705b4305a5f05a5e05a5d05a4f05a4e05a428c23f08a3a08a3708a360795f0495d9915b06959079570495598153069510594f0794d8314b0794707945059430793f0893b07937731330792b0792703b4f03b4b03b4703b430594f0594b05947059430393f0393b039370393305a460594f0594b059470594305b4f05b4b05b4705b430594f0594b05947059430693f0693b069370693305b4f05b4b05b4705b430494f0494b04947049430493f0493b049370493305b4f05b4b05b4705b430594f0594b05947059430793f0793b0793707933058430883f0883b08837088330781f0781b078170781305c5f05c5b05c5705c5305b5605a5e03a4e9624c952440595f0595b05957059530794f0794b0794707943069299412804925931249202805b4e03b4203c5d03b5d05b4e03b420495d9005003c5e03c5d03b4903b4108a4d8d2450495d06959049550695103b4003c6003b6803b6005b5c8d35403c5b03c5a8f45603c5303b5f05b5e03b5b03b5a03b578e35603b5303b5208a5f8c2570795f8115b07957089530394f0394d07945039430393f0393d0393b06939039370493503933039310792b079270794f0794b07947079430884f0884b08847088430781f0781b078170781308b5605a5e08a560795f0795b079570795306929049258a02808c5a05c5208b5a08a5f08a5a08a5708a5603a4d0795f0895b07957089530494d069410793d0792b0792703b5903b5103b4903b410495d0695904955069510794d0794503c5b03c5305a5e8725603a4e0795f0795b07957079530394f03943069290492505b4f05b4b05b4705b4305a4f05a4b05a4705a4307a3f07a3b07a3707a330494b0594a0494704946049430493f0493b04937049330492f0492b0492704923058430883f0883b08837088330782f0782b07827078230481b04c5f05c5e04c5d05b5f05b5b05b5705b5304b4f04b4b03b4904b4704b4303b4105a5f05a5d05a5b05a5707a5505a5304a4f04a4d04a4b04a4707a4504a4307a3f07a3b07a3707a330495b0595a04959049570495604953049510494704946049450493f0493b04937049330492f0492b04927049230484a8504804a6c06a600696804964049548013407a5406a4804a440395c0394c0694882144039400695004b5a04b5603b4e03b4207a5a8025606a3e06a3d0495d0495505939059310692906921 15 32767 6 63 11 2047 20 1048575
def cc_37_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xd62b580d603580d603502d403500cf173c0cf03381cd07340cd03301c61abd79c4e547815204081020407e0df807a11a1258412102e6802e 0x3c5d03c5508a4a08a460495d0695904955069515b12925121bb13cba1300585c038540384cb802cb7024b2010b0024b0014b21240585c038540384cb103caf03405b4205a4f08a4b08a4705a439023d0594f0894b08947059436512f5a12b4f127221230384bbd02fbc02bb9027b6023b501fb401bb3017ae01303c5d05b42be25d05a4f08a4b08a4705a438f23d0495d069510594f0894b08947059436412f5912b4e12721123ad05003b4b0594f0594b05947059430393f0393303c5a05c5603b4e03b4205a5e05a5a05a5605a5203a4e03a4203a3e03a3d0493d0693904935069316312d581294c125201214835803b40a70300595c0f1540394ca501803b4b03b4a05b4605a4b05a4705a4303a3f03a330594f0594b05947059430393f03933a912fa812ba6127a412303b4b05a4f05a4b05a4705a4303a3f03a330594f0594b059470393f039330692f0692b069270692303b4b04a4b04a4704a4303a3f03a330594f0594b05947059430393f039330492f0492b049270492303b4b05a4f05a4b05a4705a4303a3f03a330594f0594b05947059430393f039336112f5712b4b1271e123038330982f0982b09827098230981f0981b098170981303c5b03c5a05c5603b4f03b4e03b4d05a5f05a5b05a5705a5303a4f03a4303a3f03a3d03a3b03a3aab23803a3703a36aa235a323403a330595f0595b05957059530394f039430393f0393d0393b0393a06939a2138039370393604935a113403933039316012f5612b4a1271d1230383aa0038 14 16383 6 63 11 2047 20 1048575
def cc_37_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc9991026 0x3c5e03c5205b5a05a5e05a520494d06949049450694103c5e05b5a05a5f05a5b05a5705a53c12450595f0595b059570595306949049456812f5d12b531272712305c5e03c5303c5203b4f03b4e03b4d05a5f08a5b08a5705a5303a4f03a4d08a4503a4303a3f03a3d03a3b03a3708a3503a330595f0895b08957059530394f039430393f0393d0393b06939039370493503933039316712f5c12b5212726123 12 4095 6 63 11 2047 20 1048575
def cur_37 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_37_6 (Nat.sub p 192)) (cc_37_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_37_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_37_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_37_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_37_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_37_0 p) (Nat.blt p 32)
def f_37 : Nat → Nat × Nat := unpackForestF 0x3052280b4f016975a976b817d702bba279744c2b813db82cb70495c08eb80fd701bae02f5e492bc1e58014af0695c04eb42800b47a0471408d69097d212ba70614849e940c52123a0469404e2809a50038016860293e752b00a4b986b730d4e60adcc1530148f2493249224912892249240a00521c80508c8ad18d5a35aa462570147f140a0051d80a37874ac028ce14240094f7f6af04511fda7c02567f26c0252c04a3be13601286f4d58049fbc13601276ec100049bba16c6b6aee2975c522b59566c6b4dc141b1ab362566b26c024cda52a2fc5f5f8b6ca9b194302fc5761688c291184242fc535f4ac024bd5a2fab45b5a6d8b41815a2babb4457090ad14c0495aa3582a8be5516d3db02803c4f0c05515d2da425a444b0905514d1e2ca4344478a254d68a8ad15b4f2b69682171042815b473d4687a0e0f41a15b432b2945613cac259bb5c376a05611cd0261a0442b086560fcac1d958372c28858170b41a160542b066540c0049394154028be0516c89b61116c23028441800a2b8f3441e2883c1200a298115c1669a2cd2464280b345170702cd0408ab06b4f0d69622970442806b470e4681c0e035a18115402298045100da781b4b070a006d1c111a02038036860406004918001f 8 11
set_option maxHeartbeats 0 in
theorem rc_37 : dagCheckRootsV4 m_37 g_37 ep_37 194 bds_37 (dagTraceF m_37 s_37 8 f_37) (cur_37 0) s_37 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_0 : treeBlockF 0 32 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 194 (dagTraceF m_37 s_37 8 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_1 : treeBlockF 32 64 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 194 (dagTraceF m_37 s_37 8 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_2 : treeBlockF 64 96 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 194 (dagTraceF m_37 s_37 8 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_3 : treeBlockF 96 128 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 194 (dagTraceF m_37 s_37 8 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_4 : treeBlockF 128 160 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 194 (dagTraceF m_37 s_37 8 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_5 : treeBlockF 160 192 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 194 (dagTraceF m_37 s_37 8 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_6 : treeBlockF 192 194 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 194 (dagTraceF m_37 s_37 8 f_37) cur_37) = true := by decide +kernel
theorem nj_37_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 194 (dagTraceF m_37 s_37 8 f_37) cur_37) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_37_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_37_1 h1 h2)
theorem nj_37_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 194 (dagTraceF m_37 s_37 8 f_37) cur_37) i = true := block_join nj_37_1 (fun _ h1 h2 => treeBlockF_at nb_37_2 h1 h2)
theorem nj_37_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 194 (dagTraceF m_37 s_37 8 f_37) cur_37) i = true := block_join nj_37_2 (fun _ h1 h2 => treeBlockF_at nb_37_3 h1 h2)
theorem nj_37_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 194 (dagTraceF m_37 s_37 8 f_37) cur_37) i = true := block_join nj_37_3 (fun _ h1 h2 => treeBlockF_at nb_37_4 h1 h2)
theorem nj_37_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 194 (dagTraceF m_37 s_37 8 f_37) cur_37) i = true := block_join nj_37_4 (fun _ h1 h2 => treeBlockF_at nb_37_5 h1 h2)
theorem nj_37_6 : ∀ i, 0 ≤ i → i < 194 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 194 (dagTraceF m_37 s_37 8 f_37) cur_37) i = true := block_join nj_37_5 (fun _ h1 h2 => treeBlockF_at nb_37_6 h1 h2)
theorem nc_37 : ∀ i, 0 ≤ i → i < 194 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 194 (dagTraceF m_37 s_37 8 f_37) cur_37) i = true := nj_37_6
theorem lb_37 : LowerBin m_37 s_37 g_37 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_37 kn_37 sub_37 gl_37 rc_37 nc_37

def m_38 : Nat := 0xffffffff00000000
def s_38 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_38 : Nat := 0x111f175f00000000
def ep_38 : Nat := 0x64000000000000e004800000000000e060a0000000011101200000000001110145000000000
theorem epk_38 : ep_38 = edgePack 0xffffffff00000000 g_38 := by decide +kernel
def bds_38 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 5, g_17), (m_20, s_20, 5, g_20), (m_22, s_22, 5, g_22), (m_25, s_25, 5, g_25), (m_27, s_27, 5, g_27), (m_3, s_3, 4, g_3), (m_1, s_1, 4, g_1), (m_6, s_6, 4, g_6), (m_9, s_9, 4, g_9)]
theorem kn_38 : KnownBin bds_38 := by
  intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_17
  · exact lb_20
  · exact lb_22
  · exact lb_25
  · exact lb_27
  · exact lb_3
  · exact lb_1
  · exact lb_6
  · exact lb_9
theorem sub_38 : ∀ b ∈ bds_38, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_38 : ∀ b ∈ bds_38, canon b.1 g_38 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xce0baaa4b8cc6d06c050e5005005005004a3291033001 0x6a4a6a46592d392959253921482dd029482520216c5e6a5e6a52592d392959253921482d7829482578213c5d6b4d6b455a495a413951592e3922484d8849484588416c5e6c526b5e3b4e5a495a413939592e3922484d7849484578414835381d4815495d493e6132892a4926485d684a6846803e2032382e882a882638224044382c30243a31495e6152794a4946493d392e3922505e2052784a7846483d382e582a582638226b4fc243b23ba14f3943393b9137592f3923484f7043783b4837482f1023381f881b48173813001f 12 4095 5 31 11 2047 16 65535
def f_38 : Nat → Nat × Nat := unpackForestF 0xd0a464318ec54f14de03e110c9522178c443090852108c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_38 : dagCheckRootsV4 m_38 g_38 ep_38 14 bds_38 (dagTraceF m_38 s_38 7 f_38) (cur_38 0) s_38 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38 : treeBlockF 0 14 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 14 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
theorem nc_38 : ∀ i, 0 ≤ i → i < 14 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 14 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := fun _ h1 h2 => treeBlockF_at nb_38 h1 h2
theorem lb_38 : LowerBin m_38 s_38 g_38 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_38 kn_38 sub_38 gl_38 rc_38 nc_38

def g_39 : Nat := 0x111f175f151f177f
def ep_39 : Nat := 0x40000200000064000000260000e0048000a0068000e060a040e060811101200101012201110145015101440
theorem epk_39 : ep_39 = edgePack fullMask g_39 := by decide +kernel
def bds_39 : List (Nat × List Nat × Nat × Nat) := [(m_37, s_37, 9, g_37), (m_36, s_36, 8, g_36), (m_35, s_35, 7, g_35), (m_31, s_31, 7, g_31), (m_33, s_33, 6, g_33), (m_34, s_34, 6, g_34), (m_29, s_29, 6, g_29), (m_30, s_30, 6, g_30), (m_28, s_28, 6, g_28), (m_32, s_32, 6, g_32), (m_10, s_10, 5, g_10), (m_12, s_12, 5, g_12), (m_38, s_38, 8, g_38), (m_11, s_11, 5, g_11), (m_13, s_13, 5, g_13), (m_14, s_14, 5, g_14), (m_15, s_15, 5, g_15), (m_9, s_9, 4, g_9), (m_22, s_22, 5, g_22), (m_17, s_17, 5, g_17), (m_5, s_5, 4, g_5), (m_6, s_6, 4, g_6), (m_25, s_25, 5, g_25), (m_1, s_1, 4, g_1), (m_23, s_23, 5, g_23), (m_20, s_20, 5, g_20), (m_18, s_18, 5, g_18), (m_3, s_3, 4, g_3), (m_27, s_27, 5, g_27), (m_21, s_21, 5, g_21), (m_16, s_16, 5, g_16), (m_24, s_24, 5, g_24), (m_19, s_19, 5, g_19)]
theorem kn_39 : KnownBin bds_39 := by
  intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_37
  · exact lb_36
  · exact lb_35
  · exact lb_31
  · exact lb_33
  · exact lb_34
  · exact lb_29
  · exact lb_30
  · exact lb_28
  · exact lb_32
  · exact lb_10
  · exact lb_12
  · exact lb_38
  · exact lb_11
  · exact lb_13
  · exact lb_14
  · exact lb_15
  · exact lb_9
  · exact lb_22
  · exact lb_17
  · exact lb_5
  · exact lb_6
  · exact lb_25
  · exact lb_1
  · exact lb_23
  · exact lb_20
  · exact lb_18
  · exact lb_3
  · exact lb_27
  · exact lb_21
  · exact lb_16
  · exact lb_24
  · exact lb_19
theorem sub_39 : ∀ b ∈ bds_39, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_39 : ∀ b ∈ bds_39, canon b.1 g_39 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_39_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xac0e908a20a802913e14c85021408502140820e0808201f067c01f007c01f00790de407901d057305c817105c406f0969535948540180001 0x1514000592400c840009c7c007c78007c7401f47001e17001414000c87000c84001313000c83001314000c840008c78006c70007c68003c60003c5c01c458009c54003c5000bb58009b5400ba5401b15801114000c85800c840006c6e006c62007c5a007c56009b66009b65009b4e00bb4d004a4e00994200984200b83a01616c01516000c860004b48009b44005a4401314801214400c84800e46c00d46000c86000b15c00a15400494c00493400c81800c84800c81800514000525400493401845f01745b014457011453009b5f004b5b009b57004b53009b4f004b4b009b47004b43004a3e01015f00f15b00c15700915300814f00714b00614700414302156f02056b01d56701a563009c6f006c6e009c6b008c6a009c67008c66009c63006c62009c5f003c5e009c5b007c5a009c57007c56009c53003c52009b6f009b6b01936a009b67009b66009b63009b5f009b5b009b57009b53009a4e009a3e00994200314000993200984200c84006756f06356b05456704e56300ec6f04b46b00ec6704646300ec5f04345b00ec5703e45303534e02c24202b16e02a16600395e02915602214e00214680245f7f845b70e4576de4536d835f6cc35b6c03576b03536a934f69a34b68434767834366825f65725b63d25762a25361b24f60a24b5ec2475dd2435a223f56523b3922372cf2332a815b22e1531d314b17414314a13b0c813306812b00112300003f 14 16383 6 63 11 2047 24 16777215
def cc_39_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xf96be40f903e01f803d43f503d40ee1f598d507501d307481cd17301cb070c8a96a2de6b812e045190444100ec63b00c89147828a0220002 0xf5b41eb503d6617aca3f1f81e3d40476078e40f1b81e368bc5e078ba12d7825290a97e1b2ec0e5b81cb30495e132ac0e5381ca6039467e2880e128642404a3c764e0e85f0643804c581d8a812d6075aa382586e2a832161eab7bc56b72aced958c763784c6b1d8ce1318c762f84c5b1d8ae1314c75b784b6b1d6ce12d8c75af84b5b1d6ae12d4c252104a321328c3a4d8c092171242c2d8585b1913e04a70622f8504906438121442428813160762a0bb54094b0bc95170aa11124190b0d15bd9ab5b05675aac62f1bc26358bc67098c62f17c262d8bc57098a612d385d3784a6b174ce1298c5d2f84a5b174ae1294c5d1a899461724c0c4905c1506c6f0d8d61b19c363186c5f0d8ba1b16c1e2c86c570f8aa1b14c1e2886b6f0d6da1adac35b38eb650d6c61ad7c35ae86b5b096b21ad5c4daa86b53096a22ad3c55a58ab4715686231bc3e3688c6b078d22319c3e3288c63078c22317c462d88c57118a622dbc4db688b6b096d222d9c45b288b63096c222d7c75ae88b5b116ae22d5445a98db4f1b69636d1c6da188862190c01f5bc36b707d6b11ad41f59c3eb307d630dac41f1bc1e358ac6a0f8ce1f1981e318ab6f156d62ad9c55b187b5f136ba1ed6c25ac87b570f6aa1ed4c25a883b4f1d69a1ed2c3da387b4507686131a0763206b6c096d036d9025b003b5c096b02ad501da80eb7c096f01edd025b826170190e013160762a03b5c096b03ad501da80ba54482b03216142b7a756b4aace8d58c263784c6b098d41319c763304c63098be1316c262b84c53096de1adb825b584b6a096ce22d9825b184b62096be0ed7825ad84b5a096ae1ed5825a983b520d8d8371a04e3206c600f8b00f1405db409b643028032100463c06c70078b82b1604e2a03c502e28032100a8980c830 14 16383 6 63 11 2047 19 524287
def cc_39_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8da5190a2c1c5808a830c26180420484010315caf37486916c5358a02e8b4c4494111451b1e34866900c63154e1eb03910567045a07840f00142800a 0xfd6e1fac4ecd38252704a42c046a168d034b708966072bc0e5703cab079544c29c7851af897079260b2481b1b2d89206c6cba2e1581c2d89203d6d0d8da26db425b489b65096c2e88fad0b131132b04680e5703caa07924ae4e1585f03cba0395c0f2a80f9f81f3e8fd7e1fafa3f5b81eb48fd6207ac23b1f45e3c8ec75178e2e4d3b09395e27060485705fac8be079760f2e81a5b844b30395e072b81e5583caa2514e3a28d541c8643804b4e094841a5b844b30395e072ac125385ca304b4909682169285d190696e112cc0e5781cab0594e1727c2e4d9c1a704a4e094843e8d434b708966072bc0e55920a71b1461f25c0e4981c9203d6a1facc1b1b81e2f09b4d0969226d1425a0b723ea0294b84c81f3e83e7a1fcec0f9d47ebf03d7d07adc0f5b41e2e83c5a178b34d1601e2b0ec551d8a80f1441dab523546c69c0e96a892c2d2420d2fc225d81cb703966072bc0e5701cab4f1544629c685181c2d0c8581b2d81e5901cae07954178da2f19445b303b5e0f6b41ed581da904b4e0949c1250876bf0bd7d17aea2f5c85eb50ed661d8ec2f1d41e370bc6a9a8cc0f1885e2f0bc5d096bc1294834bf08976072dc2a59824af0495c132ac6455024a70494c1728d305105c250c8480b4681e5502c924a260922d81e5901cae07954190c02f1b45e350ec66178ca1adb81daf07b5a0f6ac0ed4825a704a4e092846e0c864180bd7d17af43b5d85eba8ec7e178fa0f1b85e3548466078c42f1785e2e84b5e094a41a5f844bb0396e152cc125784cab0494e092982e51a38a20a97c112e82a5b044b20bc6a1d8cc2f1745e2a86b6e116d422d9835b107b560769c1293824a11b832190602f5e876bb03d6e17ada2f5941eb10fc7e178f5151d85e390ec66178ca0f1781e2e84b5e094a42a5f86cbb0396e0f2cc125784cab0494e092982e51a20a205a340b249089c208be08974152d8225901e2e8bc550d6dc22da845b306b62076bc12d38252704942 15 32767 6 63 11 2047 19 524287
def cc_39_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xc11f55b6a225344a68145228a04f0989550b1e083bfc57f02f32de213bc27294baad6c22d80578e76e48f78bd815882b004a302da048401200200001 0xbc5809c5405b54802580697c089740396c079640395c059587f154039501112c0c8580c8188556f8456b815677e56309c6f09c6b09c6709c6309c5f09c5b09c5709c5305b6f05b6705b5f05b5705b4f05b4e09b420596f0696e0596b0596a059670896605963059620595f0395e0595b0595a059570795605953039520594709946059450593705936059350592d0312c0581a0c81806c6c0bc6809c6406c6003c5c0ac5809c5403c5009c7c07c7807c740bc7009b7c0bb707a1700c87003c5c0bc5809c5403c500bb5809b5405a54781580c8587c56f7b56b795677756309c6f06c6e09c6b08c6a09c6708c6609c6306c6209c5f03c5e09c5b07c5a09c5707c5609c5303c5209b6f09b6b09b6709b6309b5f09b5b09b5709b5305b4f05b4e05b4d05a6f05a6705a5f05a5709a4205a3f09a3e05a3d05a3705a3509a320697c089740696c049680d964049600c8180396c079640395c049580a954039500c8180696c0395c07954079240c8180c860732707217c0497807974049700696c089640395c079540c8700c818039240c81803b440c84804c580ec5405b54702580395c049586f154039500c8580c8187556f7456b715676e56304c6f04c6b04c6704c6304c5f04c5b04c5704c5305b6f05b6705b5f05b5704b4704a4a0496f0696e0496b0496a049670896604963049620495f0395e0495b0495a049570795604953039520494f0494e0494d0493705936049350492d0481a0c8180f96c0596811964059606b2701197c0597811974059701887c0c8706c56f15d6b6a56715d630bc6f0bc6b0bc670bc630bc5f0bc5b0bc570bc5305b6f05b6705b5f05b5705b4f05b4e05b470bb420ba4a0596f1196e0596b0596a059671196605963059620595f1195e0595b0595a059571195605953059520594f0b94e0594b0594a059470b94605943059420c86f0c86b0c8670c8630c85f0c85b0c8570c8530b84f0b84b0b8470b843c756fc456bb9567b6563b346f0bc6bb14670bc63ae45f0bc5bac4570bc5305b6f05b6705b5f05b5705b4fa534e05b479c3429724a1196f9616e0596b9516a119679416605963931621195f0395e0595b9215a119579115605953039520b94f8614e0594b7d14a0b94776146059436d1426901a0c81803e7e03e7d0fd7a03d790fd7603d710fd66645650ec6d0bc690ec650bc613d34e342420697e089760696e0696c0d9660d9640395e079562814e2114605a340395c0795405924662706517c079740395c079540c8700fe7e03e7d03e7503e726457603d7503d6e03d6d03c5d0bc590ec5503c513c34e332420697e089760396e0396c039660a9640395e0395c039560a9542714e201465b16c580600fd7c622345d17c079740395c0795407924570700c818 15 32767 6 63 11 2047 20 1048575
def cc_39_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xe503c31f4cee980d301a11732458f69e4f12a9d73b06a4bd4709cd43198432826500c8097082d045a00b20938b12d21d202a40483080408200628003 0xf93404c580ec549f3549e25805958119540c858a456fa356ba05679d5630bc6f04c6b0bc6704c630bc5f04c5b0bc5704c5305b4e0ba4a0b96f0596b0b967059630b95f0595b0b957059530594b0994a0b94709946049430b9350b81a11a7c05a701097c099700c8700bc5809c5405b5405a5811a5409958109540c8589b56f9a56b995679856309c6f0bc6b09c670bc6309c5f0bc5b09c570bc5305b6f05b6705b5f05b5705b4f0bb4e05b470bb420ba6f05a6b0ba6705a630ba5f05a5b0ba5705a530ba4f04a4e0ba4d05a4b09a470ba4505a4304a420e96f0996b0e967099630e95f0995b0e957099530e93d0593b059370b9350592f0492d0b9270e925059230b82a05d6f05d6e05d6d06c6f06c6b06c6706c6306c5f06c5d06c5b03c5906c5707c5506c5303c5106b6f06b6b06b6706b6306b5f06b5d06b5b04b5906b5709b5506b5304b510ab4f0ab4b0ab470ab4305a6f05a6d05a6705a6505a4f05a4705a3f05a3708d6f08d6b08d6708d6308c6f08c6b08c6708c630bc5f0bc5b0bc570bc5305b6f05b5f05b5705b4f05b470596708966059650595f0395e0595b0595a059570795605953039520594f0494e0594b0594a059470994605943049420593705936059350592d0581a0c81805d6f05d6e05d6d08c6f07c6d08c6b03c6908c6707c6508c6303c6108c5f08c5b08c5708c5308b6f09b6d08b6b04b6908b6708b6508b6304b6108b5f08b5b08b5708b530db4f0bb4b0db470bb4305a5f05a5d05a5705a5505a4f05a4705a3f05a3706d6f06d6b06d6706d6306c6f06c6b06c6706c630ac5f0ac5b0ac570ac5305b6705b5f05b5705b4f05b470596f0696e0596d0595f0395e0595b0595a059570795605953039520594f0494e0594b0594a059470994605943049420593705936059350592d0581a0c81807d6f03d6b07d6703d630ac6f0ac6b0ac670ac6303c5f07c5b07c5703c5305b6f05b6703b5f05b4f05b470596f0696e0596b0596a059670896605963059620595707956059550594f0494e0594b0594a059470994605943049420593705936059350592d0581a0c81807d6f06d6e07d6b08d6a07d6707d6607d6306d6207c6f03c6b07c6703c6305c5f05c5e05c5d0ab6f0ab6b0ab670ab6307b5f09b5d07b5b04b5907b5707b5507b5304b5103b4f07b4b07b4703b4305a6f05a6703a4f05a4d05a4705a4505a3f05a3706b6c04b680db6404b6003b5c07b5403b5c04b580ab5403b508d1608d1380ec7c04c708e37c04b7807b7404b708c1700c87003b44891488913804c580ec5403b6c07b6403b5c04b588a35403b5005a54881580c8589056f8f56b8b5678756304c6f04c6b04c6704c6304c5f04c5b04c5704c5304b6f06b6e04b6b04b6a04b6708b6604b6304b6204b5f03b5e04b5b04b5a04b5707b5604b5303b5204b4f04b4e04b4d05a6f05a6705a5f05a5704a4f04a4d04a4705a450494a0493a0696c059680d964059600395c079541812c0c8180697c089740395c059580a954039501712c0c81815128079240c828151600c860832708217c0597807974059701412c0c8700c81808a6407a5413128039240c82803b48131480c848 15 32767 6 63 11 2047 20 1048575
def cc_39_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc89b5136616c81d58f7cbed68d5178f6d1e0230339b26f8eadc95a029873b606f1c77a0ec01d803b006e20dc0179007a00e001c0038006040030000 0x5e7cbf170118700c8605f2701197cbb0700c8180c8281a8240c818bc2701197c0797807974bb1700c8181a81403e7e03e7d0fd7e0fd7d0fd6e03d690fd6203d610ec7d0bc790ec750bc7105b7d05b75a834ea0342c3272c02709924abe17e1197d1197c0797a0597905978079761197507974bd17205971059700696e0896a08966069620395e0795a07956039528b14e8114a7914671142ba0720c8706a01a0c8180eb4e0eb4209a4a0696e0896a08966069620395e0395a03956039520e94e0994a099460e9421581a0c818a734e9e34206a6e08a6a08a6606a6203a5e03a5a03a5603a528824e8024a78246702420994a099460f93d0f9350392d03925039211582a0c82803e7d03e7a0fe7603e750fd7e03d7d03d6e03d6d03c5d03c5a0bc590bc5803c560ec55b845403c5103b5d03b5a03b5605b5505b54a634e9d34203a5ab72589824a0697e0897a08976069720396e0396a03966039620395e0395d0395c0395a05959059580395611955119540395203951039508714e7e14a771466e1420385a0c8581581a0c818b52701197c0597807974059700c8180be7e0be7d0ed6d03d69b456503d610bc7a0bc790ec760bc710ec660bc6505b7d05b7505b6d0eb6a0bb6605b6505b640bb4e0bb4209a4a0697e0897a08976069720696e0b96d0696c0b96a05969059680e9660b965119640696205961059600395e0a95a0a956039520494e0994a09946049420e86a0c8680b81a0c8180796c059680d964059600395c079540c8180be7e0be7db257d03d790ed7503d710ec7e0bc7d0ec6e0bc690bc620bc610bc5a0ec560bb7e05b7d05b7c05b750eb7205b6d05b650bb4e0bb4209a4a0e97e0b97d1197c0897a0597905978089760b975089740b97205971059700696e0896a08966069620395e0a95a0a956039520494e0994a09946049420b81a0c818b02701197c0597808974059700c8700c8180fd7e03d7aaf57603d7203d6e03d6d03c6a0bc6903c6603c6103c560bc5503b6d05b6503b5d03b5a03b5605b5505b540bb4e0bb4209a4a0a97e0b97a0d9760a9720396e0396a03966039620395e0395d0395c0395a0595905958039560b955119540395203951039500494e0994a09946049420b81a0c8180a97c089740895c059580a954059500c8180ee7ead67a0ee760fe720bd6e0bd6d0bc7a0ec7603c6e03c6d03c5e0bc5903c520bc510bb6e05b6d05b6c05b650eb6205b5d05b550bb4e0bb4209a4a0a97e0b97a0d9760a9720e96e0b96d1196c0796a0596905968079660b965079640b96205961059600395e0795a07956039520494e0994a09946049420e8620c8600b81a0c818a92701197c059700c87004c580ec5404b580eb54a725805958119540c858ab56faa56ba8567a65630bc6f04c6b0bc6704c630bc5f04c5b0bc5704c5305b6f04b6b05b6704b6305b5f04b5b05b5704b530ba4a05a3a0596f0596b05967059630595f0595b05957059530494f0594d0594b0594a0594709946059450593b0593a0581aa21340ec7c04c70a12701197c059700c870 15 32767 6 63 11 2047 20 1048575
def cc_39_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xd481a026e76dcc0b9817302dc2db80b29332ce58349c593811c2e38046828c05064a0c040c378a4b2fcff9952b29824c1c43586870d001a0002c8001 0x8b6a02db300ed78076a4de26602d2b0129380b47c0b94a742b7b9d5adc8acee156305e378131ac178ce04c6305e2f81316c178ae04c5302db7816db80b6d608b6a02db3816d980b6c606b6202daf80ed780b6b607b5a02dab816d580b6a603b5202d37b7c9a80b4ce05a6602d2fb749680b4ae05a56025278129380948404a3f0251f0128f41729405932018980429f0134e0d917c024b80321c0098b009c54075ac02ed50134b010a54024ac35c550190b0db56f6d2b5b6159dacac604c6f0263581319c098c604c5f0262d81315c098a60bb6f05db582ed9c176c60bb5f05dad82ed5c176a604b4f025a5812d1c0968609a6f04d3582699c134c609a5f04d2d82695c134a609a3f04d1d8268dc134660496f024b581259c092c60495f024ad81255c092a60493f0249d8124e80926e0b936024998120681f2f81397407cb60125a02f2c804960680b604e5902b2b8cc15404c9234c9c1a42f80497809cba0125c19e2d8139640acae32c5503b0f80c870680b00761b0290d80c860026b70135b41f8dacf46507e2e80f1659c8aa03c51025b4812d84096aa0ba6d05d3282e974174aa0c86d06432832164098c0cc1600ec3603f5b827ad413d6607eb10571a9968cc04c5e0262e80ed740969204b4105d2e82e9541749a0ba4501c288321341908ad456f0aeb5b4559c2bac604c6f0263581319c098c604c5f0262d81315c098a60bb6f05db582ed9c176c60bb5f05dad82ed5c176a604b4f025a5812d1c0968604a4a05d190125bd9a2dc0496b024b501259c272cc04963024b101257c2b2bc0495b024ad01255d942ac04953024a90124fc1727c0493b0249d0124dc1726c04933024990124b4190de0c86b0643383218c190be0c85b0642b83214c1707e0b83b05c1b82e0ce90adf4456b97ab3ca158e4a8de04c6b91a3381318e408be04c5b8f22b81314c176df1b36b05db3c58d8c176bf1335b05dabc38d4c0969e0bb4b05da3812d0daa4942c232848b7c205b8092d70716a810b3c04598092c6fe1627a0af80e578092b6f315a750abba4558092a60395205c9f8124ecda2740b9376e09b0124cdaa25ac901a0640c00f9f807cfa0fd7a01ebc83f5d807ae20fd6662ab283b1b4178d20ec6505e30816db40b6caab34e521a126c9280d2fc0897a044bb01a5c80d2dc0f96d034b60365a80b2d20596806cb30465941b2c80696202cb0816580072bc0795a03cab00e5492029c8514a3e0a31d4508d80340c818064143189c0232f80597803cba0165c0190e00c81807f3f00f9f407cea03e7262abb00f5d407adc03d6d01e2e82f1641d8aa03c5101dae816d555469ca33424d12501a5f8112f408976034b900e5b8072d40396601cb100e578072ba0395c01cad0165640b2b00395608caa82a550072a40395101ca823c539082947b1463a0a1056068190300fd7c5f93e01e9e00f4e85f2705e0380320a01fadc0fd62549a7284d080d4dc08a6a0453301a988074bc07a5a03d2b00e9491849c8324a3d1231cc90813294099466109eb044d40f25a079252f8909ac0a8190500c860 15 32767 6 63 11 2047 21 2097151
def cc_39_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f6b1b0e283c4c185130a02120c24084810025b532b2e528ea40540227044c8691211e12189304c30c0504088610041f042e405810a8209301200009 0x1b5bc0dad606d67036b18131bc098d604c670262f81316c098ae04c53035b781adac0d6ce06b63055af82ad6c156ae0ab53025a7812d2c0968e04b43024b781a5b8092da0495f01caf012574072b80495b024ad01255c0f2ac04955800aa01254c072a40494f024a70125340927e0493d0249d8124e80926e059360249abfc4d0092660492d0240d032061f22d8079540ac0c3f49c0092f0049707c0b60365900f2a81581803c923ec9c1e22f80497803cba0125c1ec2d8089640643804e061f22c0f857401eb43dd5900d8f8f64740363600f1a1e28c803c6001f3d3f19d81fafc03d7a7d2bb00f5c807adc03d6d0263480f184098aa03b6d05db280ed74176aa04a4a05d193d45f8092f40d976024b900e5a8092d20496801cb300e588072c20396001cab0125540f2a80b93e0249d02e4d8092640492d0240d0560600fade03d6b03eb380f58c098de04c6b0263381318c078be04c5701e2982adbc156d60ab67055b180ed7c0f6b607b5701da9812d3c0969604b47025a18125bc0d2dc0496b024b501259c112cc04963024b101255c0f2ac04955024a78125380929a0493f0249d8124e80926e05936024998124b4090340c818054be0225d0072b804958054aa012540270300c86004d383c45f0190e01381801cb6012560072a015818054b600e5719803004d70771380125e0092e00a96c760b200e5719603003d600263001b5f007af007d7407eb80235a01fac007c7c01e383b11901fcfcf267a7833b03f9c9deaf4ed576026b70135b4078da04c590262882edb4176ca0bb5d05daa812928174640a97e024bd3ac5d8092e40396e01cb680e5b0072bc0495a024ac812560072a404951024a802e4f8092740b936024990124b409034ca01803eb781b5b80fad608d6a03eb381f5980fac606d6203e3780f1ac158d407c6703e3300f18c098be04c5e0262e82adbc096d60ab67025b180ed7c076ba03b4f025a5812d240768604b410553782a9ac154ce0aa6303d2f8169740f4b607a5702d2a81e94c0749e0ba4d03d2581e91c0f48a03a430251f82e8ec1746e04a3302db6036da00b6c806b6003dac00ed400b4c81813001dae02ad600b6a803b5002d2a05c4c009468151200a898016df00f6f005b74731b80169d1ca2e0141300643804c4802626004c580762a01eda0076c003b5c719ac016d50076a005a54710ac0444c0190b005b6e035b101ed680b6ac05a667012b0129380b47c0b94a 15 32767 6 63 11 2047 21 2097151
def cc_39_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xf1cfdb23a256e19db05b6035c4688cc5af8322ee6575aae035b06a44d20a992d2f0e503c9828e92f7998f8266e490e8e1118121082f4c2ec02eb8017 0x13cfd1f67a04f3b03f9c809adc04d6d0263d0271d8078dc03c6d01e2f013164078a404c5105db6826d94176ba0bb5504da4812d04094940ba32054bf0125e81b2ec0497204cb70125b4292d80395e024ad00e548092740b93602496826188190c00481a0640c0365b0092d007964024b000e5700f2a8e01340640c02ed58094dc05a6a02d33012988074bc07a5a03d2b00e948172940bc7e05e3302edd8076dd1d366025af026d58174b40697e044bd0225d80d2e40396e054b502a598072c40b9456f8a20124e4092700b9358e09a02e4b4170340c81803caa01e492344c11916c024b401e590092c00395c03caa032060176cc05a6e025350129980b4c403a5e03d2d01e958074a40b94a08c150320a0178ec0bb7e01db7460d98096bc09b5605d2d01a5f8112f408976034b900e5b8152d40a96601cb10124e4092700b9358b89a02e4b4190700b81a0640c02a5f0092f008974024b802a5b0112c8de1340640c02ed980d4dc08a6a0453301a988074bc05a5a02d2b00e948172941182a0641402f1d8078dc0fb7e8a9bb02ed98096bc09b5605d2d02a5f8172f40d976054b900e5b80f2d40796601cb102e515ba288049390249c02e4d6282680b92d0641c02e0681903008924064304489c2222f804978044ba0125c0152d80896406438032060076ac06a6e045350229980d4c403a5e01d2d00e958074a40b94a01e3303edfa206ec03b6e025af026d58174b40a97e05cbd0365d8152e40396e01cb500e598072c4049390249c02e4d61e2680b92d05c0d032061f22b80a9546800c4349c0092f004970044b23e0570152a8cf01803caa01e492164e0f117c024bc01e5d0072e0f715c03caa0321c19c03004e7e0273e83f5f618aea0fd6d01eb4c2959407ac204c7902638813194176fa0bb7505db682ed94094940ba32024bd0125e4092f00f976024b90125c4092e00f966024b2822591ea2bc0495a054ab0125481727c0493a05c9b0124c80925a0481a6680c0135bc09adc04d6d0363781b1b40d8d606c670563281b18c0d8be06c5d0362d80f1640d8ae07c550362980f144096d604b69035b3812d8c096c206b57045aa82ad3c096960ab47025a181a9bc0d4da06a6b0353382e9940d4c606a5f02d2e81a96c0d4ae05a550352982a93c154960aa47055218128fc174760ba37025198235bc11ad608d67046b18131bc098ce04c630262f81316c098ae04c53045b7822dac116ce08b6305daf82ed6c176ae0bb53025a7812d2c0968e04b43024b3822598092ca0495f01caf01256c092b40495703cab01254c072a40494f024a70125340927e0493b0249d0124dc0b26c0493302496812068190300696c01cb4036590092c00d95c03caa04e0600d2f804968024b004e0600d2d81381801f384109c0092f004970034b6036571d82a8138180273f0139f60cafa03d79782ba80f5c60aadb035650263e8131a4098c20bb7d05dba82edb4176ca04a4a05d1903e5f8092fa0697c07cb70125a8092d204968024b1012584092c00d95e024ad3ac558092a40b93e0249d02e4d8092640492d0240d04e06009ade04d6e026b68231bc0f8da08c6b01e3482319c0f8ca08c6301e3082317c1b8ba08c5b0462b823154118a608b6f035b6822d7c096b604b59025a9812d441b69e04b4b06da3812d0c114de05a6d0453582299c0b4ca08a630452f82e974114b608a570452a82294c1749e0da4b05d2383690c0947e0ba3b05d1b8128cc0d8be06c5b0362b81b14c096be04b5b025ab812d3c0969604b47025a181a97c0d4b606a570352981e93c0f49607a4703d218128fc0947604a370251981b17c0d8b606c5703629812d7c096b604b57025a7812d2c0968e04b4302d2f81696c0b4ae05a5302d2781692c0b48e05a430251f8128ec0946e04a33 15 32767 6 63 11 2047 21 2097151
def cc_39_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xcf899723242e480c9018242f835f00bd057126d43da80b5016612b65c9b58aa30931e4bbb457680d95149aa708469e6894c238fa31a9228340f08007 0x1b5800d8d803c60064300139f007ad806d600363600f1827c2e133070064300269c00f2e8d912c0643834806007ada04d6901eb28135840d8da03c690363280f1840f6ca05a6d02d32cec589b2274321229d0310321800d2d80396401cae01a5526e2680c8189b8b04c8182704e0f117c034b600e590072b8069549b09a4c41c0190300a96c044b200e5700f2a8079240640c06a050072c8069549909a032062684e13317c03cbc01e5d2622e00a96c044b200e5700f2a80c8180d40a00f9f807cfa0fd7e07ebe83f5b807ad20fd6201eb08271f4098f209c750263882edf4176eb432729f938360928604653d17e9e0bece45f00f2f404979024bc01e5d9e02ea079749a8b90125c4092e00696e860b682a5b0112d408966818b28225900d2c40395e7e0ae80e5700f2b407956768aa81e550072a47113a7209b3604b6600e40c8706880d032060134940ea32034b70225a8112cc0696201caf00e568072ac0395204ca703e5341d2740e93604c9684a068190300ea4a034b70225a8112cc0696201caf00e568072ac0395207496846068190300fa4d04d250269181f48a0696e044b50225980d2c40395e01cad00e558072a47013a7109b03e4b81325a0392a01c9300e49407248039220ac0d032060134b00395c6b8960321602b03003d6d01eb503f59807aca06c6e026350131980d8c403c5e01e2d00f158078a403b4d02d2681691654294d713a178910561281909003e7d01f3d03f9d807cea0fd7e01ebe80f5b807ada03c5d01e2d013164098b003c5604e2acb9150078a203b5d01dad4b4d60076ac0bb5505daa00e96a584b0d624a1691901a5f8112f408976034b900e5b8072d40396601cb100e578072ba0395c01cad012564092b003956958aaca4550072a40395101ca81b84e9c226cd612d01c2d0321602b0340c818859380365f0092f00797401cb800e5700f2a80c818026b501f174078b207c5501e28812da4096c20ba6d05d328169740b4aa0493a05c9104a168190b004e7e0273e8275b407ad32756501eb08131e8098f209c7602638827198098ca0bb7d05dba826db4176ca09b49025a0812928174640497a044bb0125c8132cc04965930b200e578092b40a95601ca90124e81726c0492d04c350321a0090340c81803cb600e5a01b2c80496001cae01e5501903004e7e0273ec915f407af209d7501eb88271f8098fa09c6e02634813188098c204c5a04e2b02edf4136ea0bb6d05db2812928174640997e024be83e5f00d2dc0496a024b100e578092b40a95601ca90124e81726c0492d0240d032061f64e00a97c024bc0225d0092e00a96c044b20321c01903006c6e046350231980d8c403c5a025ac80ed44074ba0ba5502d26816914092740b92207ebf00f5ea44aec03d7201eb700f5b4078d404c6901e3300f184078ac04c5501db682ed94076ba0bb550252502e8c8152fc0497a06cbb0125c8072d40396601cb100e558092ab211540249d02e4d80925a0481a0640c02a5f0112e80895c024ac02a550092a00c818 15 32767 6 63 11 2047 21 2097151
def cc_39_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa069e6f9e019cc591ad900685e97aec6fec646e58ee4d6e426c4144404440403e873e803c4932e626b126021aed198516cb16420b2d080c0800080008000020 0xf2d80996806cb201e580072b807954af2be80f5e417aea03d7105e3f0271f4138f804c7904e3a82f1c8098e210c7004e36827194176fc0bb7d05db703ad881d6b40bb5605d210168e8172fc0e97d084be0165e8132f20597802cbb02e5d40b2e80b97204cb88265c00d2dc0896a044b301a588072bc0a95a054ab00e5480b2740593605c9682e1c8190e004924ae1380425f0112f00897404cb803f5f807af55b57601eb900f1b4138ca03c5d01e2d013164218b003c5604e2a827150078a203b6a01db300ed58176aa0ba4202d1d02a5f81b2f40d976054b900e5b8072d40396601cb100e578072ba0395c01cad026564132b003956074aa842550072a40395101ca80164e80b26c0b92d01c2d032160152f808974044ae026560152a80895005f3f5659e817cec0fe7204e368131a4138ca04c6104e2e8271541d6f40bb7601db700edb4076bc03b5205d210168e8152fc0d97a06cbb02a5c8172dc0e96d084b60165a8132d20596802cb302e5940b2c80b96204cb0826580072bc0795a03cab00e5480b2740593605c9681b5bc0dadc06d6d0363781b1ac0d8ce06c630362f81b1740d8b603c590362b81f1540d8a603c51035b781adb40d6d606b6704db281ad6c096b209b4f055a5826d1c1568606a6f0353581a99c0d4c606a5f02d2e81a96c0d4ae05a550352982a93c154960aa470552183a8fc1347609a37075198235bc11ad608d67046b18231bc118d608c6304e2f82716c138ae09c53045b7822dac116ce08b6306daf836d6c1b6ae0db5304da7826d2c1368e09b43044b3822598112ca0895f01caf02256c0f2b40895703cab02254c072a40894704ca30225141127e0893b02c9d0224dc0b26c08933044968235bc11adc08d6d0463781f1b4118d603c690463381f194118c603c610462f82316c118ae08c53045b1812d84116be09b5d045ab822d54116a609b4f06da5826d1c1b68608a6f02d368229ac114ce05a650453182297c114b608a570452983693c1b4960da4706d2183a8fc1347609a3707519822188190c006d6f036b581b59c0dac606c6b0363381b18c138be09c5b04e2b82714c0d6de06b6b035b381ad8c156be0ab5b055ab82ad4c1369e09b4b04da3826d0c0d2de0696e034b681a57c072bc0695b034ad01a55c0f2ac0695301ca901a51c1328c069450349f81a4ec0b2740693702c9b01a4cc0d25a0681a0640c01f5bc07ad607d6701eb18271bc138d609c6704e3180f17c0f8b603c53055b782adac156ce0ab6301daf81ed6c0f6ae03b5304da7826d2c1368e09b4303cb781a5b80f2d60796a03cb38225980f2c60696203cab81e5580f2aa0794704ca301e5140f27e0793b02c9d01e4dc0b26c0793303c9681e0681903007d6f036b701f5ac11ad407d6703eb301f58c0dac407c6f01e3581f19c078c607c5f03e2f01f174136de0ab6b04db382ad8c076a603b5101da7826d340f68e07b4501da182a9bc154d60aa670553181e97c0b4ba07a5b03d2b8169540f4a603a4f03d2581e91c074860ea3f04d1d8268dc1d46605b6c06db4016d900d6c003b5c055ac016d50076a005b7c03dbc016dd01d6e005a7ca78b80321c0178b009c5401dae03ad600b6a803b5002d2a534560190b15156fa82b5d3959e98ac609c6f05e3582719c178c609c5f05e2d82715c178a605b6f02db7016dac116d405b6702db3016d8c0d6c405b5f01daf016d6c0f6b405b5702dab016d4c076a405a6f02d3381697c0b4ae09a4a02d238169180b47e05a3e02d1edcd5bee0ad765567b12b18271bc218d609c670863182717c218b609c5708629d7cdbc1d6d75d367075b1d68d7c1d6b758357075a983ad3c1369609b47075a1b549092e4741096fab8b70265aeac2d410967aa8b302658ea82c41095f01caf02656ea62b410957a90ab02654c072a40e93f04c9d9f44e81d26f4b13604c99b544b40d2d81781801f3f00f9f41faf403d7907ebb00f5c41facd4656504e368131a4138ca04c6105db682ed95b649434232034bf03e5f40d2f80897a044bb4145d41b2e806972034b703e5b40d2d80d96a024b48125a01b2cd4916506cb201a588092c20496001caf01e5680f2ac039523a89d3a04d9b625ad401a0640c01a5b0072b80795403c920320628e4e0f117c024bc01e5d0092e00696c044b200e5700f2a80c8700640c00e5702b0300fe7e01f3e80f9d407ce54657601eba80f5b807ada03c5d0262c827154078a203b5d05daab68928664640697e044bd0225d80d2e40396e01cb680e5b0072d403966778b282a590072c40395e01cae80e570072b404959024ac00e55a8a2aa0a95401ca900e544072a07413a7389b3684b42b0340c81807ebe4f85f00f2f0079749c0b802a5b0112c80395c03caa01e492680e00c81807eb703f58a8449a09a4a04d235049140d2dd0d16d054b60225a8112cd04165034b100e579fa2ba0395c03cad01e559dc2aa0795401ca91cc4e9ca26d4012e04c9681e4a80f24c0992503c924e0489a60340c818 16 65535 6 63 11 2047 21 2097151
def cc_39_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x9343930192c192c0920389637bb7702e643059aa4cf3432742c1414637a735c735c035c02f992f802ec32e032dc12dc02c8521eb1e0f18570bb30b4109c60027 0xc01265fc900190800c828bd8905ec8d0072b80695401e2f81b178078b603c5301e2901ad7c116b608b57035a980ed3c0769603b4701da181a97c114b608a570352980e93c0749603a4701d21e1c8ff0c47784237c111980e56c072978113fa009ddf84de702677d12f2f895df049ef424603d6f01eb700f5b4078de08c6e01e3680f17c118bc03c5b01e2c80f14c078a403c51045b7826db4116d604b69045b3822d94116c604b61045afe40d74116b608b57045aa822d4c0769e03b4b01da380ed0c114de05a6d0453582299c0b4ca08a630452f82296c114ae08a5301d2780e92c0748e03a43c791fe388ef1646f88233044b15e4580112a40394a0443103218007ade03d6b01eb380f58c098de04c6b0263501319c1b8cc04c6301e2f80f178078ae03c5301e29012dbc0d6dc04b6b025b5012d9c116cc04b63025b100ed5c076ac03b4f01da700ed34174de0ba6b05d3382e98c074be03a5b01d2b80e94c0949e04a4b0252381290c0947e04a3d0251d8128dc0b46a04a3301eb780f5ac07ace03d6304e3781b1b8138d608c6a04e33823198138c606c6201e2d80f168136de09b6b06db5026d9c136cc09b6301daf80ed78076b603b5301da900ed3c0769c03b4d075378369ac1b4ce0ea6301d2f80e96c074ae03a5304d278169341349609a4702d2282690c1347e09a3b04d1b8268cc130840c84001eb780f5ac07ace03d6305e3782f1ac178ce0bc6301e2f80f16c078ae03c5302db7816db80b6d608b6a02db3816d980b6c606b6202da7812d380b69609b4a02da3816d180b68604b4202d378369a80b4ce05a6601d2f80e978074a405a4f05d2501691c0b48c03a3f01d1f00e8f407adfd256e01eb580f59c07ac603d62e7a378371ac1b8cfca46301e2f80f16c078ae03c53e39b7836dac1b6cfc236301daf80ed6c076ae03b53e01a7eecd2f5468fa1343cc13100e968072df9116e01cb580e5a8072cf7816601cb180e5880729f7714e01ca580e5280728f7614601ca180e5080727e0393b01c9d00e4deea26c0393301c9680f9f807cfa0fd7a01ebc83f5d807ae20fd66b8ab28271b4098d209c650263082edb4176cadb2424d91d01a5f8112f408976034b901a5b81f2da0696c06cb50265a4132d00d966084b28365900d2c409961034b000e5780f2b40795601ca92144eaa226cdb12d024925c89c0212f80797803cba0265c0190e00fe7e01f3e80f9d407ce57157601eba80f5b807ada03c5d0262c827154078a203b5d05daab68909344740697e044bd0225d80d2e40396e01cb500e598072c40395e01cae80e570072b40995904cac00e558212aa0a95401ca900e544072a08413aa809b3684b41faf96b27c03d3c01e9d2804e007924b403803f5b81fac406a6e045350229980d4c403a5e03d2d01e958074a48323aa791b01253adc29b6d145024a10164e80b26c0792d024954e04a40924c079250249250048413cf96b170b38385009c0212f81287003c925a09c2ce2f80797803cba04a5c007cfc03e7d07ebf03f5f41fadc03d6907eb100f584138fa04c7904e3a8131c4176fa0bb75b79395b09c1b04849923ab50bf0425f4212f80797a04cbc81e5e00f2ec1097503cba5a45c8132e209970034b70225a8112cc0696201caf01e5680f2ac039524089d5384d9b025b6607206438016928174640696e044b50225980d2c40395e01cad00e558072a40b94e02ca5016518172840b92d035370229a8114cc06a6201d2f00e968074ac03a524011d5348d80929c0f94d07ca28125080b2740593601c968124a81f2520392601c9280e4900724203e7d01f3d03f9d807cea0fd7e01ebe80f5b807ada03c5d01e2d013164218b003c5604e2a827150078a203b5d01dad03ad60076ac0bb55b21aa00e96ac64b0d62424c11d01a5f8112f408976034b900e5b8072d40396601cb100e578072ba0395c01cad026564132b003956084aa842550072a40395101ca81f84ea9826cd612d01c2d0321600924961270084be01e5e00f2e8099700643802f5b407ad36056501eb08271f4138ea09c6d02634827194098c20eb7a05dbb02ed98176ca0ba4202d1d01a5f8112f408976034b90165b8172da0596c05cb50265a4132d00b966074b28425900b2c40996102cb000e578152b40a95601ca90164e80b26c0b92d 16 65535 6 63 11 2047 21 2097151
def cc_39_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xe203c2076c36d01d9039e2a2e2428683050601f433e8075108eb8e079789290c4e089018e0819062e0828685000a0014001c18380000e00000000000 0x6145330a2999e25c03528674570072a1841240642860c4930624806b7c06dba00edb0156c806a38cd91a00e4e334269821240641c00f5bc0dadc03d6b01eb380f58c07ac406c6f0563582b19c0d8c603c5f01e2d80f15c078a606b6f055b582ad9c0d6c603b5f01dad80ed5c076a7a034fcf9a5e70d1f3268603a5f01d2e80e96c074b403a5701d2b02a954074a60aa4f0352582a91c0d4860aa3f0351d82a8dc0d4660396f01cb680e5ac072d403967044b300e594072c60394f01ca580e51c072860393f01c9d80e4dc072660392f01c9680e4ac07254039270549300e496f2248039230541501adf01b6e806b6c025b4036d90096c006a6c05d320171b01b8d005c64036306545001908006a7c06d3a01a9b01b4c803a5c0552a64c4a01905003d6f01eb700f5b4078d603c6901e3380f18c078c203c5701e2a81adbc0d6da06b6b035b3836d940d6c606b5f035ae81ad6c096b206b5704daa81ad4c096a203b4f01da580ed1c0768606a6f0353581a99c0d4c606a5f02d2e81a96c0d4ae05a550352980e93c0749603a4701d21e5c8ff2c47794237c91198235b815ada06c6e01e2c80f144096d204b61045ab022d540b4da05a65044b100e528110c40a85a075be012de0116e804b70055b6022d900b4f987170064380271f0098e00ba7c0453a6185c0190e015130064180545800f2880c86002e3e0231e00b8e98d470c20b8630500190e00c84001e28234540190a08d160064300271f0098e005b7cc513e0229d0154d808a6401d2e02a953042e189128064380320a30a298151400642001a9b0114c803a5c03d2a2344a3062480c828 15 32767 7 127 11 2047 21 2097151
def cc_39_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x80070001f23b8196e08d90da04b3c16702af7d5a12a445480a901500a68e4d00970d2e0244631dc5b209c68fcf1f802d485a00b400f9c02740208001 0x168d00f2a805924df1286f4570072b00595401ca80164d0190a1bf67e01f39043178156fc0db7601db700ed9b786ad9f27201d356585f8072f58e17601cb9012578072b40995601ca900e514172880393901c9c00e4d4172680392ddb9286c8570072a00c850d88a600e5035c08010b5cda12e00e9600b4a803a5002d1a6e45900b249ad050034ae00e4836eadc03d62085a7042d0b2a4dc03a6ac613300e9880949c03a4a04d2300e9080747a03a3a02d1b00e8d40b4680696e034b100e574072b403956db0aa81e5500725a0392a0389480e4980b24a0592401c90812933622a803c5c025266d0543580a1b1154d92b700f5880d8dc08c6a0463301b188078ac03b4901da08129340748b9d16201cad6c05080b469ae15402c926b4943582b80395802caa00e5400b269ba67e01f3902b5f81baf40dd76056b900f5b807ad403d6601eb1042d78216ba10b4e085a16709c8074d5b8252da9286505f8072f58b17601cb96cc578072bbaf15c01cad00e564072b00595601caa816550072a40395101ca8012538072940994601ca100e4f4072740593601c9a8164d00725bab0520642801adf01b6e806b6c06db26988e007271a41340641c01b5b807ac406a6201d2d01a5b8072d40a96601cb1012538072940994601ca100e4b40dadc06d620553101e968152dc0396a054b300e5880f2bc0395d024a700e5281328c0394201c96e995b807ac406a6e0353100e974074b403a560852ae4c5b8072d58916601cb1012538072940994601ca10424b80725ba456e01eb1042d180d4dc08a6a0453301a9880949c03a4a01d2300e90b342c40395ad18956a59f807ce410c56055bf6a0df01b6ec0db7401db700edb0076cda7364085af6649c8074d5a5238c90bf00e5eb102ec03972024af00e568132ac0395201c9c80e4e00726ba213401c968320e30e24986124 15 32767 6 63 11 2047 21 2097151
def cc_39_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xa280d12068013283089163f0b1d24ce7047340b8c1d8582a83549952421510226fb137019b800d50e601525d4922187e262aa914c10a6004c0e1f8d09cc04e00004e0000 0xc8180320a006b7c036dd003b6c01ed91de23801a4e1dd1340320e00c81800f5ac06d6700f58c06c6f01b1ac06c6701b18c03c5f01f16c07c5700f14c06b6f01adac06b6701ad8c03b5f01ed6c07b5700ed4de334f788d2ddf347770d0c06a6a00e9480696f01a5b80696d01a55c0795601a5540694f0125380694b01a52806947026518069430125080693f01a4ec0593a01a4dc0593601a4cc0692d01a0680c81801f5bc03d6b01f59c03d630131bc04c6b01319c04c6300f17c04c5b01316804c5701f15804b6f01adb804b6b012da804b67022d9804b63012d8803b5f00ed7804b4f012d3804b4d02a9bc0ba6b02e99c0aa6300e97c07a5b01e95c03a5301293c04a4b01291c04a430128fc04a3d0128ec04a370168d404a3301f5bc03d6b01f59c03d630271bc06c6e0271ac08c6a02719c08c6602718c06c6200f14c03c52026dbc09b6b026d9c09b6301ed6c07b5a01ed5c07b5600ed4c07b4f01ed3807b4d02a9bc0ea6b03a99c0aa6300e97c07a5b01e95c03a5302693c05a4d02692c09a4701691409a430268fc09a3b0268dc09a3301f5bc03d6b01f59c03d6302b1bc0bc6b02f19c0ac6300f17c07c5b01f15c03c53016dbc05b6e016dac08b6a016d9c05b66016d8c06b62016d3c04b4e016d2c09b4a016d1c05b46016d0c04b420169bc05a6701e96805a5701695805a4f01691c05a3f0168f805a3d042530079480525100794000e491d62500525700795804a5500795006a1700c85001f5bc07d6e00f5ac07d6700f58c0ad6202b1bc0ac6b02b19c0ac6300f17c07c5b01f15c03c5302adbc0ab6b02ad9c0ab6300ed7c07b5b01ed5c03b5375cd3c11b4b754d1c11b4302a9a803a5201e5bc0a96e01e5ac0796a01e59c0a96601e58c0796201e53c1494e01e52c0794a01e51c1294601e50c0794201e4fc1193e01e4ec0793a01e4dc1493601e4cc0793200e4b40a86f02a1ac0a86702a18c0c84f03212c0c84703210c0c83f0320ec0c8370320cc07d6f8b55b803d6b01f59c03d638b15880ac6f8a51ae2746702b18c03c5f01f16c07c5700f14c0ab6f890dae2236702ad8c03b5f01ed6c07b5700ed4e1f34f868d2e0a347808d0dfd26a00e9480a96f7d05b80796b7ac5a80a9677905980796376c5881494f7685380794b54c52814947764518079433cc5081493f01e4ec9213a0524ddd813601e4cc0392d7500680c81800f5bc03d6e00f5b406c6f0371ac0dc6701b18c06c5f03716c0dc5701b14c06b6f036dac0db6701ad8c06b5f036d6c0db5701ad4dc134f6fcd2dba3476a4d0c06a6201a9480396b00e5a8039670225980396300e55c0d95600e5540394f00e52c0394700e50c0393f00e4ec0393700e4cc0392d03a5b003968016590039600164d004d6e00f5a803d6600f58806c6e00f18803c5d02ada80ab6600ed7403b59022d5403b5101697405a5501a5880394a02b9f80ae7d01b5f803d7200f5b403d6900f59403d6102b1e80dc7902b1d80ac7102b1980dc6502adf40db7502adb5d136501a9c803a5a01a5f80397d01a5f00397a0225d8039756405d00397201a5b80396d01a5b00396a00e5a40396802a598039657405900396200e584039600125380394a0265180394200e4e80b93600e4b40a86a0321a005a3401e55005924738901cd14c00e5200594400e5000593403210006d6e00f5880ac6d02b1a80ac6603719406b6e00eda803b6600ed8803b5a012d3803b4a00ed1803b420168f405a3501a5880395a05e0c80c83001b9f803e7202b5f40ad7a02b5d80dd7502b1f80ac7d00f1b803c6a00f19803c620371780ac5d02ad35cc34501a9c803a6a01a5f80397a0225d8039720125780395a026558039520125380394d0125300394a00e5240394802a5180394572c5100394200e5040394000e4e80b93600e4b40b97c00e5e00997400e5c00b94c02651003d6a00f59806c6e00f18803c5d02adb40db65026d7404b59026d5404b5102a9a80aa6600e97405a5501a5880394a05e1480c85001b5f803d7200f5b403d6900f59403d6102b1f40dc7502b1b410c697251940ac6102ade80ab7602ad980db6501a9c803a5a01a5f80397a0225d8039720165b80396d0165b00396a00e5a40396802a598039657205900396200e5840396002e5380394a03a5180394200e4e80593600e4b40795401e491c6250714570039580265500395002e5300994401b5b803d6202ad9805a6e00e9a803a6600e98804a4e02692809a460129080696200e56806e7e00f9c80ac7602adf803b6e00ed9810b5e710d5806a7200e9a80697e00e5e80897600e5c80b95e00e5680e95600e5480393900e4e00393570c4d00392d0320e1c167e00f9c80ac7e0371e80dc7602b1c803c6e00f1a803c6600f18810b5a042d5810b466f0d15a027200e9a99717e00e5e98f17600e5c80495e00e5680995600e5480494e00e5340494c00e5280394900e5200e94600e5140e94400e5080394100e5000393a0164d80392d 17 131071 7 127 11 2047 22 4194303
def cc_39_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xa88a86c483868203818181017c897c017b81768a5eb05b0758065683558251884f844e82480d2fb12d842c822c802888288024880d2f0987078405840501000a 0xab7c022dd003b6c01ed9007a380528d00893803e4d0039240320e007d6f02b5b803d6b01f59c03d6302b5880ac6f0231ac08c6702b18c03c5f01f16c07c5700f14c0ab6f022dac08b6702ad8c03b5f01ed6c07b5700ed4e0134f800d2dff3477f8d0c0aa6f01a9b80aa6d01e9ac08a6702a99407a6301a9880aa4f01e92c0aa4701e90c0aa3f01e8ec0aa3701e8cc0395f00e5780d95d01e56c0795702a5540395300e5480d94f02252c0d94702250c0d93f0224ec0d9370224cc0792f01a4b40392b00e4a80a92700e4980d92500e4900792302a0a806b6c012da00eb64012d8005a6400e5a006a6c02e9900396804c4c0131580371e006c700171b1fa46801719006c6000e5a1f91400321008916822456005b6401a9f00da7401a9b1f726400e97007a5400e5a1f61280320a006d6f01b5b806d6d01b1bc06c6d00f1ac06c6701f19403c5b00f16406b6f01adac06b6701ad8c06b5f01ad7406b5b012d6406b57026d5406b53012d4403b4f01ed2c07b4700ed0c06a6f01a9ac06a6701a98c06a5f01697406a5b01a95c05a5501a94c03a4f01e92c07a4700e90dfc23f7ec8edf82377d48cc0696a01a5680395800e5080494c01e5200e9440125000593461c4b00c8180125700995401e4e00b9346184b00c8180544a0059240320a015140032101f12507c057005958016550079506104b00c850032060099440164d08d12c0320608d1280320a00ab7c022dd003b6c01ed91ee23801257009954016510079387b44d18212c0320e00c81801f5bc07d6e00f5ac03d6302358808c6f0231ac08c6702318c03c5f01f16c07c5700f14c08b6f022dac08b67022d8c03b5f01ed6c07b5700ed4df334f7c8d2def3477b0d0c079670225980796501e55c0795601e5540794f0125380794b01e52807947026518079430125080793f01e4ec0593a01e4dc0593601e4cc0792d5e44b00781a0320600ab7c012de008b74012dc00aa7c0229d005c7c0231e005c7402b1c008c6802b181e81400321000aa7c0229d00aa6c02299003a5c01e951e61280320a007d6f01f5b807d6d00f18c08c6200f18407c5f02317807c5d01f15c07c5500f14c08c52022dbc09b6d022dac04b69022d9c08b65022d8c04b61022d7c08b5b022d5c08b5300ed3c07b4b01ed1c03b430229bc05a6d0229ac08a6701699408a6302297c08a5b02295c08a5300e93c07a4b01e91c03a437a88fde923b79c8dde5233012570099540125300694803a510049400320600594401a4e00b93403206004a4c0168d0059240320a00c840784941e015c0165600595401a5400494c026510059340321400c818 16 65535 7 127 11 2047 22 4194303
def cc_39_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xef03bc0ed0b987cd67244c31aec8bb02ec0ba06e80b90671d9b065c493124038f062075bb54c853012c83c3cf003b049d4087c1c10604006 0x39240320a21c25005257005958016550079500321400c8188799fa1d6720431780ab7e036dd803b6e01ed9a1b3568009e803a627ec5f9f217a7a45d9e21720125780995a0265580495201e4e4079380524d40b93400e4b41181a03206216250052570079500321400dd7801b5c2142500525700795003214010b5c84097005a580169500725000e4920d0500320a21515400e4a21656e85158810b4e042d09f926e7c49a9e826678498804a4e02692809a4601290805a3a0168d80896a0225980395e84c5761215500e5480592d00e4a80392900e4980592500e490071217580a80c82803210007c5c84054015850032100072500525720c050032060039240320a0188240320620d250056570059580165520c150032060188148659fa1867202b5f80dd7a0375d80ad7200f5b807d6a01f59803d62042d7810b5d042d3810b427fc9e803a6285c94a112507e05f9ef17a79c5d9df17283c5781495d0525700595a01e56405958016558149550165520e15201e544079500125380994a026518049420164e80593600e4b60b052032141d501a03206006b7c036dd006b6c036d920523801e4e0149340320e006b7c036dd003b6c820d920423801e4e0149340320e00dd6e03758808a6a00e9480d96e0225a8089660365880494e026528099460125080392d0460680c8180429520556e81158808a6a02299803a5e04297410a5500e949f616e7b85a9e61667785880494e026528099460125080392e00e4b41181a0320620967e81d9c810c5602adf80ab7c036dda0637400edb803b6c01ed9807b64042d79fe27a00e98a032387d45f9ec17a7945d9dc1720125780995a0265580495201e4e4079380524d41493400e4b40c8380460680c81800e4900392405297007a5003e5700895000e4900c850 14 16383 6 63 11 2047 22 4194303
def cc_39_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x91c591c08f89827580c67f857f807ccb7cc07c427bc27752774076837212627f55b34aac3eb03e413cc630332e8621f321811fc718dc17070a730a400a400029 0x3e97008a508fc5700695003214006b7c022dd00db6c02ad9008a3803e8d0069388f44d00c83801b5bc06d6b01b59c06d6301b1bc06c6b01b19c06c6302b17c0ac5b02b15c0ac5301adbc06b6b01ad9c06b6302ad7c0ab5b02ad5c0ab53904d3e4034b8f8d1e3c34302297c03a5e02296c08a5702294c03a5202293c08a4b02291c08a430228fc08a3b0228dc08a3301a57c0695b01a5680695702a5580695301a53c0694b01a51c0694301a4fc0693b01a4dc0693301a0681095c04a5501094c01a5201b94401a5023624c04a91011a3c8c88d0089248e49423815c01a5601295401a5423514c04a5101193c8c44d01e85c0321423614007a1301e84c03210006c6e01b1880ac5a02b15806b6600ed780ab5a02ad5803b5201ad3806b4d042936352450428f6342350321340c8450320e406a408c85001e84c00ed780ab5a02ad5803b52042d3812b4a04ad1810b4201a9b806a6202a9680aa5604692a3124601a8f806a3d0320b40c82501b5bc06d6b01b59c06d6301b1bc06c6b01b19c06c6302b17c0ac5b02b15c0ac5301adbc06b6b01ad9c06b6302ad7c0ab5b02ad5c0ab538e8d3c11b4b8dcd1c11b4301a9a80aa5201a57c0a95e01a56c0695a01a55c0a95601a54c0695201a53e3314e01a52c0694a01a51c1294601a50c0694201a4fc1193e01a4ec0693a01a4de3013601a4cc0693201a4b40a85f02a16c0a85702a14c0c84f03212c0c84703210c0c83f0320ec0c8370320cc06d6f02b5ac0ad6701b58c06c6fa951aea346701b18ea045f02b16c0ac57a6d14c06b6fa60dae9636701ad8e9335f02ad6c0ab57a38d4e8c34fa20d2e763479bcd0e3b26a6609480a95f00e5780695b76c5680a9579885580695300e54a5d14f9705380694b55052a57147958518069433f850a4c13f01a4ec9313a90c4de4213601a4ce3b12d8bc0680c81800f5bc03d6e00f5b406c6f02b1ac0ac6701b18c06c5f01f16c07c5701b14c06b6f02adac0ab6701ad8c06b5f01ed6c07b5701ad4e2134f878d2e19347824d0c0aa6a01e9680696f01e5b40796b01e5a8079670225980796501e56c0795a01e53c0794b01e51c0794301e4fc0793b01e4dc0793300e4b40781a00f5bc07d6e00f5b406c6f02b1ac0ac6701b18c03c5f00f16c03c5a00f15c03c5600f14c06b6f02adac0ab6701ad8c03b5f00ed6c03b5a00ed5c03b5600ed4e2034f874d2e1834781cd0c0aa6a00e9680796b0225a80a9670225980696300e55c0395602a5540a94f01e52c0a94701e50c0a93f01e4ec0a93701e4cc0392d00e1680a81a00e4922b24005253005948016510079400320600ae7e02b9c80ad7e02b5f40dd7502b5c807d6a01f5980ac760371d403c6e0371b403c6c01f1a807c6602b19407c6400f1880ac5e02b1740db4d8a8d1408a7a00e9880697e0225e80897601a5c80495e026568099560125480494e02a5340494c02a5280794901e5200d94602a51414944012508079410125000a93a02e4d80392d0361280c84802a0680c8180165f00797803a5d0059700164d00c8180379f80ae7d02b5f807d7d01f5f003d7901f5d40dd7200f5c403d7002b5b80ad6202b1f80ac7d02b1b80dc6902b1880ac6101f16807c568a0df40db7502adb40db650229a803a520365f80a97d0525f00897a01e5e4079780225d80a9750225d00a97201e5c40797001a5b80896a022598069620125380994a0265180494202a4e80b93600e4b40a81a032060039248989401495c01e5600995401e5400c8500320600ae7e02b9c80ac7e01f1980ab7600edb803b6c01ed9807b64042d7a253560229e803a6201a5f80897a0225d80697202e5780a95a03a5580a95201e4e40793802a4d41493400e4b40a81a0320600996c01e5a00b96401e5800b94c0265100c81802b5f807d7d01f5f003d7901f5d40dd7200f5c403d7002b5b80ad6288d1f40dc790371d410c7102b1b40dc6502adf80ab7d02adb80ab6201ed6807b560229a803a520365f80a97d0525f00597a01e5e4059780165d80a9750165d00a97201e5c40797001a5b80896a0225980696202e5380a94a03a5180a9420164e80593600e4b40d8720321c00a81a0320622167e8819c80ac7e0371e80dc7602b1c803c6e01f1a807c6600f18810b5a042d5810b4686cd160127a00e989fc17e7cc5e9ea17678c5c80495e026568099560125480494e0425340494c03a5280794901e5200e9460525140e944012508079410125000593a0164d80392d75c0680c818 16 65535 6 63 11 2047 22 4194303
def cc_39_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xae91379a0f840467e88fb09e83b3a64f609b0d283a4c145128a01120a24044808318d4c990631825f10ba116c22a0e53049838aa2005400000000000 0x25f250928570059580165524f13c0164d00c8508d006006d7e01b5c80ad6a02b59806c7600f1b80ac6a02b19803c6201b17806c5d042d7660355042d365e34501a9e80aa6202a5b80696a02a5980696201a5680695901a56010956012548069510125401094601a514099449344f80693a02e4d80693201a4b40681a8cc06006d6f02b5ac0ad6701b58c04c6f01b1b804c6701318c04c6201317c04c5b01316804c5702b15804c53012d9c08b66012d7c03b5e012d6c04b5a012d5c07b56012d4c03b52012d3c04b4e012d3406a6f02e9ac0ba6701a98c0ba5f02a96c0aa5702e94c04a4f01293404a4b01291c0ba4501290c04a3f0128f404a3b0128dc05a350128cc0494c03a5100594003a4f00593404a0600495c01a5200694004a06004a4c04a0a25925001a560069500125300e93c9144d01281801b5e803d6e02b5a80ad6600f58806c7e01b1c80ac6a02b19806c5e01b1765b35d924d565a34d960d1406a7a02a9880a96e01a5a80a96601a5881095e01a5740495c0425380694a01a5240694801a5080694101a5000e93e01a4ea4413601a4c80692d01a0681281801b5bc0ad6b02b59c06d630271ac04c6a02717c03c5e02716c07c5a02715c07c5602714c03c5201adbc06b6e026dac06b6301ad8809b5f026d6c0ab5a026d5c09b56026d4c06b4f01ad3806b4d01a9bc0ea6b03a99c06a6303a97c0aa5b02a95c0ea5302693c05a4d02692c09a4701691409a430268fc0ea3d0268ec09a370268d409a3394493005a340460a25525001a560069509405300e9440164d01181801649253250928570069580165500495093853009944032140118189445025035493cd1004a5c93895004a4c92891006c7e02b19a5445601add803b6e02ad9810b5e948d5806a7a02a9880a96e01a5a80a96601a58a4d15e01a5680e95601a5480694901a520069350164d00692d01a0681181802e570099540124e00b93401a4c01281803210008a509285700c85004a060069380460600ba4c8c80a006b5091c9400595801a5400b94c9145123101801a90004b5c016d5010b50026d2010b400169724524400f1b80ac6a02b19803c6204317a4b45a92515810c5201adf806b7202ada80ab66920d6a4635601ad3806b4d01a9e80aa6202a5b80696a02a5980696202e5780695a910558069520164e8069390164e00693101a4c00692d01a06a3001801b5bc0ad6b02b59c06d6301b1bc0bc6b02f19c06c6302f17c0ac5b02b15c0bc53016d7c03b5e016d6c07b5a016d5c05b56016d4c03b52016d3c04b4e016d2c09b4a016d1c05b46016d0c04b420169bc05a6e01a98805a5f02a96805a5701695805a4f02e92805a4701691805a3f0168f805a3d 15 32767 6 63 11 2047 22 4194303
def cc_39_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x971d2c0a48447868f011e02342440a6f64cf3d846ac125608ac013c7205d40807338e60198d2f105914ae1154226124b04940900a0668090c0438002 0x1719803c5e01f16807c5600f14804b49012d0404a4d0129163f16a67854a801429fc1080c840028502790400249400396c9f45924a15c012530049349e01400c81802e93009a440168d0059240320a01882400e572791540124d00c8189ec9427a15c016560059549e05400b94c026510059340320601881401b5f808d7a0235d806d7200f5b80ad6a02b59803d62042d7810b5d042d3810b428f89e99c262a1c94a8425000e5b9df16a99859803962a0857a8115d9f85700595a01a5640595801655a491550165527c15201a5440695001253a6014d02e5300994a02651a58145026510049429504f40593a0164da461350164d23e12d9dc1480c8508dc0680c8180229a80da520225b81096d00e5780d95a036558039520125380994a026518049420224b41181a0320600da6a00e9480395e00e5680395600e5480494e026528099460125080d92d0460680c8180429b408a6a02299810a6500e97803a5200e579de15a990558039520125380994a026518049420424b80892d0460680c8180228e23d12c0320e011818042d1803a5e01e96807a5600e94804a4e01a92806a4601290a3d16a66c54a7112a0460a80c82804315806b7e01adf008b769d4dd003b6e9d0db00ab6602ad9010b5e8f09e9992629cc8e00396e7705aa6316600e5880495e026568099560125480693901a4e2721359c04d23c12d0320e01181a03206006c6e00f18807c5e00f17404b59012d4403b4601ed1405a5d01695403a4d9b89140a96a00e54806c6e00f18807c5e00f17409b5d01ed5403b4d9b0d1403a4601e9140a96a00e5480384a03adb004b6801ed9004b6000ed7007b540169b18716002e9b007a6400e97007a5461858006b540544c01515000e53005c6c01f1a005c649a118003c5c01f1518416099c5000c8402345008d150016db006a7c0369d26526c01e99003a5c01e951821609904a00c82800f5ac03d6a01b1bc06c6e00f1ac03c6301b18806c5f01b17806c5d01adbc0ab6b02ad9c06b6301ed7c09b5d01ed6c04b5901ed5c07b5501ed4c04b5100ed3e6d34d01ed2c07b4701ed1403b4301a9bc0aa6b02a99c06a6301e97c05a5d01e96c07a5701695407a5300e93e6b24d01e92c07a4701e91403a439a88fe6923b9988de6323302a5a8079525e4540039429448f00ba348d80a26125001a560069500265125013c02e4d2350180168d005924 15 32767 6 63 11 2047 22 4194303
def cc_39_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0819a1f0e9d72ba993473262b4a8782cafc25d68af2f5d82ba05624a98b47ae8d08c5597842a14530474c8bcb17802f001d082c3028c00140000000 0x29f240a7853005948016510069400164d00c81800f17403c5a00f1580ac5500eda803b5e00ed6803b5600ed4804b4e01ad2806b46012d0805a3d0168d40a96a00e5481583a0320e003d6d00f5a803d6602b59406c7e00f1e808c7600f1c803c6e00f1b40ac5e00f17403b4da74d140aa7a00e9880396e00e5a80396600e5880495e026568099560125480394e00e5340394c00e5280694901a5200394602a5169c14400e5080394100e5000a93a02e4d80a92d00e1280c84802a0680c81894c9400b95c01a560099540125400b94c0265100c85003206006b6e02ad5803a5e01e96807a5600e94804a4e02692809a460129080696a02a54806c7e02b19806b7600edb80ab66042d7a9a35601a9e80aa6200e5b80696a02a5980396202e5780695a03a5580695201a4d69913401a4b40681a0320600996c0125a00b96401a5800b94c0265100c81802b5f403d790235d403d710235a406d61a5d1f408c790231d410c7101b1b408c6501adf806b7d01adb806b6202ad680ab5601a9a80aa520225f80697d0465f00395e01a5680a95600e5480b94e01a5280e94601a5080593a01a4b4088720321c00681a0320600b96c01a5a00996401a5800395c9b05500b94c0265100c81800f1a803c5a00f15803b5d02ad5409b4d012d2409b45012d0403a5a00e95805a4d0169140a96a00e5481584a03212006d7e00f5e808d7600f5c803c6d02b19403c5d0431669545500f14403b6a00ed9803b5602ad540aa7a00e9880396e00e5b40396c00e5a80396602a5966b16400e5880395e00e5740395c00e5680695901a5600395602a5569415400e5480395100e5400b94e02a5280e94602a5080593a0164d80a92d00e1680c85802a0680c8180224900c840a489429115c01a5600995401a5400b94c0265100c85003206003b5600e97803a5a00e95803a5201293809a4a02691804a4202a5a80395200f19806b7e022dd803b6e042d7a9035602a9e803a6200e5b80396a00e5980396202e5780a95a03a5580a95201a4e40693802a4d68f13402a4b40a81a0320600494c06e06006c7e0231e808c7601b1c803c6e02b1a80ac6600f18810b5a042d5810b46a28d164127a6809880396e78c5aa6a16600e5880495e0425740495c026568099569685540e9540125480494e0425340494c03a5280694901a5200e946a345140e944012508069410125000593a0164da4112d8e80680c81801293005a340164900c828a2c9424a15c0165600595401a5400494c026510059340321400c81804606010c5e01adf808b7600edb80ab66a28d5a4027a67c9880396e7885aa6916600e5880495e0265680995601254a4814502e5100693901a4e28913502e4d24012d0460680c818042d728325c01696005a540249400ba4c02691005a340164927b0500320a010b4e042d0803a5e78496a6725600e94804a4e9849340ba4c02692809a4696491404a429548f405a3a0168da472350168d28616d0225a808966a145940395e00e5480592d0224a80f12902249805925016490091218e40a80c828012d0004a4c03210006c5c012d0004a4ca0c5427a05003210008a500165523f12c03214238018 15 32767 6 63 11 2047 22 4194303
def cc_39_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x88c08299828081c3810380c180c07f857569728b6e9067db66c466426640644864406248576c4c6c40ee37662b31298625cf1ca51b4512a310880c5100af0002 0x10b4e042d0803a5e7c496ab025600e94804a4e02692809a4601290805a3a0168d80696eafc5b6be16501a5880795a01e5580592d01a4a80912901a498059250164900f121023172bc150ae01400f25003e57013850016492b9250ae0570059580165501395001b5f808d7a0235d806d7200f5b80ad6a02b59803d62042d7810b5d042d3810b428f89c9ff26ab0094abd25000e5b9ef16aabc59803962aec5780f95d03e5700595a022564059580165580f955016552ba152022544089500125380994a026518049420164e8059368f84b6b70520321400aa6201e9680a95e01e5680795602a5480494e026528099460125080a92d01a9b810a6d04299406a6201e96807a5600e579ee15aab8558039520125380994a026518049420424b80692d04315806b7e03edf008b76022dd003b6e036db00ab66ad4d9010b5e8f09c9fe26aad08e00396e7b05aaad16600e5880495e02656809956012548089390224e00f93503e4d23c12d0320e00db6c012da007b64012d800ba6c01e99005c6c01f1a005c6403718007c5800f142b01400321000aa7c0229d00da6c01e99003a5c01e952ae1280320a003d6300f58803c6b0231a807c6701f19803c6301f17c07c5e01f1740ab6f022dac08b6702ad8c07b5f026d7407b5b012d6407b5701ed5407b53012d4403b4f01ed2c07b4700ed0c0aa6f0229ac08a6702a98c07a5f01697407a5b01e95c05a5501e94c03a4f01e92c07a4700e90eb223fac48eeaf237ab48cc0dd6f0235ac08d6703758c04c6f0131ac04c6a01319c08c6601317c04c5b01315c04c53012dbc06b6e012d7c03b5e012d6c04b5a012d5c07b56012d4c03b52012d3c04b4e012d340ba6f0229ac08a6702e98c0ba5f02e96c0ba5702e94c04a4f01292c04a4701290c04a3f0128f404a3b0128dc05a350128cc0dd6f0235ac08d6703758c09c6301318809c5f00f17809c5b01f16809c5701f15809c5300f14808b6b022da808b67022d9809b63026d7c09b5b026d5c09b53022d3c08b4e022d340ea6f0229ac08a6703a98c0da5f03a96c0ea5703694c09a4f01693409a4b02691c05a4502690c09a3f0268ec09a370268cc098420321000dd6f0235ac08d6703758c0bc6f0231ac08c6702f18c0bc5f02f16c0bc5702f14c05b5f00ed7805b5b01ed6805b57016d5805b5300ed4805b4f012d3805b4b026d2805b47016d1805b43012d0808a6a01699c05a6601697c05a5701693c05a470168fc05a3e0168f40dd6f0235ac08d6703758c0fc6f0231ac08c6703f18c0dc5fb3116eca45703714c0fb6f022dac08b6703ed8c0db5fb1cd6ec5357036d4ec434fb04d2eb6347accd0e3b2627f49680d95f00e5780895b7ac5680d957ab05580895300e5480f94faac5380894b5585280f947aa85180894341c5080f93f0224ec9513a03e4dea91360224ce3b12d97c9000e94c016520059440164d00c81801b1b806c6202b1680ac5600ed7807b5a01ed5803b5201ad2805a3d0168d40696a02a5481383a0320e008e7901b9c406d7e01b5f408d7501b5c80ad6a02b59806c760231d403c6e0231a80ac6600f18806c5e01b17408b4da9cd1406a7a02a9880396e01a5a80a96600e5880695a0265580495202251806945a985100693a02e4d80692d0221280c84801a0680c8180165f00e9740165c00593403206008e7e01b9f40ad7d00f5e408d7500f5c406c7e01b1f406c6e0231a406c6201b1840ac5a02b15aa437d022dd406b6d022d9406a6a02a9480897e01a5f41097c00e5780695a02a558039520125380694a0125080693a02e4d80692d01a0680c81800e5b26e16403a57005958016550069500164d00c81800f1a803c5e00f16803c5600f14803b5a00ed5807b4d012d2407b45012d0403a5d02a95405a4d0169140a96a00e54806d7e00f5e808d7600f5c803d6e00f5b403c6a02b1a403c6600f18403c5602b15403b6d02ad9403b5da88d540aa7a00e9880396e00e5b40396c00e5a80396602a5966d16400e5880395e00e5740395c00e5680695901a5600395602a556a115400e5480395100e5400494e026528099460125080a93a02e4d80a92d02a0680c8180168d005924 16 65535 6 63 11 2047 22 4194303
def cc_39_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xb6296b06d40da41b4036316c40d841a5ad4b02940d280a387335238bbf207d82f519994b1c54b6295052029dd9388c48a447288810e0c07540038000 0x429b6df26a04299810a6504297ad42520425b81096d00e57ad715ab80558039520125380994a026518049420424badf12d0460680c81804255010a5422449089158012530099440164d08d12c03206010c6c032062dd56eb7158adb26a04299803a5e04297410a5500e94ada16eb645aad8166b5c588109560425540494e026528099460125080392e00e4b41181a0320608d12400f1808d160032182d556e00f58810a6eb5098803a5d00e96803a56042956d316e00e5aad216600e5880395e00e5740494e00e5280994600e5081092e00e4b6f745fbcd16eea457b8d14c0eb5f012d6c0eb57012d4c0eb4f012d2c0eb47012d0c1095fb8456c10957b7854c1094fb5852c10947b4450c0493f03a4ec04933e415bf8b56bd6959f4456303b1bc04c6b03b19c04c6303b17c04c5b03b15c04c53c54d1b1426ec4c9b311266c3c99003a5ec389730c256c289530424eacc5ae6f16380856da115303a52c049432704e6f9129b404a00c828016492ce24003e530059480165100894003210008d7a0235d803d6e0375b40ad6500f58806c7e0231e808c7601b1c80ac6602b19403c5e00f1740ab4db34d140aa7201e9a80396e01e5a80796600e5880495e026568099560125480494e02a5340494c02a528089490225200a9460365140f944012508089410125000b93a02e4d80a92d0165b00896803a590059600164d006e7e0239e80ae790239e008e7601b9c80ae7103f9c00ad6e02b5b408c7a0231d803c6e00f1b403c5e02b16403c52037146cb36d02ad940db5d02ad540aa7201e9680a96e0365b40f96c01e5a80896901e5a00796602a5940796402a588089610225800395e01e5680795600e5480494e026528099460125080b93a02e4d80a92d02a1880c86001a492c925003e57008958026550089500231d803c6e01adf80fb7c022dd808b7402ad9810b5eb20d580aa7201e9a80396e01e5a80796600e5880b95e0365680e95602e548089390224e00d93503e4d00a92d0320e00995c0225600b9540225400b94c02651006e7e0239e808e7601b9cac646d02b1a40ac650431840dc5d02b15408b7a022dd803b6e00edb403b5e00ed480aa7201e9680a96e0365b40f96c0165a8089690165a00596602a5940596402a588089610225800395e01e5680795600e5480b94e0365280e94602e5080593a0164d80a92d01b1f808c7a0231d806c7200f1b80ac6a02b19803c62042d6810b56042d1ac23459049ca0126a00e5b9f316aac8598039620125780995a026558049520125380f94d0125300e94a0225240894803a5180f94503a51004942022504049400164e8059369044b405924b0c9400f95c016560059540225400c85004317806b7e022dd803b6e02ad9ac23569009ca0026a00e5b9f216aac4598039620125780995a026558049520224e40893803e4d40b9349004b410b5caf097005a580169500f250016492b9050 15 32767 6 63 11 2047 22 4194303
def cc_39_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xb302b07ac02b009e39ea47a01a12670590363054d052054024d0d3404d012c24b012423358cc03300c423100c4031004de13000520004000 0x1ee278bfc9c01097c01e5e007974bf85c00c8700131600ec5402ed520426800e982fc25800e9400796800e5800395cbec5601095400e5400c858c095bf0056bbf559efa56303b1bc04c6b03b19c04c6303b17c04c5b03b15c04c53ad09aa7326280c969a525203a92804a420425bc0696e0425ac0896a04259c0896604258c0696204257c0395e04256c0795a04255c0795604254c0395201250c0494200f5b803d6dbd91a803c69bc919803c61bc915af5455026d7404b59026d5404b51042576f8159042556d7151b74526d5141ba51501096c2345800c860032062f656e00f5b403d6500f58af546600f19403c5e00f17403b4d012d2409b4500ed040394dbd05241094500e506ee1602355b011860bb91b01096cbb0182ee45eba11481196cbb058003d6e00f5b6f246eb991b6f245e00f166e745200f14409b6d012da409b65012d86f116e0425b41096cb645a410965bc058aef161bb4582eb062032182e946cba058003d6d00f5aae756600f596e646e00f1b403c5e00f17403b4d00ed2804b49012d2003b46026d140eb4400ed0403a4602e912dc15900e5440394d00e52ae5149b90520039460425141094400e5040384a03212010a6e0429b410a65b7c98adb25a042958109660425940395eb6456ae215600e5480494e026528099460125081092eb7c4b48d150 14 16383 6 63 11 2047 22 4194303
def cc_39_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xd08b9f0b3a16701cd839b03340e602c1ab5e965d84712879adfc1a46b0125724a134e38190d29244e1094210c721803a242348440039406040030000 0xc84573201540125331f13403206009b440321200494c0320631a140c6449319144c6895318134cc517f3045bcb115f28453012d7c04b5b012d5c04b53012d3c04b4b012d1c04b430128fb2715fc9856f22157c7854f1d14fc7052f1b147c5c50f4356fd095af3e567ce958c05c6f0271ac05c6702718c05c5f02716c05c5702714c04b6f012dac04b67012d8c04b5f012d6c04b57012d4c09a4ecc893004a3e0425ac1096304256c109530265380594b0265240994302650810941c585000493b0124cc0984201b1bc06c6d01b1ac0ac6901b19c0ac6501b18c06c6101b17c06c5d01b16c03c5901b15c07c5501b14c03c5101adbc06b6d012dac04b6901ad9c0eb65012d8c04b6101ad7c06b5d012d6c04b5901ad5c08b55012d4c04b5102ad3c04b4b02ad1c04b4301a5ac0f96901a58c0696101a56c0f95901a54c0695102a52c0a94303a4ec0493301b17c0ac5b02b15c06c5301ad7c04b5b03ad5c04b5303ad3c04b4b02ad1c04b4303e56c0695302a52da814303a4ec049330229a80da5200e5780795a01e558039520125380694a01a518049420224b41181a03206008c6f01f1b408c6b00f1a408c6701f19408c6300f18408c5f03717408c5b02316408c5702315408c5303714408b6f01adb404b6b012da408b67022d9404b63012d8408b5f03ad7404b5b012d6408b57022d5404b53012d440db4f012d2c0db47012d0c0896b0225a408963c485840895b022564089539d45440d94b03650c0e93b0124cc08a6a0369480395e0365680d95600e5480494e026528099460125080892d0460680c81803717c08c5b02315c0dc5303ad7c04b5b022d5c04b53036d3c04b4b03ad1c04b4302256f1015381852c0d94303a4ec0493300f17c03c5b00f15c03c5303ad7c04b5b036d5c04b5300ed3c03b4b00ed1c03b4303656e7415300e52c0394303a4ec0493301f5b80ad6202a98807a5a01a5b80896a022598069620125380394a00e5180494201e4b407d6f01b5b807d6b0235a807d6701f59807d6301b58807c6f01f1b803c6b02b1a807c6701f19803c6302b1880ab6f012dac0ab67012d8c03b5f00ed7404b5b012d6407b5700ed5404b53012d4403b4f03ad3404b4b012d2407b4701ed1403b43012d040a96b02a58c0795b01e56407953c345440794b01e5240394369c5040e93b0124cc07d6e02b5880aa6201e9680a96e02a5a80a96602a5880494e00e528099460125080792d01f17c0ac5b01f15c0ac5302ad7c04b5b03ad5c04b5303ad3c04b4b01ed1c04b43ad456c0a95301e52f0b14303a4ec0493301adb004b68036d9004b6000ed7004b5802ad5003b5003adf004b7801edd004b700169f1871700321c004c5802715003b5c012d600eb5400ed4005a54c185600c858c255bf0856bc1d59f055630131bc04c6b01319c04c6301317c04c5b01315c04c53012dbc06b6e012dac04b6a012d9c08b66012d8c04b62012d7c03b5e012d6c04b5a012d5c07b56012d4c03b5201291804a360425ac1096304256c1095301252c049430124ec0e9390124cc049310164a703268778982052586989400696c0365a00d96401a5800795800e5400c818c0496003a5000e5700a95802a55003950 15 32767 6 63 11 2047 22 4194303
def cc_39_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e88a28628227097007007006c26c06c060623f2202202202202011651601601600a60a00a00a00a0081004000000000 0x5c7cd051c009b7c012dc33624ccfc5c32c1400321c33523cca84c335348cac4c33424cca85033d45801715004b58026d533c254ccc9333b158ca05000c858cdc5800c860cd4d200bb4401292009a44cd05200c848ce517f3845bcd915f3345302ed7c0bb5b02ed5c0bb5302ed3c0bb4b02ed1c0bb4301297c04a5b01295c04a5301293c04a4b01291c04a4304256c1095304252c1094302e4f80b93b02e4cc0b9320124ac0492302e0cb2e124026db004b60cbc5b32d16003218004b48026d132b244ca85232914403212324244c951b323460026db00c860 12 4095 5 31 11 2047 22 4194303
def cc_39_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xe107840d9232cea0ae686980a600911e1ca7f21fc07f01f427d01f01790dd447111c406d1145c47291814600d9009b41c205081010304003 0xbb05800aa6c02299003a5c01e952ec128d744900c82806a09012c7cd811c35f37cd789f007a7402a9b008a6400e97007a540465f35c170bac4a00c82806a09003e7e00f9f78a57ed515f78a56e00f5a75556200f5878947e0271f40ec7c0131e409c75e211c804c710131c38637e02edf33e346e149fb7c27c01e9d807a7401a9b80aa6c02299808a6400e97803a5c01e95807a54c1c93b7517e7b05e76c172da85c7611702804e6fd129ba84a35b0720321c00c828d4c9b00aa6401a97008a54ba44a00c828d4d1b2e816001a9b008a6400e97352254ba04a3571240320a35957cd609f007a7401a9b008a6400e97351254d585c2e71280320a006a7c0229d006a6c03699003a5c01e952e61280320a35346cd4858003b4400ed1003a44d2c1208934c00e8d0039340460e00394400e4d08912c03206003b4400e9134b14804651003d6d00f5ab5156600f59406c6ed411b403c5e00f17403b4dd3cd2804b4900ed1803b4500ed1003b4100e91803a44cf08da0815900e5474e14abec526e4148d3451b4c14127c4a74a04a03212006b7c036dd003b6c02ad909e248bf08e005948bec4e00f9340320e00fa34cecd1806a6e01a9b008a6603699003a5e00e97003a5602a9530624ed1c4e746129b904a00f92503e4900c82800f9f403e7ad559d803e75d515f803d7d00f5b803d6d00f17403c5a01316404c5800f15809c5503b15003c5100ed580bb54ce8d1806a7e01a9f008a760369d003a6e00e9b003a6602a99003a5e00e97003a56d249530524e81c5a40396100e56b48159d145600395600e5449d139be84a6e312800e1680c8580320a33924ccc45033824ccc05032d130cb84c33724ccb450340124 14 16383 6 63 11 2047 22 4194303
def cc_39_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xf80f42cf3c83c23be2be0be0b459ad9439028a38628608608607c560e5e14aa3c73c03823803613603602e40b2062003 0x465b37e16000f5b803d6de111b806c6de0d17803c59d6114803c5101edb404b6901ed9404b61e085bb81169dfc58afe161bb45837d0620321837816402251007934ddc5900894401e4d08d5680321408d568de097010a50ddc570118506099f37b37c042dc37a27cde45f007974dd85900a95c0225500394c01e5101187003206008a5401e9137012401e9136f12402295007a44db849006c6c0321836446cdc0db36f360db89b35d060da55f37447cdcd1c37237cdc49f007a7402a9b008a6400e97007a54bc04a36d124d701c00c8282884e00ab7c022dd003b6c01ed90a1248bfc8e005948bf84e36b1340320e006a6c02299006a5c036952ee128d904900c828d8c8d368134d8c4e36445ed5d14b40236d8c4a76956ed5958b3f34601a9b80aa6c02299808a6400e97803a5c01e95807a5461c93b67139d984a6ed128d94497621240320a007a4406a09008a5401e9101a824 12 4095 5 31 11 2047 22 4194303
def cc_39_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xa680a484a480a480a205a102a081a001a0009f028b286b4050364c083b22368935822f0d2a891aa0160912080d890c8208880409038103010202010201000002 0x39f46c73c8c00621b00643039c15c7362a802e53002c9a00c8180190900621100640c39614072c4a80164d1d4a2fba845b74a8aee8914c04daf809b5b0136ae026d4c04da7809b4b01368e026d0c02d2f805a5700b49e01691c02d1f805a3e013464e8457dd00adb9d1577342a6e6453dcc0a5b9714772a2860264dc04c9980592b00b24e03217c0642d80c8570190a603213c0642580c8470190860160ade22b7bc256b77caceeed58c02e37805c6e00b8d604f1a802e33805c6600b8c6ed518802e2f805c5e00b8b6eb916802e2b805c5600b8a605714804db7809b6b0136ce026d8c04daf809b5b0136ae026d4c02d37805a6700b4be01695c02d27805a4e00b49a0168fc02d1f009a3256e2d69dc58d058ad9ab15300b29ceb453002ca580594900b286016509d50a0b941400132760264cc02c9580c86f0190d603219c0643180c85f0190b603215c0642980582b01903e03204eb12b7d5d56ba6aacf48158c02e37d1e46ea328d745d1a802e33d13466a188c742d18802e2f803c5e9fa8b73ed16802e2bcf64569d88a600f14804db780bb6b0136ce02ed8c04daf80bb5b0136ae02ed4c02d37805a6700b4be01695c02d27ce324e60849a0168fe7191f31523256c2d69d858d050ad9aa15399a29c01652c3e8a4cc1143906285180505e28a000993b0172660164adc982100c84000d6f8036dd001db6007b646064700364e007c9a00c838007cfc00f9f5c7abd003d79714aec00f5c5c52b338d5650138da0131a404e32804c6168668c01a9f80353e008a7601b4e801a9b80353600da6601b4c800e97801d2e007a5600f4a8c24939c88b49dc1614122b26a45445209cb021295ee2500320a1acab2006a7c0114e801a9b006d32003a5c0154a8bd84a00641408d1600190c00271f002638005b7c71c4f801e9d003536008a640074b801e950c10b82f51280190e00320a0055be008b740076d802ad918091c00a9380292680320e00640c38f67e007cfa00f9d401f3938d576007aea00f5b801eb6803c5d0098b202715401e28b4234600d4fc02a9f00453b008a740074dc00e9b001d3300aa640074bc00e97001d2b00aa5461049ce3056401ca88a3139600252bcc4a00641438327c00f4e801a9b004532006a5c01b4a8da45c17909400c828009cf8e1cdf003d3a008a5400f488dec5f1ba0b80128700138f802edf003d3a008a6400f4a801e910084be3731706c00e002291003d1a38737c0176e001e9d00452a007a446f42f8dc85c1af838003d7c007ad8e0d1f00363637917c6e22e0bc0581af03800c8607002c0bb858046ab601186011a258032061c023637e060 16 65535 7 127 11 2047 23 8388607
def cc_39_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c4c50a204f107803b09d80e447202ddd682ae357029914c0a603cb91688423e20ba05802c01600b003901c00e00038000000000 0x5c7c04f1e005c74f051c3bf170056533a51400621f00c87000ed03a4130056533a414004f1e3b9470ecd1a003c6000f173bd45801715003c5002ed6009b54016953bc158056533a214003216018854016d5018854017583b81500521700c850ee95a7b95610271b409c65016db805b6d00ed7bb035aedcd5803b52012d3804b420169b405a6501693809a420128f405a35ed84e6781310321b40c8650320e405b5402715005a5406215003b58ec85600c858062153b456eecd58809c5d027157b136e04eda813b66ec0d8805b56016d5403b4e012d0805a5d01695405a4e02690804a3d0168d7af1398304c40c85d0321540383905717c15c5b05715c15c5302697c09a5b02695c09a5302693c09a4b02691c09a4301657c0595701653c059470164bc0c85f03216c0c85703214c0c84f03212c0c84703210c0581b016560059506b850005b4e026d0ab926a9ec98a0d25a6b494809a4a02690805a3aeb05b81396a04e59a7816200e57a0c15aeac558039520124e80592d0320b7a716ce985801886c0321800bb48026d1005a44e90523a314403212018844 13 8191 5 31 11 2047 22 4194303
def cc_39_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x810c081fc4fa27c0b2dd940c6261130817c4be05d12e81702b805b0ad816c0a2a510288140298432d09fc2d01600340104080002 0x1e68a03dd15c00728004918001db000392c7ccadcf955a9f22b33e35627c28d4f7d199ed22f00745d0136ba026d5402d2e805a557bc47cc6c8c9ee0b53db1660072bc00e57401ca73da149007284f40505e58a03cf25c7b02a8f349500249e3cf45c7aa2a8f4c9500a8923d115c792288f3d179e72293cd23e63446400e569e40ab3cc14e00729a00e4b401c92bc93500078c0054581e40a200c8607aeadc00f589eb1a73173427a84dcf4898801d2e803a5a0074acf40955e592a3ca16e0072d4f1c59801cb100395e0072ba01253801ca100393d0072740164d801c9a80593400e25c00e4b62ea2fc5945b8968af10914c04daf80bb5b0136ae02ed4c04da780bb4b01368e02ed0c02d2f805a5700b49e01691c02d1fc3923e62c4650d857e188adc221577fa2a6fd053df38a5bd914778c2860264dc05c9980592b00b24e0171b00be34005c647608c0ed11600ae2801594c75228004f1e1dd238003c5c7868b001715001e2801594c750280e984c1e00a63a6140 13 8191 5 31 11 2047 23 8388607
def cc_39_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xee35782b81542a80d306903441a204f09bb0d816c03409982c816012f05702b02560a7113803d81c08e005861070800208100002 0x40215c8022a900053008ca201193c7fe269084d398f1a141b26d8064d507899a0e132bf525e7a44a40405ba0d8b680395e8342bb060571f48ad41715682c2ab04855001ca900494e81e29a02e532060a280494281227a0124e802c9b40513500b26803c4ba01896bfe01a019030f611b1fe0b0003c5802c2d80321200b1aa3f61547ba28800f5a9fdab33fa46e0078d4fe519801e31003c5e0078ba00ed3404da2803a4d00b48afe08f98e9193f716e7ea2c400e569f68ac8039560072a200e518030a280384a019090038551f912a3e215401903004c49001e303d516c7a22a804c5600a89600c81801c8d8028550024a6004934019030fcd5b9f8ab13f034e638684fbc9a9f7133003a5e7da4baf6895401d293ec16e7d62d4fa8599f48b10061567b42aa012538024a100493a00b26c00e4b801c96be801a019030f3c5000723601616c0190c0029150025a4009b4400b488f38540090a200c8487c48b800e500052303e0160 13 8191 6 63 11 2047 23 8388607
def cc_39_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xbdde2e370a3502651b73b81b2d8572a1508540200ba582c0d46030180341001000000000 0x21023041f16c8282890745b0050aa41114c81c28902c4f20409a40201883247cc848c80a8a83f614c7a628000e572080a640d14481427901c4d2020964010187926a10548f99011940415a8282acfd853a098a141115c8202a89444f00249a40001881c2b9034550024a640613402303102c572050aa25114c009268046062040ae407154009299018511ff80c404154 9 511 3 7 11 2047 23 8388607
def cc_39_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b022038802200811d8605f097c04b512c04a052414900d543308cc03108b83262098026008c323008812200880220080206680450004000 0x10fc5b21f0b000c860009690026d100252400ea448782910ec5100642444145f8808b70f515e1d229804b5f0096b6012d5c025a9804b4f009696012d1c025a1804a5f0094b601295c02529804a4f00949601291c02521c3715f86a2b70a455e108a9bf814f7e0296f7851deb0a180493700926601249c0249181616c0190c00255ba0dab6be645d0078b30e115401e28809b5d0136aa01697402d2ac3723e64e4650d05aa198b4c271668362c309c558060aabf714e7a828507c5520e8b243534e64c6850d09ba19936c262658064c4fbc969ee12b00c16684c2ca00e579f58ad4321560072a4012538024a100493a00b26c0244ba01896803c6c84a0c10ac8f99291900e46c8502d909018001d25003a4685447cc8c8ca140af42015200729400e51a15a3642a4600190c10a0d8212a3642446084cadc03d5b61823742f46d85c8d800f1a5f2232c2d4620078c30b118004db6809b6500b4da0169961491f32223284e2dc0405b6138af42615983c2a5070545f70a53db1468460c40321820c8ae4151540092980124f00640c3c9144 14 16383 6 63 11 2047 23 8388607
def cc_39_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x9409f967d05ec27b01956640588262018025d0d6445901640590144851014404f08cdc3300c812f0cbc02d08a8329048c6008c0000000000 0x722e00c850007adc00f5b62e235003c698b08cc00f1862c22b0144550136ba012d6404daa804b5100b4ba0169562091f3312327cc2bb17c5662f0aabe91517e6292f5c5062522a00395c0190311715b801eb6803d65007ac405119801e32803c5e0078ba00ed34025a4809b4500768200e93402d22c4023e66046400e575f08aa80394d8b629316851401ca0c5216002aad91381821f89732f1228a48d80585b2268303fc25c7c04a80285500249a45245e8928a50f88f9969193fc14d82628b1444b628092c4e16c89a2c000f5b801eb6c5846e0308db16117801e2cc484520078a2026db4025b4809b650096c20169b402d32c3d23e65846515c5ba2b0b6c5516c7d62d2f905962a0b145316189e2c0fec535ef8a2c4c0620190c0f24512252364491608882890f08f995119003c507e42b000e541e49a8003c5a8888acfc8d2401da0c3b12e65224400f5b401eb5448566007aca0611b801e36803c5e0078ba00ed3401da5004b4901769000ed1804da2809b4400768200e93401d25003a4600b48a0169121d11f3282327e22b200e54401ca680394a88e29311852001ca344514588628800e50401c2500c848 14 16383 6 63 11 2047 23 8388607
def cc_39_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e163418b0a089800a0007c11b8e671d981630d7c45f017c05529540540550054015004b250c842050023b14d073400cc13204b4500b4000 0x168d001cae00795400b24805448002cb40069540092687c49e23f13847d17c00f2f001e5d23e0b800395c00f2a80321c001c920039200078a085456001ca80039400178b002715002daa2142680074c11e896001d280079680072c000e5723c8ac4781540072a00321615f93c28627000b4d00169823a8bc0069700112c91bc59002526005a340190511d49f00453a47413c00d2591c95f238ab8005a7800b4e0af89a14293000697c0112d11b85800643846f16c00d4f91b89d2368b646c1640172b80165123589e00892c01903084c9a001d30005a580074a11a05a001cb00079540190b119055002d1a0079548d04d801e9923389e00392c0190300169a002d3021225836c4a000e5b003cac4631508c82b80320a001d3646326400b2891884f003c9648156f8fead71ed59e3bab1809c6f0178d602719c05e31809c5f0178b602715c05e29805b6f00b6ce016d7c02dab805b4f02169c042d095e9352842624224b46d494804d2500ba4200b4751d85bc034b747316b0112d51c059c044b346a16300d2c51a457c01caf46615b00f2b519455c03cab4611530072a40164ec0249d00592d 14 16383 6 63 11 2047 23 8388607
def cc_39_36 : Nat → List (Nat × Nat) := unpackCursorV4 0x925e48092024808b1e203860a084810604080060007f05d4a7309c426921a4068058085c117005b0568152213c34a14575140428a0808008 0x4a156e007ac400f17404e2aca036e0076d527cd9801db1003b5e0076ba012d3801da1003a5d00b4aa01693804d21003a3d00b46a00e576438aa80713991226a00e4c64ea3c49c47000b8d926d1a002e3243724c7420810d4d715e0ae3a0050856498e7c1024aa34493460854498e7810006418495560926ac12615f24bab8005c7c00b8e92591c24a2344924608524980321c1ce82041924c738081054931cd82042135c9202d923c591418ae00b94c00b268e681400640c00c83091a8d000f18001e2e48c45800b8a8fe09300642c3990407e06b8840571cc02800c81800727000e4c001e36005c649128c122116243a283de24c90a2a0e5c101e69261b114c72c080f58d72429321b415c00b268e541425fab7cbd56b972acf2d558c02e37805c6e00b8d72c11a802e33805c6600b8c72ad18802e2f805c5e00b8b728916802e2b805c5600b8a727914804db7809b6b0136ce026d8c04daf809b5b0136ae026d4c02d37805a6700b4be01695c02d27805a4e00b49b0e493002d1f805a3e0134652685be4c8b5c9116791c2c722c57e450adc861579082a60264dc04c9980592b00b24e016109ca0200059249044d07849810b12c1b725000d2d80365a006cb200696000f2b000e54001c9200c8289004b000e94001cb60079640072b802a560054aa003950 14 16383 6 63 11 2047 23 8388607
def cc_39_37 : Nat → List (Nat × Nat) := unpackCursorV4 0x9804822385163881bfa5ec8f03713b0c1802c005d1ae0516e8a04502188fc851727093809064801f28e0c6c236004b8200100004 0x9688f12bd1c001e2e4be45800b8a800f142201263a804002a2600320c0085b443f13c74e0610f8930c28a63a604000b8f92951e002e3a4bc47087a4992ec5f25d0b800c87074a08000ed000251e0039300190610f093007ca63a40409666d12b8d82549ac003b500076810ec4f1d18184b247895a8e12a11a001e30003c5c9708b001715001e2800bb580136a80169521d1264b715896c2a8032161d1020005b540138a8016952598aa005d68968ad32c958404e36809c6500b6cc016d9401daf4a535a9626ac00ed48025a7004b4200b4da01699402d27009a4200947a0168d64e8b6c9416501227326c4d407898805b5495c2a80175800a4ae0151500190a12bd5a656ab0809c6d0138ca016db802db6803b5e9466b52b0d5801da9004b4e0096840169b402d32805a4e0134840128f402d1ac9c16d9242ca03c4e64b09a80913100b6a802715002d2a4a91540076b0016950098ac4a71540190b00544e00849a00c83800b8d92a95ba542b1009c5d0138ab298dba529b54a43669466c4016d5802daa803b4e00968401697402d2a805a4e0134840128f402d1ac8d15d9102aa00e4e64609a8071310078c003e5b00a8b000c860 13 8191 5 31 11 2047 23 8388607
def cc_39_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xce0b2c3c323003b91ea8fa906a40a60e941954250194024438f0a3817e4152a4f1528545150054000ec53a04e413120c012a182220800008 0x2a490032080c29b401536002b0600171f26823c005c749bc8e1374df00a1a600c87002b08004c92001d1800c8209ae6d003ed82691ac003b5002669000ed000ac184d647801f8e13451a001e30003c5c9b68b001715001e284da35402269802e96004d2a0059540190b005610002d2a4d74540136a801655002eb44d85699acac2026db404db2805a6600b4ca00e97a6812d4d52560074a40128f80251900596d00b2ca0124b402c92805a549a48a8026d5002caa1852440190500171b269ab74d15620136ba026d5407d374d026a99e4cc03e98802d2b005a5500747c0128c802cae80595500925a01649670ab7cdf56b9b8acf36558c02e37805c6e00b8d73511a802e33805c6600b8c603f18802e2f805c5e00b8b733916802e2b805c5600b8a605314802da700334c0134de0269ac04d33809a630134be02696c04d2b809a5300b2de01659c02caf80595700b29e01653802ca680592f00b25c02648802c213ad0408e849003c902640be00897400d2911ac9200492000697c98a2e8022522339240072400072d801e59001ca446224800748000e5b2618b20079489908f001b1c002e3200596875808004e10001eb04c657c007ae00171f0046344c546000b2e00321c009c200039300078d801f16261a280059603722a0eac10002ebf4cc57a00baed32d5c802eb74ca56a00bacd32558802daf005b5d0216b8016d3804da12c027a50e4e485c9a8dc131005a5a00b4b002692804d21005a3a98e2fcae85ea620bb27c1720072dc8385aa610b30039620092740164b402c293aa05000b8d93011a002e324a34609548b1285142209263a9040 14 16383 6 63 11 2047 23 8388607
def cc_39_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xd78983b2e684f7692b10d61fc7b85d55eca519480a6c9491290091e0a30340187c10a1613c127024d0498091c523024504784842c080008201000008 0x119c94001ca800593475e0a14299fa84b39005d7ea0eaf40175d8056b9003d6e00bada0175b002eb3005d6500bac800f58804e36809c65a066fd404dea801bb4ff37200b6cc016d9401daf003b5d0076b800ed38025a1005a6d00b4ca01697802d2e805a4e0134840128f402d1a80595e99c2b801656402ca94ca1519442a13f84e50709880585275c0a001f5b8056b100aa6200f4b401a5b8044b500896600d2c401656801ca700994a01328c00e50802c9d00593600f25a01f5bc03eb7003d6b00face00f58c056b1009c6f0158d602719c05631803c5f0138ba01f16c03e2b807c550078a601edbc035b7007b6b00f6d401ed9c045b3007b6300d6c4016d5c02dab005b5500769e00ed3803da3807b430076840169bc02d33803a5f00b4ba01695c02d2a805a4f00b47e0128f402d1b805a350152d602a58c03cad80395301329602e50c03c9dcfc13900f26601e4c402c95803c5f00f8b601f15c01e29803b5f00f6b601ed5c01da9808b4f011696022d1c045a1803a5f00b4ae01693c02d23805a3f00f2b600e54c044a58089430132760264cc02c95803c5f00d8b601b15c01e29803b5f00f6b601ed5c01da9806b4f00d69601ad1c035a1803a5f00b4ae01693c02d23805a3f00f2b600e54c034a58069430132760264cc02c9580aa6a0154c401e96801d29009a4a0134840168e8034b700896a0112cc01a58803cad00994a00b2740164b403e2f803c5b00f8ae00f14c04daf809b5b0136ae026d4c01da7807b4b00f68e00ed0c02d2f805a5700749e01691c02d1f80a95f0152b602a55c054a980794b00f28e00e50c04c9d8099370132660164ac02c93805d6f00badc0175ac046b5005d699f4ad001759c02eb3005d6300dac40175867cab0007c6f0078d601f19c01e31805c5f00b8bc01f17404db7809b6b0136ce026d8c02daf805b5e0136ba00ed3c03da5807b470076860169bc02d33805a5f00b4bc01697401d27805a4700b47e02a5ac054b180595e00b2b601656402ca98059529f02a33dc54003ca58039430132760264cc02c958058520190a00175b002eb2007b5c0292b92845400ac28003d60007ce000f1b27a232006b7c9e06e801ad3001da44f13440076800371e003638005c6c01b8d00171900363000f94c9402800561000a89800c830007ac06145300a8a0013840007ae00171f003e3c005c749e28e00231a2782304ef17002929927c500064380138408c44a001e5400ac2800c8189eacfc00f9c802ebf00dd7a00baed3cd5c801eb7003d6d007ad800f5a801eb3005d6500bac800f1b404e32cf237e0076f53b8dd801db9003b6e0076da016d7801dae807b5c00969c00ed0801d36805a6500b4bc01697402d27009a4200747a0168d402caf01495c00b2b201654a648a8c9e1509da27200e4c402c290158508822811005021f09043e14000b8f93a51c2740b843d1400190e10f04821e0a04e645800b8a8012d6004daa004a5801d4a93945621d0a000c8589d6adf3a95ae73ab3ce456300b8de0171ac02e33805c6300b8be01716c02e2b805c530096de012dac025b3804b630096be012d6c025ab804b530094de0129ac02533804a630094be01296c0252b804a530212d604258c084ad81095300b29c01652c02ca480594300b2840425061c8a000493b0092660124ac0249180584200b8d93891a002e3200fc609a68b00531400c1a60158409b08f003f1c001e2e4e045800b8a800f1400b9a6015840 15 32767 6 63 11 2047 23 8388607
def cc_39_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xee65d51f965704add0f8eb2fc852369831213e08eb3b6640cbd2d741ab8c5604a90cfb611f6200e36286810ac91580280c4a185ce0a060e180850004 0x2eb7806d6e00bada01b1bc03635806c6700d8c601717c02e2e805c5b0078b201715c03e2a805c530078a201adbc035b5806b6700d6c6016d5c02dab009b5501369e026d2c04da3809b4300b4de01699c02d2b805a5600b4aa01693c02d23805a3f00d2d601a58c02cad80595a01f2b347c56002cab00595300b2a202a52c054a180993b0132660164ac02c2d00c858007ad801759002db2006b5c9b02b92d054009c28508578007ae000f5b002eb2009c6400d6b80169926b0ae4b21500270a00179e001e36006c6800b8c803718003e2c00dc509aa2992c450009c2047425000d2a001253004ca20059340270a00320628eb3cd1c67100bafc0175f402ebe005d7600baea0175d2872b9005d6ea0ead401759806eb1009c7d0138ea016dd802dba803b6ea026d546cd9801db1005b5ea1c6ba01ad70025a7004b4200b4fa0169d402d2f005a5d00b49c0269080251e805a3500b2bd35057002cac8059529982a32c05428d09caba13100b0a404e1400453500da5200b2d400e57803cad0079560072a401253804ca50099460092840164e802c9b00892d027034032060046b7808d6b011ad202359c046b180dd610118de0271b404635808c670118ca02318c04e2f80bc5b0138ae02f14c02db3805b6600b6ca022d7c01daf008b5b00f6b4022d5c03dab008b530076a4022d3c025a7008b47011686012d0802d37805a6d00b4ce01699402d2f805a5700b49e0168fc0251e805a3700b46a0225ac044b180d95b01b2a602652c05ca180893ba302720224cc0449880592b00f8be01f16c03e2b807c530116be022d6c045ab808b5300f69e01ed2c03da3807b4300b4be01695c02d27805a4700b47e02256c044a980794b00f2860264ec04c9980592b0114d402298806d2d00da5201349402690802d1d00896a0072bc01e56803cab0039520132940164e802c96808c5f0118b602315c04629808b5f0116b6022d5c045a9809b4f013696026d1c04da1805a5f00b4ae01693c02d23805a3f0112b602255c044a980d94f01b29603651c06ca180993b01326e0264cc02c9580592700bade0175b8046b6805c6f00b8dc01f1b68b236005c6b0078d201719c02e32805c6300b8c400f18401e30008c5f0118b602315c04629805b6f00b6dc026db4045af808b5b0116ae022d4c04da7809b4b01368e026d0c02d37805a6e00b4da01697c02d2b805a4f00b48e0168fc02cb700596b00b2d201658c02cb1515161a282c002256c044a980d94b01b2860264ec04c9980592b00b0c403218001eb6005d640116b803e572578a83ba050015af000f5c001eb6005d640138c8016d90045ae005a6401f2b92b4541dc82818514c02a280ee010002f38003c6c00f8d001719278a30007c589e88a144058007ca64ac1400190c0edc10002e3a005b7c8d64a0022541db028512679a22ce20175f802ebe805d7ca1caf40175d802eba805d7400badc02b5a802eb34f35620138fa0271d402dbf005b7d0076dd3fcdaa879b3003b6200b6bd438d74045ae004b4e0096840169f402d3a805a5e00b4ba01693804d21004a3d00b46a01657807cae00595900b2a532c546558a850d1394f8262016149da828006d6f00dad602b5a4036b3806d6300dac201b1bc03636806c6b00d8ce02719403631809c5f0158b602715c05629805b6f00b6dc016db4035af803b5e00d6b601ad68035ab807b5600d6a600ed48035a7804b4e00d68e01ad0c025a1005a6f00b4da01699c02d32805a5f00b4ae01693c02d1f804a3d00b46e0168d4034b58069630152b602a54c04ca580b94300d27603e4e40349980693100b2560175b002eb2005b640076b934c572550a83b4050a10af002b5c001eb6005d640138c800ed7002d324d115c9502a0ecc14004eb2005a64a10ce14191f00463a003b6c00f6c801ad3001da450534400f68000ed000989800c83001f29804c501d902050647800d8e00171b282a34005c640078c000eda004db2005a64a082d003e532530a000c8687620806145300a8a00138409e26b9340572528a85021380270a00320e002ebe005c7c0078f00171d005638008c680158c133c532520a001384001b6b803e572518a83b0050 15 32767 6 63 11 2047 23 8388607
def cc_39_41 : Nat → List (Nat × Nat) := unpackCursorV4 0x9880978297809682899a890189008704828968b4678267016700648560885c8858095781558454035400520452005004439940073f023c063c0031160ec5001d 0x53e24c8a22804dc9029e0a054656ea62ac401b1b804635008c6600d8c400f17803e2d007c560078a53a0938c3926ce823e67e46551453aa20a6d4214ca822935005165d0a153f14189e2814f44b69d892bbf0420190811344c29c0a644d1400350980321000963e007c7800f8e94e51c008cbe53717089828006a13006420003e7e007cfb5715fa97abed5c56e007ad34c158801eb0d5a47e00b8fa0171f003e3d50147900f8f001f1d802e3a805c74ab28e55611c6a8a38006c6e0118d402319803631003c5e00f8b401f15801e29009b7d0096f2026dd4025b8805a7d00b4eb39c93983926ce723e67c4655345f8f78bcd49172a8e2e34e85c26e0a70811499722851ec506258a05360720190e0ef81080642044a1400190811244c004634006c60a642991245000642053457c00f8f14cd1c004634006c60a622e112050006420005c6c01b8d001719003630007c580078a006050006420003b5c0076813989700251e4db15c9702a12dc4c1de82800c830a5426000ed000991e00393002306000e5300989600c8180076814a88f001d1852803000768000e8c008c9e52813000d6dc016da802db3006b620076bc00ed6801dab003b5200769c00ed0801da0803b409cc49ccf490a9691f004a3d00746a00e8ca9609f52b139a522651e44c6230985270320190602009623d12800f95c00b2b00165523c8a800c850026698056100034b60089640072b801e5500989600c81800d8dc0231a804633006c620078bc00f16801e2b003c529ca49cc189367291f33b232a4829c03e53407ca652314901f28b2dc50a910a0c4614077808403210001f3e803e7aa60cec00f9d697abf003d7d007adc00f5b40363f008c7aa388f20371e00463b006c72a228e201b1c001e37003c6aa128d202b1a001e33003c620078c200f18001e2f003c5d0078b800f16a9722cd264580078ac01715402e2a003c520078a200f14001dae803b5a0096b202ed6001dab009b550136a800ed4401d2e803a5a0074ac01695402d2a4e424e60a49b3908f99d1192181690072c200e56a928acd211580072ac00e5466c8a707e14996a2851dc506210a000385a0190b0eec10806420006c5f00d8b601b15c03629806b5f00d6b601ad5c035a9809b4f013696026d1c04da1805a5f00b4ae01693c02d23805a3f00d2be01a56c034a980a94f01529602a51c054a180993b01326e0264cc02c95805927 16 65535 7 127 11 2047 23 8388607
def cc_39_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xab1de337315c036a198885b1d681580958255055405308e993808d82330cac8280c982230c68919044480e0c3020c003000a08202050c005 0x24012801495c00b2b0016550054a800c8500190315859f801f3e803e75007ce55815d801eba803d6e007ada01b1f80463d51d4790118f00231d8036395124710158e000f1b801e35003c660078c400f17801e2e803c5c0078b557d1640562c003c5600b8aa01715001e29003c510078a000ed74025ac809b550076a200e97402d2acea24e61049b3a88f9a111955e1590072a337c538420a4cbd1428fe283164501e102100c84000f8f155d1c2a30b84581400190800585b00a8b00128609e2cf95405f2a60b855b1680250e00321a001f3e55757c00b6f953c5f2a58b8454130a720e00320c003dae4e925c9bc2b92f05425d0983c10500190611484c00a91e01183002a258032062a981801193caa626155d5b801eb4d33562007ac2016db801db5003b6600b6c400ed78035ad006b560076a4012d38025a14e924e6824840128f40251ad5613eaaa2735504ca3e098c4f130aa40640320c00b2b200c85802a4d00320800b1360152600230c06119f2a81be007b7800f6e953cdc2a71b40118700190600545a007cb200c86802a2600320c2a1a3600fb6ca700c15195f2a623e007c7800f8e952d1c2a50a6454140a6e0e003210003ca40832588fc4a152057002cac0059548f82a00164d00642854314c8a42800321000a9a63c0040a868bd4c91480a89600c8183004986145300642045123ca7846800e570034aa137134 14 16383 6 63 11 2047 23 8388607
def cc_39_43 : Nat → List (Nat × Nat) := unpackCursorV4 0xe04dbf077c0ef41dc89b8076046420b4515c32655498c7f50f621e61b90f6a9ea8b5462a7854e82961d2a0a2ca34c45064982118608ea0c140840004 0x1f3e803e7ab06cec00f9d6c12bf003d7d007adc00f5b401e2e803c5a0098b202f16001e2b009c550138a800f14401dab00bb54af069c01a9f80453b003a6e0074cc00e97801d2e003a560174a95bc9190e8b48039610072b5604566bf8ac0039560072a359c4a401c2d00c858672468ce08d19b91a00ba7c66c4695ec5c0064383342340098b0027150025ac00eb540174a8ccc8d2bc8ac00c858afaadf5f15aebd2b3d785630098de0131ac02633804c630098be01316c0262b804c530096de012dac025b3804b630096be012d6c025ab804b5300948c0128d99911a01096b0212c604256c084a980494b0092860124ec0249980b92900d8de01b1ac03633806c6300d8be01b1740362d803c5900d8ae01f15403629803c5100d6de01adb4035b5806b670136ca01ad8c035af805b5d00d6b6012d64035ab809b5500d6a6012d4404da780ab4b01368e02ad0c034b580696300d2b603e564034a980695101529602a50c04c9d80b9330114d403694805d2100395e00f2b401e55801ca900494e013294026518024a100892d0118de01f1b404635803c690118ce01f19404631803c610118be02316c0462b808c530116de026db4045b5804b690116ce016d94045b1804b610116be026d74045ad808b570116aa022d4c04da780bb4b01368e02ed0c044b58089690112c75d4584044ad80895301b29603650c04c9d80b9330110c403218005531007a5a01748401a5b8044b500896600d2c400e53804ca500994600728401e4b403eb7806d6e00fad60235a803eb3807d6600fac601b58803e37803c6b00f8ce00f18c04db780ab6b0136ce02ad8c03daf809b5d00f6b600ed6403dab805b550076a600ed4401da7809b4d00f69601ed1c03da2803b430152d602a58c03cad80795900f2a75cc54403ca580394301327602e4cc0463c006c700078b802b16002e2a003c5002e28003210007ca60131400190800231e003638007c680078c000f17282a2c005c540078a0012d6004daa005a54ae02b00445000642c00c84000969cb0c9a94593121c25a37c4a4026928034b700896a0112cc01a58801caf00795a00f2ac00e54802c96d2f56fae2ad758159eb7ab1805c6f00b8dc0171ac04635005c6700b8cc01718c03631005c5f0078bc01716c03e2d005c5700b8ac01714c01e29009b6f0096d6026d9c025b1809b5f0096b6026d5c025a9804a4e00947cb085ad450b1a1b15b3782a601653802ca580594900b28601650ab70a08031400132760124cc02c2100c84000d2d802e5a006cb200696001903000e570054ac00a9540072a00320600641456a2700232f801e5e003cba00b9700190e00320600641400bc580138a802ed52b412c00395c0172b004655001ca800c8580190315b15beb5ab5d69567aceac60271bc05e35809c670178c602717c05e2d809c570178a602ed3804d2500b96f00d2dc02e5ac044b500b9670112cc02e58c034b100b95f0072bc02e56c03cad00b95700f2ac02e54c01ca900994b00b29402e0680640c5a056fb38ad761959ebf2b1809c6f0178d602719c05e31809c5f0178b602715c05e29d7734eaec4dd5d099801d2f572256ada48cb045ad440b1a1a15b3762a602652c05ca1d6612900d6b9388572600a80178509044a003e57002cac00595401b2a003214001f3f003e7dac2af400f5e6ae2bb003d71ab8acd5815940363f008c7a0118ec01b1c803637005c6d00b8d80371aab223480dc6801b8cc01719402e32006c629fe8c201b18001e2f007c5aa148b201f16003e2b003c529ea8a200f14004db6804b690136ca012d8402d36805a659d649cc249367591f343232ac62d277c5850c8ac9ba1519c229c2145265f8a14811418ba280f10108064205345640158b000f1422e0a000c84000b8f801f1e002e3a4f14703082e00505000643800c8400076b93805725f0a83c3050 15 32767 6 63 11 2047 23 8388607
def cc_39_44 : Nat → List (Nat × Nat) := unpackCursorV4 0x8219fc366659415f19685570d58156014064f053c04f01246451114044050c14300e0b3800e003800c86108840010003820c082430804008 0x138f80131c005d3e007a7430c2e00321c00549c00b93401903167d9f801f3e803e75007ce56795d801eba803d6e007ada00f1740262c809c550078a35f0d380353f008a760074dc00e99801d2f003a5c0074ac02a952b892359d1590072a35ac4a6c78b8004e7c00f4e801e992cb8be5941700250e00271f003d3a01097cb262e16281c2cb0be592170b120e001e550c333e59737c0216e16585f003cba01187000f4c963d5f2ca23e593470b244f801e9d2c403856a23800b28802e4e005c9a36823c01903163d5bac22b157b34e00d4dc02299801d2f007a5630848d6384d6c6894d8c1250258f96291c2c493e007a740232f96205c001f3f003e7db36afd6095f6cdab7003d69b06ac400f586cd23f009c7d0138f80131e404e3ad994720098e202f1c2bd1a759827e0174f801e9d803d3a006a6e0114cc00e97803d2b560246b2a2fc7c85e6c88b9590171b162e15a44a6c383900c870b0aaf96105c00353600ba64ad047002e4e005c9a00c818af269c01a9b804533003a5e0074ad5c091ac009480f925 14 16383 6 63 11 2047 23 8388607
def cc_39_45 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d009b088e348e008e008d828b498b408b018ac18ac0865277fa6a765e3159d14cf4412f356f318f24362304220421c1204620011dc9146607b30702005b0001 0x376f801ede003dba5c0370b7e4f80469c008cbe5be170007cfc00f9f6ebabf30957dbaeadc00f5a6dcab1003d610138fa0131e404e3a804c71bac6fc03adf4075be007b7a0096f2012de003dbb00eb7500f6e9754dc8025b8804b7000d6dc022da8045b3006b620076bc01ed6803dab003b52ba84fc0169f402d3e005a75ba64e55e892a739234e7236ac046b7405f8f98bcdcb172b942e37045c2d309c8711311502520e4486de83900c870b76af96e85c2d292407024014e4700e08c0024a600e94801d28801250002c9c00c81801f26801adb8045b5008b6600d6c400ed7801dad003b560076a55e492a729234e5236ae046a03e4f6db89c80f935b6c2636d44a6da090803e7d007cf56e59d801f3ab0957e007afa00f5b801eb6803c5d0078b40131640262c003c560138aa03b15001e28806b7e0116f4022dd8035b9003b6e0076d400ed9801db1003b5e0076ba00ed7001dad004b590096b000ed58075aa80eb540076a400ed4401da8003a5d0074b400e95802d2a805a54af049539091a7211b56f2354402d200e58401cad5b8159b662b000e55801ca8da41390dc2622984a41b09080385a0190b00135bc026b7004d6d00d8de01b1ac03633806c6300d8be01b1740362d803c5900d8ae01f15403629803c5100d6de012dac025b4806b670096c6012d84035af806b5d0096b601ad5c045aa80ab4f00969602ad1c025a1805a6f00b4da01699c02d32805a5f00b4ba01695c02d2a805a4f00b48e0168dc034b580696300d2b603e564034a980695101529602a50c0749d80493300b25601a1680642c008d6f011ad602359c046b1804c6f0098da0131ac02633804c650098c601317c0262d804c570098a6012d9c045b3004b650096be00ed78025ad804b5a0096ae01ed58025a9803b5200969e012d38025a6805a6f00b4ce01697c02d2b804a4700946e0128d802d1a80896b0112c603656c06ca980494b0092860124ec0849c8049330092620164ac0241d00c8380114d40369480752500496a0072bc01e56803cab00395200929c01a528034a300494200b2740164d80449681381a0190300135bc026b7004d6d0118de01f1b404635803c690118ce01f19404631803c610118be02316c0462b808c530116de01adb4045b3808b650096c6022d7c025ad804b590116ae012d4c025a880db4f009696036d1c025a1805a6f00b4da01699c02d32805a5f00b4ba01695c02d2a805a4f00b48e0168dc044b58089690112c76bc584044ad80895301b29603650c0749d80493300b25601b5bc036b5806d6700dac60131bc02636804c6b0098ce01319402631804c5f0098b601315c02629804b6f00d6dc012db4025af803b5e0096b6012d68025ab807b560096a600ed48025a7804b4e00969a0169bc02d33805a5f00b4ae01291c0251b804a3600b46a01a5ac034b180a95b0152a601252c024a180493b01f2720124cc0249880592b00fade00f5ac03eb3803d630098de0131ac02633804c630078be0131740262d804c570098aa00f14c025b7806b6e0096d6012da8025b3808b660096c6012d88025ab807b560096aa012d3c025a7004b4d00b4de01699c01d2f805a5700948e0128dc0251b005a350152d602a58c03cad80395300929601250c0249d8109390092660124c402c9580aa6200f4b403a928034b700896a0112cc01a588024ad00494e00729400e518024a100593a00b26c01e4b403eb7806d6e00fad60235a803eb3807d6600fac601b58803e37803c6b00f8ce00f18c0262f804c5e0098ba02adbc025b580ab670096c600ed7c01dae807b570076aa012d4c01da7804b4b00969201ed1c01da1804b4100b4de01699c02d2f805a5d00b4ae01695401d27805a4d00b48e01691402d1b80a96b0152c601e56c03cac807953b562a201e52c01ca180e93b0092660164ac03c2900c85000d2d80365a006cb20069600072b802a560054aa00395000924969c9c0084be00797800f2e803a5c0064380039240098b003b15002daa5a52580072b803a560084aa0039500190b16a55bed42b5da6567b48ac603b1bc0263580ec670098c603b17c0262d80ec570098a6016dbc02db3805b5f00b6ae016d1c02521005a3a01d2de01a5b8074b580896a01d2ce022598074b180696201d2be00e578074ad80795a01d2ae01e558074a980395200b2760164e802496ddb56fbb0ad76f159ed92b180ec6f0098d603b19c0263180ec5f0098b603b15c0262980eb6fb626dc012daed81b500eb67b5c6cc012d8ed69b100eb5f0076bc012d6ed61ad00eb57b546ac012d4c01da9005a6f00b4ce01697c02d2bd7724a00b48f38c91802d1bce3236ada46ab105ad460b1a1f15b3802a603a52c024a180e93bb462720124cc3689880592b14a2520d448405c9c00b934007cfc00f9f6cfabd003d79b36aec00f5c6cdab359e5650138da0131a404e32804c61afa69c01a9f80453b006a6e00d4d803699805d32003a5e00f4ad4bc91ad08b49e216143c2b26fc546b6094d85564 16 65535 6 63 11 2047 23 8388607
def cc_39_46 : Nat → List (Nat × Nat) := unpackCursorV4 0xce8ed59b1120ee8205f4551b14014c112044218f063c00ec13320cc03300c813200a88212484020048001e0860617045c015080540100001 0x3d6f007ad600f59c01eb180ec6f01b8d603719eefa31803c5f0078b600f15c01e2980da6a0074a403a92808cb780696e01b2d60225a806cb38089660232c601a58801ca980395202329e012538074a580994a01d28e02651808ca180494202303403206001eb7803d6b007ace00f58c0763780dc6b01b8cf7a118c01e2f803c5b0078ae00f14c01dab5e726ebca4cc00e97af21275e224601b2d6a3858c01cad80395301d29643850eef09480494c01b29003a510024a0003e7e007cfb7695e801ebcdd7576007ae375d59983ab2809c6d0098d202719402630806b7e0116f4022dd8035b9006b6e01d6da01adb006db5004b690096d0036d98075b280db6400d6c4012d84025b0003b5e00f6b401ed5801da9005a6d00b4cb5f492a759234eb236a5e46b7705a4f18b0a211593822a36a44e43a8988ab12907a2436ed590024a600a94801d2880125000640c5da67e007cfa00f9d401f39307576007aea00f5b801eb6803c5d0098b202715401e28806b7e0116f4022dd8035b9003b6e0076d400ed9801db1003b5e0076ba00ed7001dad004b590096b000ed58075aa80ab540076a400ed4401da8003a5d00b4ab5f092a751234ea236ae246b76456401ca8da81390e82622a84a41e090dc9170009cf97485f2e78b801b87001d6f80425f2e70b85c007000b4f001e9d003d325d117cb9a2e16fc1c003dbc007b7400b4f80465f2e60b801187000f2a861d9f2e913e007a7800f4e80429c2e88be0119700230e001e992e4abe5cf37c00f6f001edd2e71b85cd27cb984e16f81c2d39240732401524700ec8c0024a600e94801d28801250002c9c5c31203004780320c0034b60039640072b801a5509b89a00c81830026970c8f29f09a5c956eb74ac401adb8045b5008b6600d6c400ed7803dad007b560076a55ec92a741234e823630846b7204f6e389cdc6135b8a2637104a6e1090807a64 14 16383 6 63 11 2047 23 8388607
def cc_39_47 : Nat → List (Nat × Nat) := unpackCursorV4 0xc009b334a5b696bc8bac7e7575a366bc5ea05e415e405d445b095a045847574455874ba83e753dc23a0f3943331928aa258c1a6d0fea0ccc01ec01c001810006 0x5f5260bfe2d80165a002cb25f31600072b801e55002c9a00c818017cfc02b9f4056bf005d7d00baf80235e8056bc808d78011aec0175d402eba00dd72015ae38015c0036b7008d6a011acc01b58803e3e803c7900f8ea00f1c4055bf00ab7d0156dc02eda4055b100ab610136ba012d6404daa804b5101369a01ed2803da3009b450156880169f402d3a805a6d0114d402299802d3280ba640074bc00e97401d27003a4201b2f37f85c4054acdf215100fade00f5ac03eb3803d630138de01b1b804e35808c6a0138ce02319804e31806c620078be00f17803e2b803c530078a4026dbc04db7009b6b0136ce026d8c055b1003b5f00f6b601ed6803dab807b560076a6016d1c02da3005b4500b4de01699c01d2f803a4f00749a01691c01d22805a3f00b47a0168dc02d1aac616b0152c601e56c01ca980994b01729202650c04ca080993b0132660164ac03eb7803d6b00face00f58c0263780ac6e0098d601319c02631804c620078be0131740262d804c5a0098ae01f1580262a803c530096de01adb8025b5804b6a0096ce022d98025b1804b620076be00ed78025ae804b570096aa00ed4c01da9004b4f00969c012d3402d37805a670074be01293c02526804a4700b48a00e8fc01d1e804a3700746a0425ac054b180795b0072a601252c024a180493b0212720124cc0249880592b0090740320e002eb780ad6b00bace02b58c01e37803c6b0078ce00f18c01e2f80bc5e0078ba026dbc05db5809b670156c6026d7c02dad804b5900b6ae02ed4c025a8803b4700768c01ed1402d3780da6a00b4ce02e99801d2f803a5e0074ba00e93c01d23805a3f00b46e0365ac054b180595b0172a600e52c01ca180993b0172660164ac03eb7807d6b00face01f58c02e37807c6b00b8ce01f18c02e2f804c5e00b8ae01f14c03e29009b6f0156d602ada804db380ab660156c600ed7c01daf003b5d00f69e01ed3802da5804b4900b68e01ed0c03da1004b4100b4de02a9a802d3380aa6600b4be01e97802d2b807a5200749e00e93801d26805a3f00b46e02a5ac054b180795b00f2a601652c03ca180993b0172660164ac03c29005d6f00dadc0235ac02eb380ad6300dac401f1bc01e35807c670078c602adbc045b5808b670156c602ad7c02dad805b570156a600ed3c06da6807b4b00f68e02ad1401da1805a660154bc00e938044b580a96300b2b602a54c03ca580394301d27602e4cc02e37805c6e0078d600f1a402e33805c6300b8c400f18401e30005c5f00b8bc01716c02e2c805c5700b8a601b14802e28805b6f00b6dc00edac01db4805b670076c6016d8801db0807b5f0076b601ed5c01da9805a6f00b4d601699c02d3180aa5f0154ba02296c0452b80ba550154a601693c02d25805a4700b48600e8fc05d1e807a3b00f46e02a8d401d1980596b00b2c602256c054a980594b00b28601e4ec01c9980b92b01724601618802f3f00ae7a00bcec02b9c805e36805c6900b8ca02f18405e2e807c550156f4016dd801db7003b6d0076bc00ed4805539005a6a00b4d001e96805d21005a3a0152fc02a5e8054bb00a97201729c02e52805ca300b9420072740164b402c9200496400d28800e4d00640c5f5270be82f80225e0044ba5f317000d2d8022590024a60099440154f80229d00549e00692c00faf80169c00553000697c0112d002a5800643800ba5c0134a802e4f002496005b5c00b4a002e900024ae00994801728003214003eb7803d6b00face00f58c0563780bc6bbe48ce02b18c01e2f807c5b00f8ae00f14c02db7805b670076be016d3c02da380aa6200f4b402e90802d1d00a96f00d2dd7c45ac044b55f01670112cc02a58c034b100b94f00929d7bc52c04ca55ee14701328c02e50c024a100393b0072740164b402eb7e0956e015ad78215a802eb3e03566015ac780958803e37803c6b00f8ce00f18c055b780bb6bbfa6ce02ad8c05dafdfc35d00b6b76b0d6402dabcf63550176a77ecd4401da7dfa34d00f69601ed1efc9a2803b4300b4df7e09a802d33df72660074be00e97801d2e803a4f00749c00e90802d1f805a3758a2d602a58c02cad892159bec2a77b454403ca58039432b027602e4cc02c9580495400926802b1b40563500ac660178ca01adb801daf003b5a0076ac00ed48025a7003a56bc02737ac4c40bc1900c830bc24717804e007c9a00ad7d015af402b5d805eba80ac7e0158fa00f1b801e35003c660078c402f1780562e803b6600d4fc0229d801d37004a5e0134ac0129380252600aa46bd44897a4524054a0ddf1290078de00f1ac01e34803c670078c600f18401e2f803c5d0078b600f16401e2b803c550078a600f144035b7806b6d00d6d601ad9c06db2806b6300d6be01ad74035ad804b5900d6ae026d54035a9804b5100769e00ed2c01da3803b4300d2d601a58c034ad80d95900d2a601a54401ca580394301d27603e4cc04535003a5222448400e57801cad0039560072a401253804ca50099460092840224b401e37803c6d0078d600f1a401e33803c650078c600f18401e2f803c5b0078b200f15c01e29803c510116de026db4045b5804b690116ce022d94045b1804b610116be03ad74045ad808b570116aa022d4c01da7803b4b00768e00ed0c01d2300896b0112d202258ef30b080895b0112a600e52c01ca180e93b22026602218806430003d6f007ad600f59c01eb1804c6f0098d60131a80263380dc660098c600f17c01e2f003c5b0078ae00f14c01e29004b6f00d6dc012dac025b5004b670116cc012d8c025b1003b5f0076bc00ed6c01dad003b570076ac00ed4c01da900d96b0212c600e56c01ca980494b0092860124ec0749c804933009262a4898801d2d009a4a00d2dc0225a8044b30069620072bc00e56801cab00395201325a00f5bc01eb5803d67007ac60271bc03637009c6b0118d402719c04633009c6300d8c400f17c01e2f003c5b0078b400f15c01e2b003c530078a4026dbc04db580db6a0136ce026d9804db1803b5f0076bc00ed6c01dab803b530076a40365ad480b180395b0072a602652c04ca4809943bc62820264ec04c99809842019080032062f092400494cbc0290046510024a000c818 16 65535 6 63 11 2047 23 8388607
def cc_39_48 : Nat → List (Nat × Nat) := unpackCursorV4 0xcfc0ce46c468b735b6c1b30fb204aa5fa16495ee8aec87cc7d2b73286f8e65a86580658064065be1551b496f3bf635d82fd82c0f24dd1776083d080000200000 0x187c9a0034b661e1680292c801a58006434003d6f007ad600f59c01eb1e1d46f0178d603719c05e31803c5f0078b600f15c01e29805b6f00b6ce00ed5c02da7805b4701b4d400e94805d21005a3a0292de01a5b806cb580896a01b2ce0225980a4b180696201729e0125380a4a580994a02928e02651805ca180494200b2760164e801c96803d6f007ad600f59c01eb1803c6fc528dc00f1ac01e35003c67c4e8cc00f18c01e3162336f0176d6036d9c05db1803b5f0076ba00ed6c01dabe223550076a600ed3c01da6803b4bc4269200ed1f101a2803b430076820169bc02d33803a5a0074ae00e95801d23803a46c2448a0168fc02d1b80d96b5262c600e56c01ca980394bc3829200e50c01ca095a13b0172660164ac01c2500c84801903002b1b405e32807c5a00f8ac022d9801daf005b5a00b6ac00ed48025a7008a66c1a2738684c40bc1d00c838c1c4718344e00849a00c838015afc02b5f405eba80ad7200fad401f5980563b00bc750078dc01f1a803e33003c620158bc02b174045bb003b6e00d4fc0229d805533004a5e0134ac0129380252600ba46c3248986052405ca0e0c12901709403212006414007c6f0078d600f1a402e33803c630078c201f17c01e2d807c570078a602edbc02db5805b670176c602ad7c055ae808b5b0116ae036d54055a9803b4f00f69601ed1c01da180da6e00d4bc01691802cb580d9630112b602a54c03ca580394301d27602e4cc06c31006c6f00d8da00f1ac03633807c650078c601b17c02e2e803c5b0078b201b15c03e2a803c530078a201adbc035b6806b6b00d6ce03ad94035b1806b5f00d6ba01ad6c025ac806b570136aa01ad4c025a8803b4f00f69601ed1c01da1806a6600d4ac01a5ac07cb480696300d2c201a56c07cac80695300d2a201e52c01ca180e93b01f26601f1bc03e36803c6b0078d201f19c02e32803c630078c201f17c03e2e803c5b00f8ae01f15401e29808b6f0136da022dac025b4808b670116ca022d8c025b0808b5f0156ba022d6c045ab808b550116a600ed3c03da5807b470076860225ac044b48089630152c202256c044ac8089530152a201e52c01ca180e93b22a26602a98801d2d00ba4200d2dc0225a8044b300696200929c02652804ca300494200b25a0175bc02eb7005d6b011ad401759c02eb3005d6300dac400f1bc01e35803c670078c602adbc055b580ab670156c6016d7c04dae805b5b0096b2016d5c02daa805b530096a200ed3c01da6803b4b00768e01ed1401da1805a660074bc00e938054b580a96300b2b601656402ca9e1315100729600e50c05c9d80b93300fade00f5ac03eb3803d630098de0131ac02633804c630078be01316c0262d004c5700f8ac00f14c025b7806b6e0096d6012da8025b3808b660096c6012d8801daf803b5e0096b6012d68025ab807b560076a600ed48084b580a96300f2b600e54c024a580494300927603a4e4024998049315924d400e94804d2500696e0112d4022598034b100395e00f2b401e55801ca900992d02303403206003eb7803d6b00face00f58c04e37806c6e0138d60231a804e33808c660138c601b18801e2f803c5e00f8b601f16803e2b805c560078a600f14804db7809b6b0136ce026d8c01daf807b5b00f6b401ed5c03dab003b535902d602a58c03cad80395301329602652404ca1e101410132760264cf0712400494cc1a290046510024a000c84800fade00f5ac03eb3803d630158df8311ac0763380ac630078be01f16c03e2b803c530154c401e9680752500a96f00d2dc0465ac044b50119670112cc02a58c034b100795b00b2b404653c024a700e94b01329403a51c04ca301194300928401f5bc01eb5807d67007ac602b1bf0ba3580ec670158c600f17c03e2d807c570078a7858d9801daf61526ec284cd84895b0892760f24658e2d602a58c03cad80395301d29644c50f0589480c82800bade01b5b802eb6806c6f0078d601b19c01e31805c5700b8ac01f154035b7806b6b00d6ce01ad8c02daf805b5d00b6b6012d6402dab809b5500b6a6012d4401da7807b4b00f68e00ed0c02d37806a6a00b4ce01699802d2b805a5600b4aa00e93c02d1f805a3700d2d601a58c02cad80f95900b2a601654403ca580394301727602e4cc02c95807d6f00fada00f5ac03eb3807d65007ac601719c02e33005c650078be00f17803e2b803c530078a4022dbc045b5808b690116ce022d8c055b0803b5f00f6b601ed5c01da9808b4f01169a022d2c025a4808b4701368a022d0c025a0805a6f00b4da01699c02d32803a5f00749e00e93402d23803a4500b47e0168dc044b580896300f2b600e54c044a580a949011286022504ac89d80b93300b25602317c0462d808c570118a601ed7c01dad807b570076a601ed3c01da5807b4700768601697c02d2b805a4f00b48e00e8fc04cad80995301129602250c03c9d80393300b25601f17c01e2d807c570078a6012d7c025ad804b570096a600ed3c025a5804b4700768601697c02d2b803a4f00947e0128dc044ad80895300f29600e50c0249d80493300b2560229a804531007a5a0074a402e92805d21005a3a0112d401e568024a700994a01328c01250802c9d00592d00f8be00f16c03e2b803c530116be022d6c045ab808b5300769e01ed2c03da3803b4300b4be01695c01d27805a3f00b46e02256c044ab80895300f29601e51c01ca180b93f01727602e4dc05c9980592b00b24e0175bc02eb7008d6d00b8de0171b803e36807c5f0078b601f15c01e29805b6f00b6dc026db7039b6005b6b0096d2016d9c02db2805b6300b6c4012d87031b0008b5f0116b6022d5c045a9803b4f00f69601ed1c01da1805a6f00b4dc0169b402d2f805a5700749e0168fc02d1b80596e00b2d60165a402cb1805962c0a2c3810580044ad80895300f29600e50c05c9d80b93300b25601618806430006d6f00dada00f5ac036b3807d65007ac60171bc02e37005c6d0078be00f1780362b803c530078a401adbc035b580bb6900d6ce01ad8c035b0803b5f00f6b601ed5c01da9806b4f00d69a01ad2c025a4806b4701368a01ad0c025a0805a6f00b4da01a9a802d33806a6600b4ca00e97c01d27803a4d00d49401691c03523003a450074880168fc02d1b80696b00d2c601e56c01ca980694b01f29201a50c034a080f93b0172660164ac0342500c84800b8dc0131a802633005c620078bc00f148055b700bb690156c402ad8404dae807b5a00f6ac026d54055aa006b4d00969201ad14025a0805a6d0114d402299802d3280ba640074bc00e94801d26803a45c022937cc5040bc2500c848 16 65535 6 63 11 2047 23 8388607
def cc_39_49 : Nat → List (Nat × Nat) := unpackCursorV4 0xd3a062edf0329729eb881da63ecf09599ca58ecea864b551e8e8495bd0a9da1cd82a6c0036001aa0cc4a15bcd276d12a227a363cc09b660d50c51b21d57072f001700001 0x2e3780dc6d00b8d60171a402e33805c6500b8c60371840462f808c5b0118ae02314c02db780bb6d00b6d6016da402db3805b6500b6c602ed84045af80bb5d0116b6022d5c045aa808b5301769e02ed2c05da380bb4300b4de0169b802d36805a5f00b4bc02294802d2780da4a00b48e01691802d1f805a3700b2d60165a402cb1e3f1610112b602254c06ca580d94301727602e4cc02c9580c84f01909603211c0642180b83f01707602e0dc05c1980582b01903e03204c06e37e5646d00b8d600f1a402e33e0346501b8c600f18406e2f808c5b0118ae03714c05db7e5536d00b6d76c0da402db3d133650176c7950d87291afe5135d0116b6022d5f281aa80bb5301b69e02ed2f259a380bb4300b4df9289bb1a136805a5fc944bd8d494802d27e1624a00b48f7dc91802d1f805a3700b2d62545a7248b1e401610112b6a5854d110a580d9432ba27602e4cc02c95e3e0620190c00235a4036b0806c6e00d8da0231940363100ac5a0158ac012d98045b2803b5e00f6b401ed5801da9004b4e00d4cc03e4e407c9881383a0190700239e403738806d7e00dafa0235d4036b900ad6a015acc01b1d80463a803c6e0118d402b19801e31006c5e00d8ba01add80353f003a6e0154cc01297804d2b008a46c7848803e524044a080f9290110940321200641400396400726803206001e2e803c5a0078ac02b15402db7003b6a0076cc00ed8801daf004b4e0154cd8b44e71d09881783a0190718b88e31689c01093401907000f5b401eb5003d66015aca01b1f801e3d008c760078e400f1b801e3680ac5e0078ba02add80553f003a6e0074cc01297804d2b003a4e00749800e91b1c9226381490072838b04a401c2500c84801905002ad7c055ad80ab570156a601ad3c035a5806b4700d68603a97c05d2d80ea570174a601a93c03525806a4700d48602a8fc0551d80aa3701546603e56c07ca980694b00d28602a4ec0549980e92b01724604e14804637805c6b00b8ce02318c0362f806c5b00d8ae01b14c045b7805b6b00b6ce022d8c035af806b5b00d6ae01ad4c055a780ab4b01568e02ad0c0453763626c00b4bc02a91802cb580896300d2b601a54c054a580a94301d27602e4cc04431006c6f00d8d601b19c03631805c5f00b8ba01716c01e2c805c5700f8aa01714c01e28806b6f00d6da01adac035b380bb6500d6c6016d7c02dae805b5b0096b2016d5c04daa805b530096a202ad3c055a580ab4701568601699802d2b00696b00d2c601656c07cac80595300b2a202a52c054a180b93b01726601b5b8036b1006a6200f4b4468908034b700396a0072cc01a588024a700994a01328c01250803c96806d6f00badc00f5ac01eb5007d67007acc01b58c036b1006c6f00d8dc00f1ac03e33803c6300d8c401adbc055b580ab6700d6c601ed7c04dae807b5b0096b201ed5c03daa807b530096a200ed3c075a6807b4b00f68e01ed1401da180aa660152d601a58c03cad80795900f2a78cc54403ca580394301d2764604cc036b780ad6b015ace01b58c02637806c6e0098d601319c02631804c620098be01316c0262d004c570158ac01314c025b7806b6e0096d6012da8025b3808b660096c6012d88025af803b5e0096b6012d68025ab807b560096a600ed4807cb58069630152b604254c024a580494300927603a4e40249980493101f4d471894804d2500696e0092d4012598034b100395e00f2b401e55801ca900992d023034032060036b780ad6b015ace01b58c03637805c6e0138d60131a804e33808c6600d8c601b18804e2f803c5e0138b601f16804e2b807c560138a600f148035b7806b6e0136d6026d9c035b1806b620136be026d6c055ad009b570136ac026d4c07cb58069630152b671054c04ca58099490132878c050404c9d809933c5c49000e533168a400f944007280032120036b780ad6b015ace01b58c0363780fc6b01d8ce01b18c0762f80ac5b0158af8b114c0353100aa5a01d49401a58c02cb100f95f0072bc02a56c03cad00a95700f2ac03e54c01ca900f94f00929c03a52c04ca500e94701328c03e50c024a1006d6f015ad602b59c036b1806c6fc768d603b19c0363180ec5f0158b602b15f1ba29e35366c684dc00e97b1912b63124ec5e48c03e5ac034b180a95b3842a603a52c8b0a1e2b12901905000f5bc01eb7003d6d0078de00f1ac01e34803c670078c600f18401e2f803c5d0078b600f15c01e2a806b6f00d6d601ad9c035b1806b5f00d6ba01ad6c025ac806b570136aa01ad4c025a8803b4f00769600ed1c01da1805a6f00b4da01699c02d32805a5f00b4ba01695c02d2a803a4700b47e0168dc034b580696300d2b6036564034a980695100729600e50c07c9d80b93300b2560229a801d2915c24a0072d400e57801cad0039560072a401253804ca50099460092840164e802c9b00892d02703403206001eb7803d6e007ada00f1bc01e36803c670078ca00f18c01e2f803c5b0078b200f15c01e29803c510116de026db4045b5804b690116ce022d94045b1804b610116be022d6c045ab808b5300769e00ed2c01da3803b4300b4de0169b402d33805a6500b4be01697402d2b805a5500749400e91c01d23005a3f00b46e0225ac044b4808963c502c202256c044a980394b00728656c4ec05c9980592b01903000f5b4026b4803d65007ac200f1b401e32803b6d0076d2022d9401db080ab5a0156ac00ed3404da2805a6d00b4ca01697402d2a803a4a00748d8785a7130b081786a0190d187c96001cae61e15801f2a800e5400642c00ae7e015cfa00f5b401eb4803d65007ac201b1f801e3d008c760078e401b1b801e36806c6c0078d400f1a401e3400ac660078cb89519001e31003c610078c002ade805dbc80ab760156e202ad9805db2803b5d0136aa00ed34025a4809b450076820169f402d3a805a6d00b4ca00e96801d2b003a4601548b8905a4054b0e1d14900728202a1a80643400384a01909001f5bc056b5807d67015ac600f1bc01e35803c670078c600f17c0762f003c5d0136de02edac05db5009b6701b6cc02ad8c01daf803b5e0076ba00ed3c01da5804b4900768e00ed0c01da0805a6f00b4ce01697c02d2b803a4700748c01e91402d1f805a3701b2d602a58c03cad80e95300729600e50c04c9d80b93300b25603a14801c25003d6f007ad600f59c01eb1804c6f0098d60131a80263380dc660098c600f17c01e2f003c5d0078b600f15c0262a803c530078a4012dbc035b7004b6b0096d4012d9c045b3004b630096c400ed7c01dae803b5b0076b400ed5c01dab004b5500769e00ed3801da6805a6f00b4ce00e95c02527804a4d00948e0169140251f804a3d00946e0168d406cb58109630072b600e54c024a58109490092860125040249d8109390092660124c402c95809d6f00dadc0275ac046b5009d67011acc02758c036b1003c6f0078d600f19c01e31803c5f0078ba00f15c01e2a803c530136de026dac05db5009b670136cc026d8c01daf803b5e0076ba00ed3c01da7003b4b00768e00ed0c01da1005a6f00b4ce01697c02d2e805a5700b4aa00e91c02d1f805a3d00b46e0168d406cb5a951630132b602656404ca980b95100729600e50c04c9d80993901326602e4c402c95803924 17 131071 7 127 11 2047 23 8388607
def cc_39_50 : Nat → List (Nat × Nat) := unpackCursorV4 0xb568b24ca7eaa7c0a781a6069d6396da88f87af86bfc661759f14e6e413540c138e038c0370729381e6b15e2158115801502130811c510850f840dc703e8000f 0xdd6f011ad602359c06eb1804c6f0098d60131a802633808c660098c601317c0262d804c570098a6012dbc035b7004b6b0096d4012d9c045b3004b630096c4012d7c01daf004b5b0096b4012d5c03dab004b530076a40225ac084b181095b01b2a601252c024a180493b01d2720124cc02498a5326244c4b4026928024b700896a0112cc01258801caf00795a00f2ac00e54804c9680dd6f011ad602359c06eb1809c6f00d8dc0231ac04635008c6700b8cc02718c02631009c5f0078bc02716c03e2d009c5700f8ac02714c01e29009b6f0116d6022da8045b3808b660136c6026d7c04dad809b570136a60225ad4d0b1a2515b01b2a602652c04ca4809943cba2820264ec04c998098420190800320632d92400494ccb4290046510024a000c81801bade0235ac046b380dd6301d8de0231ac0463380fc6301b8bf96516c0762b80dc530114d40369480752500896b00b2d403657c01caf01195b00f2b404655c03cab00d9530072a404653c024a700e94b01329403a51c04ca30119430092840460680640c00dd6f011ad602359c06eb180ec6f0118d602319f33a3180dc5fcc68b603b15c06e29e6236ebf06ad98099801d2f65f256cbc49d970918044b5a981634482b603654c074a591b143cb025200f5bc01eb7007d6700fac600f58803e37803c6b0118d401f19c03e33003c6300b8ae01715802e2a80ab6f0116d6022d9c055b1807b5f00f6ba01ed6c025ac807b570136aa01ed4c025a8803b4f00f69601ed2403da3803b430176820169bc02d2f805a5d00b4ae01695401d27805a4d00b48e01691402d1f805a370112d602a58c03cad80d95900f2a601e54403ca5807949007286036504af09d80b93300b2560275bc026b7008d67013ac601b58806e37808c6b0118ce03718c04e2f807c5d0138b600f16404e2b807c550138a600f14404db7808b6b0116d4022d9c045b3009b6300b6ae016d5802daa809b4f01369c026d2c04da3809b430176840169bc02d2f805a5d00b4ae01695402d27805a4700b47e0168f402d1b805a350112d6a5c58c04cad80b9590132a6026545118a580d9430132760264e404c9980b93100b2560375bc046b5808d6701bac60131bc02636804c6b0098d401319c04633004c650098c601317c06e2f004c5b0098ae01314c02629004b6f00d6dc012db4025b3804b650096c6012d88025af803b5e0096b6012d68025ab807b560096a600ed48025a7804b4e00969a0169bc02d2f805a5700949e01293402523805a4500947e0128f40251b805a350112d604258c084ad80d953009296042524024a18049410092760424e40249980493100b2560235a4036b0806c6a00d8cc023194025b1003b5e00f6b401ed5801da9004b4e00968401a9b802d36806a620154b402a9580251e804a3501f27203e4c409c1900c830011afc01b5f729abe006d6e00dada02b1f401e3c808c750078e201b1b404634808c6500d8c201b17401e2c80ac550078a2026df4025bc808b750096e201ada8045b4806b660116ca022d90035b0806b560116aa01a9f80353e806a6e00b4da01a9b003531005a5d00b4aa02a9280552300897901f2e20225a4034b080f95900d2a20221c80643800685a0190b002f5bc05eb700ed6d0158de0171ac02e3380bc6300d8be02b16c0562b806c530136de016dac025b4805b670176c6012d84045ab808b560116aa026d3c055a5809b470176860169bc03537006a6d00b4be01695c02d2780aa4a00b48e02a91802d1f805a3700b2d602e58c074ad80695301529603650c04c9d80b93300b25602e1880742d005d6f009adc01759c046b1808d620118de0231ac04633808c630118be01716c02e2b808c530116de022db805db6808b5f0116bc016d6c025ac805b570116a6022d48025a8809b4f01769602ed2804da380db460176860169bc04537005a670114c401697c0452f00ba5d00b49e03692802d2380ba4600b47e0168dc044b580896300b2b602254c06ca580d94301327602e4cc02c9580885201903001b1b803631003c5e0098b401315801e29009b6d0116d4022d9804db280db640076bc02ad6401da900bb5100769a012d2401da2804b410154dc02a98802d2e807a5a00f4ac0169540552a005a4d00b48b93c527230a08178420190819209c3268be00597800b2e99185c002c9a00c870015afc01f5f403ebe005d7a015af20175e002ebb007d7500bae802f5c8056b8e4e57000dadc0235a8046b3006d6200f8fa00f1e403e3a803c710158bc02b17404dbe804b790136ea012dc404db6808b6a0116cc026d9406db2003b5e0076ba00ed38055a4803b4201768202a9f80553e80aa6e0154c401697402d2a805a4d00f49401e91802d2280aa440172f39145c4054ace4c1510170e40321c00542900c85000b6de016dac02db3805b6300d6be01ad6c035ab806b5300b69e016d3402da5805b4701568a016d0c02d37805a6b00b4ce01698c0352f806a5d00d4b601a95c0452a806a5300b49e01692c02d23805a4301547e02a8ec0551b80aa3300b2d601658c034ad80695300b29601650c0549d80a93301725602e48c02c3100dd7d00baf20175d406eb880bc7d00b8f20171d405e3880bc6d0118ca016df802dbe805b6e0116c4036d6802dab005a7a00b4f00229a806d2900ba4200b47400e578054ad00a9560072a402e53805ca500b9460172840164e802c96805872c7e0e0016490024aa005934c904c191c5b003cb4007964c8c2c000e57003caa00c86001b4d801e99006c9e00392c01903001698006d2800396c00f2b003654005d2e009a540172780124b002dae005a5001748001257004ca400b9400190a00375bc046b5808d6701bac603f1bc04635808c670178c603717c05e2de454570178a6016dbc02daf805b5700b69e016d1c0453500da520174840168e806caf80395ec882b601e56b218ab80795601b2a600e54805ca780494ec8429602652b208a380994601728601250802c9d80593a00b25a0229a806d2900ba4200b47400e578054ad00a9560072a402e53805ca500b9460172840164e802c9680c82d 16 65535 6 63 11 2047 23 8388607
def cc_39_51 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc4975b137571b290cb1cdfcbac17b58119e1c48ec61a5af72c6c9e2f8d97c00b2185783260b92f0297014a42a02a0ce665a1a2d0014a3ca206431c19508b2302c5a002c 0x229a801d29010a4a08446400e5a801caf00395a0072ac00e548024a700694a00d28c01250802c9d00593601125a04e0680640c003d6f007adc00f5b401e37803c6d0078d600f1a401e33803c650078c600f18401e2f803c5b0078b200f15c01e29803c510116de01adb4025b5804b690116ce022d94025b1804b610116be012d6c025ac808b570096a6012d4401da7803b4b00769400ed1c01da3008a6f00b4da0229ac04533805a650114c602297c05d2e808a5b0114ae02295404529803a4f00749600e91c01d21804a3f01747602e8dc0251980896b0112d202258f3f0b080895b0112a600e52c01ca181093b00926602e4ac20091803d6f007ad600f59c01eb1804c6f0098d60131a80263380ac660098c600f17c01e2f003c5d0078ae013154025b7806b6e0096d6012da8025b3808b660096c6012d8801dab803b560096aa02a9bc0553580aa670154c600e97c01d2d803a570074a601293c02525804a470094860128fc0251e804a3b00946e0168d40251980a96b0152c600e56c01ca980494b0092860124ec0849c80493300926202e4ac05c91804b4e009684a7c98801d2d004a4200b47401a5b8044b500896600d2c400e57801ca900494e00928400e4e802c96803d6f007ad600f59c01eb180bc6f0098d602f19c02631803c5f0078ba00f16c01e2b80bc5500b6de016db802db5808b6a00b6ce016d9802db1806b620076be00ed7801dab803b530076a4012d3c025a7005b47009686012d0802d3780da6a00b4ce01699801d2f803a5e0074ae00e94802527804a4e00b48e01290801d1f803a3e00747a0365ad4e8b180395b0072a602e52c024a180593b00b2720164cf3d89880592b007ade00f5ac01eb3803d630218de0131ac06e33804c630078be00f16c01e2b80bb6f01b6d602ed9f1c1b1803b5f0076b600ed5c01da9804b4f01769602ed1c025a180da6a0074a401290805d1d01096f00d2dc0365ac044b500d9670112cc04258c034b10039530072a401250c024a101093f0172760164e805c9b80593602126600e4b401eb7803d6b007ace00f58f41237804c6b01b8ce01318c01e2f803c5d0078b600f16801e2b803c56d008aa00edbf3f9b7003b6b0076d400ed9f3e9b3003b630076c400ed7c01daf003b5d00769f9f0d3801da680ba6f01b4d602e99f1b931803a5f0074b600e95c01d29804a4f01749602e91c02521803a3f00747a00e8ec01d1be7a2350074660365ad4d8b180395b0072a604252c024a180393bcf227200e4cc01c9880b92b07c24600e0e80641c006d6e00dac401a98803d2d16124a00d2dc00e5a801cb300696200b2b401253804ca50099460092840164e802c9b00792d007ade00f5b403eb3803d6500dac60171bc02e37005c6d00d8be01b17801e2d807c570078a601b14803db7809b6d00f6d6012da403db3807b6500f6c6012d84035af80ab5b0156ae01ad4c01da7807b4b00f68e00ed0c02d37805a6d00b4ce0169940552d005a570154ac00e93c02d26805a4700b48a0168fc02d1b80796b00f2d201e58f3b8b080a95b00d2a601e52c01ca196013b0172660164ac03c3100c86000bade0135b4036b3806d6500bac60171bc03635806c6700b8c601b17c0362d806c5700d8a6016dbc035b5806b6a0096d201ad9c035b3005b630096c201ad5c035ab00bb5501369e02ad2c04da380ab4300b4ce01a99805d32805a5f00d4b401695c0352b005a4f00b48e0168fc02d1b80696b00b2c601a56c034a980a94b0152860264ec05c9980592b00d0b40239f80373e808d7e00dafb8f15f00563e803c790118ea00f1c403636808c690118ca01b1840362e803c590158aa00f144035bf006b7d00d6dc01adb4035b6008b6900d6c401ad84035ae804b590136aa012d44055a500ab4600b4fa0169d403535006a6600b4ca0229900352b008a550112f203e5c4044b480696101f2b201a54405eb780ed6e017ada02b1bc04635808c6701b8c601717c0562d80ac5700b8a601adbc035b7006b6d00b6be02ed6c025ac809b5700b6a6012d4404da780ab4b015694026d1c055a300bb4300b4de01699c02d2b808a560114aa01693c02d23805a3f00b46e0225ac074b180b95b00b2a602a52c06ca180993b0172660164ac036b780ad6b015ace01b58c02637806c6e0098da0131ac02633804c650098c60131880262f804c5b0098b401315c0562b004c530096de012db4025b5804b6a0096ce022d98025b2804b5f0076bc012d6c025ad004b5700f6ac012d4c01da9004b4f00969c012d3402d33805a5f00b4ae01293c02526804a4700b48a0128fc0251e804a3700b46a03e5ac034b180a95b0212a601252c024a180493b0212720124cc0249880592b0090740320e004eb7804d6d013ace023594036b1809c6f00f8da0271ac01e34809c6700f8ca02718c01e30806c5f0158b602b15c03629805b6f00b6dc016db4035af806b5e0136b6026d5c035a9806b5201369e026d2c055a5009b4701368c026d0c02d37805a6d00b4ce01699402d2b805a4f00b48e0168fc02d1e805a3700b46a0265ac04cb48099630172c203e56c034a980a94b3922860264ec04c9980592b007ada00f59401e36803c690078ca00f18403db6804b6900f6ca012d8404dae809b5500769400ed1801d36805a650154b402a95801d26805a45cd62d39c05840bc3100c860cd84d00165b3358b401496400b2c003206001eb6803d69007aca00f5840363f003c7a0118ec00f1c802e37003c6d00b8d800f1a801e34803c680158cc00f19737a32003c620078c200f18001e2f003c5d0136fa026dd404db6804b690136ca012d8401dad00ab590076ac00ed4401da300ab450154f402a9d80553300ba650074ba01695401d26805a45cd42d202a587370a48039410072480320633612c00395ccd62b003e55001ca8006d6f015ad602b59c036b1806c6f0178d603f19c03631e6a45f0158b602b15c05e29805b6700b6be016d5c02da7805b4700d4c402a96805d21005a3a01f2be00e578054ad80795a0152ae01e55807ca980395201729e01253807ca580994a01f28e02651805ca180494200b2760164e802c96806c6f0158d602b19c03631805c5fc128ba02b16c01e2c80ac57cec8aa01714c01e28806b6fcea6da02edaf3a1b3e7336500d6c6016d7e8f1ae80bb5bce46b202ed5f389aa805b53b5a6a39b4d3c055a580ab470176879889a802d33e4a26600b4af92895b3012a805a4f00b48e0168fc02d1b80f96b00d2c603e56f348ac8059531262a202a52ce38a195f13b0172660164ac0473c806e7100dafa01b5e8036bb008d7500d8fc01b1f401e37006c6a0158cc00f1880462f006c5d00d6fc02ad980353b003a6e0154cc01297804d2b006a46ca648803e524034a080f9290118d402319805e2e80ac550096dc016da802db3004b6200f6ac00ed3803d2b65a139ccc26205e0c80641865b238cb42700424d0046bd008d76007adc02f5b4056b2803d6200d8fc0231e80463b006c720158cc02b19401e2f003c5d0156fc01ed980553b003a6e00f4cc01297804d2b004a4e00949802a91b329226641490152839644a403637806c6b00d8ce01b18c02e2f806c5d00d8b601b15c0562a805c5300d6de01adac035b3806b6300b6be01ad6c035ab805b5301569e02ad2c055a380ab4300b4cc01a95b1b12a00696b00d2c601a56c02ca980a94b01528603a4ec05c99808a6a01b4a402e90801caf00795a00f2ac00e548024a700994a01328c01250802c96805c6f00f8da0171ac01e34805c6700b8ca01718c01e30806c5f0118b602315c03629805b6f0136da016dac025b4805b6700b6ca016d8c025b0806b5f0176ba022d6c045ab808b5500d6a602ed3c055a580ab470176860169b802d2f005a4600b2d60165a402cb1e611610112b601a54c054a580d94301727602e4cc02c3100c86000fade00f5b803eb5808d6a00face01759801eb1803d6200f8de00f1ac04635007c6700f8cc00f18c055b7808b6b0116ce02ad8c03daf809b5d00f6b6012d6403dab807b5500f6a6012d4401da780db4d00f69601ed1c03da2803b430112d602a58c03cad80795900f2a603654403ca58079490072860365040749d91d133 17 131071 7 127 11 2047 23 8388607
def cc_39_52 : Nat → List (Nat × Nat) := unpackCursorV4 0xa24f28110992e64dae8bcf614367c911e29f76e39c9a46b2e988495ec6961b3518dd2542432c4f03937694db843601cd60435010bd2e2d8388fcd1bd04601e12aac3b1f084d00042 0x3eb7806d6e00fad60235a803eb3807d6600fac601b58801e37803c6b0078ce00f18c04db7804b6b0156d4026d9c04db3004b630076be00ed7801dae803b4f00769c00ed0c01da1003b410154de02a9ac0553380aa6300f4be01697403d2d807a5700b4aa01e94c01d27803a4d00749600e91c03d22803a4300947e0268ec04d1b804a330152d602a58c03cad80795900f2a7a7c54401ca58039430132760124cc05c9580e92300f0a4032140025a7004b4259c4d400e94802521005a3a00d2dc0225a8044b300696200f2b401e558024a70049420092740164b403eb7803d6b00face00f58c05637804c6b0178ce01318c01e2f80bc5d00f8ae02f15401e29805b6f00b6dc016dac045b5005b6700b6cc016d8c035b1003b5f00b6b601ed6802dab805b5600769e00ed3802da3804b430076840169bc02d33803a5f00f4b401695c02d2b004a4f00949c01691c02521004a3f00947c0128f5668b580a96300f2b600e54c05ca580494300b2760164e402c99e9d13100b2560160c806418007d6f007ad601f59c01eb180ac6f0098d604319c02631803c5f00f8ae00f14c055b7e6436b0176ce02ad8c01daf807b5b00f6ae00ed4c025a780bb4b01768e012d0c05531007a5a00948402e8e8054b780696e0212d60225a8084b38089660152c601a58803cad80795a00728600e5080849f80b93b00b27402e4dc02c9b01093300925a01f5bc01eb5807d67007ac602b1bc02635ea846ad4e8cfa9919802631803c5f0078bda9517403e2be8e4550078a600f148055b7ea436e0096d7a88da8055b3ea13660096c7a80d8803dabe9e356d1c6aa00ed3c01da7003b4d0154df98c9ac05d3380aa630074be01e96c03d2b803a5300949e02e92c05d23804a4300947f6b08f405d1d80ba37d3846a0128cd660b580a96300f2b600e54c084a5804943021277a6c4e4024998f313101725610c48c036b7806d6e00dada01b1bc01e35806c670078c601b15c0362b007c5500d6de01adac035b5006b6700d6cc01ad8c035ab806b560136aa00ed3c03da5803b4300d4de01a9ac03533806a6300d4be0169740352d806a5700b4aa01a94c01d27807a4b00f48e00e90c04d1f809a3b01346e0268cc034b580696300d2b603e564034a980695100f29600e50c04c9d80993301d25603a48c0342d00c85800fade01f5b401eb5807d6700faca00f58c03e33807c6600f8ca00f17c01e2f007c5b0098b401f15c03e2b003c530078a4022dbc04db6808b6b0116ce022d94045b1803b5f00f6b600ed4c01da7803b4d011696012d24045a3803b45011686012d0404537808a6b0114d202299c0453180aa610074be01e96c03d2b803a5301149e01693404525808a4700b48a02290c0751f809a3b01346e03a8cc044b58089690112c602a58403cad80395301129602a524044a180894101327647c4cc5689580e92300b8be01716c02e2b805c5300b6be00ed6c02dab803b5300f69e00ed2c03da3803b4300b4be01696c02d2b805a5301149e02292c04523808a4300747e01e8ec01d1980595b00b2a602252c044a180793b0072660264ac04c91808a6a0114c401e96801d29009a4a01348403a8e80751900896a00f2b402652802c9d00593600f25a01f17c01e2d807c570078a6022d7c045ad808b570116a600ed3c03da5803b430114be02296c0452b808a5300749e01e92c03d23803a4301347e0268ec04d1b809a330112b602255c044a980794b00f28e00e50c04c9d80993701326603a4bc0749580e92701d24601f5bc03eb7008d6d00f8de01f1b803e36807c5f0078b601f15c01e29807b6f00f6dc026db4045af808b5b0116ae022d4c01da7807b4b00768601e9bc03d37005a6dd2e4d801e9ac03d33805a6500f4c601e9880452f808a5b0114ae02294c01d27807a4b00f48e00e90c04d1f809a3b01346e0268cc03cb700796b00f2d201e58c03cb1696161d2a2c002256c044a980794b0072860264ec04c9980e92b01d24601e18806430006d6f00dada00f5ac036b3807d65007ac601b1bc03637006c6d0078be00f1780362d804c5a00d8ae01f15801e29803c5200d6de01adb4035b5806b6a00d6ce01ad9804db2806b630076be01ed6c01da9803b4f00769a01ad2c035a5004b4900d68e01ad1801da2803b4400d686012d0403537806a6b01d4d201a99c03531806a610074be01e96c03d2b803a5300d49e01693403525806a4700b48a01a90c0751f809a3b01346e03a8cc034b580f96900d2c601a58403cad80395300d29603e524034a180694101327603e4cc07c9580e92300dadc00f5a801eb3006d620098ba00f1640262a803c510096da022d98025b2803b5d0096a2012d28025a4804b4100b4ba01695405d2680aa450134720128c4084ac8109510250a40321400373f008e7a011cec01b9c8026b7004d6d0138fc0131f40463b004c750138e80131c801e37003c6d0078bc0131680262c804c580078a401314404dbb004b750136dc012db7491b6003b5e0096b401ed5801da9004b4e00969a02e9b404d3280ba5d0154aa01293404d24809a450094820128f405d1a8099690212c2026524024a08109390092620261880643000483a01907001f5bc036b7008d6b00face02b58c036b1007c6f0078d601f19c01e31804c5f0098bc013174045b3809b660136ca02ad7c055af00db5d00769e00ed38025a5807b4700768600ed0805537808a6b0114ce02a98c0552f807a5b00f4ae02a94c01d2780ba4d00f49601e91c05522803a4300947e02e8ec05d1b804a330112d602a58c03cad80a95300f29600e50c06c9d80493301725603a48c0542900d83a011ade0275b8056b6807c6f00d8dc00f1ac01e34807c670138c602718801e30803c6000f8be01b1780462d809c5900f8ae02714c03629009c5100f6de026db801db5803b6900f6ce00ed8c04db1003b6100f6be00ed6c03dab803b5300f69e026d38055a6809a6f0114d602299c04d3180aa5f0154ba02296c0452b80da550154a602693c03d25807a4701348600e8fc06d1e807a3b00f46e02a8d401d1980896b0132c602256c054a980794b01328601e4ec01c9980e92b01d24602610803eb7807d6b00face01f58c02637804c6b0098d401319c04e33004c630078be00f17801e2e804b6f0096d6012d9c025b1803b4f00769c00ed340553780aa6b0154ce02a98c03d2f807a5b00f4ae01e94c02527804a4b00948e01290c0251f804a3d0094760128dc05d1a804a330152d602a58c03cad80795300929601250c0249d80493301725602e48c03c29005d6f00dadc0175ac02eb5005d67011acc01758c02eb1007c6f0078d601f19c01e31805c5f0098ba01715c03e2a803c530136de02edac04db380ab630076be00ed7402dab803b5500b6a600ed3c03da5803b4300b4de0169b802d3380aa6200b4ae01695802d2a803a4f00f49401691c02d23005a3f0134740168dc02d1b2cb16b0152c601656c074ac80595300b2a201e52c01ca180993b0172660164ac02c9480e92100fcfc02b9e803f3b00ae7200fadc01f5b40563d009c760078dc00f1b401e2f007c590078a4027144075b6807b6900f6ca03ad84075ae807b550154e401e9a803d34007a5a01349403a8c8054bf00a97a0152ec02a5c8024ad00394a01727402e4d803c96807862d0c0c002a9f00453a00a93c00d25801f5f003d3800aa6000d2f80225a0054b000c87001d4980169100749e00c81800f48003a8c002c9c00e93000fade00f5ac03eb3803d630138de0431ac04e3380ac630078be01f16c01e2980ab6f01d6d7930d9c055b1803b5f00f6b601ed5c01da980eb4f013696026d1c075a180aa6200f4b40269280751900a96f00d2dda2c5ac044b568a1670112cc02a58c034b100795b0092b400e52c01ca500e93fd122760164eb4409b80593601d26601e4b405531007a5a01349403a8c8054b700a96a0152cc02a588024ad00394a01727402e4d803c9680c82d00fade01f5b803eb580ad6a00face01f59803eb180ad6200f8de00f1ac03e33803c6300f8be01f17803e2e809b6f0136d602ada804db3809b660136c600ed7c01daf003b5d00769e00ed3803da5807b4900768600ed0804da080aa6f0154d602a99c05531807a5f01d4ba01e96c03d2c807a5700f4aa01e94c07528803a4f01d49a01e92c03d23807a450074860268fc04d1d809a3701346602a5ac054b180795b00f2b201e54f430a880794b0072860264ec04c9980e92b01d24602a1bc0543580a8670150c601e12c01c1d80c82f01905603209c0641180c81f01902601f5bf4cab700ad6bd30ad401f59f4a2b300ad63d26ac401f1bc01e35807c670078c601f17f4722f67c45d0136dfa44daf481b5009b67d1e6cc02ad8c01daf803b5e0076ba00ed3c01da7007b4bd1c69200ed0c01da16803410154de03a9af2593380aa6301d4bfa3497403d2d807a579ec4aa03a94c01d27e2224d00f49601e91efc922803a4301d47e0268ec04d1b80ea335942d602a58c03cad953159d182a7a1c54403ca58039430132764784cc5609580e923d0a0a4032140026b7003d6a007acc00f58801e2e803c590078aa00f144025b5004b690136cc012d8401dad003b590136ac012d5401da6803b4a00768c012d140553680ba6500b4ba01695404d1c804a310212b20425440942d00c858009cfc0139f401eb6803d69007aca00f5840263d004c790138ec0131c404e33004c650078ba00f16801e2b004c5500d6fc00ede8045bb003b720136cc00ed97419b2003b5e0076ba012d3801da680aa7d0174ea0269b405d32809a4900948200e8f405d1a8109690132c20424e401c9880986a0190d000e0e80641c00ac5f01b8b603715c05629804b5f0096b6012d5c025a9803b4f00768602a97c05d2d80ba570154a602e93c05d2580ba470174860128fc0251d804a3700946603656c054a981094b0212860124ec0249980b92b01724604a10803eb7809d6b00face02758c02637804c6b0098ce01318c01e2f803c5e0078ba00edbc01db5803b670076c600ed7c04daf003b5dd026b800ed3c025a7003b4d0154de02e9ac05d3380aa630134be01e96c03d2b809a5300949e01292c02523804a4300747e00e8f401d1d803a3701746a00e8cc06cb580a96300f2b602654c024a580494300727600e4cc05c9580b9230130a400e0e801eb7803d6e007ada00f1bc01e35803c690078ce00f18c01e30803c5f0078ba00f16c01e2c803c570078aa00f14c01e28806b6f0096d6012da4035b3804b630096c201ad7c035ae804b5b0096b201ad5c045aa804b530096a200ed3c01da5803b4700d4de01a9b403535806a670174ca01a98c0352f805a5d00d4b601a95c02d2a806a5300749e00e92c01d23803a4300947e02e8ec05d1b804a3300d2d601a58c034ad80d95900d2a601a54401ca580394301f2760124cc05c9580f923 18 262143 7 127 11 2047 23 8388607
def cc_39_53 : Nat → List (Nat × Nat) := unpackCursorV4 0xbb6d6de1fb14cab59fa72ca7fba9a0be5f128f11a1f3a81ebdff90788edcb2e6b6ed8dc06164163c45409d33b946ec0fd3d378f8c6af2b0d493321bb245ca4104dc2042018d0000c 0x9cfc0139f4056be803d79011aea00f5c4036b6808d69011aca01b5840363f004c7d00d8dc0131b403636004c6a0098d20131a004e2f004c5a0138ac013148045bf004b7dd7e6f801adb8025b6803b5e0096b402ad5801da9004b4e00969a02e9f40453a806a6d0114d202299403530804a4d01349202691402520804a3d01746a0225e407cb880896900d2c2026524024a080f93900926201317c0362980ab5f0156b602ad5c055a9806b4f00d69601ad1c035a180ba5f01d4b602e95c07529806a4f00d49601a91c0352180aa3f01547602a8dc0551980f95b01f2a601a52c034a180a93b01526602e4ac0749181385a009ade0135b8026b6808c6f0118d602319c04631806c5f00d8b601b15c03629806b6f0116dc01adb75e9b6006b5f00d6bc01ad74035a7804b4b00d69401ad1c055a3004b430114de0229ac04533808a6300d4be01a96c0352b806a5301549e02a92c0552380aa4300947e01a8ec0351b804a330112d602258c034ad80695301529602a50c0349d80493301725603a48c0562f80dc5b0158ae03714c025af804b5300969e012d2c025a3804b430174be02e96c05d2b80ba5301749e02a92c0552380ba4300947e0128ec0251b804a330212b604254c054a580d9430092760124cc05c9580b9230250b40275bc046b5808d67013ac60131bc03637004c6d0098be01316c0262b804c530096de026db8025b6ebb36c0096be012d6c025ab804b5300969e012d38025a6809a6f0114d602299c04d3180ba5f0154b602a95c05d29804a4f00949601291c02521804a3f00947a0128ec0251b80ba350094660225ac04cb180a95b01b2a601252c024a180493b00926602e4ac05c91806c6f00d8d601b19c03631806c5f00d8ba01b16c01e2c806c5700f8aa01b14c01e28804b6b00d6d4012da4035b3806b6600d6ae01ad58045aa809b4f009696026d1c025a1806a6f00d4da01a9ac0353380ba6500d4c601a97c02d2e806a5b00d4ae0169540352980aa4f01549602a91c05521804a3f0134760268dc0251980696b00d2c601a56c07cac80695300d2a202a52c054a180993b00926602e4ac0749180685a0190b001b5bc036b5806d6700dac601319c03633004c650098be01316c0262b804c530096be012d6c025ab804b5300969e012d38025a6806a6f00d4d601a99c0353180aa5f0154b602a95c05529804a4f00949601291c02521804a3f00947a0128ec0251b80ba3500946601a5ac034b180a95b0152a601252c024a180493b00926602e4ac05c9180686a00dadc01b58803531007a5a0214941288c8034b700396a0072cc01a588024ad00494e00729400e518024a100593a00b26c01e4b4036b7806d6e007ad600f5a803eb3803d6600dac601b58803637806c6e0078d601f19c01e31806c620098be0131780262e806b6f0096d602ada8055b380ab660076be00ed74025ad804b5900f6ae00ed54025a9804b5100769e012d2c025a4807b47007686012d040353780aa6b0154ce01a98c03d2f805a5d00f4b601e95c02d2a807a5300749e02e93403d25807a4700f48a00e90c0251f80ba3b01746e0128cc054b580696300f2b601e56403ca9eb715100f29600e50c0849d80493301725612048c03c2900c85000dade0235ac046b3806d630098de01b1b802636804c670098ca01317c0262d804c5a0098ae02b15802629804b670116cc012d94025af803b5e0096b6012d68025ab807b560096a600ed4803537808a6b0114ce01a98c05d2f80aa5b0154ae02e94c02527804a4b00948e01290c0251f804a3d0094760128dc02d1a804a330112d601a58c054ad80d95300929601250c0249d8109390092660124c405c9580b9230090740320e0036b7806d6b00dace01b58c02633806c660098ca01317c0262d804c570098a6012dbc035b7004b6d0096be012d6c025ad004b570156ac012d4c03537806a6b00d4ce01a98c0552f80aa5b0154ae02a94c02527804a4b00948e01290c0251f804a3b00946e0128cc034b58069630152b602a54c024a58049430092760124cc05c9580b923009094012d38025a100fa6a39c4a401290802d1d00696e00d2c400e57803cad0079560072a4012538024a100493a00b25a01b5bc056b580ad6700dac601b1bc05e36804c6b0178ce02f19405e2f804c5b0158ae01314c02db7805b6e00b6ce016d8c035b1005b5f0076bc016d6c03dad005b5700b6ac016d4c01da9004b4f00969c016d1c025a1804b4200b4de0169b802d33806a6200b4be02a96802d2b805a5600949e01293802d23804a4200947e0128f80251e80f96b00d2c602a56ce60a980b94b0092860164ec02c9c805933d662620164ac02c1900c83000dade02b5ac056b3806d6300d8de0131ac07e33810c5f0098b602b15c02629806b6f01f6d602ed9c035b180bb5f0156b602ad5ef49a9804b4f01769602ed1c025a1806a620154b401290805d1d00696300d2c403e57c01caf00a95b00f2b402a55c03cab00f9530072a401250c024a100f93f0172760164e805c9b80593601f2660124b4036b780ad6b015ace01b58c03637eb846d0098d7ad11ab5f233ebc466d748cbab117c0262d80ac570098a601adbf5c9b76b836d0156be00ed78025adea035a0156afad8d58025a9803b5200969fad4d3b5a1a6806a6fcce4d602e99c0353180ba5f0154b602a95ef4129804a4f01749602e91c02521804a3fb5a47a02e8ec05d1beb223500946603e5ac034b180a95b3942a604252c024a180f93bd622720124cc7f09880b92b08c24600f5bc01eb7003d6d0078de00f1ac01e34803c670078c600f18401e2f803c5d0078b600f16401e2b803c550078a600f144035b7806b6d00d6d601ad9c04db2806b6300d6be01ad74035ad804b5900d6ae026d54035a9804b5100769600ed1c01da1806a6f00d4d601a99c03531806a5f00b4ba01a96c0352b805a5500d4a600e93c01d25803a4700748603a8fc04d1d809a3701d46601a5ac034b180695b01b2b201a54c034a880394b0072860264ec07c9980f92b01d2460229a801d290fb24216047400e5a801caf00395a0072ac00e548024a700994a01328c01250802c9d00593601125a00f5bc01eb7003d6d0078de00f1b401e35803c690078ce00f19401e31803c610078be00f16c01e2c803c570078a600f144045b7809b6d0116d6012da4045b3807b650116c6012d84045af809b5d0116b6022d5c045aa808b5300769600ed2801da3803b460076860229bc02d36808a6b0114ce01699404531808a5f0114b602295c04529803a4f00749600e91c01d2180ea3f0134760268dc0751980896b0112d202258f570b080895b0112a600e52c01ca180993b2442662bc4ac074918088620190c001b5f801ebd008d76007ae400f5b801eb6804c7d0098f40271d80263a803c6a0098d200f19801e30803c560098aa026df8025be803b6e0076d400ed9801db1003b560096aba48d50025a7004b4d0074da02a99401d2e80ba550134920129040251e80ba350212b200e5440849c804931007ade00f5ac01eb3803d6300b8de0171b802e35808c6a00b8ce01719802e31806c620078be00f17801e2b803c530078a4026dbc05db5809b670176c600ed6c01dab803b5300b69e026d3402da5805b4700b68a0169bc06d35005a6700b4cc00e97c01d2f003a570074a400e93c01d27003a4d00b47e0268e802d1b805a3601b2d6a8858c01cad80395300b29601652402ca180e94101327602e4cc02c9580592901d24200f5bc01eb5803d67007ac60271bc06e35809c670218c600f16c01e2b803c53cdc6de036dac06db380eb630076be00ed6c01dab803b5301d69e026d2c04da380eb4301b4d400e94804d2500ea320292de01a5b806cb580896a01b2ce0225980a4b18069620072a600e54804ca580794a01d27e0524ec02c9d01493700b26c03a4cc01c9681481a01903000f5bc01eb5803d67007ac600f1bf57a37003c6b0078d400f19f56a33003c630078c400f17c01e2f003c5d0136de036dac04db3eac3630076b600ed6b529ac803b570076ac00ed4c01da8803b4700768da78d173693780da6b01b4ce03a98c01d2f803a5d0074b600e95efd12a803a5300749e00e93401d25803a47d5648a00e90c0751f809a3b01346e03a8cc06cb5aa01630072b600e54c01ca5eaa14900728600e50404c9d92013315c25603a48c03eb7803d6b00face00f58c02637806c6e0098da0131ac02633804c650098c60131880262b80ac560098aa012d9c055b3004b650076be00ed78025ae804b5b0096ae012d5401da9803b5200969e012d3401da5803b4a00968e00ed18025a2803b4400968602a9bc04535808a670154c600e97c03d2d807a570074a601293c02525804a470094860128fc0251d804a370094660225ac054b180795b0072a601252c024a180493b00926602e4ac05c9180483a009cfc0139f403ebe803d7900faea00f5c404e3f004c7d0138dc0131a802634804c680098c401318401e2f004c5d00f8ac01315404e2a003c520136fc012df7419be006b6e0096d4022d98025b1009b560096aa00ed3801da680ba7d0134ea02a9b405d32804a4d01349202691402520804a3d01746a0265e4084b88099490092820424e402498804d6f009adc0135b403e37803c6b0078d201f19c01e31803c6100f8be00f16c03e2b803c530156de036db8055b680ab5f00d6bc012d6c045ab804b5300d6a401ed1c04da3009b450174de0229ac0453380da630154be02a9740452d808a570174aa02a94c01d27807a4b00f48e00e90c0251f80aa3b01546e0128cc044b580d9630112b602a54c03ca58039430152760124cc05c9580e923007ade00f5ac01eb3803d630098de0131ac02633804c630078ae00f1580262a804b6f0096d6012d9c025b1803b570076ac012d57409aa003b4f00769c00ed340553780ba6b0174ce02a98c01d2f803a5b0074ae00e94c02527804a4b00948e01290c0251f804a3d0094760128dc05d1a804a3301b2d602a58c01cad80395300929601250c0249d80493301725602e48c026b7804d6e009ada01b1bc03636803c6b00d8ce01f19401e31806c5f00d8ba00f16c01e2c806c5700f8aa00f14c01e28806b6f0096d601ada8025b4806b6700d6cc012d8c025b0806b5f00d6ba012d6c035ad003b590076b001ad5c035ab008b550076a600ed4401da7807b4700768601a9bc03536806a6b00d4ce02e99403531806a5f00b4ba01a96c0352b805a5500d4a600e93c03d25807a470074860128fc05d1d80ba3700946601a5ac034b180695b01f2b201a54c034a880794b00728603e4ec0249980b92b01f24601a1680642c007c5f0078b601f15c01e29804b5f0096b6012d5c025a9803b4f00968e00ed0c0452f808a5b0114ae02294c01d27807a4b00f48e00e90c0251f804a3b00946e0128cc044ad8089570112a601e52c03ca380394300927e0124ec0249980b92f01725602e49c05c91807d6f007ad601f59c01eb1804c6f0098d601319c02631803c5f0098ae00f14c025b3808b660096ca012d5c03dab004b5500969e012d38025a6808a6f0114d602299c04531803a5f00f4b601e95c01d29804a4f00949601291c02521804a3f00947a0128ec0251b805a350094660225ac044b180795b0072a601252c024a180493b0092740424e75189c0049360092660124c405c9580b9230090740320e0026b7804d6e009ada01f1bc03e36803c6b0078d201f19c03e32803c630078c201f17c03e2e803c5b00f8ae01f15401e29808b6f00d6da00edac01db4808b670116ca012d8c01db0808b5f0096b6012d64045ab804b530096a200ed3c03da3803b430114de0169b404535808a6700b4ca02298c0452f80aa5d0114b602295c0452a808a5300749e01e92c03d23803a4300947e02e8ec05d1b804a330112d60225a4044b180a9610112b602254c03ca58039430212760124cc05c9584512300dade00f5ac036b3803d630098de0131ac02635004c6700d8cc01318c01e2f804c570078a6012dbc035b7004b6d0096ae01ed58025aa804b4f00969c012d3403537806a6b00d4ce01a98c01d2f807a5b00f4ae00e94c02527804a4b00948e01290c0251f804a3d0094760128dc02d1a804a3300d2d601a58c03cad80395300929601250c0249d80f9390092660124c405c9580b9230154c400e96804d2500ea3200d2dc0225a8044b30069620072940164e802c9b00792d 18 262143 7 127 11 2047 23 8388607
def cc_39_54 : Nat → List (Nat × Nat) := unpackCursorV4 0xad52aac12a2d0a6eb995eba324b84afdf639770d1c2346ec399e3a5f1116136564413db749ab9014b386fcbfc429cc48eb11c8e45fa517218598615c1454851324034b0054fc002a 0x7ade00f5b401eb5803d6a007acfbe959801eb2803c6fdf28dc00f1b401e2f803c5e0078ba01adbc06db580db6700d6c600ed7c01dad803b570076a600ed3c01da6803b4b007695be0d277b9a4003b4700768dbd4d17799a2003b4300768201a9bc06d3580da6700d4c600e97c01d2d803a570074a600e93c01d26803a4b007495bc892001d23803a46de048bbb891001d21db223fafc4774808dda211980d96b00d2c600e56d160ac8039530072a200e52c01ca56ed149dbe29000e51801ca18039412c42764a04cc5b09584e123007094032120036b7006d6200d4c401e968859210b523a00d2dc00e5a801cb300696200d2b400e53804ca50099460072840164e802c9b00792d007ade00f5b4036b5804d6900face00f594036b1806d6100d8de01b1b803636806c5f00d8bc00f16c03e2b803c5300d8a401edbc04db6807b6b0076d201ed9c03db2803b630076c202ad6c055ad009b570156ac01ad4c01da7809b4d00f69601ed1c03da2803b4300f4de0169b403d35807a6700b4ca01e98c0352f80aa5b0154ae01a94c01d27807a4b00f48e00e90c0751f809a3b01346e03a8cc03cb580796900f2c7b74584054ad80695300f29600e50c04c9d92713316825603a48c02eb7804d6e00bace01758c036b1006c6f0158d602b19c03631805c5f00f8ba01716c01e2c805c5700b8aa01714c01e2880bb6b0136ce01ad8c02daf809b5d00b6b6016d5c02daa809b4f015696026d1c05da1805a6f00b4dc01699c03531005a5f00b4bc01697402d2780aa4a00b48e01691802d1f809a3a00b46e0168d807cb580696300b2b601656402ca980e95101529674450c04c9d80b93300b2560164a407490806d6f015ad602b59c036b180fc6b0138ce01b18c04e2f80ac5b0138ae04314c035b780eb6b01f6ce01ad8f121af80ab5b0156ae03ad4c075a7809b4b01368e03ad0c0353100aa5a01349403a8c8034b180496201f2be00e578054ad80795a0152ae01e55807ca98039520132960225280749f80f93b00b27403e4dc02c9b00e93300d25a01b5bc036b7006d6d00d8de01b1ac03633806c6300d8be01b1740362d80ac5900d8ae02b15403629806c5100d6d601ada804db4806b6700d6cc01ad8c035b0806b5700d6ac026d5404da7809b4b01368e026d0c03537806a6d00d4d601a99c07532806a6300d4be01a9740352d80ea5900d4ae03a95403529806a5101549e02a92c0552380aa4301347e0268ec04d1b809a3300d2d601a58c034ad80f95900d2a601a544054a580a9430132760264cc0749580e92300d0c602a13c0542580a8470150860260ec0641780c82b01904e03208c0640f80c81300dadfb455bb5c2b6806c6f0158d602b19c03631806c5fd328ba02b16c01e2c80ac57db88aa01b14c01e28ed736bdac6d5b54da404db3eca36600d6c7ae0d8404dabeca356da66aa026d3c055a5809b47d0468601a9bf3a93680ea6bca44cf94499403531806a5fa3c4ba03a96c0752bedb25500d4a788c93c0552580aa4701d48603a8fc04d1d809a3701d46603e5ac034b180f95bdb42b201a54caa0a880a94b39e2860264ec928998b312b01d247b641680642c004e7e009cfa01b5f4046bc808d7500dae201b5b401eb480ad65007ac201b1d80263a808c740098e40131c402638006c660098ca0271780262d009c560098a401add8025ba806b660096cbafcd9001daf004b5a0156ac00ed48025a7004b4d00d4fa0229e40453a806a7100d4da02e99402526809a4901348a0129040251e80ba350112f201a5c407cb480696101329201250407c9c80493100d0d40321a00241d00c838009ade0135b8026b6806c6f00d8d601b19c03631806c5f00d8ba01b16c0362b80ac5500d8a601ad9c035b3008b6500d6ae01ad58045aaebd35401169e012d2c045a3804b4300d4de01a9ac03533806a6300d4be01a96c0352b806a5301549e02a92c0552380aa4300947e0228ec0451b804a3300d2d601a58c034ad80695301529602a50c0449d80493301725603a48c0342d00883a00dade0275ac04eb3806d630098ce02319802632804c5f0098b601315c02629804b670136cc012d975d9b2004b5f0096b6012d5c025a9804b4f00969c012d3403537809a6b0134ce01a98c05d2f80aa5b0154ae02e94c02527804a4b00948e01290c0251f804a3d0094760128dc05d1a804a330132d601a58c054ad80d95300929601250c0249d80493301725602e48c04c3500483a0114d403694804d2500ea320072bc01e56803cab00395200d2940164e802c9b00892d02503403206004637807c6d0118d600f1a404633807c650118c600f1840362f808c5b0118ae01b14c035b7806b6e00d6da01ad7c035af004b5300d6a4012d4404da7804b4b015694026d1c04da3004b430114de0169b404535808a6700b4ca02298c0352f80ba5d0114b602295c0452a806a5301749e02a92c0552380da4300947e0268ec04d1b804a330112d60225a4044b1ed41610112b601a54c054a580d9430132760124cc05c9580e92300fade00f5b803eb5808d6a00face01f59801eb1803d6200f8de00f1ac04635007c6700f8cc00f18c0262f804c5e0098ba02adbc045b3804b630076be00ed74025ad804b5900f6ae00ed54025a9804b5100769e012d2c025a4807b47007686012d0405537808a6b0114ce02a98c03d2f805a5d00f4b601e95c02d2a807a5300749e02e93403d25807a4700f48a00e90c0251f80ba3b01746e0128cc044b580a96300f2b601e56403ca980d95100f29601e52401ca180d9410212760124cc05c9584d12300dade01b5ac036b3806d630098de0131b402633806c660098ca01317c0262d804c570098a6012dbc035b7004b6d0096be00ed78025ad804b5a0096ae01ed58025a9803b5200d4de01a9ac03533806a630154be02a96c0552b80aa5300949e01292c02523804a4300947e0128f40251d804a3700b46a0128cc034b58069630152b602a54c024a580494300927603e4e40249980493101725602e48c025a7004b424be4c48ac96802521005a3a0112d402259801caf00795a00f2ac00e548024a70049420092740164b406eb7808d6b011ace03758c05e3780bc6d0118ce02f1940263180bc5f0098b602f15c02629805b6f00b6d6022da802db3805b6600b6be00ed7802dad807b5a00b6ae016d5802da9803b5200969e012d3802da3804b430096840169bc04535005a6700b4cc01697c02d2b804a4f00949c01691c02521004a3f00947c0128f4044b5aa71634542b603654c05ca580494300b2760164e402c99ed013100b2560375bc046b5808d6701bac603f1bc04633804c6301b8be01316c0862b804c530176de022dac045b380fb630176bf860d6c05dab80db5300969e02ed2c05da3804b430114d40369480252100ba3a0112d60225a806caf80395e0212b601e568084ab80795601b2a600e548024a180494202127e02e4ec02c9d00b93700b26c0424cc02496808d6f011ad602359c046b1804c6f0118dc0131b402633804c650098c60131880262f804c5b0098b401315c06e2b004c530096ce022d98025b2804b5f01b6bc012d6c025ad004b5701b6ac012d4c025a9004b4f00969c012d3404537808a6b0114ce02298c05d2f80ba5b0174ae02e94c02527804a4b00948e01290c0251f804a3d00947602e8e40251b80ba350094660128c4044b580896301b2b603654c024a58049430092760424e40249980493101725602e48c0443580c85f0190b603215c0642980484301705e02e0ac05c1380b82301903e03204c06eb7808d6b011ace03758f6ba37ed646edaa8da02319f64a32804c63d688c403717c0262dea845ad228afa4115802629808b67da66cdb24d9406daf803b5e0096b7a88d6806dabed23560096a600ed48025a7ed134ed6869a02e9bc04535808a67c764c602e97f0b92d80ba5701b4a601293c05d2580ba470094860128fed811e80ba3b01746fb3c8d40251980896b54a2c68a456c06ca981094b0092860424ef6709c80493320e26202e4ac25891ecd03a01907000f5bc01eb7007d6b009ad401f59c046b3007d63007ac401f1bc01e35808c6a00f8ce01f19801e31807c5700f8ac01f15404db7808b6b0156c601ed7c035ae803b5b0076b201ed5c04daa807b530076a200ed3c04da6807b4b00f68e01ed1401da180aa6f0114d602299c05531807a5f00b4ba01e96c03d2b805a5500f4a600e93c03d25807a4900f48e00e90c06d2080ea3f0134760268dc0751980896b0152c601e56c06cac80795300f2a201e52c03ca480394301b2820264ec920998b212b01d24601b5bc046b7006d6d00d8be01b1780362e808b6f0116d6022d9c045b1806b5f00d6b601ad5c035a9806b4f00d69a01ad2c035a380ab4500d6860229bc04535808a670114c601a97c0352e806a5b00d4ae02295403529806a4f00d49601a91c0352180aa3f01547602a8dc0551980896b0112c601a56c034a980694b00d28602a4ec0549980e92b01d24601a128046b7808d6b011ace02358c02637808c6e0098da01317c0262d804c5a0098ae02715802629804b5f0096b6012d5c025a9804b4f00969c012d3404537808a6b0114ce02298c05d2f80ba5b0174ae02e94c02527804a4b00948e01290c0251f804a3d0094760128dc05d1a804a330112d602258c06cad80d95300929601250c0249d80493301725602e48c0241d005d6f009ada01759c046b2805d6300b8de0171b402e35803c6900b8ce01f19402e31803c6101b8be02316c0462b80dc5300b6de016db402db3809b6500b6c6026d7c045ad80bb5301369e02ed2c04da380bb4300b4ce01699802d32805a5f0114b401695c02d2b005a4f00b49c01691c06d21005a3f0134740168dc02d1b00596b01d2d201658c02cb080895b5482a68a052c06ca180993b0172660164ac02c9480e921011cfc0239f406ebe808d79011aea0375c40463f009c7d0118dc0231a404631009c6101b8b4027158075be808b790116ea03adc4075b6808b650114f40229e00453500da5201349403a8c8024b500395e0152b402a55801ca900694a01727402e4d80449681281a0190300369b003d3200d93c00725805e0a00640c008a6001b4a000e5b003cac00d95002f03003a93002d2200e93c0370500320600452000ea3000b27003a4c00dc0c008a6a01b4a40269280751900896a01b2bc05e5680bcab00d95201329403a4f80dc9d01b93601d2640224b40441080dd6f011ad602359c06eb1809c6f0118d603f18c04e2f810c5b0138ae03714c07db7808b6b0116ce03ad8c06daf80eb5bbfc6ae036d4c075a7809b4b01368e03ad0c0453500da5201349403a8c8044b580496a01b2be00e57b630ad80795ad8a2ae01e55806ca980395201329601a5280749fec413b00b275b0c4dc02c9b00e93301125bb080680640c008d6fd92addad55b406e37ecb46d0118d600f1a404633e9446501b8c600f18406e2f808c5b0118ae03714c04db7eca36ed726da026d7f651af008b5bd926b3af8d4f5e1a96ba35101369fa9cd2f531a5009b47d1e68c036d0c07537ec826d0114d602299e8993280ea63ce84bf9cc9740452d808a57ca04aa03a94c06d2780ea4bbfa48e03690c0751f809a3b01346e03a8cc044b5956169d8e2c7b04584044adaa315344e29603650c04c9d92313316225603a48c026b7004d6d009ac401358403e36803c6900f8ca00f1840362e808c590118aa01b144035b7004b6d0096c4012d84035af004b5d0096b4012d6404da7004b4a01368c012d0802d36805a6500d4ba0229640452a806a5100947a0268e404d1a804a3101f2d203e584044ac8069510132720124c40943500c868 18 262143 7 127 11 2047 23 8388607
def cc_39_55 : Nat → List (Nat × Nat) := unpackCursorV4 0xb2c059406c7074dac979ec4ce1dc94de9f6b482c729541e9a9f4908a2c38d77e640f2a4f8eec87700319418808c4004c2c2581128089204332c19010c800600825160025 0x1bf84937f91a00395cdfa2a800f17c0362f003c5d00d6be01ad6c035ab806b5300769e00ed2c01da5003b4700768c00ed0c0352f806a5b00d4ae01a94c01d27803a4b00749400e91c01d23003a43b7447f6108ee9891bb562330072b600e55c01ca980394b00729400e51c01ca3003943e1827fc2c4ef8389bf03133e0425fc044af80093efc12300709400f5bc01eb7003d6d0078de0231b801e36f0d46c0078be01b17801e2e808b6f00f6d601ed9c045b1806b5f00d6b601ad5c035a9803b4f00769600ed2801da3803b460076860229bc03d35807a670114c601a97c0352d806a5700d4a600e93c01d25803a4a00748e00e91801d21db923fb064774c08ddaa91980896e00f2d60225a4044b180896201f2c3bec580034ad80695300729600e52801ca300394301f27603e4cc07c9580f9230110c400e12801e35803c6a0078d200f19c03633003c5700d8ac00f154035b7806b6b00d6ce01ad8c035af806b5d00d6b6012d64035ab809b5500d6a6012d4401da7803b4b00768e00ed0c03537806a6b00d4ce01a98c0352f805a5d00d4b601a95c02d2a806a5300749e00e92c01d23803a4361247f6088ee9791bb5423300d2d601a58c034ad80d95900d2a601a54401ca580794900728600e50407c9d80f93301f25603e48c01eb7803d6b007ace0131bc03637004c6b0098d401319c06e33004c630098c400f17c01e2f003c5b0078b400f15c01e2b003c530078a4012dbc035b7004b6b0096d4012d9c045b3004b630096c400ed7c01daf003b5b0076b400ed5c01dab003b530076a400ed3c01da7003b4d00d4de02e9ac05d33806a630074be00e96c01d2b803a5300949e0129340252580ba4900948e02e91402521804a4100947e0128f40251d804a3700b46a0128cc06cb58069630072b600e54c024a58109490092860125040249d8109390092660124c405c9580b9230078be00f16c01e2b806b5f0096b6036d5c025a9803b4f00769600ed1c01da1806a5f01b4b602e95c03529803a4f00749600e91c01d21804a3f01747602e8dc0251980d95b00d2a600e52c01ca181093b00926602e4ac29891809a4a01d46401a5b8024b500496600d2c400e57801cad0039560072a400e52802c9d00593601325a04a0680640c003d6f007ad600f59c03637806c6e0138d60131a804e33808c6600d8c601b18801e2f803c5e0078b600f16801e2b803c560078a600f148035b7806b6e0136d6036da804db3809b6600d6c601ad8801daf803b5e0076b600ed6801dab803b560076a600ed4801da7803b4e00769a01a9bc06d3580da6700d4c600e97c01d2d803a570074a602693c02d26809a4b01348e01691404d21809a3f01d47a0268ec04d1c809a3701346a0268cc0751880d96b00d2c600e56c01ca980994b01329202650f7b0a080993b0132720264cc9709880e92b01d2460269280751900696e0112d4022598034b100395e0072b400e55801ca900e93a01d26c0264b40940d00c8180078be00f16c01e2b806b5f01b6b6026d5c035a9803b4f00769600ed1c01da1806a5f01b4b603695c03529803a4f00749600e91c01d2180ea3f0134760268dc0751980d95b00d2a600e52c01ca180993bde82662e04ac07491803c5f0078b600f15c035af80db5b01b6ae01ad4c01da7803b4b00768e00ed0c06cad80695300729600e50c0749d92d13300b69c02ed0805d21005a3a00d2dc01a58801caf00395200929c02652804ca30049420072740164b401eb7803d6b007ace0171bc02e37005c6700b8c601b18801e2f803c5e0078ae00f14c01e29006b6f0176d602ed9c035b1803b5f0076b600ed5c01da9805b4f01369a016d2c025a4805b4700b68a016d0c025a0805a6f00b4dc0369a802d33805a6600d4c400e97c01d2f003a5a0074ae00e95801d29003a4f00749c00e93402d1f805a3e0174740168dc02d1b00ba3201b2d601a58c01cad80395300b29601652402ca1ef114101727602e4cc02c958059290a4242016d2405da0805a4a01746401a5b8044b30069620072bc00e55801ca900b93e01727402e4d805c9900592d0078be00f16c01e2b805b5f01b6b6016d5c035a9803b4f00769600ed1c01da1806a5f0174b603695c03529803a4f00749600e91c01d2180ba3f00b4760168dc05d1980d95b00d2a600e52c01ca180593bdde2665904ac05c91803d6f007ad600f59c0363780dc6b01b8ce01b18c01e2f803c5b0078ae00f14c035b780db6b01b6ce01ad8c01daf803b5b0076ae00ed4edc1a7d8134ba4a68ed20d0c06d35006a620074b400e948b192512c24216e4741448c8034b18069620072a600e54807ca780494e01f29602652807ca380994601f28601250807c9f80f93b00b27403e4dc02c9b00f93300725a03e93807d2680fa45dd2485b9c8e807d1b00696e0112d4022598034b100395e0072b400e55801ca900f94601f28b48c4eb7609b00f92edd225a04c4c007d26ee924a01f48c03e91407d1f6e323200d2dc0225a8044b30069620072bc00e56801cab00395201f29c03e536db09d6ea13601f25dba44b40ac0d00c8181122482244e007d265b534e68e685b9c92807d2300fa3d01f46a01a5b8044b500896600d2c400e57801cad0039560072a5b9853a918a56e5146b6c28403e4d807c9a81581a01903004c490098a000c840b6869c03e93b7192100fa3500d2dc02259801caf003956dc429db8451807c97003c5f0078b600f15c035af80db5b01b6ae01ad4c01da7803b4b00768e00ed0c0352f80da5b01b4ae01a94c01d27803a4b00748e00e90ed991fd7f23ba4246ed148cc034af80d95b00d2a600e53c01ca580394301f27fbac4ec07c9bee813301f25fb904ac07c93ee0123 17 131071 7 127 11 2047 23 8388607
def cc_39_56 : Nat → List (Nat × Nat) := unpackCursorV4 0x831683008300830083008104810081007d877c827c017b817b807a0360b33a4d1a4009a109800980098009800901070407000700070003870282010300810001 0xfadc00f5a4046b1003d610114d402298803d2d003a522d04944d09085e11d0572320072d401a56b900a701294a02528c4c45085d89d71f13600f25a0320b78d92671a240035098032100054b60039640072b801e5538c09e7171340190300320a00d41200c818e24241c488d001cae00795400f8be01f17801e2d803c590078a602314801e28808b5f0116b6022d5c045a9803b4f00f69601ed1c01da1808a5f0114b602295c04529803a4f00f49601e91c01d21dbe23fb104774dc8ddae11980395b0112ae02254c03ca5807947007287c744ff8e09df19137e2c267c544bf8a095f13127e2224600e16c03c2580c83f0190760320dc0641980c82f01905603209c06411803d6f007adc00f5b403e37807c6e00f8da01f17c03e2f003c5b0078b200f14c04629003c5100f6de04adb403db5807b6900f6ce01ed9403db1f263610116be022d6c045ab808b5300769e01ed2c03da3803b4300f4dfc889b403d35807a6900f4ce01e99403d31811a610114be02296c0452b808a5300749e01e92c03d23803a43b7a47f61c8ee9b11bb5b23300f2ddc845b003cb580796900f2c601e58b8f0b0f101600112b602254c03ca58039432cc2764c04cc5d0958551230070b601e12c0641f80c83b01906e0320cc0641780c82b01904e03208c0640f80c813007ade00f5b801eb6807c6ffee8ddbe51b403e2fff745e0078b600f16401e29efa4520078a3fd0dbff91b6807b6bd446d201ed9f4a1b2fed363fd86c202ad7c045ad808b570156a600ed3c03da5807b47007687f949bff1936807a6b00f4cf80c997ed93180aa5f0114b602295c05529803a4f00f49601e91c01d21dbc23fb0c4774d48ddad119fd616e00f2d67ac5a7e50b1fa4162f1a2c3ca8580044ad80a95300f29600e50cb289d92f13317225615048f8783100c8600078be00f14c055af80ab5b0156ae02ad4c035a7806b4b00d68e01ad0c0552f80aa5b0154ae02a94c03527806a4b00d48e01a90edd91fd8523ba6846ed648cc054af00a95b0152a602a548034a580694301f27603e4cc07c9580f9230150a5c249100463470a24ce10480032100034b60039640072b9c185538289e7041340190300229900641400696c0072c80320637f8906fe144 16 65535 7 127 11 2047 23 8388607
def cc_39_57 : Nat → List (Nat × Nat) := unpackCursorV4 0xbb02e81b906e40a64e8c3a302842a1027c29f027819e027419d025c69702581930e0d05c9d70058116003f64fc03c0cf0024600e10204002 0x1cf84f0c192074156ee00ac4022da8045b3007b5a00f6ad720d3ba01a5540346e7e68563892a9d92373b23e0be47bcf452b9e0a373b129e66243cbc4839911a00695c0072a970c8f39c09a73623402a249cd04f19709273245edfe8a570c8fb9891972d136e6025ccb84c00a8a072d124019081ce55bb7e2b15c234ee6e49dcd490b9991af2f23400d2dc00e59801caf00395c00f2ac01e553970a772c1460be25c01f17fc622f003c5b0078a7bed148055af808b5b0116ae02ad4c01da7807b4b00f68e00ed0c0552f808a5b0114ae02a94c01d27807a4b00f48e00e90ee091fd8b23ba7446ed848cc01cad8089570152a601e52c03ca3803943f1227fe104efba89bf51133e9425fd084af9d093f2b12300f681ca44c00d41e00c83000fadc02358804635008c6600f8b401f158035b7003b6a0076cc01ad8801daf006b5a00f6ac00ed4803da7007b4db14492d80906e011ef28235e4e2724c44c40642680c845019073c944e00641c01a834007ada00f594036b0806c6d00f8ca00f18403e2f008c520256dbc90da4095b2dc036100f4cc01e9940452d008a5600f49401e91adf91f35f232e462d22ec5840641680c82500f69e00ed2c01da1808a4f01149602291c04521803a3f00f47601e8dc01d1980894f01129602251c044a180393f00f27601e4dc01c9981192f02325604649c08c9180384b00f0760320bc0641580c82701904603207c0640d80c81701902601e4e003c98058120 14 16383 6 63 11 2047 23 8388607
def cc_39_58 : Nat → List (Nat × Nat) := unpackCursorV4 0xe00700350da80d20e31b181881c406203101880b833891b82dc06c0b505a80cc24e62605282901460a20508284012c0804400008 0xec02d9d7c593af0ae75d154eb0259d4c0619709875b45ee088a5d604ebad09b74c12e8a0245d604d3ab0b601396402b2b9d54553aa09e753134ee8addc0d58bb4926f5724aee248ddbc917a591f73523200d2dddb85b4054b600396a0072cddb459401cb20069620072bddb057401cae00695a00f2adda855403caa00395230229dda4537b209ef6213cb8a275d844dbae09af5913428025dd5c4b7a900d00c818019050614530c289a74c134e7c249d415bb812b153d3460114cc01e95ba792774e246e9a29dd2c50ba309c97c1250190500320604689273814ce682682344e0c012674956ee02ac5710d39b39a174824ae8e48dd188f79d91a80696e0072d400e598034b100395e00d2b401e55801ca974514ea82295d1051ae28a117c136e7626bd0c0680640c73212000d4d802299001d2e007a5426e469cc44c0c189200c828 13 8191 6 63 11 2047 23 8388607
def cc_39_59 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c39c09449409219209209208e25f85074e14e04834804613a62e62262201661601601601601600a60a0062003000000 0x18024cef6299ddc103bea2f708452ef627ddcc4cbbd8a077824ceee481e0d5bb83ab1008c6a0118cc01f16803e2b77934e28069be0893bc0926f7f24ca8048bdf890bbe12077a14e30229bde84fbbc89cf71132ede263d1c4ab9e09377604201908001a5b001cb200695c0072a9d8c4f3ad89a00c81865c249dcc903b90a675a124ee029800e5907c8ae006954ed0279d804d3ab00c00696c0072b9dac553b389e75f1340270303e45b001cb2006954ecc279d784d00ac0c00696ced62c800e573b289e75d134eaa031da05b3b38b276615ceca2a84dc4d3aa00c76345ee0a8a40544c3a6096736120 12 4095 5 31 11 2047 23 8388607
def cc_39_60 : Nat → List (Nat × Nat) := unpackCursorV4 0xba02c0ab002bc1af02bc0af0290b9f167819c0a604921a48091064018b155f43294c8030087921e007411c0470006580c302040800200002 0x3cf9ae79e35000f4b001e940b69241412400092b8026523cd8a000c850f38298012973cd92a00a97c0072e800e5b003cb279a14cf32289e604f004c9600c81818449001e8e3ca8a4005934019071e444d003d2a005934f2a498016913ca09e00c81800f49001e9006091c06023000b271e404c3c889e00c828f2048800e5b003cb278f13c00b25801f5bc07eb7003d6b007ac603f58805637808c6b0118ce02b18c01e2f807c5b00f8ae00f14c055b7808b6b0116ce02ad8c01daf807b5b00f6ae00ed4ee51a7d9034ba8e68eda8d0c0453500aa6200f4b400e948b612513f2421804741788c801cb580396a00f2b601a56bd18a780494ef4029602652bce8a3809946f2e28601250bcb09ff9313b00b275e484dc02c9b78e13300f25a00f17c01e2f003c5d00d6be01ad6c035ab806b5300d69e01ad2c035a3806b4300d4be01a96c0352b806a5300d49e01a92c03523806a43b9247f63c8eea311bb692330072b601a55c034a980394b00d28e01a50fc589ff8813bf0626fdd04cfa8097f4912be8224fce448cc28a600c840f16addc31588045b5008b6600f6b401ed589c1a776934db9047be288d7c38a5786149ef428dda4507bd09b17e135e9a25dcdc48bb909a770144f10addc2d58bc392778624def248bd5c90ba411d73d23600d2dc00e5a801cb30069620072bc01a56803cab0039522fc28dde4516a089d78513627025dd5c4b7c012677d240019081de0103c022f70a452 14 16383 6 63 11 2047 23 8388607
def cc_39_61 : Nat → List (Nat × Nat) := unpackCursorV4 0x9801300260048878e071a06300c5818905120224042847b14f209dc1368a6d00d80598331046200c4018802d875806a4184210487080208100020000 0xf16af9ef91f3dea387bc37c00f6f001edd38e83878857c2d62f9c701c0064187b5230f68481e011b38d83077d46cf6a6d9ed0d838d03078357c00f8f001f1d3dca387b837cf6e6e1ed8933d9920719070019081d8d1b38c03075b46ce2e0c1dd15f09f0be00a96c0072c800e57003caa7b113cf60269c581c00640c00c860ea0af9eb8df3d693e007a74e2a0e00320a3a4abe0bf17ce280e0032063a0abe007b74f546e1ea49f3d41387a6120e260e1cc91b02d8b6712060e72af9e988d02e8be00395c00f2a9c441c001eb7803d6e007ada01f1bc03e37007c6df188d801f17c03e2f003c5b0078b200f14c04629003c5100f6dff20db403db5807b6900f6ce01ed9403db1fc63610116be022d6c045ab808b5300769e01ed2c03da3803b4300f4dff089b403d35807a6900f4ce01e99403d31fbf2610114be02296c0452b808a5300749e01e92c03d23803a43b9647f6448eea491bb6c2330072b602255c044a980794b00f28e00e50fdd89ffba13bf6426febc4cfd6097fab12bf4e24fe9448c03c317100602dc4b050894003d24007a40f442b001254004ca279c14400d4d800e97003d2a00c828f444b8026953d089e00492c 15 32767 7 127 11 2047 23 8388607
def cc_39_62 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e87322e5c243228582f949f00b99258eaac154e2a9035086a101382a7004d82941d28023c534cc68049ec92c4183630005820ac108b411001c1800e 0x2c2d805458008c30005c7c0098f001f1d278a38009b7cfbe6e00465f3e00b87de1400230e0032103c79380059700230e003206001f3f003e7d00fafc01f5f403eb7003d69011ac400f5840763e807c7900f8ebf851c403dbb007b740116cc01ed5ae99a7007a7e00b4f801a9b801d33003a5e00f4adf8093bee92300797e0232f801e5e403cb97d2171f7e2e1f704a403c3901187000f4b800f1740362c803c5500d8a201ad7401dac807b550076a201e95803d2a808a4a01148c01e8e803d1b55015dfb42ab65c4a5bd89080796c0078ba00f15403628806b5d00f6aa00ed46a812e810a59fb04aa04294403cab00795501129402251803c9d007936ba225cde848803eb717956c0078de00f1b801e36807b6f00f6dc01edb403da7807b4e00769600ed2401da1808b4200768201e9bfec936807a6b00f4d201e99c03d32807a630214c202293c04525808a4701148600e8fc03d1d807a3700746601e5bfeb8b680796b00f2d201e59c03cb28079630232c202253c044a580894701128600e4fc03c9d8079370072677404beca895d4d1276ea24601e18b908307a12782804e00125e3e88a6009944f304904e0900024ae7cf154013291e509e02f938005934f1e471f3051002c9c7d147c0098e001edd003c9c7200700250c00131e004dbe7cf370f9c49801e5000943800c84000b4f9f309c003c98062120e3e0e000f9f801f3e807d7e00fafa03f5f003eb7003d69011ac400f587eaa3e807c7900f8ebf511c7e99be807b7900f6ebf48dc403d3d007a780114d402298803d2d003a522de49450c9086191d0612320072d401a56be80a716914af9a28c4d45085e89d7cb13600f25a01e1cb8f038007b6c007ada01b5a401eb2806d6100d8da00f1a403e32803c6100f8bc02314803db3007b650116b4022d5803da5007b46a984dbf24996ca11cb742312702d3ef0594a00b0fbe13df7026a01ed0008c9e01513001906001f5b801eb4808d62007ac20231a804633007c5a00f8ac01adb801db5003b6600d6c400ed78035ad007b560076a401ed3803da6d932496e64837388f7e391afbd14df6e28a5004e7dc89a93813100f6a82344e3e289a00c83800f4d800f5b401eb2806d6100d8da01f19401e30807c5e0078b202314801e28d4c36df886d3f0cd96e71b0807a6600f4ca0229680452b007a4a00f48d7348f9b91197ad1650be2c3eb84b7d489281094c02a28003210003eb7008d620116cc01ed5ae61a7006a6e0074cc00e97803d2b7c124ef8048dea04d42f894faa125 15 32767 6 63 11 2047 23 8388607
def cc_39_63 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc205c0429e85480e96dac56c1f076df326d44b5a217b64b5904a6124e0924068c8b45819c8c8a2844d8726c01300c8c18418920018a6b4451c073703800121400120000 0x3d6f003d67003d63004c6f004c6b004c6a004c67008c66004c63003c5f003c5e003c5b003c57003c53003c52004b6f006b6e004b6b004b6a004b67008b66004b63004b62003b5f003b5e003b5b003b5a003b57003b56003b53003b52003b4f003b4e003b4d00aa6f008a6b008a6700aa63003a5f003a5b003a57003a53004a4f004a4b004a47004a43004a3f004a3d004a3b004a37005a35004a3300896b00a96300395b00395300494b00494300493b01093900493300493100b92b00b92300aa62003a5a009a4a00ea3200496e00896a00896600496200395e00395a00395600395200394a00593a00593600992d003d6f003d67003d63009c6f006c6e008c6b008c6a008c67007c66009c63004c62003c5f003c5e003c5b003c5a003c57003c56003c53003c52009b6f008b6b008b6a008b67008b66009b63003b5f003b5e003b5b003b57003b53003b52003b4f003b4e003b4d00aa6f008a6b008a6700aa63003a5f003a5b003a57003a53009a4f005a4d009a4b009a47005a45009a43009a3f009a3b009a37009a3300896b00a96300395b00395300994b0099490099437fd14100993b00993300e92b00e92300984200c84000aa62003a5a00ba42005a3a00896a00896600395e00395200494e00994a00994600494200393a00592d003d6f003d67003d63005c6f005c6b008c6a005c67005c66003c5f003c5e003c57003c53003c5200ab6f008b6b008b6700ab63003b5f003b5b003b57003b53005b4f009b4d005b4b004b49005b47005b45005b43004b41005a6f008a6a005a67005a66003a5f003a5e003a57003a52003a4f003a4e003a4d005a3f005a3700896b00a96300395b00395300594b0059490059437fb14100b93b00b93300592b003d6f00ad6e003d67003d63003d6200ac6f008c6b008c6700ac63003c5f003c5b003c57003c5300ab6f008b6b008b6700ab63003b5f003b5b003b57003b535d934f59d34b55e34738c343008a6a003a5200896b00796a00395300395200a94f00494e00a94b00994a00a94700994600a94300494200a93f00a93b00593a00a93700593600a93300392d00a81a00c818003d6f80156e003d6d003d67003d65003d63003d62003c677ff466003c65003c5f003c5e003c5d00ab6f008b6b008b6700ab63003b5f003b5b003b57003b53003b4f003b4d003b4b7fe349003b477fc345003b43003b4100aa6f008a6b008a6700aa63003a5f003a5b003a57003a53003a4f003a4d003a4b003a477fa245003a435d823f59c23b55d23738b23300896b00a96300395b00395300394b7f914900394300394117013b1441330c412b063123003d6f003d6e003d6d003c5f003c5e003c5d007b6f007b6b007b67007b63006b5f006b5b006b57006b53006b4f006b4b006b47006b43007a6f007a6b007a67007a63006a5f006a5b006a57006a53006a4f006a4b006a47006a435d723f59b23b55c23738a23300796e00796b00796900796300796200f96178c16000695b00695300694b00694300f93b00f93300f92b00f923007862004e7c005e7400ee70007b6c005a7c00ea707da17c7c91700128707a127000497000696c00896400395c00795401287000c818007e7e7f167d004e7c003d7e003d7d003d6d006d69003d65006d61007c7e007c7d006c6d003c69007c65003c61007c5e003c59008c52003c51007b7a007b79007b78007b76007b75007b747f1371007b66007b65008b5a008b56007b4a007b467eb27d007a79007a7500ea7155a26d7f626559a23938923100797e7d917c0079790079727d51717c81707f5169169161007872012870009a4a00ea3200496e00896a00896600496200395e00795a00795600395200794a00593a00593600992d01281a00c818003d6f003d6d009d6b004d69008d67003d65009d63006d61007c6f006c6d003c6b003c69007c67007c65003c63003c61007c5f003c5b003c53007b67007b66007b65009b5f008b5b008b5a008b57008b56009b53003b4f007b4b007b4a007b47007b46003b43009a6f005a6d009a6b009a67005a65009a6300aa5f008a5b008a5700aa53003a4f007a4b007a47003a43009a3f009a3b009a39009a37009a3300ea3100996b7f316900996300996100895b00a95300794b00394300993b00993300e92b00e923007c74007b4c01616c015160729060005b7c005b744f1370007b40005a7c7e227001097c7c71707f013072807000c830798270009970727070003e7e003e7d007d7e007d7d007d6e003d69008d62003d617f147d007c7a004c79004c78007c76007c75007c74008c6a008c66007c5a007c56007b7e7f137d009b7c006b6e003b6a003b66006b62003b5e006b5a007b56003b52007b4e007b4d00ba7d007a79007a757e12715992493882415d523d7ef23500797e01097c0079790079727d41717c61707ee139135131007872726070007d6f003d6b003d63004c6f004c6b004c6a004c67008c66004c63003c5f004c5b004c5a004c57007c56003c53004b6f006b6e003b6b003b6a004b67003b66004b63004b62003b5f003b5e004b5b004b5a004b57007b56003b53003b52004b4f004b4e004b4d00aa6f008a6b008a6700aa63003a5f007a5b007a57003a53004a4f004a4b00ba49004a47004a43004a41004a3f004a3d004a3b004a37005a35004a3300896b00a96300795b00395300494b00494300493b01093900493300493100b92b00b923004e7c38e674005e707ea378009b74005a6438723001096c08d1607250607ea47c004c7038e37c004b78007b74008b64007b5401097c7c41707e913872407000c838004e7c007e7400be70009b6c00bb60007a7c7d816c7c3160012860794270007954723070003d7e003d7d003d6d003d65006d61007c7e007c7d006c6d007c65003c61007c5e003c59008c52003c517eb37d007b79007b7500bb7155a36d7e83697e73655d5361007a7a007a78007a76005a75005a74007a66007a65008a5a008a56007a4a007a465d423e38623200797e7d717c0079790079727d31717c21707e61690bd161007872722070005b4e00bb4200ba42005a3a00896a00896600795a00795600494e00994a00994600494200593a00592d003d6f003d6d005d67003d65005d63005c6f005c6d005c67007c65003c63007c5f003c5b003c53005b6f005b6d005b6b004b69005b67009b65005b63004b6100ab5f008b5b008b5700ab53003b4f007b4b007b47003b43005a67005a66005a65005a5f008a5a005a57005a56003a4f007a4a005a47005a46005a3f005a3e005a3700ba3200596b7e416900596300596100895b00a95300794b00394300b93b00b93300592b7e2344004a5c7df254004a4c4f124400ec7c004c7000eb7c004b78007b74004b7001097c7c1170011870 17 131071 7 127 11 2047 24 16777215
def cc_39_64 : Nat → List (Nat × Nat) := unpackCursorV4 0xbfc2b69296c08f8e74375e2c3fbd26b21d92003b 0x3d6b007d67003d63004c6f006c6e004c6b004c67004c63004c62003c5f004c5b004c5a004c57007c56003c53004b6f003b6e004b6b004b6a004b67008b66003b63003b62003b5f003b5e004b5b004b5a004b57007b56003b53003b52004b4f004b4e004b4d006a6f00ba6b00ba67006a63003a5f007a5b007a57003a53004a4f004a4b004a47004a43004a3f004a3d004a3b004a37005a35004a3300d96b00696300795b00395300494b00494300493b01093900493300493100b92b00b92300483a00c83800da6a003a52009a4a00ea3200696e00496a00496600696200395e00795a00795600395200694a00593a00593600992d01281a00c818003d6f003d6e009d6b004d6a009d67008d66006d63003d62003c6b007c67003c63007c5f007c5d003c5b003c59007c57007c55003c53003c51006b6f006b6e009b6b009b67006b63006b62006b5f006b5e006b5d003b4f007b4b007b4a007b47007b46003b43006a6f00da6b00da67006a63009a5f005a5d009a5b009a57005a55009a53003a4f007a4b007a47003a43009a3f009a3b009a37009a3300d96b00696300995b00995900995380715100794b00394300993b00993300e92b00e92300da6a003a5200ba42005a3a00696e00696200795a00795600494e00994a00994600494200593a00592d003d6f003d6e005d67005d63003d62003c6b007c67003c63005c5f007c5d003c5b005c57005c55006b6f00bb6b00bb67006b63005b5f009b5d005b5b004b59005b57005b55005b53004b51003b4f007b4b007b47003b43005a6f005a6e005a67006a62005a5f005a5e005a5d003a4f007a4a005a47005a46005a3f005a3700d96b00696300595b00595900595380515100794b00394300b93b00b93300592b00585200c850003d6b007d67003d63006c6f00dc6b00dc67006c63003c5f007c5b007c57003c53006b6f00db6b00db67006b63003b5f007b5b007b57003b535dc34f5a134b563347391343006a62007a5a00396300396200795b00795a00d94f00494e00d94b00994a00d94700994600d94300494200d93f00d93b00593a00d93700593600d93300692d003d6f003d6e003d6d003c6b80146a003c69007c677f7466003c63003c61007c577f74567ff455006b6f00db6b00db67006b63006b5f69935d00db5b80835900db57806355006b536a0351003b4f007b4b007b47003b43006a6f00da6b00da67006a63006a5f60925d00da5b00da57804255006a53003a4f007a4b007a47003a435db23f5a023b56223739023300d96b00696300d95b8031590069531db15100794b22d1490039431d214117313b1481330c712b067123003d6f003d6e003d6d003c67006c66003c65003c57006c56003c5570d454006b6f006b6b006b67006b63006b5f006b5b006b57006b53003b4f003b4b003b47003b43006a6f006a6b006a67006a63006a5f006a5b006a57006a53003a4f003a4b003a47003a435da23f59f23b56123738f23300696b00696300695b00695300394b00a94900394300394100f93b00f93300f92b00f923006d6e003d62008a6a003a62003a5a003a5217224a1472420c623a06623200395a00494e00994a00994600494200593a00593600792d003c6f006c6e003c6d003c5f006c5e003c53003c52003c51007b6f009b6d007b6b004b69007b67007b65007b63004b61006b5f008b5b008b57006b53003b4f003b4b003b47003b43007a6f005a6d007a6b007a67005a65007a63006a5f008a5b008a57006a53003a4f003a4b003a47003a4330723f59e23b56023738d23300796e00796b00796900796300796280016117916000895b00695300394b00394317113b1461330c512b06412300786200c860 16 65535 7 127 11 2047 24 16777215
def cur_39 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_39_64 (Nat.sub p 2048)) (cc_39_63 (Nat.sub p 2016)) (Nat.blt p 2048)) (cc_39_62 (Nat.sub p 1984)) (Nat.blt p 2016)) (cc_39_61 (Nat.sub p 1952)) (Nat.blt p 1984)) (cc_39_60 (Nat.sub p 1920)) (Nat.blt p 1952)) (cc_39_59 (Nat.sub p 1888)) (Nat.blt p 1920)) (cc_39_58 (Nat.sub p 1856)) (Nat.blt p 1888)) (cc_39_57 (Nat.sub p 1824)) (Nat.blt p 1856)) (cc_39_56 (Nat.sub p 1792)) (Nat.blt p 1824)) (cc_39_55 (Nat.sub p 1760)) (Nat.blt p 1792)) (cc_39_54 (Nat.sub p 1728)) (Nat.blt p 1760)) (cc_39_53 (Nat.sub p 1696)) (Nat.blt p 1728)) (cc_39_52 (Nat.sub p 1664)) (Nat.blt p 1696)) (cc_39_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_39_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_39_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_39_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_39_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_39_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_39_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_39_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_39_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_39_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_39_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_39_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_39_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_39_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_39_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_39_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_39_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_39_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_39_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_39_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_39_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_39_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_39_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_39_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_39_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_39_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_39_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_39_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_39_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_39_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_39_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_39_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_39_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_39_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_39_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_39_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_39_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_39_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_39_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_39_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_39_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_39_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_39_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_39_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_39_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_39_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_39_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_39_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_39_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_39_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_39_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_39_0 p) (Nat.blt p 32)
def f_39 : Nat → Nat × Nat := unpackForestF 0x401b598072a3006d56014a8c01a558032b200317dfe6b74001617f98ccff2d25ff4a0bfcb457fb282ff2915fe4a4800c5b70f8bcfea995fd4b4b87b6f7f32d2e1edb5fb9bebf81307ee46afdc4e5c3db1b87b617e66fafd31f1fa49c3f33697e66cafcc5a5c3d37bf216970f4dafc4d11f7238bee24e7de6e0fbc501f71233ee12970f4c6fb4555f5d36bec2557d72dae1e5b9f2e3ebe5c717cb6faf96dc5f463e3e594e7ce6e0f9c931f2ca33e62707cb26ce1e58df2532bd2b6d7c746af4ad85f149a3e1b697c36caf4a9b5f01273e02467a54c2f791f1ef2383de37c7a527ef4a4edece383d9b7c7b36e0f66931ed1b63da3607b3480f4a4ddec09e3d81347a5266f5adf1eb53e3d292f7a5256f50dc1ea13e3d42707a524ef4c8d1e9491b8796278e29ef42971e849e3c714b79e6b8f3cd41e38a3bce14c7984a8f30531e60a23cc13c78e286f1c4fde51263ca13c78e276f1c4dde449e3c7a4478f278f1c4cdc3cb0b95c5e78aadcf148d5cac9fbc2d6e78549cf0a935e149b39593b776adceec939dd926bc045e776498eec909df62f3bb24077b280eec4f9dd89cbbba4c777480eec109cac9bba956e772480ee4531d49233b814c75248aea45b5d48b2ba915d76b2c8ea4555d48a6bb296c7652c8eca571d94aa3a913d7638bcea44f1d489b3ae96c75d2c8eba571d74aa3a913575a8bceb44d9d489a3ac13475225aea65b1d4caa3a993c753268ea4069cac99ba5d6e74b49ce96919d2ca73a613474b284e564bdd0eb73a1a4a74348ce868f5d0ca73a1946743034e564adceeb739db4a73b684e7c4f1ceca539d94673b252e5649dcb2b739c13472c49ce6c8d1cb12139a13c72c46ae61179cc11939812e72c468e58539cb49239614672b246e1e581ca498393a35727272e20d85c949c391b697232d2e209b5c40b638f94e71f26ce20585c449fb8893b71a498e34901c449bb8b93c717268e224cdc4497b8892b71124ee248d1c4491b8816070f0c400315dbee3637e13f6fc276e10931c25223842406fc26ee08551c109e3821346fc266df84bdbf095b7e1276fd468dfc491bf4aa37e1236fb2c0dbf599b7e3736fb496df690dec505b7da2b7a1336df688dbe921bc4a0b6fa456ef266dbe911b7ca4b761366e0276dd24d9ba496b701336e5494dca539b94a337012b6e1484dc2539b84a33701236df29000314db74b0b6cc556d94aadb2565b642d000b5f6cd8ded9b1b9b3636b6a1616cd6ccd9ad59b35a73681316cd46ad9a4e5b341d000b5b6c18dad82d79b05acb60a6d6c12c6d8456db08abb6113b6c226ed84069b04b0800b576bf6f8d6319daf5b6358c666bb6d8d63195ac5b7358b6d6b72a2d62d59ac5a7358b4d6b3262d628d5ac49c800b536aa8dcd5c585aaa333553636aa48ad54524005a7b4dc6a69b8ced37199a6e2eb4db6e6a3270d36da9a6db334db6269f2a2d36d59a7498b4da3569b272002d2da16b7342d6a6954d8d2a585a54b0342d66685ac4d24db1a15b5b42b6a6856ccd0ad25a152eb429536882d6d1059da209db441376852a2d0c545a1429000b476836c8cf31bda05ae33cc556796dccfc5859e5b333cb4e67b262cf28d59e49c800b436772c2cd31559a5b6b34b676696cacd2d659a5aab3816166e8c8cdc5259a5a7b35a5866b2b0cd517d9a4ac800a5f6588c6ccc4c5991223321496588b6cb0db9984b0b2c2666584accb0939974a0b2c24665a490cb45219662db2c1290014b6c7d1b58f9b6b1f361653af8c7cd7d8f9aeb1f35564f292c995c1934be32615163e68ec7c9798f8b1b232606462d8c8c5819062bb2095b6412aec8252d904a3b1f16163f2c2c7c1880052bb1e24462b8d6c744c58e12231c14962b8a6c6c9b18adb3315a6e6332a2c569598ad2731814162b48cc5a9218b4a431645362b25200294d8723731416161c8ccc4c5858923231216961c6dec38d55871a4b0e34561e4d0c3c5a187637b0e14900149ec344c58612230c14960b8d6c16d9982d37305a666132a2c1695982d2730814160b48cc1a921834a430646b60b25200292d7b6b72f6d6a6046d8c08d81810b0b021605edaccbdb589804a4aff5705ff2d8bfc5c57b5b3af6b5d5ed6a2bdad357b5a2af6a6a5ed4ccbda54d7cd382f997c5f32e0bdd19d7b8b5af71675ee296bdc51d7b4a8800a475eb262bd29117a4a4aef4635de4dcbcc585779332ef24e5e3282bbc919781242f01485df8c6bbc4a400521aee1695a3adebb39f9764acad1d6b5bdadcb7adf96f5b92dea7e5bd4e4ba29f1744be2de97e5cc6f8b98dc17313e2e62705bd2e4b7a5c570ab72e113d5c2272b844d570898ae11295c3478b844856f4b82df3705be4f8b7c5c16f4392d1d675baaf8b745c16cf3b2d99595b4272b684c56d094ada1215b32b0b4758d68db72d1b6a5af2c2b46d9968db12d1b5a5ab2a2b46d59692b7ad256b5a74e0b4959d6952c2d25635a32720028fd684b4ab356f59dcfcb3b5d9674acab356b587adcb0f1f961e392c3a7e5966f8b2c5f161cbf2c947c5928e0b249f161cb92c397158cadcb184d563094ac61255872e0b111c16213e2c41705870e4acd59d612be2c217057fcecaff5f95fcacac012957f2b0acd58d5e2b7abc56b57b2e0af159d5e4ac2bc56356669cacc9b95d4b0ab32665732a2acc9595bab5ab815856eac6adc505599232b3d6f567ad6ad49c159eb3ab4258567ac6acc4a40051dab1c695632d27275bd57b3f2af57655e8b2abc564e4eb5a9b56e55b2d0a6d1f94da3929b471552adcaa44f95489caa9132553260aa40c94da382a737c54e6e0a9cda14d8bf2a547c54a8e0a945314d8b92a415c5362e2a775b94eca729d94d5438bca765314eca4a9d94553b282a7c9314ec96a9e14053b24aa6c5c14de3829c14c5372e0a6c1c8e4eb3a98d7c5318e0a645314c4b8290e76521afca4316549d1f29393e527272a548f149c99294130527064a43161484aca9114e522292a44505484ac1c9d6351f2b07271b946b3ca8d67151a6cca344e4e4e35a8c1393938d4a291b1450b0a8a1603938cca1b9e543738a8816050d6cca1ad754349c9c9c633938c49fd9f93fb392846704feaf4a091e1412342821684fe6fca044e13f9bd27f3764fe6e49fc4e4e4e2da7e1393938b49ef5a13deb027b9514f72a07271593b73f27a4644edae49dadf93be38277c604ef2e09dadd93b49c9c9c534e4ade9c95ad3a2382741704e4ace9cb161394ac27256339347c9c51a133ab7a704584cead69bb1c1375be2675674da8b09b4d5133ab1a6ad694d78a89ab5853552b26746a4cfadc9a515133eb1267a6a4cf4cc99d168e4ca726157a4c2ae49855a930ab12644784c22fc98b5f1316302611764c38a0984598e4ca1a60468484ade97d161212b5a5d4704ba2f89745c1212b3a5b4584b62b096c551212b1a58d694b32a89635852c5ab24246a4acad295c5512b2b0a563564848c49475b92a4aa251d624a72a8946db928db5251b664a36c490916927eb724fb6e49f6cc90914926e3c24dc7049b8d09085bd210b5a4957c492ae09251c1256b0249468493ac0925181210b3a4796c48f2c890858d232342464584842be90856d21e30243c584878a090855d215322421533932849049a1186b7a40258461ad68f89c11f0be23e170461ace8f09611e0ac23c154461ac68c25bd1d13e23a13c4612d68e35f11c6b823096746f2d88d69d11acb623596446b2788c258d184afa33a6c4672788c256d184aba3215c4624c88c44f1184a99c994145e2b28bc554f1a2fa2d56e45a2928b4514f1a2da2645e44c2dc8985b5130b622616244c2c28a117914096a2812544c2c089a5b1134b02260623c68ae8931b1124b0221d6644329288652110ca2a2245644328878d14d0ea2fa1d45b43e2d887c5810ea2ba1d94843b28887514cf191f21bc5543747c78c57d0c9a721926e4324da864558f18ada11c6e4238da8471b108e31211c6042a8d885518108d1f2143604232bc846565092362124604230c478c55cff9a720fc6041f2d87fc999074b61ff2653fe2da7fc5750651f1ff15c3fe2ac7fc55504d1f2099564132847fc551040ae2081543fe29a81a571034aa1ff14540a2b8814550ff89ea0315c4062a880c510ff89aa021543fe25a7fe570ffcaa1ff94c3ff2687fc068f18a99fe1603f5acc7eb1b8fd6331faa3e3f52dc7ec550fd4b11e314f3e8adc7e4950fa2b11f434e3e84d47d0998fa12e9f416e3e82d47d0598fa0b11f401a3c62967b55b8f6ab51ed5663daac47c5170f6a351f01603da8cc7b48f8f74ae1ed16a3da2cc7b4524f18a39ec1543c7adc78ed38f54aa1e3a6e3d34a878e988f44ae1e3a553cc8bc799148f311f1e614e3c74a878e5b8f25a81e41443c72cc78c50ce4ca01ca56f3c38b07295acefe381e014c3bf2e072959cef22c1de158394ac676d5a4edab09dc1503b66ac76c4e4e52311d7d6e3afac4764560ebdb71d7b623af272729168e50a61d596e3ab2ac728504e562f9cac5b3a62d874c580e562b9d19483a328872b14ce54af9ca95b39e8d873d180e54ab9cd95c39b2a872a54ce54a79ca94b39528e72c950e54a19ca1403930840028dce44b496856f38ccfc71c9f0e32bb1c61592d0ad66b75b8d6e3f1adc723876f86b6df8d6d3f1bec6e37d8bc6fa5b8df4b49c046c37d2c46fc580df4311ada7c3766f86ec9f0dd8be1bba5c3772b86ec590d6cbf1b6c7c36d8e06dadf0db53e1b736c36e6c06dc9b0db4921ad97236b2686b65c4d8ab71b41343622726c44a4d88929b1c5e3632526c4490d6cb81ae47035c6f86b89f0d74921ae17035b0e45a159cd5abe1ab27c3572486ac5c0d173b1a2d7e3528d86a4580d2ab31a546d34a694694528d28a31a514134b290694128d152a1a295934627268c4a4d14ac168563316ade62d5accfe381a012433f2e062d59ccee2c19da5433b2b062d58ccce2f999c5b3372c066715ccd1a419a1483338a662c930c5e2f98bc5b32d2d865c490cb4b018bc57329488652520ca4a218bc533172be62e56cc8e361922443238c062e55cc7cae18f95431f26862e54cc5ca798b94b31728e630950c64a218c13431728662c500b41a316826e2d04d8624584b41331881532d04c85a0970c34a896825630b2865a0950c16b7982d6b305ace60c560c16b196824e3034d05f55bcc052c17d56b2fe4e05fc5c0beab397da582fb2b05f558cb409497c1592d18be5e95b8bd23317a1492d18b65d7178bacb71759622eb2c25dd178bacb01761602eb0c45a315cba2361741602e4acc5c91b8b90a49721482d18a65c4558b44ad96f9562df25a5a254cb5eb716bd622d74d45ae5b8b5cb516b9662d72c45a252cb4ab71692622d22dc5a4598b44a196812800146659c900b35a2954c5b2cb6da55315cb25281643562a96b658d1b4aa5ab954b4f2c34a0584d58aa5a595ba522be2da57c594add2815e1502b72bc56e548ae12815c15c2b70a4552d1cad1b215a2382a968655a8fcab51d9581402ad46e55c4a0ab5199549562a929c552518aa49b00095b2a668a54c5108be3595237d22f8ce542d54a84aa117c5f29e48053c530a71a294e14422f8a6532d58a649a117b6b2978fa45ed9ca522a94a15422f6be522940a44ae147b5628f26845ed4ca34a2917b4f28b4a0512d58a249a917b4b2774a450a5b4a14b293ba502832a04ee5789dcae93f94227f0844ee5709f4b213b9522784a04f05709e4aa13c1502770a445ed1c9c1ba13836c2704704e04d49c49513813422f6864dc91498da693634526349a4c68fc98d1d933c602672804c68dc9913613212826346645e5589852812f35525f4a04bcd148bca791794e2586ba4b0d349652812c34522f28e45e51895528126c562534a049ad58944a012735424e68849c950934af11793f2448b44945709122b12235a2474a0488d589152212215622f26e45e4d88f1a791e34b23f2b8478d1c8f49a11e34322f25a460d3c8e12811c15c23068e46c5008d12291a23523029c4645008c52311813622f03400254c752b70ea56222b480454d147523591437d1d48ce44c940895ab0ea36b2238fa3a8d9c8833f1106721d469e4379f886f3910e25021b6ac3a8d2c82f3f105e7220b4a44255b8854aa1095622122ba42455482d2810815020b2bc4165488312810615020b0a43a8d1c80f3f104364203ce4406dd0812b71025622034703a8d0c7f9a78ff34b1fe68e3fcd0c751350faa3f1f54763f31a07e4a00faa371f64c83ec4a07d5198ea16e1ec69e3d8d2c7c1280f815c1ec68e3da8e07b49a0f63431d42d43ca8fc7951d8f41401e546e3cc4a0795198ea1661dc69e3b8d2c781280f015c1dc68e3ba8e07749a0ee3431d42c43a8538750a30ea1361d569e3ac940755a38ea01a0012962eb5b8741b28e81641758de39a900734a60e5b451cb2882eb18c722328e41641756de38a940714ae0e1b561c32682ead8c7073f0bab4f1bccfc37a9406f4ae0de3561756963579f86e4b20d5a521b6adc36c5546ad280da1501ab2bc3615b86c4aa0d81421ab2b835c5506b1280d615c1ab0a42ead1c68b3f0d137c1a26c834d5b86891c0d1d6e1a32543444d05d5a18ccb4f19969633a970674ae0ccb4719a4683344d0665a18baa6219247e3248ec654a00c92371932503248cc5d4b70bcb5d17947e2f28ec632380c614017946e3129f0624940bca3317a47e2f48ec614a60bd2371832482f48cc5e89f8bfa4c17f4802f44dc5e8978bd12717b4682f448c5e4b00ba96617529c2ea5185d49b00094314bade2e49c05c6bb0a5d6b1664e42da5345b4a28b327016b2e02cc5f8598b90b3a701672f82cc1c852eb38b1b541634b029758c585380b056514b6de2bd5f452db38ae27015baec296d7c5673d0a5b5714b2dc2965a852cb30a596214b2b4296558532b78a656b14f2e029959c534ac0a656314b26c0024ec524b2864d6f1474e028b5d8514aa864d6b1304e4280934501228a012e1304e027c5c04c0bf09817d13a2c42741884c0be09b2701372c026c4d04c0b9098a701312f82644d04c4b80980720c9ace2531504a5ac094a581292aa2545284a4aa064d63126aca24c5903263789257d0c98ce2435d8484aa064c5f11fcf419315c471b308e1340c96d6232980464b608bb66117268192d8c451bb08a1340c96b62229c0444be087b7610f268192d4c4353808557510b4e0215594324b786496e0c92d42075f440eb6882270103aca19259c324b307f9540ff2681925883f53807ae760fb4e01eb5d83e4b007b5740f6ac81ed1d03d4bf06495f0c92b41d79e83c4be075e760ebaf41dc9c03aebb0764640eb2ec19255c324ab06ed6f0ddad61cadc0394b806ed670e26b01c4560376b18702560dd4d41bc9983752d0649360d6ade1ad5ac364be06b5670d72a81ad58c3249686556f0d24e01a45f032ab38681600ce8ca19d154328b70661600cb8cc1945583240d000933069ade18c9c0316bb034d6b0ba4e41824f43049a85d2700bf2e01745f82e8b905da700bb2e01741c81a6b385bc540b74b00d358c2d53805a5650698de1655f41a6338582700afaec0d317c2b73d034c570a6ade14d5ac2a5380535670a74b014d58c1a5a704ed6f09dad61444d02853804ed6709e6a813c960276b1834b42098ade1315ac262b384c5630694940d25b81a4b50349660692c40d25681a4ab043d6f087ad6118df02349c046170087ace110d502249c044158087ac60d25381fab783f56b0824e01045f01fab383fa5807f2a80fd58c1a4a503bd6f077ad60f45c01deb383c158077ac60d25181bab783756b0724e00e45f01bab3837a5806f2a80dd58c1a4a103556f06b4e00d559c1a40d00092b002ade0ca9c0194be032576002ad60c48d01553902fa3505f25c0aa9c0174b802a97e05b2480b4588154be02c2340564e00ac5f01543900156704f8b009ed5013d2c02814a04f2a800558c132330261440028d6092980124b6023c6604728800518c1123b0221440028b60829c0104be01fc7603f28800514c0dab781b56b03a4e00745f00dab381ba580372a806d58c009a7016d6f02dad60629f00c4be016d6702e4a805c5500b6b18012420022dc004598008ab011d6f023ad604c5c008eb3812158023ac600453800eb7801d6b01e8e003c5c000eb380dc5801b2b000758c00db500245f0048b602a5b0054b00024570122900245100122980215f0042b601b1b00363000215700a2b8014550010a980214f00429600851c0152a0021430032800045180049180003f 12 11
set_option maxHeartbeats 0 in
theorem rc_39 : dagCheckRootsV4 fullMask g_39 ep_39 2057 bds_39 (dagTraceF fullMask rootStock 10 f_39) (cur_39 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_22 : treeBlockF 704 736 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_23 : treeBlockF 736 768 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_24 : treeBlockF 768 800 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_25 : treeBlockF 800 832 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_26 : treeBlockF 832 864 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_27 : treeBlockF 864 896 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_28 : treeBlockF 896 928 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_29 : treeBlockF 928 960 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_30 : treeBlockF 960 992 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_31 : treeBlockF 992 1024 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_32 : treeBlockF 1024 1056 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_33 : treeBlockF 1056 1088 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_34 : treeBlockF 1088 1120 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_35 : treeBlockF 1120 1152 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_36 : treeBlockF 1152 1184 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_37 : treeBlockF 1184 1216 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_38 : treeBlockF 1216 1248 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_39 : treeBlockF 1248 1280 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_40 : treeBlockF 1280 1312 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_41 : treeBlockF 1312 1344 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_42 : treeBlockF 1344 1376 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_43 : treeBlockF 1376 1408 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_44 : treeBlockF 1408 1440 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_45 : treeBlockF 1440 1472 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_46 : treeBlockF 1472 1504 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_47 : treeBlockF 1504 1536 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_48 : treeBlockF 1536 1568 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_49 : treeBlockF 1568 1600 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_50 : treeBlockF 1600 1632 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_51 : treeBlockF 1632 1664 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_52 : treeBlockF 1664 1696 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_53 : treeBlockF 1696 1728 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_54 : treeBlockF 1728 1760 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_55 : treeBlockF 1760 1792 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_56 : treeBlockF 1792 1824 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_57 : treeBlockF 1824 1856 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_58 : treeBlockF 1856 1888 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_59 : treeBlockF 1888 1920 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_60 : treeBlockF 1920 1952 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_61 : treeBlockF 1952 1984 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_62 : treeBlockF 1984 2016 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_63 : treeBlockF 2016 2048 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_64 : treeBlockF 2048 2057 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
theorem nj_39_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_39_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_39_1 h1 h2)
theorem nj_39_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_1 (fun _ h1 h2 => treeBlockF_at nb_39_2 h1 h2)
theorem nj_39_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_2 (fun _ h1 h2 => treeBlockF_at nb_39_3 h1 h2)
theorem nj_39_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_3 (fun _ h1 h2 => treeBlockF_at nb_39_4 h1 h2)
theorem nj_39_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_4 (fun _ h1 h2 => treeBlockF_at nb_39_5 h1 h2)
theorem nj_39_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_5 (fun _ h1 h2 => treeBlockF_at nb_39_6 h1 h2)
theorem nj_39_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_6 (fun _ h1 h2 => treeBlockF_at nb_39_7 h1 h2)
theorem nj_39_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_7 (fun _ h1 h2 => treeBlockF_at nb_39_8 h1 h2)
theorem nj_39_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_8 (fun _ h1 h2 => treeBlockF_at nb_39_9 h1 h2)
theorem nj_39_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_9 (fun _ h1 h2 => treeBlockF_at nb_39_10 h1 h2)
theorem nj_39_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_10 (fun _ h1 h2 => treeBlockF_at nb_39_11 h1 h2)
theorem nj_39_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_11 (fun _ h1 h2 => treeBlockF_at nb_39_12 h1 h2)
theorem nj_39_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_12 (fun _ h1 h2 => treeBlockF_at nb_39_13 h1 h2)
theorem nj_39_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_13 (fun _ h1 h2 => treeBlockF_at nb_39_14 h1 h2)
theorem nj_39_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_14 (fun _ h1 h2 => treeBlockF_at nb_39_15 h1 h2)
theorem nj_39_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_15 (fun _ h1 h2 => treeBlockF_at nb_39_16 h1 h2)
theorem nj_39_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_16 (fun _ h1 h2 => treeBlockF_at nb_39_17 h1 h2)
theorem nj_39_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_17 (fun _ h1 h2 => treeBlockF_at nb_39_18 h1 h2)
theorem nj_39_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_18 (fun _ h1 h2 => treeBlockF_at nb_39_19 h1 h2)
theorem nj_39_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_19 (fun _ h1 h2 => treeBlockF_at nb_39_20 h1 h2)
theorem nj_39_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_20 (fun _ h1 h2 => treeBlockF_at nb_39_21 h1 h2)
theorem nj_39_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_21 (fun _ h1 h2 => treeBlockF_at nb_39_22 h1 h2)
theorem nj_39_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_22 (fun _ h1 h2 => treeBlockF_at nb_39_23 h1 h2)
theorem nj_39_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_23 (fun _ h1 h2 => treeBlockF_at nb_39_24 h1 h2)
theorem nj_39_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_24 (fun _ h1 h2 => treeBlockF_at nb_39_25 h1 h2)
theorem nj_39_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_25 (fun _ h1 h2 => treeBlockF_at nb_39_26 h1 h2)
theorem nj_39_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_26 (fun _ h1 h2 => treeBlockF_at nb_39_27 h1 h2)
theorem nj_39_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_27 (fun _ h1 h2 => treeBlockF_at nb_39_28 h1 h2)
theorem nj_39_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_28 (fun _ h1 h2 => treeBlockF_at nb_39_29 h1 h2)
theorem nj_39_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_29 (fun _ h1 h2 => treeBlockF_at nb_39_30 h1 h2)
theorem nj_39_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_30 (fun _ h1 h2 => treeBlockF_at nb_39_31 h1 h2)
theorem nj_39_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_31 (fun _ h1 h2 => treeBlockF_at nb_39_32 h1 h2)
theorem nj_39_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_32 (fun _ h1 h2 => treeBlockF_at nb_39_33 h1 h2)
theorem nj_39_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_33 (fun _ h1 h2 => treeBlockF_at nb_39_34 h1 h2)
theorem nj_39_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_34 (fun _ h1 h2 => treeBlockF_at nb_39_35 h1 h2)
theorem nj_39_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_35 (fun _ h1 h2 => treeBlockF_at nb_39_36 h1 h2)
theorem nj_39_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_36 (fun _ h1 h2 => treeBlockF_at nb_39_37 h1 h2)
theorem nj_39_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_37 (fun _ h1 h2 => treeBlockF_at nb_39_38 h1 h2)
theorem nj_39_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_38 (fun _ h1 h2 => treeBlockF_at nb_39_39 h1 h2)
theorem nj_39_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_39 (fun _ h1 h2 => treeBlockF_at nb_39_40 h1 h2)
theorem nj_39_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_40 (fun _ h1 h2 => treeBlockF_at nb_39_41 h1 h2)
theorem nj_39_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_41 (fun _ h1 h2 => treeBlockF_at nb_39_42 h1 h2)
theorem nj_39_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_42 (fun _ h1 h2 => treeBlockF_at nb_39_43 h1 h2)
theorem nj_39_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_43 (fun _ h1 h2 => treeBlockF_at nb_39_44 h1 h2)
theorem nj_39_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_44 (fun _ h1 h2 => treeBlockF_at nb_39_45 h1 h2)
theorem nj_39_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_45 (fun _ h1 h2 => treeBlockF_at nb_39_46 h1 h2)
theorem nj_39_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_46 (fun _ h1 h2 => treeBlockF_at nb_39_47 h1 h2)
theorem nj_39_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_47 (fun _ h1 h2 => treeBlockF_at nb_39_48 h1 h2)
theorem nj_39_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_48 (fun _ h1 h2 => treeBlockF_at nb_39_49 h1 h2)
theorem nj_39_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_49 (fun _ h1 h2 => treeBlockF_at nb_39_50 h1 h2)
theorem nj_39_51 : ∀ i, 0 ≤ i → i < 1664 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_50 (fun _ h1 h2 => treeBlockF_at nb_39_51 h1 h2)
theorem nj_39_52 : ∀ i, 0 ≤ i → i < 1696 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_51 (fun _ h1 h2 => treeBlockF_at nb_39_52 h1 h2)
theorem nj_39_53 : ∀ i, 0 ≤ i → i < 1728 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_52 (fun _ h1 h2 => treeBlockF_at nb_39_53 h1 h2)
theorem nj_39_54 : ∀ i, 0 ≤ i → i < 1760 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_53 (fun _ h1 h2 => treeBlockF_at nb_39_54 h1 h2)
theorem nj_39_55 : ∀ i, 0 ≤ i → i < 1792 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_54 (fun _ h1 h2 => treeBlockF_at nb_39_55 h1 h2)
theorem nj_39_56 : ∀ i, 0 ≤ i → i < 1824 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_55 (fun _ h1 h2 => treeBlockF_at nb_39_56 h1 h2)
theorem nj_39_57 : ∀ i, 0 ≤ i → i < 1856 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_56 (fun _ h1 h2 => treeBlockF_at nb_39_57 h1 h2)
theorem nj_39_58 : ∀ i, 0 ≤ i → i < 1888 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_57 (fun _ h1 h2 => treeBlockF_at nb_39_58 h1 h2)
theorem nj_39_59 : ∀ i, 0 ≤ i → i < 1920 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_58 (fun _ h1 h2 => treeBlockF_at nb_39_59 h1 h2)
theorem nj_39_60 : ∀ i, 0 ≤ i → i < 1952 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_59 (fun _ h1 h2 => treeBlockF_at nb_39_60 h1 h2)
theorem nj_39_61 : ∀ i, 0 ≤ i → i < 1984 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_60 (fun _ h1 h2 => treeBlockF_at nb_39_61 h1 h2)
theorem nj_39_62 : ∀ i, 0 ≤ i → i < 2016 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_61 (fun _ h1 h2 => treeBlockF_at nb_39_62 h1 h2)
theorem nj_39_63 : ∀ i, 0 ≤ i → i < 2048 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_62 (fun _ h1 h2 => treeBlockF_at nb_39_63 h1 h2)
theorem nj_39_64 : ∀ i, 0 ≤ i → i < 2057 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_63 (fun _ h1 h2 => treeBlockF_at nb_39_64 h1 h2)
theorem nc_39 : ∀ i, 0 ≤ i → i < 2057 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 2057 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := nj_39_64
theorem lb_39 : LowerBin fullMask rootStock g_39 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_39 kn_39 sub_39 gl_39 rc_39 nc_39

def wg : List Gate := [⟨GateOp.and, [5, 0]⟩, ⟨GateOp.or, [3, 6]⟩, ⟨GateOp.and, [1, 0]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.or, [5, 0]⟩, ⟨GateOp.and, [11, 3]⟩, ⟨GateOp.or, [12, 2]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.and, [13, 9]⟩, ⟨GateOp.or, [14, 4]⟩, ⟨GateOp.and, [16, 15]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 3940608128) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4007717024 * 2 ^ 32 + 3940608128)) (12 - 1) := by
  rw [show canon fullMask (4007717024 * 2 ^ 32 + 3940608128) = g_39 by decide]
  exact lb_39

end PEqualNP.Outside.L_meta_88015

theorem PEqualNP.Outside.L_meta_88015 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717024 * 2 ^ 32 + 3940608128) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 3940608128) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_88015.table2_from_lowerBin (4007717024 * 2 ^ 32 + 3940608128) 12 PEqualNP.Outside.L_meta_88015.root_lb PEqualNP.Outside.L_meta_88015.wg 17 rfl PEqualNP.Outside.L_meta_88015.wfits PEqualNP.Outside.L_meta_88015.weval
