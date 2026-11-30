import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_87997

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

def m_0 : Nat := 0x2200220022002200
def s_0 : List Nat := [0x200020002000200, 0x220000002200, 0x22002200]
def g_0 : Nat := 0x20002002200
def ep_0 : Nat := 0x200200000000200000020000000000000000000000002000200000000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x2200220022002200 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x2200220022002200 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xf0000000f000000
def s_1 : List Nat := [0x500000005000000, 0x300000003000000, 0xf000000]
def g_1 : Nat := 0x100000007000000
def ep_1 : Nat := 0x600000000000000000000000000000000000000000000000000000001000000020000000100000004000000
theorem epk_1 : ep_1 = edgePack 0xf0000000f000000 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xf0000000f000000 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_3 : Nat := 0xf000f0
def s_3 : List Nat := [0x500050, 0x300030, 0xf0]
def g_3 : Nat := 0x100070
def ep_3 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040
theorem epk_3 : ep_3 = edgePack 0xf000f0 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xf000f0 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xf000f0000000000
def s_4 : List Nat := [0x500050000000000, 0x300030000000000, 0xf0000000000]
def g_4 : Nat := 0x100070000000000
def ep_4 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040000000000
theorem epk_4 : ep_4 = edgePack 0xf000f0000000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xf000f0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_7 : Nat := 0xff000000
def s_7 : List Nat := [0x55000000, 0x33000000, 0xf000000]
def g_7 : Nat := 0x17000000
def ep_7 : Nat := 0x600000000000000120000000000000014000000
theorem epk_7 : ep_7 = edgePack 0xff000000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xff000000 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_8 : Nat := 0xff0000000000
def s_8 : List Nat := [0x550000000000, 0x330000000000, 0xf0000000000]
def g_8 : Nat := 0x170000000000
def ep_8 : Nat := 0x6000000000000001200000000000000140000000000
theorem epk_8 : ep_8 = edgePack 0xff0000000000 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xff0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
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

def m_9 : Nat := 0x2222222222222222
def s_9 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_9 : Nat := 0x2020202022222
def ep_9 : Nat := 0x200202000000200000020200002000000000000000202020202000000000000000000000000000000000000
theorem epk_9 : ep_9 = edgePack 0x2222222222222222 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_9 : ∀ b ∈ bds_9, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := fun _ => []
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0x4444444444444444
def s_10 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_10 : Nat := 0x4044404040444
def ep_10 : Nat := 0x400000000000440000000400004004000000040000404000404040000000000000000000000000000000000
theorem epk_10 : ep_10 = edgePack 0x4444444444444444 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_10 : ∀ b ∈ bds_10, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xaa00aa00aa00aa00
def s_11 : List Nat := [0x2200220022002200, 0xa000a000a000a00, 0xaa000000aa00, 0xaa00aa00]
def g_11 : Nat := 0x20002002200
def ep_11 : Nat := 0x200200000000200000020000000000000000000000002000200000000000200020022000000000000000000
theorem epk_11 : ep_11 = edgePack 0xaa00aa00aa00aa00 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_11 : ∀ b ∈ bds_11, 0xaa00aa00aa00aa00 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := fun _ => []
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0x3300330033003300
def s_12 : List Nat := [0x1100110011001100, 0x300030003000300, 0x330000003300, 0x33003300]
def g_12 : Nat := 0x1100130013003300
def ep_12 : Nat := 0x200200000000200000020000000000000000000000002000200000000000000000000001100100010000000
theorem epk_12 : ep_12 = edgePack 0x3300330033003300 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_12 : ∀ b ∈ bds_12, 0x3300330033003300 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xf000f000f000f0
def s_13 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_13 : Nat := 0x10005000100070
def ep_13 : Nat := 0x2000000040000000600000000000000000000000000000000000100000001000200010005000100040
theorem epk_13 : ep_13 = edgePack 0xf000f000f000f0 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_13 : ∀ b ∈ bds_13, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xf000f000f000f00
def s_14 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_14 : Nat := 0x100070007000700
def ep_14 : Nat := 0x600000000000600000000000000000000000000000000000000000001000200020002000100040004000400
theorem epk_14 : ep_14 = edgePack 0xf000f000f000f00 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_4, s_4, 4, g_4)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_4
theorem sub_14 : ∀ b ∈ bds_14, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xf0f00000f0f0000
def s_15 : List Nat := [0x505000005050000, 0x303000003030000, 0xf0000000f0000, 0xf0f0000]
def g_15 : Nat := 0x10f0000070f0000
def ep_15 : Nat := 0x60000000000000000000000000e000000080000000000000000000001000000020000000100000004000000
theorem epk_15 : ep_15 = edgePack 0xf0f00000f0f0000 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_15 : ∀ b ∈ bds_15, 0xf0f00000f0f0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xff000000ff00
def s_16 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_16 : Nat := 0x170000003700
def ep_16 : Nat := 0x200000000000000000000000000000000000000006000000040000001200000032000000140000000400
theorem epk_16 : ep_16 = edgePack 0xff000000ff00 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_16 : ∀ b ∈ bds_16, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xff000000ff000000
def s_17 : List Nat := [0x5500000055000000, 0x3300000033000000, 0xf0000000f000000, 0xff000000]
def g_17 : Nat := 0x1100000017000000
def ep_17 : Nat := 0x600000000000000000000000000000000000000000000000600000011000000120000001100000014000000
theorem epk_17 : ep_17 = edgePack 0xff000000ff000000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_7, s_7, 4, g_7)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_7
theorem sub_17 : ∀ b ∈ bds_17, 0xff000000ff000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0x5555555500000000
def s_18 : List Nat := [0x1111111100000000, 0x505050500000000, 0x55005500000000, 0x555500000000]
def g_18 : Nat := 0x1115155500000000
def ep_18 : Nat := 0x440000000000004004000000000000404000000000011101000000000000000000000000000
theorem epk_18 : ep_18 = edgePack 0x5555555500000000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_18 : ∀ b ∈ bds_18, 0x5555555500000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_6, s_6, 4, g_6)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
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
def g_21 : Nat := 0x10103070
def ep_21 : Nat := 0x20600000000000000040000000000000000000000000101030200000000010100040
theorem epk_21 : ep_21 = edgePack 0xf0f0f0f0 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_21 : ∀ b ∈ bds_21, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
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
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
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
def g_24 : Nat := 0x17003700
def ep_24 : Nat := 0x20000000000000000000000000000600040000000000120032000000000014000400
theorem epk_24 : ep_24 = edgePack 0xff00ff00 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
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
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_8, s_8, 4, g_8)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_4
  · exact lb_8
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
def g_26 : Nat := 0x377f
def ep_26 : Nat := 0x48000000000000040800000000000032200000000000000440
theorem epk_26 : ep_26 = edgePack 0xffff g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_26 : ∀ b ∈ bds_26, 0xffff &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := fun _ => []
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 4 f_26) (cur_26 0) s_26 4 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 4 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xffff0000
def s_27 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_27 : Nat := 0x171f0000
def ep_27 : Nat := 0x8000000000000060e000000000000121000000000000014100000
theorem epk_27 : ep_27 = edgePack 0xffff0000 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_27 : ∀ b ∈ bds_27, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := fun _ => []
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 4 f_27) (cur_27 0) s_27 4 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 4 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xffff00000000
def s_28 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_28 : Nat := 0x175f00000000
def ep_28 : Nat := 0x48000000000000060a0000000000001200000000000000145000000000
theorem epk_28 : ep_28 = edgePack 0xffff00000000 g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6), (m_8, s_8, 4, g_8)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_6
  · exact lb_8
theorem sub_28 : ∀ b ∈ bds_28, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := fun _ => []
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 4 f_28) (cur_28 0) s_28 4 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 4 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0x5555555555555555
def s_29 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_29 : Nat := 0x1115155515151555
def ep_29 : Nat := 0x400000000000440000000400004004000000040000404000404040011101000101010000000000000000000
theorem epk_29 : ep_29 = edgePack 0x5555555555555555 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_18, s_18, 5, g_18), (m_2, s_2, 4, g_2)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_10
  · exact lb_18
  · exact lb_2
theorem sub_29 : ∀ b ∈ bds_29, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := fun _ => []
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 5 f_29) (cur_29 0) s_29 5 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 5 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xaaaaaaaaaaaaaaaa
def s_30 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_30 : Nat := 0xa020a020a222a
def ep_30 : Nat := 0x20020200000020000002020000a000800080008000a020a020a000800000200020022200000000000000000
theorem epk_30 : ep_30 = edgePack 0xaaaaaaaaaaaaaaaa g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_11, s_11, 5, g_11), (m_0, s_0, 4, g_0)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_9
  · exact lb_11
  · exact lb_0
theorem sub_30 : ∀ b ∈ bds_30, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_30_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c2218822088220791e0781d16c9b06c1a1681a0681a059160581514c9304c121409003c4e107401 0x1e13471141b24c68131904058101701854051203441140f24c38530d14028500b02c2409030201494020100c5002124808f9f13f744ed8137504cd303f440ecc037200cc701f1806c40170404c001f 10 1023 4 15 11 2047 18 262143
def cc_30_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_30 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_30_1 (Nat.sub p 32)) (cc_30_0 p) (Nat.blt p 32)
def f_30 : Nat → Nat × Nat := unpackForestF 0xa3e093ff134093bcc50ca4cc84cc8400937a818b040a8140933083f9034083b6c506a4c694c69400837482c514048240833081f081b2a500817194011240813001f 5 11
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 33 bds_30 (dagTraceF m_30 s_30 6 f_30) (cur_30 0) s_30 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_0 : treeBlockF 0 32 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 33 (dagTraceF m_30 s_30 6 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_1 : treeBlockF 32 33 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 33 (dagTraceF m_30 s_30 6 f_30) cur_30) = true := by decide +kernel
theorem nj_30_1 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 33 (dagTraceF m_30 s_30 6 f_30) cur_30) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_30_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_30_1 h1 h2)
theorem nc_30 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 33 (dagTraceF m_30 s_30 6 f_30) cur_30) i = true := nj_30_1
theorem lb_30 : LowerBin m_30 s_30 g_30 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0x3333333333333333
def s_31 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_31 : Nat := 0x1113131313133333
def ep_31 : Nat := 0x200202000000200000020200002000000000000000202020202000000000000000000001110101010100000
theorem epk_31 : ep_31 = edgePack 0x3333333333333333 g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_12, s_12, 5, g_12), (m_0, s_0, 4, g_0)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_9
  · exact lb_12
  · exact lb_0
theorem sub_31 : ∀ b ∈ bds_31, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := fun _ => []
def f_31 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 0 bds_31 (dagTraceF m_31 s_31 5 f_31) (cur_31 0) s_31 5 = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_31 g_31 ep_31 bds_31 0 (dagTraceF m_31 s_31 5 f_31) cur_31 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_31 : LowerBin m_31 s_31 g_31 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xcccccccccccccccc
def s_32 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_32 : Nat := 0xc044c040c044c
def ep_32 : Nat := 0x40000000000044000000040000c004800080048000c0408040c040800000000000000000000044004000440
theorem epk_32 : ep_32 = edgePack 0xcccccccccccccccc g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_19, s_19, 5, g_19), (m_5, s_5, 4, g_5), (m_20, s_20, 5, g_20)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_10
  · exact lb_19
  · exact lb_5
  · exact lb_20
theorem sub_32 : ∀ b ∈ bds_32, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x38e9d1a29d0a0ec701 0x38303828645051403840325c21283828823f723b423712333832382a001f 7 127 3 7 11 2047 16 65535
def f_32 : Nat → Nat × Nat := unpackForestF 0xa3f28eec50a500a37497112828cc01f 3 11
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 9 bds_32 (dagTraceF m_32 s_32 6 f_32) (cur_32 0) s_32 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32 : treeBlockF 0 9 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 9 (dagTraceF m_32 s_32 6 f_32) cur_32) = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 9 (dagTraceF m_32 s_32 6 f_32) cur_32) i = true := fun _ h1 h2 => treeBlockF_at nb_32 h1 h2
theorem lb_32 : LowerBin m_32 s_32 g_32 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xf0f0f0f0f0f0f0f
def s_33 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_33 : Nat := 0x10f070f070f070f
def ep_33 : Nat := 0x60000000000060000000000000e000800080008000000000000000001000200020002000100040004000400
theorem epk_33 : ep_33 = edgePack 0xf0f0f0f0f0f0f0f g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 5, g_14), (m_15, s_15, 5, g_15), (m_22, s_22, 5, g_22)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_14
  · exact lb_15
  · exact lb_22
theorem sub_33 : ∀ b ∈ bds_33, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := fun _ => []
def f_33 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 0 bds_33 (dagTraceF m_33 s_33 5 f_33) (cur_33 0) s_33 5 = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_33 g_33 ep_33 bds_33 0 (dagTraceF m_33 s_33 5 f_33) cur_33 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_33 : LowerBin m_33 s_33 g_33 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0xf0f0f0f0f0f0f0f0
def s_34 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_34 : Nat := 0x1010105010103070
def ep_34 : Nat := 0x202000000040000020600000004000000040000000000000000010101000101030201010105010100040
theorem epk_34 : ep_34 = edgePack 0xf0f0f0f0f0f0f0f0 g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 5, g_13), (m_21, s_21, 5, g_21), (m_3, s_3, 4, g_3)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_13
  · exact lb_21
  · exact lb_3
theorem sub_34 : ∀ b ∈ bds_34, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_34 : Nat → List (Nat × Nat) := fun _ => []
def f_34 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 0 bds_34 (dagTraceF m_34 s_34 5 f_34) (cur_34 0) s_34 5 = true := by decide +kernel
theorem nc_34 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_34 g_34 ep_34 bds_34 0 (dagTraceF m_34 s_34 5 f_34) cur_34 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_34 : LowerBin m_34 s_34 g_34 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0xff00ff00ff00ff
def s_35 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_35 : Nat := 0x1f005f001f007f
def ep_35 : Nat := 0x2000000040000000600000000000000000000e000a000e000800100000001000200010005000100040
theorem epk_35 : ep_35 = edgePack 0xff00ff00ff00ff g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 5, g_13), (m_23, s_23, 5, g_23), (m_3, s_3, 4, g_3)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_13
  · exact lb_23
  · exact lb_3
theorem sub_35 : ∀ b ∈ bds_35, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_35 : Nat → List (Nat × Nat) := fun _ => []
def f_35 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 0 bds_35 (dagTraceF m_35 s_35 5 f_35) (cur_35 0) s_35 5 = true := by decide +kernel
theorem nc_35 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_35 g_35 ep_35 bds_35 0 (dagTraceF m_35 s_35 5 f_35) cur_35 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_35 : LowerBin m_35 s_35 g_35 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def m_36 : Nat := 0xff00ff00ff00ff00
def s_36 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_36 : Nat := 0x1100170017003700
def ep_36 : Nat := 0x600200000000600000020000000000000000000000006000600040011001200120032001100140014000400
theorem epk_36 : ep_36 = edgePack 0xff00ff00ff00ff00 g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 5, g_11), (m_12, s_12, 5, g_12), (m_14, s_14, 5, g_14), (m_16, s_16, 5, g_16), (m_17, s_17, 5, g_17), (m_24, s_24, 5, g_24), (m_25, s_25, 5, g_25), (m_0, s_0, 4, g_0)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_11
  · exact lb_12
  · exact lb_14
  · exact lb_16
  · exact lb_17
  · exact lb_24
  · exact lb_25
  · exact lb_0
theorem sub_36 : ∀ b ∈ bds_36, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xf2e8a0cc01 0x7c59f49de909c96c929724b2486c16e829b04ba087d2d7a56725b24a5c92c921b05ba0a6c12e821f696892c919c94b728ee4fe499b92f9247a12ec23d83fd06760bf411c81f7036e05e409801f 10 1023 5 31 11 2047 15 32767
def f_36 : Nat → Nat × Nat := unpackForestF 0x192f1981f 1 10
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 m_36 g_36 ep_36 3 bds_36 (dagTraceF m_36 s_36 7 f_36) (cur_36 0) s_36 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36 : treeBlockF 0 3 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 3 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
theorem nc_36 : ∀ i, 0 ≤ i → i < 3 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 3 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := fun _ h1 h2 => treeBlockF_at nb_36 h1 h2
theorem lb_36 : LowerBin m_36 s_36 g_36 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def m_37 : Nat := 0xffff0000ffff
def s_37 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_37 : Nat := 0x175f0000377f
def ep_37 : Nat := 0x2020000000000000000000000048000000480000060a0000040800001200000032200000145000000440
theorem epk_37 : ep_37 = edgePack 0xffff0000ffff g_37 := by decide +kernel
def bds_37 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 5, g_16), (m_26, s_26, 5, g_26), (m_5, s_5, 4, g_5), (m_28, s_28, 5, g_28)]
theorem kn_37 : KnownBin bds_37 := by
  intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_16
  · exact lb_26
  · exact lb_5
  · exact lb_28
theorem sub_37 : ∀ b ∈ bds_37, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_37 : ∀ b ∈ bds_37, canon b.1 g_37 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_37 : Nat → List (Nat × Nat) := unpackCursorV4 0x9991907b6a686160593c0e01 0x389070a1920415c38b0a8d0c922a443488cd5112211243851493e525ba4714867128e15001f 8 255 3 7 10 1023 15 32767
def f_37 : Nat → Nat × Nat := unpackForestF 0x64f192e15c191cb545910a443910924190c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_37 : dagCheckRootsV4 m_37 g_37 ep_37 11 bds_37 (dagTraceF m_37 s_37 6 f_37) (cur_37 0) s_37 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37 : treeBlockF 0 11 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 11 (dagTraceF m_37 s_37 6 f_37) cur_37) = true := by decide +kernel
theorem nc_37 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 11 (dagTraceF m_37 s_37 6 f_37) cur_37) i = true := fun _ h1 h2 => treeBlockF_at nb_37 h1 h2
theorem lb_37 : LowerBin m_37 s_37 g_37 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_37 kn_37 sub_37 gl_37 rc_37 nc_37

def m_38 : Nat := 0xffff0000ffff0000
def s_38 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_38 : Nat := 0x111f0000171f0000
def ep_38 : Nat := 0x60000000000000000000000000e000000080000000e0000060e000011100000121000001110000014100000
theorem epk_38 : ep_38 = edgePack 0xffff0000ffff0000 g_38 := by decide +kernel
def bds_38 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 5, g_15), (m_17, s_17, 5, g_17), (m_27, s_27, 5, g_27)]
theorem kn_38 : KnownBin bds_38 := by
  intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_15
  · exact lb_17
  · exact lb_27
theorem sub_38 : ∀ b ∈ bds_38, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_38 : ∀ b ∈ bds_38, canon b.1 g_38 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_38 : Nat → List (Nat × Nat) := fun _ => []
def f_38 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_38 : dagCheckRootsV4 m_38 g_38 ep_38 0 bds_38 (dagTraceF m_38 s_38 5 f_38) (cur_38 0) s_38 5 = true := by decide +kernel
theorem nc_38 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_38 g_38 ep_38 bds_38 0 (dagTraceF m_38 s_38 5 f_38) cur_38 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_38 : LowerBin m_38 s_38 g_38 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_38 kn_38 sub_38 gl_38 rc_38 nc_38

def m_39 : Nat := 0xffffffff
def s_39 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_39 : Nat := 0x171f377f
def ep_39 : Nat := 0x2060000000000008004800000000060e040800000000121032200000000014100440
theorem epk_39 : ep_39 = edgePack 0xffffffff g_39 := by decide +kernel
def bds_39 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 5, g_19), (m_21, s_21, 5, g_21), (m_23, s_23, 5, g_23), (m_24, s_24, 5, g_24), (m_26, s_26, 5, g_26), (m_27, s_27, 5, g_27), (m_3, s_3, 4, g_3), (m_5, s_5, 4, g_5), (m_7, s_7, 4, g_7)]
theorem kn_39 : KnownBin bds_39 := by
  intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_19
  · exact lb_21
  · exact lb_23
  · exact lb_24
  · exact lb_26
  · exact lb_27
  · exact lb_3
  · exact lb_5
  · exact lb_7
theorem sub_39 : ∀ b ∈ bds_39, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_39 : ∀ b ∈ bds_39, canon b.1 g_39 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_39_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb00cdd66c136099145ba283140890c482240ef27703b81d06e236f13781b44bcf5e02f017049143d59e80f407622b80c4c06e001 0x485c80d7a034e7c97502556c9356245388d439590e544785e12174485c16164485578148585116140484d12114302a1e098485c16141c35d6cd55234d68d1552565491839490e504a13a1a4d8484d161244845161043940348d1835d40d55734d58d15525e54938c2361a57839595054839510e540813a1a4d8485d1616448551614439501217058500e4e05838120d0d2441e090d2441a491245e4516904563d148e3563095839490e50469341213458491211458411209478242457039502893c82470e53c394b0e51c39430e4ac39271213c584b1211c5843160ac882a1209c78260e07c381b0e05c38131a53c69471a494484f1612c48471610c581b1a06848171a058405c16140534f0cd1c394b0e50c393b224e869361613c584b1611c5843160ec583712094381f0e04c7b4f1ed1c4a4f1292c4a471290c4a3b128dc7936124b8384b0e10c383b1e0e86836120b8382b0e08c482284d3dd3476493d32472c8dc394b0e50c393b1c4e861360e4ac484f1612c48471610c583b120dc582b080a8482704098381f0e04c001f 13 8191 5 31 11 2047 18 262143
def cc_39_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9045010002 0x750206ad0346712eae955249b12450ea48750448ba245512268b124488a2c4114150f09848b82c50 10 1023 5 31 10 1023 17 131071
def cur_39 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_39_1 (Nat.sub p 32)) (cc_39_0 p) (Nat.blt p 32)
def f_39 : Nat → Nat × Nat := unpackForestF 0x44914169ef34e792ebc148168ed35d69aab4d14149ea35d51a6a8d15449ca152052399178c8b46456322918d58d4886256051b9093c92b84247049d024d8369e205c0da3820a8104c001f 6 11
set_option maxHeartbeats 0 in
theorem rc_39 : dagCheckRootsV4 m_39 g_39 ep_39 35 bds_39 (dagTraceF m_39 s_39 7 f_39) (cur_39 0) s_39 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_0 : treeBlockF 0 32 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 35 (dagTraceF m_39 s_39 7 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_1 : treeBlockF 32 35 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 35 (dagTraceF m_39 s_39 7 f_39) cur_39) = true := by decide +kernel
theorem nj_39_1 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 35 (dagTraceF m_39 s_39 7 f_39) cur_39) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_39_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_39_1 h1 h2)
theorem nc_39 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 35 (dagTraceF m_39 s_39 7 f_39) cur_39) i = true := nj_39_1
theorem lb_39 : LowerBin m_39 s_39 g_39 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_39 kn_39 sub_39 gl_39 rc_39 nc_39

def m_40 : Nat := 0xffffffff00000000
def s_40 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_40 : Nat := 0x111f175f00000000
def ep_40 : Nat := 0x64000000000000e004800000000000e060a0000000011101200000000001110145000000000
theorem epk_40 : ep_40 = edgePack 0xffffffff00000000 g_40 := by decide +kernel
def bds_40 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 5, g_18), (m_20, s_20, 5, g_20), (m_22, s_22, 5, g_22), (m_25, s_25, 5, g_25), (m_28, s_28, 5, g_28), (m_4, s_4, 4, g_4), (m_2, s_2, 4, g_2), (m_6, s_6, 4, g_6), (m_8, s_8, 4, g_8)]
theorem kn_40 : KnownBin bds_40 := by
  intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_18
  · exact lb_20
  · exact lb_22
  · exact lb_25
  · exact lb_28
  · exact lb_4
  · exact lb_2
  · exact lb_6
  · exact lb_8
theorem sub_40 : ∀ b ∈ bds_40, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_40 : ∀ b ∈ bds_40, canon b.1 g_40 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_40, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xce0baaa4b8cc6d06c050e5005005005004a3291033001 0x6a4a6a46592d392959253921482dd029482520216c5e6a5e6a52592d392959253921482d7829482578213c5d6b4d6b455a495a413951592e3922484d8849484588416c5e6c526b5e3b4e5a495a413939592e3922484d7849484578414835381d4815495d493e6132892a4926485d684a6846803e2032382e882a882638224044382c30243a31495e6152794a4946493d392e3922505e2052784a7846483d382e582a582638226b4fc243b23ba14f3943393b9137592f3923484f7043783b4837482f1023381f881b48173813001f 12 4095 5 31 11 2047 16 65535
def f_40 : Nat → Nat × Nat := unpackForestF 0xd0a464318ec54f14de03e110c9522178c443090852108c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_40 : dagCheckRootsV4 m_40 g_40 ep_40 14 bds_40 (dagTraceF m_40 s_40 7 f_40) (cur_40 0) s_40 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40 : treeBlockF 0 14 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 14 (dagTraceF m_40 s_40 7 f_40) cur_40) = true := by decide +kernel
theorem nc_40 : ∀ i, 0 ≤ i → i < 14 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 14 (dagTraceF m_40 s_40 7 f_40) cur_40) i = true := fun _ h1 h2 => treeBlockF_at nb_40 h1 h2
theorem lb_40 : LowerBin m_40 s_40 g_40 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_40 kn_40 sub_40 gl_40 rc_40 nc_40

def g_41 : Nat := 0x111f175f171f377f
def ep_41 : Nat := 0x60020200000064000002060000e004800080048000e060a060e040811101200121032201110145014100440
theorem epk_41 : ep_41 = edgePack fullMask g_41 := by decide +kernel
def bds_41 : List (Nat × List Nat × Nat × Nat) := [(m_36, s_36, 8, g_36), (m_39, s_39, 8, g_39), (m_37, s_37, 7, g_37), (m_40, s_40, 8, g_40), (m_32, s_32, 7, g_32), (m_30, s_30, 7, g_30), (m_31, s_31, 6, g_31), (m_35, s_35, 6, g_35), (m_29, s_29, 6, g_29), (m_38, s_38, 6, g_38), (m_33, s_33, 6, g_33), (m_34, s_34, 6, g_34), (m_13, s_13, 5, g_13), (m_9, s_9, 5, g_9), (m_10, s_10, 5, g_10), (m_15, s_15, 5, g_15), (m_12, s_12, 5, g_12), (m_14, s_14, 5, g_14), (m_5, s_5, 4, g_5), (m_0, s_0, 4, g_0), (m_27, s_27, 5, g_27), (m_1, s_1, 4, g_1), (m_6, s_6, 4, g_6), (m_11, s_11, 5, g_11), (m_17, s_17, 5, g_17), (m_16, s_16, 5, g_16), (m_28, s_28, 5, g_28), (m_26, s_26, 5, g_26), (m_22, s_22, 5, g_22), (m_18, s_18, 5, g_18), (m_21, s_21, 5, g_21), (m_23, s_23, 5, g_23), (m_19, s_19, 5, g_19), (m_20, s_20, 5, g_20), (m_2, s_2, 4, g_2)]
theorem kn_41 : KnownBin bds_41 := by
  intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_36
  · exact lb_39
  · exact lb_37
  · exact lb_40
  · exact lb_32
  · exact lb_30
  · exact lb_31
  · exact lb_35
  · exact lb_29
  · exact lb_38
  · exact lb_33
  · exact lb_34
  · exact lb_13
  · exact lb_9
  · exact lb_10
  · exact lb_15
  · exact lb_12
  · exact lb_14
  · exact lb_5
  · exact lb_0
  · exact lb_27
  · exact lb_1
  · exact lb_6
  · exact lb_11
  · exact lb_17
  · exact lb_16
  · exact lb_28
  · exact lb_26
  · exact lb_22
  · exact lb_18
  · exact lb_21
  · exact lb_23
  · exact lb_19
  · exact lb_20
  · exact lb_2
theorem sub_41 : ∀ b ∈ bds_41, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_41 : ∀ b ∈ bds_41, canon b.1 g_41 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_41_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9b849a84988896498974878785c7858182cb82427fca71f863f85d1b55204b67412940043e083428324732012ecd236e1a251a001a001904115f0a9b00690001 0x171b00cc6802b19005c600131700cc5802b15004c5002b1f006c7801b1d00cc7002adf00cb700265c0038700131700cc5802b15004c50032d600ab5401e9500995800e1601e56f0755ac1c56706d58c0ac6f0171b80ac6b0231a80ac670231980ac630171880ac5f0131780ac5b01b1680ac5701b1580ac530131480ab6f02adac0ab6702ad8c0ab5f02ad6c0ab5702ad4c07b4f01ed3807b4d02a9380aa3e0265ac0996302656c099530264ec099390264cc0993100e1ac0386300e16c0385300e12c0384900e10c0384100e0ec0383300e04c0597c0225d00596c01e5a00e964016580038180125b006964012570079580365500495000e060038600269c01717c01a5e00697401e5c00596c0225900495c01a5500387000e06004b4400e1200bc5803f15007b540269600495c01e560151540125400385800e0601956f0615ac1656705158c0bc6f02f1ac0bc6702f18c0bc5f02f16c0bc5702f14c09a6b02698c09a5b02694c09a4b0269280ba4601e5bc0596e01e5ac0796a01e59c0896601e58c0596201e57c0495e01e56c0695a01e55c0695601e54c0495201e53c0b94e01e5340793501e4bc0992e01e4b40386b00e18c0385b00e14c0384b00e10c0382300e06c0781a00e0640381801e0580381300e0444356f1095ac4156710158c0fc6f0331ac0fc6703318c0fc5f03316c0fc5703314c3b34e0269ac09a6302696c09a5302692c3424a0c091809a430665bc0596e01e5ac2f16a06659c2e16601e58c0596206657c0495e01e56c2d15a06655c2b15601e54c0495203253c2614e01e52c1f14a03251c1a14601e50c1314200e1ac0386300e16c0385300e12c0384300e08c0381b00e0640381300e04404e7e0139f405d7a0135e405d760135c405d6604359405c6d0331a40fc6501718405b7a016dc805b6a03ada005b62016d8006b5a012d480d34a028d0806a560145280386900e184038310139f804e7d0175f805d7d0175b804d6901758804d6103f1f40cc7903f1d40cc7101ade806b78042dc815b70022da805b6201ad6804b52030d280834201a958109720565c00314a0421f8038790421c80387100e1c0038310175bc08d6b02359c05d630171bc08c6b02319c05c6303b17c0cc5b03b15c0cc5303ad5808a5f01297808a5b01a96808a5701a95808a5301294808a4f02e93808a4b02292808a4702a91808a430229080386b00e18c0385b00e14c0384b00e10c0382b00e0a40382300e08406d6f0135ac06d6701358c0dc6f0331ac0dc6703318c04c5f01b16c06c5701314c06a6f0169b806a6b01a9a806a6702299806a6301698806a4f02e93806a4b01a92806a4702a91806a4301a9080386b00e18c0385b00e14c0384b00e10c0382b01a0a80382900e0a00682600e08c038210169b00aa6803299005a6002b1f00cc700329f006a7801a9d00aa7003e5c0038700355bc12d6b03159c12d6302b1bc0ac6b02b19c0ac6302b17c0ac5b02b15c0ac5302a9bc05a6e02a9ac08a6a02a99c08a6602a98c05a6202a97c04a5e02a96c06a5a02a95c06a5602a94c04a5200e1ac0386300e16c0385300e12c0384900e10c0384100e0ac0382900e08c038210169f008a740169b00ba6803a99005a6000e0a00386003f1f00bc700249f006a7801a9d00ba700169b008a6401297006a5403e5c00387000e0a00a56f04b5ac0856704b58c0bc6f02f1ac0bc6702f18c0bc5f02f16c0bc5702f14c0cb5602e9bc05a6e02e9ac08a6a02e99c08a6602e98c05a6202e97c04a5e02e96c06a5a02e95c06a5602e94c04a5202e5280b92a00e1ac0386300e16c0385300e12c0384900e10c0384100e0ac0b82a00e0a40382802e0980382300e08406d6f01f5ac06d6701f58c06c6f0131ac06c6701318c0cb6f032dac0cb67032d8c07b5f01ad6c06b5701ed4c04b4f032d3406b4b01ad1c0cb45012d0c0ea6a01294804a500129080ca3201e5480c93a00e1ac0386300e16c0385300e12c0384300e0ec03833056dc00417c0265c0038700155bc12d6b00d59c12d6302b1bc0cc6b02b19c0cc6302b17c0cc5b02b15c0cc5302ed080ca560465bc0996b04659c0996304657c0995b04655c099530464f40386b00e18c0385b00e14c0384b00e10c0381b00e04c1156f04b5ac1056704b58c15c6f0331ac15c6703318c12c5f03316c15c5703314c0f36a016d880e35a012d480b34a01cd08062560085280386b00e18c0385b00e14c0384b00e10c03831aad17ea545b97d15e54453940d7e4835b900d5e393538ccd3e2634b860d1e0f34381c97e002577e893dea2477548fda823768057d9715b61055d7b15358853d5614b51451d361434b04fcdf13b2f44dc441330484ac0112700e16c0385300e12c0384300e0ec0383300e0ac0381b00e04c0003f 16 65535 6 63 11 2047 22 4194303
def cc_41_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8bc1456122310efc477c03be01de02ec857600ba0219f62cf8067c0336117748a23344991b6dcd1144f33268212c108e104289141a89810460c2300100307e0434160034 0x7958365509a70665f079700e1c0bc583f1507b5846d509a581e56199540e163f56ff95afd567f158ccc6f2f1accc672f18ccc5f2f16ccc572f14c7b6f1edac7b671ed8c7b5f1ed6c7b571ed4c9a6b2698c9a5b2694c9a4b32928ca462690c7a3b1e8e87a361e8cc796f165b8796b1e59c796316588795f1e56c795a1e55ec1561e54c794f1e534794b1e52879472a51879451e50c793b1e4e879371e4d879330e1ac38630e16c38530e12c38430e0ec38330e08c381b0e04d096c669f07a70e05f099700e1c1394433160ac541ed507a58669509958d85503858e95bf956bdd59f55632b1bccc6b2b19ccc632b17ccc5b2b15ccc5332d389a6f1e9ac9a671e98c9a5f1e96c9a571e94c9a4f2e9389a4d2691c9a451e90c9a42265bc996b2659c99632657c995b2655c9953264d4792f264b4386b0e18c385b0e14c384b0e10c382b0e08c381b0e04f2470665f079700e1c3356f4b5af15674b58cab6f32dacab6732d8cab5f32d6cab5732d4c9b4d328f8c96f1e5acc9671e58cc95f1e56cc9571e54cc94d324fcb93e1e4ec79332e4c8386b0e18c385b0e14c383b0e0cc381b0e04c5d6f235ac8d671758c5c6f231ac8c671718ccc5f3316ccc573314c5a632696c9a532692c9a431e59c89661e594795f12578795b1a56879571a558795312548794f2e538794b1e52879472a51879431e50879351e4bc992e1e4b4386b0e18c385b0e14c384b0e10c38230e06c38190e04c38111f5bc7d6e1f5b48c6f1b1b48c6b131a48c671b1948c63131845c5f2316c8c571714c8b6f2adb48b6b22da48b6722d948b632ed845b5f22d6c8b5716d4ceb4f32d2ceb4732d0c895b22564595326544994b2650c993b264cc386b0e1a438630e184385b0e14c384b0e10c383b0e0cc38131b5bc4d6b1b59c4d63331bccc6b3319ccc631317c6c5b1b15c4c531ed389a6b2698c4a532692c9a431a5bc596e1a5ac696a1a59c89661a58c59621a55c69561a554694f2e538694b1a52869472a51869431a50869351a4bc992e1a4b4386b0e18c385b0e14c384b0e10c38230e06c681a0e06438181a05838130e0445d6e175886c5e1b174ab5d1ad547a5d1a9546949265046d6f175b86d6b235a86d671b5986d63175886c6f131ac6c671318c6c5f1b1786c5d36dbccb6b36d9ccb631ad7cab5d1ad6c6b591ad5c6b551ad4cbb5112d3c6b4b1ad1c4b43b08f8996b2658c694b1a524494326504993b264cc386b0e18c385b0e16438530e144384b0e10c383b0e0cc381316db0bb683ad905b6012d70bb5836d504b503f1f0bc703edf06b781add0bb70265c038702f160fc5412d70bb583ed504b501e95099580e162a56fa55ae85679d58cbc6f2f1acbc672f18cbc5f2f16cbc572f14cbb6f16db8bb6b22da8bb6722d98bb6316d88bb5f12d78bb5b1ad68bb571ad58bb5312d487b4f1ed387b4d265ac99632656c99532652cb94a26524b9462650c99412e4d8386b0e18c385b0e14c384b0e10c383b0e0e438330e0c43813165b079683a5905960165f08974125707958365504950269c2317c1a5e069741e5c0387012d20cc582b1507b5426960597c225d0495c1e5621154125403858955be456b8959e05632b1bcac6b2b19cac632b17cac5b2b15cac531ed389a6b2698c9a5b2694c9a431e5bc596e1e5ac796a1e59c89661e58c59621e57c495e1e56c695a1e55c69561e54c49521e51ca9461e51479351e4bc992e1e4b4386b0e18c385b0e14c384b0e10c38230e06c38190e04c3811 17 131071 7 127 11 2047 18 262143
def cc_41_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xe23fe200de08da87d982d38cd380d282d182c696c680c680c680c582ba96ba80b982b980b882ad96ad80ad80ad80ac039e1c843464404dad372d1db301390002 0x6656f16d6b6456716d630bc6f0bc6b0bc670bc630bc5f0bc5b0bc570bc530cb6f0cb670cb5f0cb570bb4f0bb4709a6b09a6309a5b09a5309a4b09a4a0ba4609a3b0996f6116e0996b0996a099671d96609963099620995f1695e0995b0995a099575f15609953099520993b0993a099370c9360992f0992e0992d0386f0386b03867038630385f0385b03857038530384f0384b0383b038370382f038230587c530740586c098685d064058604a02c0381c5816c521641295c4d1544812c0381816814099600386009a705b1705a07c098784e074098705706c510641285c4c0544702c0381c0996058060099601686005d6e05d6d05c6d5746505c5d04c595645504c510bb6905b6105b5d0ab5505a6d0ca6505a5d0ca55099690596109959059510993a0b93604d605206009d6e09d6d5446d04c694e46504c615345d5145505b6d0ab650bb590bb510ca6d0ca650ca5d0ca55099690996109959099510993a0b936099601686005c604d06005d6e4f56a4e56605d6212c6a4c46609c5e09c5d04b5d0ab550bb490bb410ca5d0ca550ca4d0ca45099590995109949099410993a0b9364916c09960480604a45f12c5b4745712c530ab5f0ab5b0ab570ab530ab4f0ab4b0ab470ab430ca5f0ca570ca4f0ca470aa3f0aa370995f0995b09957099530994f0994b09947099430992b099275c56f12d6b5956712d630bc6f0bc6b0bc670bc630bc5f0bc5b0bc570bc530cb6f0cb670cb5f0cb570bb4f0bb4709a6b09a6309a5b09a5309a4b09a4a0ba4609a3b0986f5506e0986b0986a098675006609863098620985f1285e0985b0985a098574b05609853098520983b0983a098370c8360982f0982e0982d4602c0381d0381cbb56fb856ba05679c5630fc6f0bc6b0fc670bc630fc5f0bc5b0fc570bc530cb6f0cb670cb5f0cb570bb4f0cb4709a6b09a6309a5b09a5309a4b6724a9324609a3b9016f0596e0996b8f16a8b1678a16609963059628315f0495e0995b8215a7a1577915609953049520993b1313a0c937741360992f7012e6712d0386b038630385b038530384b038430383b038230381b5e01a038190381845016038130381104e7e04e7d05d7a04d7905d7604d7105d6610d6505c6d0cc690fc6505c613f34e09a6905a613a24a332460597e0597a05976059720596e0596d0596c0596a079690796805966199650e9640596205961059600495e0695a06956049522a14e2514a1e146191420386903861038190381105e7e04e7d04e7504e7210d7604d7504d6e04d6d04c5d0cc590fc5504c513e34e09a5904a513924a12a460597e0897a08976059720496e0496a04966049620495e0495d0495c0495a079590795804956139550d9540495204951049502914e2414a1d146181420385903851038190381104e7e04e7d05d7e05d7d05d6e04d6905d6204d610fc7d0cc790fc750cc713d34e10a7e09a7910a7209a7109a703724a312461097e1997d1997c0697a07979069780697610975069741097207971079700596e0896a08966059620495e0695a06956049522814e2214a1c146161421087e03879108720387103870038190381104e7d04e7a05e7604e7505d7e04d7d04d6e04d6d04c5d04c5a0cc590cc5804c560fc550fc5404c5104b5607b543c34e04a5a09a5909a5804a5604a513524a12a460597e0597a05976059720496e0496a04966049620495e0495d0495c0495a07959079580495619955199540495204951049502714e2014a1b146141420485a0385903858048560385103819038110596c05960 16 65535 7 127 11 2047 20 1048575
def cc_41_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xd505d089cf82cb09b33090c58e058b858807838969356704670064064a344981490148814880458645014500408925b6228622011c8b1b821a820e190c830019 0x496c0995804950168181281405d7009a7006978099700d96c7c1640495c600184c01404d6005c6005d7c04d7806d7412d7008d6805d6006c7c04c707c46405e7e8167a7f67605e727e57a7d57609d6e09d6d04c6d0ac650bc590bc510cb6d0cb650cb5d0cb5509a6909a6109a5909a5109a4a0ba460d97e0997a7b176099720496e0496d0496c0495e0695a09959069580495209951099500993a0c9360992e0992d03869038610981a038195f018098164b0140381106d6f05d6e06d6b08d6a06d6706d6606d6305d6206c6f04c6b0dc6a06c6706c6604c6306c5f06c5e06c5d0db6f0bb6b0db670bb6304b5f04b5d06b5704b5506b5304b4f06b4b06b4906b4704b430bb410ca6f0ca6706a5f07a5d06a5706a5504a4f0ca4d06a4706a450ba3f0ca370996b099630695b0695906953099510694b0694904943099410993b099330992b0386b038630385b0385903853038510384b038430383b038330382b0381305b6c0eb6807b6405b6007a6404b5c0db5807b5404b5007a5407b7c06b7806b7415b7007a7409970038700bc580fc5404b5c15b5807b5404b5007a5409958038587856f7756b76567755630cc6f0bc6b0cc670bc630cc5f0bc5b0cc570bc5307b6f05b6e07b6b08b6a07b6707b6607b6305b6207b5f04b5e07b5b06b5a07b5706b5607b5304b5207a6607a5607a4e07a3e0996b099630995b099530994b0c94a0c9460793b07939079290386b038630385b038530384b038430383b038390383303831038130596c099680e9640596009a707217c069780697409970038707356f12d6b7156712d630ac6f0ac6b0ac670ac630ac5f0ac5b0ac570ac530cb6f0cb670cb5f0cb570ab4f0ab4709a4209a3a0996f0596e0996b0896a099670896609963059620995f0495e0995b0695a099570695609953049520993b0793a09937079360992d0386b038630385b038530384b038430383b0381b0381903813038114a01412814490146d27c09a706c17c099700387047014128140bc580ac540cb5409a586a254099586915403858128146f56f6e56b6b567685630ac6f0ac6b0ac670ac630ac5f0ac5b0ac570ac530cb6f0cb670cb5f0cb570ab4f0ab4709a6f09a6b09a6709a6309a5f09a5b09a5709a5309a3b09a370996f0996b09967099630995f0995b09957099530993b0993a099370c9360386b038630385b038530384b038430383b0382b038230381b0981a0981646014038130597c1d9740596c0996822964059600386009a706517c099781d974099706316c1d9641695c601541487c03870099601486c1286c0386005d6e05d6d05c6d6346505c5d04c596245504c510bb6905b6105b5d0ab5505a6d0ca6505a5d0ca55099690596109959059510386d0386503859038550385105c60099601486c05d6e1dd6a1dd6605d6216c6a6046609c5e09c5d04b5d0ab550bb490bb410ca5d0ca550ca4d0ca45099590995109949099410385d03859038510384d03845 16 65535 7 127 11 2047 20 1048575
def cc_41_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9680c7a75ff7cff017f40bf805f70afb807dc03e80dcd4ed0ac664431e295f60913d468422a150c126e3025e291e20851442012100108007b1225b0039e80c2005020005 0x1284404d6d04d6a05d6604d6505c6e05c6a05c6605c6204c5e04c5a04c5604c5204b4d04b4604b4504b4407a4d07a459e14a0994904946049416913a129361684a0384903848128460384104e7d04e7a05e7604e7505d7e04d7d04d6e04d6d04c5d04c5a0bc590bc5804c560ac550fc5404c5104b5d04b5a04b560cb550cb5404a5a09a5909a5804a5604a516824a12a460597e0597a05976059720496e0496a04966049620495e0495d0495c0495a0995909958049569f1559d1540495204951049501413a751361292e6812d0485a038590385804856038511681a038190381812816038119714c9613c963609a4709917c099709514c038700fb6c96360038609745f12c5b9545712c530fb5f0fb5b0fb570fb530fb4f0fb4b0fb470fb430aa5f0aa5b0aa570aa530aa4f0aa4b0aa470aa430c95f0c9570c94f0c9470c93f0c9370a92f0a9270385b038530384b038430f83e0383b038330f8320382b038230381b9b56f12d6b9856712d630ab6f0ab6b0ab670ab630ab5f0ab5b0ab570ab5309b4d0ca6f0ca670ca5f0ca570aa3f0aa370b96f0996b0b967099630b95f0995b0b957099530b94d9414c0992b0b92a0b9270c9260386b038630385b038530383b038330382b0381b0b81a0b8160381309a700997809970089648715c0d954630185701409a708017c0697806974049708615c0695403870620185601405e7e05e7d05d7d9257505d6d04d699156504d610bc7905c7105c6d0ac6505b7d0cb7505b6d0cb6509a7905a7109a6905a6109a4a0ba460597a0997909978059760597205971059700596609965089648415e0995a0d956099520993a0c9360992e0992d03869038610981a038196101809816550140381105d6f08d6b08d6705d6305c6f08c6b08c6705c630bc5f0bc5b0bc570bc5305b6f08b670cb5f0cb570bb4f0bb4708a6b05a6309a5b09a5309a4b09a4309a3b0896708966089650895f0495e0895b0695a089570695608953049520894f0b94e0894d0893b0793a08937079360892f0992e0892d0386b038630385b038530384b038430383b038230381b0881a03819038180881603813038110596c049680e964069600e95c069541d818540140597c09968059601d8185301404e7009a7008978099700596c0e95c7c1541d8185101409e7e09e7d8e57d04d797f57504d718d56d8c56505c7d0ac750bc690bc610cb7d0cb750cb6d0cb6509a7909a7109a6909a6109a4a0ba460597e0597d0597c0596e0896a09969089680596209961099600e95e0995a7b156099520993a0c9360992e0992d03879038710981a038191d81809816500140381108d6f08d6e08d6d08c6f06c6d08c6b04c6908c6706c6508c6304c6105c5f0ec5d08c5b08c5708c5505c5305b6f05b6d08b6705b6508b6305b5f08b5b08b5908b5705b530bb510eb4f0bb4b0eb470bb4308a6f07a6d08a6707a6505a5f0ca5d08a5708a550ca4f0ca470ba3f0ca370896b0896908963099610895b0895905953099510994b099430993b099330992b0386b0386903863038610385b038530384b038430383b038330382b0381309a7009978099708716c0e96406954168181281409a708017c0897806974059708516c08964038701681812814099608757404d688656405c7c8547405c6c04c688046404c6004e7a8967605d7e04d7a8857604d7204d6e04d6d0bc6904c6104c5d0ac5504b6d0cb6504b5d0cb5509a6904a6109a5904a5109a4a0ba468417e0997a0e976099720496a0996909968049660496204961049600495609955069540993a0c9360992e0992d03859038510981a038191681809816128140381106d6f04d6b06d6704d630bc6f0bc6b0bc670bc6304c5f06c5b06c5704c530cb6f0cb6704b5f06b570bb4f0bb4709a6b09a6306a5b04a5309a4b09a4309a3b0696f0596e0696b0696a069670896606963059620695706956069550694f0b94e0694d0693b0693a06937079360692f0992e0692d0386b038630385b038530384b038430383b038230381b0681a03819038180681603813038110d97c089740495c059580d954089501d8184f0140386009a708017c038701d8184e014 17 131071 7 127 11 2047 20 1048575
def cc_41_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xb53f4692861c3b58197000d97aafcc5998b00d4c528064f049d05341a641412e7e10fc01e8437966e04c4616c72d025a00aa29540290646300ff8007 0xc145f12c5bbf45712c530ab5f0cb5b0ab570cb530ab4f0cb4b0ab470cb4311a5f07a5b11a5707a5311a4f07a4b11a4707a4307a3b0aa3707a330385b038530384b038430383b038330382b03823de56f12d6bd956712d63d846a05c62d745a04c520ab6fd436b0ab67d13630ab5fce35b0ab5712b537034dca26fc826712a5fc5257c224dbe24c11a3f0aa37931323012a0386b038630385b0385303841038400383b038330382b0596c228185d01404e7e04e7d05d7a04d7905d7604d7105d66ba56505c6d0bc690ac6505c6105b6d0cb6509a6905a616f24a9b2460597e0597d0597c0597a059768d1750e974059720596e0596d0596c0596a099690996805966bc1650e9640596205961059600495e0695a06956049521913a781367312e6f12d03869038616601a03819038185c0160381109a708017c0697806974099700596c089640495c0695403870038180495c168181281405e7e04e7d04e7504e72ba57604d7504d6e04d6d04c5d0bc590ac5504c5104b5d0cb5509a5904a516e24a12a460597e0897a08976059720496e0496d0496c0496a049667e1650d964049620495e0495d0495c0495a099590995804956b91550d9540495204951049501813a771361292e6e12d03859038511681a0381903818128160381109e7cb217c0697806974ad1700595c089540494c069441287c1687003818b517c0697806974099700596c089640495c06954069241487ca70700381805d6004c600386009e7c04d6c05d6005c6c04c60b217cb5170a907ca60700386009a70069746c12c03870650185a0141286c168601486c03d6c1286c148601696c04d6d05d6904d6505d6105c6d04c6905c6504c6106b6d06b6507a6d07a65b216e09969b1162099616c13a99136b006e03869af06203861038600495405944ac12403818ac16c099601486ca5060ad27c09a708017c0596c049640495c05954ab1341487ca40700381803d6803e7c1297c14970a907c0687806874148701d8640585c088540484c068440596c089640495c069540692403818a3014038600496405954a513403818128141696ca31601286016a7ca7270a617c0697806974a41700596c089640495c0695403818a201404e7e04e7d05d7e05d7d05d6e04d6905d6204d610ac7d0bc790ac750bc710cb7d0cb75b727e09a79b627209a7109a706b24a98246b417eb317dae17c0697a0997906978069767f17506974aa17209971099700596e9216d0596c0896a089668c16508964059620495e8915d0495c0695a069567d15506954049521613a761367112e6b12da807e03879a107203871038706401a0381903818590160381104c5409a580495c6912c038581681812814 15 32767 6 63 11 2047 20 1048575
def cc_41_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8fa18dc78895884186c67de470b5637561c65e4e56215408508e491e4786440e3c5f3c013a8636902f9c2e06271c258621511a1d188616880aef065205c20017 0x4e7e04e7d05d7a04d7905d7604d7105d6612d6505c7a05c7205c6a0ec6805c6205c6006c5a06c5804c5204c5005b6d0bb690ab6505b617334d05a6d0ca65c424dc124c9b1323312a0386903861038410384004e7c05d7cdb170069301287c168700383005d6e04d6905d6204d6104b6a05b5a06b4e09b4a09b4606b4207a3d07a359a142db132069303212a1283e038391683203831038300383006c78db470c024c1287c168700384004e7e04e7d05d7e05d7d05d6e04d6905d6204d6106c7a06c78dd472dc47008c6a05c6206c5a04c520ab7d0bb790ab750bb717134d0ca7d0ca75c324dbf24cda1720f970981323112a1287e03879168720387103870038410384005d6f08d6b08d6908d6705d630ed6105c6f0ac6d08c6b08c6708c6505c630ac5f0ec5b0ac570ec5308b5f04b5e08b5b06b5a08b5706b5608b5304b5205b4f05b4e08b4b08b4a08b470ab4608b4305b4205a6f08a670ea5f0ea5711a4f0aa4708a3f07a3d08a3707a350386b038630385b038530384b038430383b0383903833038310382b06d6f06d6e04d6b06d6704d630dd620ac6f0dc6b0ac670dc6304c5f0ac5d06c5b06c5706c5504c5306b6f05b6e06b6b06b6a06b6708b6606b6305b6204b4f04b4e06b4b06b4a06b470ab4606b4304b420da6f0da6704a5f06a5710a4f0aa4706a3f06a3d06a3707a350386b038630385b038530384b038430383b0383903833038310382b06c680ec6006c5804c500ca4c038400ac6d0ac6508b6a04b5e06b5a06b5604b5205b4207a3d07a350a9420c92a038390383108d7a05d720dd6a04d6205c7e0ac7d0ac7505c720bc6a0ac660ac5d0ab760ab7504b6e0bb6ad636604b620bb5dd535c05b4e05b4d0ca5d0ca5c0ba4d0aa450ba3d0ca350a9420c92a0385103850038390383106c680ec6006c5804c500ca4c09960038600384005c6d0ac6505b6204b5e06b5a06b5604b5205b4207a3d07a350a9420c92a038390383105d7a05d720dd6a04d6205c7d05c7a05c760ac750ac740ac5d05b7e05b7d04b6e05b6ad336604b6205b5dd235c0ab4e05b4d0ca5d0ca5c05a3d0ca350a9420c92a0385103850038390383108c780dc7008c6805c600ca4c038400ac5d0ac5505b6e08b6a08b6605b6206b5a04b4207a3d07a350a9420c92a03839038310ed7a05d7206d6a04d620bc7a0ac7604c6e0ac6d0ac6504c620ac5d05b7e0bb7ad037605b720ab660ab650bb5dcf35c04b4e04b4d0ca5d0ca5c0ba3d0ca350a9420c92a038510385003839038310383006c78cd47007a4c09970038700384005c6d0ac6504b5e06b5a06b5604b5205b4e09b4a05b4605b4205a660ca4e0ca3e0c942038390383105d6d04d69cc56504d6105c7a05c7205c6acb46805c6205c600dc5a04c5205b7d0ab7505b6d0bb690ab6505b610cb4d05a7605a6607a4c0ca3e0c932038690386103841038400ec6806c6006c5804c5007a4c03840c957d04d790cd7504d7107c7a07c780cc7213c7008c6a05c620dc5a04c520ab7d0bb790ab750bb710ab6d0ab650cb4d05a7e05a6e0ca5607a4c0c9320387903871038410384008c7805c700dc5808c5007a4c038400ac5d0ac5505b6e08b6a08b6605b6206b4e09b4a09b4606b420ca6604a5e0ca4e04a3e0c942038390383105e7ec767a0ce7605e720ec7a05c7206c6a06c680cc62c646006c5a04c520ab6d0bb690ab650bb610ab5d0ab550cb4d0ca7604a6e04a5e07a4c0ca3e0c9320386903861038410384005b6c07b680eb6405b6005a6c07a6411b7c06b7806b7407b7007a7c07a740f97003870c456f12d6bc356712d630ac6f0cc6b0ac670cc630ac5f0cc5b0ac570cc5307b6f05b6e07b6b07b6a07b6708b6607b6305b6207b5f04b5e07b5b06b5a07b5706b5607b5304b5207b4b07b4a07a6e07a6607a5e07a5607a4e07a460386b038630385b038530384b038430383b0383903833038310382904d6e04d6d05c6a04c6905c6604c6105c5612c5505b5d0bb590ab5505b5105a5d07a5911a5505a5103859038511286c1686004d6e04d6d05c6e05c6d05c5e04c5905c5204c510ab6d0bb690ab650bb6111a6d07a6911a6507a61c01620f9601286e03869168620386103860 16 65535 6 63 11 2047 20 1048575
def cc_41_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xc847de4bef1037801bac2d84a6ba11482a9a53c58f6260cfe2a6ee0b681db400da006b04304a9457a9f864f01a68210a5464c1310297e14b80e57891f198ea1c3f6c003f 0x2eb70235a811acc05d620262c81ad640d6a20ab4d055a2826564132a20c93e0649900e164070a205e7e7fb3d0339d80bce40ac6d05e3482b194178c20ac5d0562a832dd8096dc04b5e065a70269a4134c20ca4e065210328d00b2fc0e97a074bb0165c8192dc1196d7f0b601a5a8132d206968034b30325940d2c80c96204cb0826580092bc0695a034ab0125481926a07934064970324b4070d20386101c0c80e0452e2680fa6c07dbe3ec5f0132e09513401c383f15bc25ad6fa567096b182b1bc158d60ac670563182b17c158b60ac5705629826d38194de0ca670652f83295c1549e0aa470651a82a5bc132d60a96704cb182a57c132b60a95704ca982a4d5282680992b0549380e1ac070c60385b01c2980e12c070860382b01c0d80e04c134e07217c034bc01a5d0092e0f015c034aa00e1c00bcfc05e7d02eb68135a5f0aca04d6102e3e82b1d4158d205c6102db6832d94134f205a7104d348169841549c09a4204d1d0468d80b2f40997904cbc0165d80b2e40597102cb8016598132ca08964770af0265681b2ac0995204c9d0464d81325c0992d01c3480e184070320381102e2f82316c118ae05c5302daf822d6c116ae05b53055a782ad2c1568e0ab4302d2f81e96c0f4ae07a4f03d2581e91c0f48607a3f03d1d81e8dc112b60595304ca582650c132760993303c9581e48c070b60385301c2580e10c070760383301c1580e08c0702605d6f046b582359c0bac605c6f0463582319c0b8c60ac5f0562d82b15c158a605b6f045b383ad7c1d6ae0ab4f055a38229ac0b4c609a5b04d2982692c1348609a3b044b3822598112ca0895f024af02256c0d2b408957034ab02254c092a408947054a30225141127a0893b03c9d0224dc0f26c089357b09a0224bc1325c0892d01c3580e18c070b60385301c2580e10c070760382301c0d80e064070260381102cb60125a01d2c806960074ae01a55013cfc09e7d7a2be8135e5d4aea04d710563c8171c4158da0ac65065be832dd4134f209a7104d348269841549c09a4204d1d0468d80b2fc0597d02cbe0165b8112d409969044b4016588132c209960074af026569d22ac0995204c9d0464d81325c0992d01c3c80e1c40703203811046b78235b811ada08c6f036368231ac098d208c670363282318c098c205c5f0462d82315c0b8a608b6f045b5816da40b6c605b6102daf82ad74116b608b57045aa816d4c1569e0eb4b055a383ad0c114de07a6d0453381e9940b4be08a570752783a91c2347e0aa37044b58225a4112c609961044ad8225640b2a60995104ca582650c132760993304c9580e1ac070d20386301c3080e16c070a60384b01c2180e0ec070660382b01c098269c0e42f808978034ba0165c1de2d808964026b43c15900b8f8ef47402e360131a0e48c804c6002ebf0135e9e2aec04d72026b70135b4098da0ac650562c813144096ba0cb5504d34812984134b204a51055270269081347411a36770bf0265e81d2ec09972024b50265a4132d004966024b1012584092c00495604caa81a550132741193604c970264b4070b20385101c0c80e0440dade04d6b036b381358c158de0ac6b0563382b18c098be06c5b0362b81314c1b6de0db67025af81ad5c1569e0ab4704d3582698c0d4b604a5304d2582690c134760696f02cb701a5ac0d2d406967044b301a58c0b2c406957034ab01a5540d28e0a946034a281a4ec0d2740693703c9b01a4bc1325c0692d01c3580e18c070b60385301c2580e10c070760382301c0d81a06807032038180340b00e04c070220d97c044ba0125700b2b00d954044a80269c0e42f80387002ebe0135e00dae812d70046b40175800d8f804c7002f3f3ad9e9d4cec05e7204eb70275b4158d204c610562e82b154196da0cb6504d34826984134b209a51055270269081347411a3606cbf0265e9d22ec09972024b70125b4092d80495e034ad0265640d2b00495204ca8826540132741193604c970264b4070d20386101c0c80e0440dade05d6e036b58235a80dace06d66036b18175880d8de04c6b0363381318c0d8be06c5e0362e82adbc1b6d60ab6706db181ad7c0d6b604b59025a9812d440969e0ab4d035a581ad1c0d68a04b4306d3783699c0d4be07a5d0352b81a9540949e06a470851f82a8dc132d609963034ad81a5640d2a609951034a581a524092860994104c9d8264cc132560386b01c3180e16c070b20385301c2880e12c070860383b01c1980e0ac0702605b6c075b401ed900b6c005a6c025ae036d600f6a804b5003d2a01edf00d6f006b7408db801e9f0132e0038700662c02b150096b811b5803daa012d400f4a80995801c2c3995bdcaad6e456771ab182b1bc198d60ac670663182b17c198b60ac570662981edbc0b6dc07b6b045b501ed9c0f6cc07b6302db101ed7c096bc07b5b035ad01ed5c0d6ac07b53025a901e9b80f4ac07a4603d1f0265ac132c60995b04ca982650c0f2760793903c9480e1ac070c60385b01c2980e12c070860383b01c1c80e0cc070620381302cbe0225d00b2d809968074b201658007030e156f096b5ae959c25ac60ac6f05e3582b19c178c60ac5f05e2d82b15c178a60cb6f065b3832d7c196ae0bb4f055a3826928132de0596e04cb58225a8132ce0896604cb1816588132be0495e04cad81a568132ae0695604ca9812548132760793a04c9b81e4d81325a0386b01c3180e16c070a60384b01c2180e0ec070360981a01c0c80e0601302c0381301c08ca95be50ad71756788ab182b1be1e8d60ac6786a3182b17e168b60ac5784a29c14dbe066cf0035f7e9ab846d3c1568e09a6b04d3182696c134a6f924e04d2199c908134763423a0111b3dc5bc0b2dc0996b7a8b53cc59de42cc0996302cb13b457c092bc0995b760ad3a055dce2ac09953024a90264ec3e274119377109b0264bdc025c6712d01c3580e18c070b60385301c2580e10c070760382301c0d80e0640702603811 17 131071 7 127 11 2047 21 2097151
def cc_41_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b0089c589c0880787c187c0864678f673d46ed46dc46dc067d858bd57064ce94ac841273f863569338729e729c02807244f192d18040d6b0d400c0501aa0006 0x8f13e0269c0e42f81487c0e43800f9f0252f8149708e03e01a1e00d0e8148700349205a9f2344e11917c034bc01a5d0392e004e7e0273e8175f80bafa05d6e026b481758809ac20ac7d05e3c82b1d4178e20cb7d065bac9c9f8134f32627204d388269c1f449c6b2421b91d00c8da482fd2317d8f8be01a5e8132f206978034bb3a85d40d2e91d17204cb88265c00b2dc0896a044b3016588092bc0695a034ab01254844274e41365d0971ac4b6360fc038798c03900e1c4070e00381901c0882e938174840ca3a0651b0165b80b2d40596602cb1012578092b404956024a902e5182528a0c93a0649b02e4b81725a0381901c0881e9280f48c0ca3e065190165b80b2d40596602cb1012578092b404956024a90325380f29407946064a10324b81925a0381901c08813160134b00495c350960171b80b8d405c6602e31013178098b404c5602629012d280969204b48025a081e9340f48b1314a04ca4812518092821293e350990d84a82524c0384901c208139f409cf405e760273a8175f809afa04d6e026b6813174098b40bc598b22c013158158aa0ac5402628812d74096b404b56065aac54d50094b409a5904d2c012958094a212a4e341210d48e82546c0597e02cbd0165d80b2e40496e024b5012598092c40495e024ae812570092b40995904cac01255a282ab12154024a9012544092a02013a7189b04a4b8d025a0485a01c2c80e160090ac0385101c0c80e0441d2d806968034b2012580092b80695402ebf02b5f415aea05d7205eb502b598158ec0ac750263702f1aa208cc04c6202e2f0171741769a0cb450552f02a9481349209a410651d0328d80b2fc0897a044bb0165c8092dc0a96a06cb30125881728c0a945690a202a4e81926c0b92e0549680e124070820381901c088269801d2d806968034b2012580092b80695401c300175f40baf405d76056ba8171f80b8fa04c6e02e35439198098c40ac5e02e2e816d341968a0aa5e055290269240b4820ca3a0651b0165f80b2f40597602cb90125b8152d40d966024b10165181528ad51440549d0324d81725c0a92d01c2480e104070320381106cbe0225e0112e80597002cb602259017af40ad76026b702b5b415aca04d6202e3f02f1ea188ec05c720563302b194098bc04c5d05da6832d14154bc0aa5204d24826904194740ca3602cbf02a5e81d2ec05972024b701a5a80d2cc0496205ca302a514252880a93a0649b02e4b81525a0384901c2080e0640702209a7006cbe0225e0112e80597002cb602259009ada04d6a026b302b5940b8fc04c7a8523b0131c8098dc04c6d0562f0131740969a0cb450552f02a9481349204a410651d0328d80b2fc0a97a074bb0165c8092dc0496a024b30125880928c0a945678a202a4e81926c0b92e0549680e124070820381901c088269c2102f806978034ba0265c00f2680387002eb501b174098b206c5502628816db4156ca05b5902da88265640b2a20c93e0649900e164070a205d6d026b4c1d59409ac205c7d0563a8171b4178d20ac6502e30816dd80b6cc0cb4e04d348169841949c0ca4202cbf0165e80b2ec0597202cb70165b40b2d80596a04cb48265a00b2cc11965830b20165880b2c205960024af0365681b2ac049520649a81e4d01925c0c92d01c3480e1840703203811034b60265a01d2c806960822be8135e419aea04d710563e82f1e4158ea0bc710563682b1940b6fc05b6e065ab0269e4134e20ca4e065210325f8232fa1397c03cbd0265e40f2f007976064ba81e5d0192e40997104cb80165b8112d40896602cb10125781b2b40d956024a90324b81925a0387901c3880e0640702209a70810be0225e0112e80997002ebf0135ea02aec04d720263682b194098ba0bc590562a813144096cc04b5604d2c8129441949c0ca4202cbf03a5e81d2ec05972024b70125a8092cc04962024af012574092b80495a04cac826560092ac11955084aa012548092a204950064970324b4070b20385101c0c80e0440b2f808974044ae0265601b2a808950 16 65535 6 63 11 2047 21 2097151
def cc_41_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xd9e36809ef69559c39b6346cde0f4eec3765a12f4717608b9045450a38d4e47070043683160a88f42470117980ba042d60130707c383e001a0a0b8305c002e0016020016 0x4d6f026b581359c09ac605c6f02e3581719c0b8c604c5f0262d81315c098a605b6f02db3812d7c096ae0fb4f07da381297c094ba04a5b0252d01295c094ac05a550252981693c0b49605a4702d218168ec0b46e0496f024b68125ac092d40496702cb3012594092c60494f024a581251c092860493d0249d8124dc0926a0492f024968124ac092540492702c930124967a2480492301c3580e18c070b60385301c2580e10c070760382b02c15016098070460381b01c0981317c098b604c5702629816d7c0b6b605b5702da9812d3c0969604b47025a181697c0b4ae04a4f0252383e8fc1f46e0495b024ab81254c0929604947024a18264fc132760993704c998264ac1324e0385b01c2980e12c070860383b01c1980e0ac0703603813026b78135b809ada04c6f0263681319c098ca04c630262f81316c098b204c5702629813144116de0ab6d045b5822da4116ce08b65045b182ed840b6be0fb5d045ad822d5c116aa05b53025a7812d2c0968e04b430453781e9b4114ce07a6502d2f82295c0949e04a470ad1f83e8dc0b2dc0896b034b482258c112c4099619e8b0016578112b60895902ca9816548132a20494b024a5012518092860993b04c998264ac070d60386901c3180e184070b60385301c2580e10c070760383301c1580e04c09ade04d6b026b381358c178de0bc6b05e3502f19c1d8cc0bc630262f813178098b604c5702629813148176de05b6e05db5822da8176ce08b6605db1816d88096be04b5b025ad012d5c096ac04b4f025a7012d34194de0ca670252f81295c1749e0ba4705d1f81e8f41746e07a3504cb582658c092b60495304ca5826524132860994104c9d8264e4132660693104c9580e1ac070c60385b01c2980e12c070860383b01c1c80e0cc070620382b01c098135bc09ad604d67026b182b1bc0b8dc0ac6b0463502b19c118cc0ac6302e3101316c098b404c570262b01314c156de0ab6b075b502ad9c156cc0ab63025af812d78096b604b57025a9812d480969e04b4e025a68469bc1d4ce04a5f0252b82a93c0f49a0aa4703d2282a8fc1546e0996b04cb181256c092a60994b034a482650c132820993b04c9c8264cc132620992b01c3580e18c070b6038530542700e12c07092038430542100e104070800383b01c1980e0ac0702604d6f026b581359c09ac60cc6f0663583319c198c604c5f0262d81315c098a607b6f02db701edac116d407b6703db301ed8c0b6c407b4f03da701ed2c1569407b4703da301ed0c1768407a6e03d33012978094ac07a4e03d230128f8132d609963024ad82652c132860793b0349c81e4a4070d60386301c2d80e14c070960384301c1d80e0e4070660383101c1480e04c098be04c5b0262b81314c1f6be0cb5b075ab832d4c0969e04b4b025a3812d0c0f4be0ea5b03d2b85694c0948e04a4303d1f8328ec0f46e0ca3304cad82654c092960494304c9d8264cc0f2560992301c2d80e14c070960384301c1d80e0cc070560382301c098135bc09ad604d67026b18371bc1b8d60dc6706e3181317c098b604c5702629836dbc1b6ce04b5f025ab83ed3c1f68e09a6a0252901a5bc0b2dc0696b034b501a59c112cc0696302cb101a53c1729c0694b034a501a51c1528c06943034a101a4ec0d2740693703c9b0124b4070d60386301c2d80e14c070960384301c1d80e06c0d0340381901c0c01a0580702603811026b78135ac09ace04d6307e3783b1ac1d8cf434630262f81316c098ae04c53a09b783ad9c096be04b570ada783ed1e7e4dc09a6b04d31cf8988094b604a5a0252b02692c1348609a3b024b78165b8092d60496a024b3cf0598092c604962024a7cec538092960494a024a3ce851809286049420249e8124ec09274049379c89b0124d6702680492f9b8970124b4070d60386301c2d80e14c070960384301c1d80e08c070360381901c0980e04409cfc04e7d02ebd0135e40baec04d7102eb304b5940b8da0bc69056328171840b6fc05b7602db7016db00b6cc0eb64025af01ad59c269c05a6d06532cbc8d5f82940386901c3080e0e41f2e0069600943e05a1c01f6f806b740943e05a1c009cfc04e7d02ebf0175f40badc04d6902eb1013584158fa0bc790563a82f1c6686fc0fb7c035bb01add00b6dc08b66025af01ad597469c0ca7d0653acb88d6662e40f9707d0a504a1f8070f21687201c3880e1c00707208c6f036368231ac098d208c670363282318c098c205c5f0462d82315c0b8a605b6f02db6822dac116d208b6702db2822d8c176c205b5f045ad822d64116ae05b5305da883ad3c176960eb4705da18229bc0f4da08a6703d3281697c194ba08a570452a83293c1948e0ba3f0651b80e1ac070d20386301c3080e16c070a60384b01c2180e0ec070660382b036b78175b80dad608d6a036b381b5980dac605d62036378131ac0d8ce04c6306db782edac1b6ce0bb63025af812d740d6b606b59035ab812d540d6a60bb51025a781ad2c0d69206b47025a182ed04194de0ca670352f81e9740d4ae06a55025278329340d48e06a4505d1f8328dc070d6038630342f00e16c070b2038530342900e144070a00384b01c2180e0ec070660382b02e3603b1a00f8c805c6003e3e01b1e00d8e819c7007cb800e1c25eade12d6b972b384b58c0f8de05c6e03e358231a80f8ce07c6603e318171880f8be04c5e03e2d81b1680f8ae06c5603e29813148196de0bb6b065b382ed8c196be0bb5b065ab82ed4c0f69607b4903d1f0324e8070d60386301c2d80e14c070960384901c2180e10407076038339aab784b5ae64ace12d6307e3782f1ac1f8ce0bc6307e2f82f16c1f8ae0bc5302db74c4d98096bd30356701a70329bc194ce0ca5f0652b82e93c1948f2d2357c8a500e1ac070c60385b01c2980e12c070860383901c158165b009cfc04e7d02ebd0135e40baec04d7102eb31c55940b8da0bc69056328171840b6da0cb6504d34816985f849c6f2421d11d0148d80b2fc0597a02cbb0165c80b2dc0596d02cb60165a8132d20996802cb34ac5941d2c80596202cb0816580092bc0695a034ab0125484a274e6136708971bc4b4070d20386101c0c80e044092b805e7e0273e8139d409ce471576026ba8135b809ada04c5d05e2c82b154098a204b5d065aa826964094a212a4e371210e48e82546c0597e044bd0225d80b2e40496e024b5012598092c40495e024ae812570092b40995904cac01255a522aa0d954024a9012544092a02413a7289b04a4b8dc25a0385901c2880e0640702209e7c910be01a5e00d2e91e1700943e05a1c24a4f806a780353a0269c00d2481487c8d0380279f2442f9251708e03e4641c0134e0069743689648449009ada05d69026b28175840b8da04c6902e328131840d6d206b6103d3681e996442dc09969900b1026585f627c6d1321c095010498070d203861 17 131071 7 127 11 2047 21 2097151
def cc_41_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x946fa314184305fca876b11c2316870587355990949b950a3932214a449240a44890f8b337cccca2a2f26cb60d2a860aa002a40896a5204ac7022190604ab310250292f05a94002d 0x5d6f026b581b59c09ac605c6f0463582319c0b8c604c5f0362d81b15c098a605b6f045b3812d7c0d6ae0fb4f07da38229ac0b4c606a5b0252982692c1348609a3b034b38225980d2ca06957034ab01a5540d29e0b94e034a581a5280d28e0a946034a181a5080d2760693a0349b81e4d80d25e0992e03496cf44b0070d60386301c2d80e14c070960384301c1d80e08c070360681a01c0c80e0600d02c0381301c0881b5bc0dadc06d6d036378131ac098d204c630263081717c0d8ba04c5b0362b81b154098a608b6f055b6822dac116d208b67045b2822d8c176c205b5f045ad822d5c0b6a604b4f035a581ad1c0968608a6f03d3682299c0f4ca05a5f0452b81293c0d48e13a3f07d1b8125ac092d208963024b082256c112b20595304ca881a52c092860993b04c998264ac070d60386901c3180e184070b60385301c2580e10c070760383301c1580e04c0dade04d6b036b381358c178de0bc6b05e3382f18c098be06c5b0362d01b15c0d8ac04c5305db7816db8176d608b6a05db3822d98176c605b62025af812d780d6ae04b53025a901ad3c0d69c06b4d0653783299c094be06a5705d2782e91c1747e07a3d05d1b81e8d4132d609963034ad81254c132960994904ca18265041327604939024998124c4132560386b01c3180e16c070a60384b01c2180e0ec070720383301c1880e0ac0702606c5f0262d81b15c098a60ab5f055ad82ad5c156a604b4f035a581ad1c0968607a5f03d2d81e95c0f4a604a4f0352581a91c0948606a3b03d1b81e8cc132b609953034a581250c132760993303c9581e48c070b60385301c2580e10c070760383301c1580e08c0702606d6f026b581b59c09ac60ac6f02e3702b1ac118d40ac670463302b18c0b8c404c5f0262f01b16c098a604c52055b782adac156ce0ab63025af81ad6c0d6b406b57035ab012d4c0d69e06b4e035a68369bc234ce04a5f0352b82a93c1549c07a4dad92602a91c0f48a0aa420551f82a8dc132d609963034ad81254c092960494904ca1812504132760993904c998264c4132560386b01c3180e16c070a60384b01c2480e10c070820383b01c1980e0ac0702606d6f026b581b59c09ac60cc6f0663583319c198c604c5f0362d81b15c098a607b6f02db701edac116d407b6703db301ed8c0b6c407b4f03da701ed2c1569407b4703da301ed0c1768406a560351f0265ac132c60495304ca582650c092760493903c9480e1ac070c60385b01c2980e12c070860383b01c1c80e0cc0706203813036b78135ac0dace04d6306e378371ac1b8ce0dc630262f81b16c0d8ae04c5306db7836d9c096be06b5707da783ed1c134d609a6a06d3302698c094bc04a530252902692c1348609a3b034b78365b80d2d60696a034b38365980d2c606962034a783e5380d2960694a034a383e5180d286069420349d81a4e80d26e10936024978124b80925a0386f01c3580e19c070c60385701c2980e13c070960384701c2180e0ec0706e0382f01c1181b5bc09ad606d67026b18371bc1b8d60dc6706e3181317c0d8b606c5702629836dbc1b6ce04b5f035ab83ed3c1f68e09a6b04d35036998134c604a5e025298129481349609a4304d1d81a1bc1b0dc0686b0343501a19c1b0cc068630343101a13c1f09c0684b0342501a11c1f08c068430342101a0ec0d074068370841b0120bc0905c0482d01c0e80e0700dade04d6b036b381358c1b8df6146b07e3383718c098be06c5b0362b81314c1b6de13b67025af81ad5c2b69e0fb4704d35d809aabe4cc09a630252f01294c094a409a4b04d218268ec1b2de0596e034b5d785a81b2cf5d166034b18165881f29f5c14e034a5bb05281f28f5a146034a1a085080d2762d13a0849bd644d80925e0492e0249680e1ac070c60385b01c2980e12c070860383b01c1180e06eb00340381901c0c55c058070260381102eb781b5b409ad606d67036b281358c098be04c5e0362d81b1680d8ae06c56026298131480b6de08b6b045b4822d9c0b6c60db61025af81ad6c0d6ae04b53045a7822d34116960bb49045a382ad141168608b4102d378369b4114ce08a650252f81a95c1149e07a4d0452381e9142747e13a3701c3580e1a4070c60386101c2d80e14c070960384901c2180e104070760383301c158231a8098bc06c5a0362b0131480d6b406b5602da081e9340f48a0896a024a900e1240708208e7a0473c0179c80bce00dd6d02e3f0371f41d8ea05c720563682f1840d8b406c5606dbb03add41d6db5436c045b0822d80096bc06b5a035ab012d480b69c05b4d0653683a8f42746a0897a024a900e1840707203831046350131780d8b406c560262903ada41b6c206b5a035ab016d341b4da0ea6503d2681e914112d40495201c2480e104238d407c620462d0171481b69a0aa4d05d2082256809264038410773f0379f411af408d78076b95495c011ad405d620363e8131e40d8ea04c7106e2e816df80b6fa05b6e075b4816d881b6c20ab5d05da881ad280d68c0ea7e09d3ed449f01d4ea0ea7206d3683a994194ba0896a024a100e1e4070e203851036b78135ac0dace04d63056378171b8158d608c6a05633823198158c605c620262f8131780d8b606c5a0362b81b158098a604c52055b782adac156ce0ab63025af81ad6c0d6b406b57035ab012d4c1b4de11a670252f81a95c1549e07a4d0552381e9141547e0aa3701c3580e18c070b60385301c2580e124070860384101c1d80e0cc0705606d6f026b581b59c09ac60bc6f05e3582f19c178c604c5f0362d81b1680d8ae06c560262982edbc0b6dc0bb6b045b502ed9c116cc0bb6302db1012d7c096bc06b5b035ad01ad5c0d6ac04b53025a90329bc194ce04a5f0352b82e93c1748e0ba3f03d1e82e8dc0f46a0386b01c3180e16c070a60384b01c2180e0ec070720383301c1880e0ac0dade04d6b036b381358c0f8de05c6e03e3581f1a80f8ce08c6603e318171880d8b606c5a065b7832dac196ce0cb63025af81ad6c0d6ae04b5303da781ed340f6960bb4903da382ad140f68607b410352b01e8f8070d60386301c2d80e14c070960384901c2180e104070760383309f3d0179c81fada0ac6d05e30816df81d6f40eb7602db9046db4236d807b6103db0012d780d6b406b56025a90369f80f4d806a5607d2303e8d8272f40495201c3080e0e40706205b6e045b5022d980b6c404b5e035ad01ad58096a40fa4e07cb5012548070720383109f3d0179c81fada05c7e0763d03b1d80b8e407c6d03e3603f186968c004c5e0362d01b158098a40ab6d05db083e9381f47c0f97a024a900e1840709203841025260169100b6be04b5b035ab812d4c0b69e04b4b035a3812d0c0b4be08a5b0452b81694c1f49f4924b07d23d2090c0947e06a3b0351b8128cc0b2be0895709ca784e51c0927e0693709c9783e49c070b60385301c2580e10c070760383301c1580e08c0703605d6202e378131ac0d8ce04c6304e2e816dbc116d608b6702db1812d3c0d69606b47025a18169bc114ce04a4f0352384e8fc1f46e0e95da38ae01253c0929c0694b034a381250c092840e93f0449d83a4dc112660892b0749380e1ac070c60384b01c2180e0ec070660382b01c0d80e04eaaad405d62036378131ac0d8ce04c639ba2e836dbea66d75036706db1d3cd769c6a204b4f035a581ad1c096860da6f09d33d349740949e06a47a611fd288de8c2d40494201c3580e18c070a20384b01c2180e0ec070660382b02e368171a80b8cc0ec6502db7012da8096cc04b62025ad012d581169c04b4a025a3012d080f47a07a3502cb7016588092b4049560349c8164c4070720383102ebe8175e80baec0ed7502e3f0171f4098dc04c6a026330131881d8bc05c5d02da684ed140b4fc05a72025350129981349205a4102cbf0125e80b2ec0497205caf012568152ac0495202ca70125340b2980494a024a48125200b28c04945a20a201250809282049400249e8124e81926c049350649a0364b80925a0384901c2080e0640702204d6a0262e8131540b6da0eb65055ae82ed64156aa0bb5102d3303a9582b47c0596e02cb101a5640b2a20494a024a300e164070a204d6d026b481359409ac205c7d0763a8171b42b8d20fc6502e30816dd80b6cc15b4e02d3f0169c8134d205a610252d0129580b2fc0497a02cbb0125c80b2dc0496d02cb60125a8092d20496802cb3012596842c804962024b08125801929c0494a08ca30125080926a0793406c970124b4070d20386101c0c80e0440b8be04c5b0262b81314c096be04b5b025ab812d4c0b4be05a5b02d2b81694c1f49e12a4b07d2384a90c0947e04a3b0251b8128cc0b2be05957094a784a51c0927e0493709c9783e49c070b60385301c2580e10c070760383301c1580e08c0703605d6e026378131ac098ce04c630262a816dbc0b6d605b6702db1812d3c0969604b47025a18169bc0b4ce04a4f0252384e8fc1f46e0496f024b58125a8092ce05966024b1812556802a80493f0249d8124dc092660492d0249581249c0924a0386b01c3180e12c070860383b01c1980e0ac0703603813 18 262143 7 127 11 2047 21 2097151
def cc_41_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xd5e4648cef06957429e1b4d43a48451f898c4742085db6ad335660733001930abc1b5355a90154800a2834a8da5401250a8d0b4640a1e28f534642d29910e2d42d88002d 0x175bc0bad605d6702eb18171ac0b8d405c6702e3301718c158be04c5e0562d81b168158ae06c56056298131480b6de05b6e02db5816d9c0b6c605b62055af82ad6c1b6b40ab57055ab02ad4c0b69e05b4e02da68169bc0b4ce11a5f06d2b82a93c1549c07a4dbf92602a91c0f48a0aa420551f8468f41546e0aa3502cb581658c132b60995304ca5822524132860994104c9d8264e4132660993104c9580e1ac070c60385b01c2980e12c070920384301c2080e0ec070660382b01c098175bc0bad605d6702eb18171bc0b8d605c6702e3183317c198b60cc570662981ed7c096bc07b5b035ad01ed5c0d6ac07b53025a901ed3c0f69c07b4b055a501ed1c0f68c07b4305da10169b80f4ac07a4602d1f0165ac132b60995304ca582650c0f2760793903c9480e1ac070c60385b01c2980e12c070860383b01c1c80e0cc070620381302eb78175ac0bace05d6302e378171ac0b8ce05c630762f83716c1b8ae0ec5302db7816d9c1d6be0db5707da783ed1c0b4c409a5a044af812578112b60695a044ab81a558112a604952044a782e538112960894a044a382a51811286089420449d81e4e81126e0793602c9680e1ac070c60385b01c2980e12c070860383b01c0d80e064070260381102eb78175ac0bace05d6302e378171ac0b8ce05c6307e2f83716c1b8af8245302db7816d9c276be0db570ada783ed1c0b4d605a6a02d3358c978134b609a539f12902692c1348609a3b02caf8125780b2b60595a02cabe045580b2a60495202ca7e005380b2960594a02ca3df85180b2860594202c9d8164e80b26f7d13602c97df04b80b25a0386b01c3180e16c070a60384b01c2180e0ec070460381b02c0d00e064070300581601c0980e044098de04c6d026358131a4098ce04c6502631813184098be04c5b0262c81315c098a604c51045b782adb4116d608b69045b3822d94116c60bb6102daf822d6c116ae05b53025a7812d2c0968e04b430453781e9b4114ce07a6502d2f82295c0949e04a47b691fda08dc0b2c405952024a500e1ac070d20386301c3080e16c070a60384b01c2180e0ec070660382b02eb48131b4098d204c6502630822d940b6b405b5603d3681e9940b2a40494a01c3480e1840bcfc05e7d026b68135a409aca04d6102e3f0171d80b8dc05c6c02e335e5190098bc05b7a075bc816dd80b6e205b66075b282ed241568a05a7d0753a8169b4274ca0ca4502cb90125680b0d40386901c34016198070c20384902e3701b1780b6d405b6605da48329140b2c40685e034290175b8098ba04c590262a8131440b6d405b66045ac81e9740f4aa05962024a500e164070a205d7e02ebb0135b80b8fa05c7a02e3b03b1d4178b20ac5502dbf016df4096dc04b6d025b6012da8096cc05b65bb9b2012d880b6b205b5802daadd8d501d69c05b4d0652a8168f42746a05972024b500e1640707203831026b78135ac09ace04d6305e3782f1ac178d40bc670763302f18c098be04c5e0262d81315c098a604c5205db7816db8176d608b6a05db3822d98176c605b62025af812d78096b604b5a025ab812d58096a604b520653783299c094be04a5705d2782e91c1747e07a3d05d1b81e8d4070d60386301c2d80e14c070960384301c1d80e0e4070660383101c1582b5bc0badc0ad6b046b502b59c11acc0ad6302eb10131bc098d604c670263181317c098ba04c5b0262c81315c098aa04c530262882adbc156d60eb6a055b382ad98156c604b4f025a7012d2c0968e04b43025a10469bc1d4ce0aa5f03d2e82a95c0f4aa04a4f0252382a8fc1546e0386b01c3180e16c070b20385301c2880e12c070860383b01c1980e0ac098da04c6902632813184156da0bb69055b282ed840b4ad6c23e02ca9012528070d20386105e2c047150176b17135404c9c0135b409ad204d65026b08171f80b8ec05c6e02e3601719ae48c804c5e02dbe83add40b6db7036907db2816d841969211b4502d3b01699ad647c05972024ad00e1a4070c20384903eb78175b80fad608d6a03eb381f5980fac605d62026378131ac098ce04c630262d813164196de0cb6b065b3832d8c0f6be0ab5d03dad81ed640f6ae07b5503da982ed440969e04b4b025a3812d0c0f4cc04a4e03d1f00e1ac070c60385b01c2c80e14c070a20384b01c2180e0ec0706611b7c03dbc022dd00f6e007a7c02e365b11901d4c805d7eb6abb0135b8178b20ac5502dbf03ade81d6ec05b72025b7012da8096cc04b6203dac81ed60236aa11b54b593f0129980f4a80fa4607d1b04e5c8092d40385901c1c80e0c40f8f808c7803e3a5a51c2cc28005b6e045b5022d980b6c404b5e025ad012d58096a40fa4e01c1c80e0c41b2d9664660262f02ad141f47c0596e02cb1012568092ac0994501c248175fad0aec04d6e02e3f03b1e81d8ec05c72026370131a8098cc04c6207e2cd9d1600f8aa07c5405dac82ad541f49c0fa3e07cb90125a81f2856514001c2c80e1240708204d6f026b581359c09ac605c660262f016dbc0b6d605b6702db1812d7c096b604b57025a98169bc0b4ce04a5f0252b84e8fc1f46e0495f024ad812568092ae04956024a98165168e2880593f02c9d8164dc0b2660592b02c9380e1ac070c60385b01c2980e0ec070660382b01c0d8160680b02c03813026b78135ac09ace04d6302e375e9198098bd7836f075b583ad9eea6c604b5f025ad812d5c096a774349b99a2dbc9bc1d4ce04a5f0252bdb8916d447f64237b18b1012568070d60386301c2d80e14c070920383b01c1980e0ac0bafc0dd7d076ba8175c80dad406d6606e3b03b1d4098dc06c6a036330131880b8bc05c5d075a684ed14114f408a76025370129881349209a4102cbf0225e8112ec0597205caf02a568152ac0b952044a7036534112980d94a034a481a5201d28c0d945094a20225080d282069400649d0324d80925c0492d01c2480e1041b0340381901c0c0360580702205d6f026b581b59c09ac605c6f0463582319c0b8c604c5f0362d81b15c098a605b6f045b3812d7c0d6ae0fb4f07da38169bc0b4dc09a6d0353582299c134ca05a6302d3102693c0d49609a470352181a8ec1346e0495f024af0265740d2b60695704caa81254c092a40994f044a582651c112860893b04c9b8164bc0b25a0492b0249502649c0924c059250249201a48c070d60386301c2d80e14c070960384301c1d80e0ac130540982601c1180e06c0702609d6d0263081717c098b606c5702629816d7c116b608b5702da9812d3c0d69606b47025a181697c114ae04a4f0352384e8fc1f46e0d96da00b601657c0b2bc0695b044ab81654c0b2a40d93f0349d8364dc0d2660692b06c9380e16c070a60384b01c2180e0ec070660382b01c0d8360681b02c03813 17 131071 7 127 11 2047 21 2097151
def cc_41_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a2ca2011820c1e7c171d05a54462ecd6c3f53ee53633472cd158e41484fc123a890d52a33838ce0032624ba9e2ea00b8052aa6ca50b28028931a208887618172cc36cc051140028 0x235e811aec04d6e076b683759409ac405c7e0463d0231d80b8e40dc6606e32813178098ba0db4d09da28169f80b4e406a6a03533026924134820496e034b501a598092c40b95e054ad02a558172a40694e06ca681a5301b29408949044a40365181d28b9f144034a10225040d2800c93a0649b0164b80b25a0384901c2080e0640702205d6e02eb1013164156ba0bb59055aa82ed44114cc15a3e02cb70165880b2b205951034a501a518070b20385102f3f0239e811cec05e7207e368371a41b8ca15c610762e837154116ec04b6e025af056d380b4fc05a7204d348269840d4b406a5606cb703a5b73a2d80696a044b481a5a00d2cc0d965034b2036588112c208960024af01a5680d2ac04952064a703a5282328c0c9420749a81e4d00b25c0592d01c3480e184070320381102eb78135b80dad604d63026b10171bc098d608c6a0363381b198098c606c5f0362f01b1740b6de08b6b045b3816d8c0d6be0ab5d035ad81ad640d6ae06b55035a982ed440969e06b4b035a3812d0c0b4de08a670352f81e9740d4ae06a550252781a91c2147e0fa37044b581658c0b2b605959034a98165440d29606949024a1826504132760993304c9580e1ac070c60385b01c2c80e14c070a20384b01c2180e0ec070660382b01c098175bc11ad608d6702eb18171bc118d608c6a046338231980b8c60bc5f05e2d82f15c178a605b6f02db7022d9c0b6c605b6205daf812d78176b606b5a05dab81ad58176a604b52045a7822d381169a05a6f0453383297c194ae0ba4f05d2382e8fc0f47a0ba3703d1a8225ac0b2c60995b04ca982652c132920994304ca08264ec0b2720593302c988264ac070d60386301c2d80e14c070960384301c1d80e0e4070660383101c1580e04c0bade08d6b046b381758c0b8de05c6e0463581718c0b8c40ac5f0262f02b16c0d8b40ac570362b02b14c098a405b6f045b5822da8116ce08b6602db182ad7c156b60ab57055a9822d3c1169c08b4d02d3782299c1d4be11a570552781e9341548e07a450551f82a8dc112d60596304cad82654c0b2960594904ca1816504132760993904c998264c4132560386b01c3180e16c070a60a84e01c2580e124070860a84201c2080e100070760383301c1580e04c0bade08d6b046b381758c0b8de08c6b0463381718c198be0cc5b0662b83314c0f6be04b5e03dad81ad680f6ae06b5603da9812d480f69e07b4e03da582ad280f68e07b4603da182ed080f4cc07a5603d2701e8f80b2c60995b04ca982652c132860593b02c9c81e4a4070d60386301c2d80e14c070960384301c1d80e0e4070660383101c098175bc11ad608d6702eb18171bc118d608c6702e3183b17f3c8b60fc5707629816dbc116ce0eb5fce1ab856d3c1f68e05a6e02d31816988134b76025aa312b02694c1349609a4304d1d83a57c092bc0895baf0ad03a55f362ac08953024a903e53f3429c0894b7a8a503e51f3228c08943478a10224ec5e27415937cc09b0164bc0b25c0592d01c3580e18c070b60385301c2580e10c070760382301c0d80e0640702603811026b78135b80dad606d6a036b38235980bac604d6202e378131ac118d406c670363301318c0b6de08b6b045b3816d8c0d6be06b5d035ad82ed640d6ae0ab55035a981ad440969e06b4b035a481ad1c096860eb4102d3782299c0d4be06a5d0352b81e9540949e0ea4d0352381a9142147e10a3701c3580e18c070b60385901c2980e144070960384901c2180e104070760383301c158175bc0badc08d6b046b502359c11acc05d6302eb10171bc118d608c6702e3182b17c0d8ba0ac5b0262c82b15c0d8aa0ac5302628816dbc116d608b6a045b3822d980b6c60ab4f055a582ad1c1568605a6f0453382a97c0f4ba0aa5703d2a83a93c2348e0aa3f0551b80e1ac070c60385b01c2c80e14c070a20384b01c2180e0ec070660382b02eb78235ac11ace05d6302e378231ac118d408c670463301718c178be0bc5b05e2b82f14c0b6de05b6e045b5822da8116ce08b6602db1816d88176be04b5e05dad81ad68176ae06b5605da9812d480b4de08a670652f83295c1749e0ba4705d1f81e8f41746e07a3501c3580e18c070b60385301c2580e10c070760383901c1980e0c40705605d6e046b50235980bac406c5d045b5022d98096a207a5d03d2a8165880d2940385901c288379f40dafa06d7c026b88135c0158fa0bc7104635023198098bc0ec5d06e2a8131481b6fb9337c035b881adc00b6dc08b6a045b3016d881b6ac0db55025a7012d34194fa0da3d09d1a8165880d2b40387101c1c80e0c40b8dc08c6a046330171880d8b408b6a045b3036d641d6a204b4d0752e8369540f49a07a4502cb101a568070920384106f3e81b5f40daf80dd71c8ab80175b811ad408d6602eb101b1f4098e20dc5e06e2e82adf4176e208b6a045b3012d78096ba04b4e06da4812d081d6820ca7d09d2e8369541d49a0da4502cb101a528070e20d85e01c2c836148070a20385003eb581f5a80b8de08c6b0463381718c0f8be06c5d03e2d8131640f8ae06c5503e298131440b6de08b6b045b3816d8c0f6be07b5d03dad82ed640f6ae0ab5503da981ed441969e0cb4b065a3832d0c0f4cc07a3e01c3580e18c070b60385901c2980e144070960384301c1d80e0cc0b8dc08c6a046330171881569a0bb49055a282ed04114cd8a23e02cb101a5680709203841036be0135c0238f80bc70c69be02edc00b6d808b6404c9c0379f40dafa06d7c06eb8e395c00badc08d6a046b30175880d8fa06c7c026388131c0236fa0cb7107dae836d641b6ab8c351075a6836d14114cc04a5e025276248f80b2c40694a01c3880e164070a206d7cc52b801b1f0098e004a5c07f3e8435f409ae20ac7d05e38846df4236f807b7103db8016db8116d408b6602db1012d781b6b40db56025a901e9f00b4dd8925607d2303e8d80b2c41395a01c3880e0e40706205b6e045b5022d980b6c404b5e035ad01ad58096a40fa4e01c1c80e0c413ada04c61055b683e8f8132da0595e02ca901a5280d28c0386107f3e8435f409ae207c7d03e3e03f1c70e8e005c6e046350231980b8c404c5e06e2d037158098a40ab7d05db883e9381f47c0596207cad03e50b0c2800387101c2480e106f8adb9646d0263081717c118b608c5702e29e54db7286c205b5f045ad822d5c0b6a60eb4fc91a5e40d1c1d6878f26d02d2f82295c1d49f8b247c411fe148dc0b2a55f14a01c3080e16c070a60384b01c2180e0ec070660382b0262e813168098ac0dc55025b5012d98096bc04b5a025ab012d480d69c05b4a02da3016d080f47a07a3502cb5016598092bc049520449c8124c40707203831026b68135a809acc0dd6502e3f0131e80b8ec04c72026370131b41b8bc04c5d025a684ed140b4f405a76025370129881349204a41024b70125a8092cc0496205caf016568152ac05952024a7012534092980494a02ca48165200928c05945c18a2012508092820494002c9d0324d81d25c0592d01c2480e1040b0340381901c0c0160580702204d6b026b501759c09acc05d6302e378171b8098d605c67026318171880b8be05c5e02e2e816dbc0b6d605b6702db181ad7c156ba06b5b035ac81ad5c0d6aa06b5305da8812d3c1f69a06b4b035a381ad140968605a6f02d3381a97c0f4ba06a570352a81293c2149a06a47035228428fc1f46e0596b02cb50165980b2c60495e034ad81a5640d2a60695204ca8cf45400929c0694b034a481250c092840994104c9d8264cc132560386b01c3180e16c070b20385301c2880e12c070860383b01c1980e0ac0702605d6f02eb581759c0bac605c6f02e370171ac0b8ce05c6302e3102f17c178b60bc5a05e2b837158178a605b6f02db5816da80b6ce05b6605daf812d78176b606b5a05dab81ad58176a604b5202da7816d380b69a05a6f02d3383297c194ae0ba4f05d2682e91c1948a0ba3f03d1e82e8dc0f46a0596b02cb182656c132a60994b04ca482650c132820993b04c9c8264cc112620992b01c3580e18c070b60385301c2580e10c070760383901c1980e0c4070560381302e2f81716c0b8ae05c5302daf816d6c0b6ae05b53055a782ad2c1568e0ab4302d2f81696c0b4ae05a5303d2781e92c0f48e07a4302d1d8168dc0b4660595b02ca982652c132860993b04c9981e4ac0f2460385b01c2980e12c070860383b01c1980e0ac0704603813 18 262143 7 127 11 2047 21 2097151
def cc_41_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0cfd468260872d068dd1c6a0a320719008c8045a162d01168088c543229d784e90572c3b9601c310e1806e84b04e1467886b9361a946d478562e9b14068706016440016 0x98be06c5b0362b81314c096be06b5b025a9822d3c1169608b47045a181257c0d2b606957024a982253c1129608947044a182a4fc152760a9370549980e16c070a60384b01c2180e0ec070660381b01c0981b17c098b606c570262982ad7c156b60ab57055a9812d3c0d69604b4303d1f02657c132b60995704ca981253c0d29606947024a18264fc132760993704c9980e16c070a60384b01c2180e0ec070660381b01c0981b5bc0badc06d6b046b501b5a77cad006d67036b301b58c0bac406d6102eb001b1bc098d606c670263181b17c0d8bc06c5d055b782adac156ce0ab63035af81ad78156ba04b4f035a5812d0c0d4bc07a3e06cb78365ac1b2ce0d963034af81a5780d2b606959034ab81a54c0d2a409951de8a801253c0d29606947024a182a4fc152760a9370549980e1ac070c60685e01c2d80e164070a60685201c2880e140070960384301c1d80e0cc070360381302e3e01b1e00f8e810c700463404f1800fafc0ed7a03ebb04f5c809adc04d6d026b60135a809acc07d6503eb20131b4158ca05b7e025bd6ecdd8096e404b6e025b681ed78096ba06b5c055a701e9780f49c0f95d03cac81e5541f2a20f9390249880e164070a20383901c188171b00b8c005c7006e2c01f1500f8f9b7470db0be03e5c0070e005c70da22c01f150176b00ab5403d2c0469501f2b1b315401c2c02b1740d8aa07b5d035aa8169b80b4c406a560352a8264a40d243b956fdc2b5ed559f64ac607c6f02e3701f1ac0f8ce07c6302e3101f17c0f8b7b145a03e2b81f1580f8a60ab6f055b582ad9c156c60ab5f055ad82ad5c156a607a6f03d3581e99c0f4c607a5f03d2d81e95c0f4a60f96f07cb583e59c1f2c60f95f07cad83e55c1f2a60794f03ca581e5240f28e0794307ca082a4fc152760a9370549981e4bc0f2560792703c9180e1ac070c60385b01c2980e12c070860383b01c1980e0ac070460381b01c098269a00b2d809968074b2016580094a00496c034b2012570132b00d954024a80269c35a2f806978034ba0265c0092b80695401c38033160158a807b5404d2c012570132b1ab154024a800e1635eadfae56bd62b3ea958c158de0cc6b0563383318c158be0cc5b0562b83314c1f69c09a6b04d35618998134c76525e04d2d82694c134a409a4b04d2502a918132de0596e04cb58225a8132ce0896604cb1816588132be0495e04cad81a568132ae0695604ca98125480f25e0792e03c9680e1ac070c60385b01c2980e12c070860382901c1180e084070360381901c0980e047a6adfd256be72b3f2558c0f8de05c6ee3235f151a80f8cfc3466e0a318171880f8be04c5ee022defd1680f8afbc456dd229813148156de0cb6b055b3832d8c156be0cb5b055ab832d4f6049db023ed08b783e5af0a2ce0f963b20af83e56e942ae0f95307ca781e52c3e2920794707ca1ea45041927e0a93b0549b8324cc070d60386301c2d80e14c070960384901c2180e104070760383301c0d80e04c09ade04d6d02eb58175a40bace04d6502eb18175840b8be05c5e0262d81715c098a605c52035b782adb40d6d606b69035b381ad940d6c60bb6102daf816d6c0b6ae05b53025a781ad2c0d68e04b430353781e9b40d4ce06a6502d2f81695c0949e06a470851f8428dc092c40595a024a101a1b8070d60386901c3181a188070c20386001c2d80e14c070960384301c1d80e0cc0705605d6f02eb581759c0bac605c6f02e370171ac0b8ce05c6302e3102f17c178b60bc5a05e2b837158178a605b6f02db7016dac0b6d405b6702db3016d8c0b6c40bb5f025af02ed6c0d6b40bb57035ab02ed4c096a405a6f02d3383297c194ae0ba4f05d2382e8fc0f47a0ba3703d1a80e1ac070c60385b01c2980e12c070860383b01c1c80e0cc070620382b02eb78175b40bad605d6902eb38175940bac605d610563781b1b4158d604c690563381b194158c604c6102e2f81716c0b8ae05c5302daf816d780b6b605b5702da9816d481569e0ab4b06da502ad1c1568c0ab430553781e9b4154ce07a6502d2f81695c2349e0da470551f82a8dc070d60386901c3180e184070b60385301c2580e10c070760383301c158175ac0bad207c6f0363681f1ac098d207c670363281f18c098c205c5f02e2d81715c0b8a607b6f055b681edac0f6d207b6703db281ed8c176c205b5f02dad816d5c0b6a60cb4f065a5832d1c1968605a5e03d2301e8f8070d60386901c3180e184070b60385301c2580e10c070760383302f3f0135a421aca0bc6905632816df80b6f405b7602db901eda40f6d011b6508db2012d781b6b40db56025a90169f80f4c80da5607d2303e8d80b2f41395201c3480e0e40706205b6e02db5016d980b6c404b5e035ad01ad58096a40fa4e02cb503e548070720383102f3f0135a421aca05c7e02e3d0171d80b8e40fc69d123401f1940f8c804c5e06e2d037158098a40bb69055b283e9381f47c0597a07ca900e1a4070920384102eb70171bc0b8d605c6702e318131674e8aa05b6f02db5816d9c0b6c7a6359d29aa84ad3c1b6960db47095a18169bc0b4cfa42550952783691f4647fa123702cb54fc508070d60386301c2c80e12c070860383b01c1980e0ac118d408c6602db7016d88096bc06b5a035ab012d480969c08b4a045a3012d080f47a07a3502cb70165880d2b40695602c9c8164c40707203831 17 131071 7 127 11 2047 21 2097151
def cc_41_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xce29dc756df096d84b6c05aa1ad5016609a6d8cb8fe5b0318aa80d740209f120f28c6d18b620db100d10f65862b6ed5708a9054b529e6e8c85647b920c60ba9839480039 0x171bc0b8d605c6702e3181717c0b8ba05c5b02e2bf7d1540b8a605b6f02db6816dac0b6ce0cb6502db1816d7c0b6ba05b5b02dad016d5c0b6ac0ab5502da9832d3c176960cb4705da18169bc0b4da05a6b02d3501699c0b4cc07a6502d3181697c0b4ba05a5b02d2d01695c0b4ac07a55e212a01694c0f49e07a4b03d2381e90c0b2de0596b02cb381658c0b2be0595b07cac81655c0b2a605951b58a783652c1b28e1594305c9f8324ec1926e0b93303c9781e4ac0f24e0792301c3580e18c070b60385301c2580e10c070760383301c1580e08c0703603813036b78175b80fad606d6703eb18175880d8de04c6b0363381318c196de0bb6b065b382ed8c0f6be07b5e055ae81ad6c0d6ae07b5503da981ed480969e0cb4d035a581ad1c1968a04b4303d3781e9ac0f4d407a670753301e98c0f4be04a5e03d2e8129700d4b606a5703d2a81294c094a404a4f0252701e9340d49606a4703d2281290c094840d96f0acb5e2459c1b2c60795f034ad81e5640d2ae0795307ca881253c0d29606947024a182e4fc192760c93705c9981e4bc0f2560792703c9180e1ac070c60385b01c2980e12c070860383b01c1980e0ac070460381b01c098165b0132d00e96402cb0012570132b00d954024a80269c3b42f806978034ba0265c0070e00bc5807e2a01ed50134b00495c04cac760550092a003858ee2b7f6d5afb2acfd756307e3782f1ac1f8ce0bc6307e2f82f16c1f8ae0bc5304d3582698c134b609a5305d2702690c134840996f02cb70265ac112d409967044b302658c0b2c40995f024af02656c0d2b409957034ab02654c092a40792f03c9701e4b4070d60386301c2d80e14c070960384301c1180e06c070320381301c08fa55bfd0ad7e6567f22b18471bc178d611c6705e3184717c178b611c5705e29846dbc0b6dc07b6bf19b5046d9fc46cc07b6302db1046d7c096bc07b5bf09ad046d5fc06ac07b53025a97789bbba4adb0246d811b68c5bc2b2d7881670acb1da857c2b2b74c1570aca982e53c232961194705ca181e4fc23277d613908c9b81e4cc262623b12901c3580e18c070b60385301c2580e10c070760383901c1980e0c4070360381302dae0139f809cfa05d7a026bc8175d809ae205d66086b28171f80b8f405c7602e390171b80b8da05c6c02e357511a41d8d005c6603e3281f1900b8c405c6102e300131780d8b406c5602629016db4176d20ab6502db0ee493b7247c0f96902cb08945275e2820386901c3080e1240708205e7e0273e8139d409ce410d76026ba8135b809ada05c7e0463d7211e4118f008c7602e3904f1c40b8e004c6e02635013198098c404c5e0262e813170098b413c5906e2c0131580f8aa07c5402629013144098a004b5d05dac82ad54096a3b824edc11f03e564092a224149d70a080e164070a20384901c2081ad736e4b804d69026b0816db8096d404b6602db1012d780b6b405b56025a901ad3b6e49c0993904c9880e0e40706205b5e045ad022d580b6a404b4e035a501ad1809685b613edb09700e0e40706204e7e0273e8175f80bafa05d6e026b481758809ac210c7e03e3e81f1f00d8f410c790363c01b1d80f8ea06c74086397451c7a08e005c6e046350231980b8c404c5e0362d01b158098a40ab7d05dbc82add4176e3b524eda91f0425fb9e2f80f979084b903e5c41f2e022149d60a08421f8070f21087201c3880e1c00709203841025ae6d09700f47805b6e02db5016d980b6c404b5e025ad012d58096a404b4eda1277308f8132720993101c1c80e0c40b6dc05b6a02db3016d88096bc04b5a025ab012d4b6627db312e01c1c80e0c409cfa04e7a02f3b0139d40bafc04d7d026b70135b40b8fc05c7ae3a3c83b1e00b8ec05c7202e388171c0098dc04c6a02633013188098bc04c5d0262e01316b9a8b3cb4580262b01f1540f8a804c5202628813140096ba04b5a05dac832d60096ac0ab55055aa012d44094ac07a54d91276c88f8092b40f95907cac01255b942a804951100a4ea8504090b40385901c2c012158070a20384901c208135b00fac807b6402dae0135b00fac80ac6402dae01e99390cf3c767102ebf01f5f40faf807d7603eba81f5d00bae407d6e09eb501f5981dac40ac7d0563a81edd80f6ea04b6e085b5042d98096c405b5e02dae816d700b69c07a5e03d2703e5740f2b20795507ca883e4e41f2620385901c2880e0e40706205d6f046b58235a411ace05d63076b08171bc158da08c670463281718c158be0cc5b0562b83314c0f6ce07b6603db2822d7c096bc08b5b035ad022d5c0d6ac08b53025a9016d3c0b69c0596f044b582259c0b2c60e95f074ad83a55c1d2a60c94f054a582a51c192860893f0449d8264e41126e089330449880e1ac070c60385b01c2980e12c070860383b01c1c80e0cc070620381b01c0981f17c0f6be07b5b03dab81ed4c0b69e08b4b045a3816d0c0b4be05a4f0452581690c1547e0aa3b0551b82a8cc0f2be0795b03cab81e54c0b29e0894b044a381650c1d27e0e93b0749b83a4cc1525e0a92b0549382a48c070b60385301c2580e10c070760383301c1580e08c070360381303eb781f5b811ada07c6f0363681f1ac098d207c670363281f18c098c205c5f0462d82315c0b8a607b6f03db702adb40b6be08b5b02da982ad3c156960ab47055a181e9bb884d80796f03cb581e5a40f2ce0796304cb081657c112b60895702ca983a53c1d2960e947074a182a4fc152760a9370549980e1ac070d20386301c3080e16c070a60384b01c2180e0ec070660381b01c0984f5a40bac205c6d05632816db40f6ca05a6e02d36816968214ac0f92902c9084f9e40bce205d7e02ebe8175f00baf405d7603eba81f5d00fadc0dd6a03eb304f5880b8fa0ac7502dbf016df4096dc05b6a085b3012d880f6bc05b5d045ae02ad380f4bdc225c03d2703e5740f2b20795507ca883e4e40b2620385901c2880e0e40706207d7e09ebd01f5d81bae404d6e03eb681f5b00dacc07d65036b2013588158da0ac6502dbf042de8276ec05b7203db301ed94096bc04b5d025ae012d380f4bdb125c03d2703e5740f2b20795507ca883e4e41f2620385901c2880e0e40706206d6f026b581b59c09ac60ac6f0663582b19c198c604c5f0562e81b15c0d8aa04c53035b7816db80d6d606b6a035b3822d980d6c605b62035ab81ad580d6aa04b4f025a76c49381b2de0d96b06cb383658c092be0695b034ab81254c1929e0a94b054a383250c0d27e0693b04c9c81a4dc0d2660693101c3580e18c070b60385301c2580e10c070760383901c1980e0c40703603813 17 131071 7 127 11 2047 21 2097151
def cc_41_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xbeadadbbeafaeaa533a18fa693a9667e4a1f8ea7e19c28306df1b574cf5b4bd666d97c3b54b4d441d4bca913383cb04db2f30ebcbc8e286d89a8e1f6e85fbc106f024ba01cec000e 0x1b5bc1bad606d6706eb18131bc098d604c670263181317c218bc04c5d055b7832dac196d40ab67075b3032d8c096be04b5e025ae812d3c096960bb49025a1812d040948c0d96f074b583a59c1b2c60f95f034ad81a55c1f2a60494f024a581251c092860c93f0549d82a4dc192660386b01c31842178070b6038530842900e12c070860383b01c1980e06c0702604d6f026b581359c09ac60bc6f05e3582f1a8178ce0ec6605e3181317c098bc04c5d0262b82f154098a604c5205db7816db8176d608b6a05db3822d98176c605b62025ab812d58176aa04b4f025a7012d34094ac1296f074b583a59c272c60495f024ad81255c092a60b94f05ca582e51c172860b93f05c9d8264e41726e0b93304c9880e1ac070c60385b01c2980e12c070860383b01c1c80e0cc070620381b01c0982b5bc0badc0ad6b046b502b59c11acc0ad6302eb10131bc098d604c670263181317c098ba0ab6f055b5832da8156ce0ab66055b1812d7c096bc04b5d025a7812d380969604b43025a103e5bc1d2d60e96707cb182a57c152b609959054ab82a54c132a20494f024a581251c092860a93f0549d82a4dc152660386b01c3180e16c070b20385301c2880e12c070860383b01c1980e06c0702604d6f026b581359c09ac60fc6f0663583b19c198c604c5f0262d81315c098a609a6b04d3503a998134c604a5e025298129481349609a4304cb78165b8132d60896a04cb3822598132c60596204ca782e538132960994a04ca382a5181328609942024978124b80925a0386b01c3180e16c070a60384b01c2180e08c070360381901c0980e04409ade04d6b026b381358c098de05c6e026358131a8098cfff46602631813188276de0cb6b075b3832d8c096be04b5d025ad812d5ffc6aa04b53025a7812d3409697fd349025a3ff0d140968604b410252b012918252de0e96b074b384e58c092be0495b024ab81254c0929e0494bfd8a481251c09286049410649fc004ec2526e0c93301c3580e18c070b60385301c2580e124070860384101c1d80e0cc070360381302eb781b5b40dace06d65026b181b19c0d8cc06c650262f8131780b6de08b6b045b4822d9c0b6c60cb61025af81ad6c0d6ae04b53045a7822d34116960bb49045a382ad141168608b4102cb78225ac112ce05963024af81a56c0d2ae04953044a782252c1329208947044a18225041927eff13b6389b8324cc070d60386301c2d80e14c070960384901c2180e104070760383301c0d80e04c118be05c5b0462b81714c0d6be04b5b035ab812d4c0b69e04b4b025a182a57c152b60a957054a981653c112960894702ca18124fc0d276069370249980e16c070a60384b01c2180e0ec070660381b01c0981717c098b604c5302daf822d6c116ae05b53025a781ad2c0d68e04b4302caf82256c112ae05953024a781a52c0d28e0494305c9f82e4ec1726e0b93301c2d80e14c070960384301c1d80e0cc070360381302e2f81316c098a605b5f045ad822d5c0b6a604b4f035a581ad1c096860595f044ad82255c0b2a60494f034a581a51c092860993f04c9d8264dc132660385b01c2980e12c070860383b01c1980e06c0702606d6f036b70235b40d8de06c6e0363681717c098b604c53035b781adb8156dbf836c035b581ada40d6ce06b65035b181ad88176c3f736002daf822d6c116ae05b53025a781ad2c0d68e04b430353701a5bc0d2dc0696b034b481a59c0d2c60696204cb0fd85800b2be0895b044ab81654c0929e0694b034a381250c1927e0c93b0649b8324cc0d0dc0386b01c3480e18c0d0c40386101c3000e16c070a60384b01c2180e0ec070660381b01c098171b8118d408c6602e310131780b6dc0cb6902db1032d84156ba06b5a035ab02ad540b69a06b4902da281ad04114cc0ca640252f0129381947c0994904ca083249407092038410673f0339f419afc06d7d036be0235e819af208d78046bb01b5d40dae80ed72066b8fd15c00badc08d6a046b30175880d8fa04c790363a8131c40b6fc05b7d02db7032da40b6c40cb61055ae82ed64156aa0bb51055a681ad280d68c0ab4506da20329f80f4f808a66065320129780949c0ca3e074bc8565c4192b20f9510649280e1e4070e20385901c2881b5bc09ad606d67026b182b1bc0b8dc0ac6b0463502b19c118cc0ac6302e3101317c098bc0ab6f055b702adac156ce0ab63065b101ad6c0d6b406b57035ab012d4c0d68e06b46035a282a918094880aa3e06cb783e5ac1f2ce0d963024af81a56c0d2ae04953054a782a52c132920a947054a18265041527e0a93b0549b82a4cc070d60386301c2d80e14c070960384901c2180e104070760383301c0d80e04c0dade04d6b036b381358c178de0dc6e05e3582f19c178c60bc620262f82f1740d8b606c5a0362b81b158178aa0bb6f02db702edac116d40bb67045b302ed8c0b6c404b5f025af02ed740d69e06b4e035a68365bc2b2d78c16706cb181257c0d2b606957024a982e53c172960b94705ca182e4fc172760993905c9b82e4cc132620386b01c3180e16c070a60384b01c2180e0ec070720383301c1880e06c0702606d6f066b581b59c19ac604c6f0263581319c098c604c5f0662f013174156de0cb6b055b3832d8c0d6b60bb59035ab832d4c176a204b47025a301ad14194cc04a5e025230328f81b2de0e96b074b383658c192be0695b034ab83254c0929e0494b024a381250c1927e0a93b0549b8324cc1924a0386b01c3180e16c070a60384b01c2180e0ec070660381b01c0981b5bc0dad606d67036b181b1bc0d8d606c670363181b17c0d8bc0ab6f065b5832da8156ce0db66065b1812d7c096bc04b5d035a781ad380d69606b49035a181ad08176820ca660352f0129381947c0d96f06cb583659c1b2c60695f034ad81a55c0d2a60694f034a581a51c0d2860c93f0549d82a4dc192660c92501c3580e18c0d0bc0385b01c2981a148070960384301c1d80e0cc070360381302e378171b8098d604c690363381f18c0b8c404c610263001717c0b8bc07c5b03e2c81b15c0b8a605c5203e2881adbc0f6dc04b6b025b481ad9c096c607b62025b0816d7c096b606b57025a981e9bc0f4d607a6903d3381e98c194c205a5f0652e82296c114ae0ca5502d2981e93c0d49606a4703d218128fc1947a06a3b0351b8328d4094660796f03cb581e59c0f2c60595f044ad82255c0b2a60794f034a581a51c0f2860493f0349d81a4dc092660c92f0649583249c192460386b01c3180e16c070a60384b01c2180e0ec070660382b01c1180e06c0702606e7e06f3d01b9d81bce405d7e06ebb01b5b813ad804c59065b681ada40d6ca0cb61065ac832d541969a06b4503d3b0129b80949c07a3e06cb901a5a80d2d00694a0649900e1a4070c2038590373f0379e80dcec0de720663681b1a40d8ca0cc610662e81b1540f6ec04b6e025af01ed381b4fc0da720353501a9a40d4d006a660353201a9680d4ac0ca4e0652101e8d00b2fc0d97a06cbb0165c81929c0c94a064a30325080f26a049340349701a4b4070d20386101c0c80e0440dade04d6b036b381358c1b8de0cc6b07e3383318c098be06c5b0362b81314c1f69c0da6e04d3582698c134c406a5b0352d01a9581949c09a4b04d21826908132de0596e04cb58225a8132ce0896604cb18165881329e0b94e04ca58265281328e0a94604ca18265081326a049340349781a4b80d25a0386b01c3180e16c070a60384b01c2180e08c070360381901c0980e0440dade05d6e06eb5fe55a80dacff556606eb18175880d8de04c6b0363381318c1b6de0cb6bf99b3832d8c196bff235d035adf84d640d6afbc355065a9fc4d440969ff034d035a581ad1fde68a04b43f71330129780949ddd23e06cb7e705af162ce0d963f68af81a56c5a2b206957f60a9fac5440929e0694b034a381250c1927efd13b6289b8324cc0c24a0386b01c3180e16c070b20385301c2880e12c070860383b01c1980e06c0702604e7e0273e8175e809af205d76026b881759821aca05c6d05e3482b1940b8c205b7e02dbd016dd80b6e405b6e02db6816db00b6d407b6903db4016d98236ca0eb6402db1016d840b6c004b5e035ad01ad58096a405a7e02d370169b00d4adb9246dc91b03e5a40b2c3dc1390c8988fc4a4070d20386101c1c80e0c40bcfc04e7d0273a8139c821aec04d75026b70135b4098ba0bc590562a8131440b6fc08b7a045bb016dc8096dc04b6a025b3012d88096bc04b5d025ae012d680f6b207b58025ab046d541b6a804b52025a8812d400b4fc04a660252b01e9537048db823607cac812547b6272181311f09480e164070a20383901c18816978114b408a5602d290129380d49406a46025210165780d28db6136db09300e0a40704204e7e0273e8175f80bafa05d6e026b481758809ac20ac7d05e3c82b1d4178e210b7e08dbe846df00d6f407b79035bc01add8216ea06b74085b901edc40f6e005b6e045b5022d980b6c404b5e035ad01ad58096a410a7e03d3e0169b80d4adb5246da91b0425fbce2f80f979084b903e5c42b2e1d91390b0988f44a4210fc038790843900e1c4070e00383901c188169b80b4d405a6602d31012978094b404a56025290165b8092adb3136d989300e0a40704204e7d0273d0179d809cea05d7e026be8135b809ada04c5d0262d02f164178b004c560562a847150098a205b7e02dbd016dd80b6e404b6e025b5012d98096c404b5e025ae812d70096b407b5903dac012d58236aa11b54025a9012d44096a005a7e025330129580f4a9b2246d911b0125681f2b215958024ab794550092a3d71390a0988f04a4090b40385901c2c012158070a20383901c188175bc11ad608d6702eb18171bc178da08c670463281718c178be0bc5b05e2b82f14c0f6ce08b6603db281ed7c096bc07b5b035ad01ed5c0d6ac07b53025a901ed3c1769c07b4d02d3701e9580f46c0596f044b582259c0b2c60e95f074ad83a55c1d2a60b94f05ca582e51c172860793f03c9d8264e40f26e0793303c9880e1ac070c60385b01c2980e12c070860383b01c1c80e0cc070620381b01c0981f5bc0fadc07d6d0463781b1b4118d604c690463381b194118c604c6102e2f82316c118ae05c5302db7816db40b6be08b5b045ac816d4c176a20eb4f05da583ad1c1768608a6ee21360169781d48c0896f044b58225a4112ce0896304cb081657c112b60895702ca983a53c1d2960e947074a182e4fc232761193705c9980e1ac070d20386301c3080e16c070a60384b01c2180e0ec070660381b01c0981b5bc09ad606d67026b182f1bc178d60bc6705e3181317c178ba06c570362a81314c0d6de05b6e035b581ada80d6ce08b66035b1816d880d6ae06b56035aa81ad3c1769c06b4d0351b0365bc1b2d60d96706cb181257c0d2b606957024a982e53c172960b94705ca181a4fc0d276099390349b81a4cc0d2620386b01c3180e16c070a60384b01c2180e0ec070720383301c1880e06c0702606d6f02eb701b5ac11ad406d67036b301b58c0bac406c6f0263581b19c098c606c5f0362f01b1741b6de0bb6b06db382ed8c096be04b5d025a781ad2c0d69204b4305da08365bc1b2d60d96706cb181a57c0d2b606959034ab81a54c132a20494f034a581a51c092860b93f08c9d8464dc172660386b01c3181a178070b60385901c2981a148070a20385001c2580e10c070760383301c0d80e04c0b8dc05c6d02e2f017148156da06b6503d3681a9940b4b405a56034b48265840d0dc06862 18 262143 7 127 11 2047 21 2097151
def cc_41_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4d43743ed5ceb3544c4f0eeb51b0f3eb49ea7ab28a299aafe40d486f29fdbc76b19b6c8660f57d3657af5403d4d8511eaf40ed8e43f320e0ab3a22efc7135156dc3c33072fc0039 0x235bc0ad6e0375b405c6f0171b804c6b0131a406c6702b18c05c6201318404c6001717c05c5e02316c0ac5901b15c05c530171480ac5101adbc0ab6e012dac04b6901ad9c04b6302ad8804b61016d7c04b5b01ad5c04b5301ad3c0ab4e036d340aa6f02a9b808a6702a98805a5f03697408a5703a9540aa4f01a91c04a3f03a8f406a370368d40a96f0225ac0896702a58c0595f02256c0895701654c0a94f01a52c0694702a50c0493f01a4ec069370124cc0f92b03e49c0386b00e18c0385b00e14c0a84e00e12c0384302a1080383b00e0cc0382b00e06c0381301b5bc06d6b01b59c06d6302b1bc0ac6b02f1a80ac6702b1980ac6301317c04c5e01317406b6f01adac06b6701ad8c04b5f012d3c04b4e012d340ca6f03299c06a5f01a95c0aa4f02a91c06a3f01a8f406a370328d40d96f0365ac0d96703658c0695f01a56c0695701a54c0a94f02a52c0a94702a50c0693f01a4ec0693701a4cc0c92b03249c0386b00e18c0685e00e16c0385301a1480384b00e10c0383b00e0cc0382b00e06c0381301f5bc05d6e01f5ac07d6a01f59c08d6601f58c05d6201b1bc04c6b01b19c04c6301b17c06c5d02adbc0cb6b02ad9c0cb63012d7c04b5d012d3c06b4b012d0c07a6e01a95806a4601e8d80d96f03e5ac1396703658c0795f01e56c0995901e55c0795301e5440494f01a52c0694701250c0c93f02a4ec0a9370324cc0792900e1ac0386300e16c0385900e14c0385100e12c0384300e0ec0383300e06c0381301b5bc04d6b01b59c04d6302b1bc0fc6b02b19c0dc6301317c06c5b01b15c04c53036dbc13b67012d7c06b5703ed3c0ab470369b809a6b02698c09a6201a96c06a5a01a95804a5302692c09a4a02a91809a430268ec0996f0165b80996b0225a809967022598099630165880695b01a5680695701a5580495301252c0494a02651c0494602650c0993b01e4e80993701e4d80692f01a4b80692d00e1ac0386300e16c0385300e12c0384300e0ec0382300e06c0381900e04c0381101b5bc06d6e01b5ac0dd6a01b59c06d6601b58c0dd6200f17803c5c01adbc04b6b01ad9c04b6301ad7c06b5e01ad740aa6f02a9ac0da6a02a99c0aa6602a98c04a5f01297804a5d0128fc04a3e01a8ec06a390128cc04a3202a8c40d96f03659c0695f0425740695701a5540493f0424f40693701a4d40a92f02a49c0d86f0361ac0d86703618c0685f03e1740685b01a1640685701a1540685303e1440483f01a0ec068370120cc0a82f02a0ac0a82702a08c0f81b03e05c06d6f01b5b806d6b0375a806d6701b59806d6303758806c6f0131ac06c6701318c06c5f01b17806c5d02adbc0ab6b036da80ab6702ad980ab63012d7c04b5e012d7404b4f012d3806b4b01ad2404b43012d080ab410369bc0da6701a97c10a5d01a95c06a5501293c10a4d01a91c06a4502a8fc0aa370365bc0d96b03659c0d96301a57c0f95d01a56c0695901a55c0695501a54c0f95101253c0694b01a51c0494302a4fc0a93b02a4dc0a93303e4ac0f92700e1bc0386b00e19c0386300e12c0384700e10c0383b00e0dc0383300e0ac0382700e07c0381b00e05c0381301b5bc05d6e0375ae2556a01b59e2256603758c05d6201b1bc04c6b01b19c04c6301b17e1d45e8491740ab6f880dae1f36a02ad9e1e366036d8c04b5f012d7804b5d012d3c04b4e01ad2e1d349012d0c04b42850d040da6f04e99c10a5f87097406a576f095404a4f7f893406a477bc91411a3f02a8dc0d96f03e5ad9016703658c0f95f01a56cec15901a55c0f95386c5440494f01a52c0694701250c0f93f02a4ec0a93703e4cc0f92b05649c0386b00e18e1a05e00e16c0385900e14e1905200e1440385000e12c0384300e0ec0383300e0ac0381b00e04c05d6e0135a804d6601358804c5d01316404c5501314405b6a02ada405b66016d8404b5d012d6804b59016d5805b55012d4404b4d012d2804b4602ad1405a6d03299407a5d01e954099590265440385900e14405e7e0179f404d6d0135a404d6501358405c7a02b1e405c760171c405c6602b19404c5d01316804c5602b15405b7e012de805b76012dc805b66012d9617364012d7804b5d02ad3804b4d0169f40ca750169b40ca650128f40ca3503e5a40596103e4e4049310161a80386900e1a00586600e1840383900e0c40dc5f03b16c0ec5703714c0ab5f02ad6c0ab5702ad4c04b4f012d2c04b47012d0c0ca5f03295c0ca4f03291c0aa3f02a8dc0d95f03a56c0e95703654c0f94f03e52c0f94703e50c0a93f02a4ec0a93702a4cc0c92b03249c0385b00e14c0384b00e10c0383b00e0cc0382b00e06c0381301b5bc0ad6b01b59c0ad6302b1bc0ac6b02b19c0ac6301317c04c5e01317404b6f012dac04b67012d8c04b5f02ad7804b5d854d7004b4f01ad3804b4d0329bc0ca6702a97c06a5702a93c0aa470128fc04a3d0128dc0ca350365bc0e96b03a59c0d96302a57c0695b01a55c0a95302a53c0a94b02a51c0a9430124fc0493b0124dc049330324ac0c92700e1ac0386302a1780385b00e14c0a85200e12c0384300e0ec0383300e0ac0381b00e04c04d6f0135b804d6d0131bc04c6d0131ac04c6901319c04c6501318c04c6101317c04c5b01316404c5701314c04c51016dbc05b6d022dac06b69022d9c05b65022d8c0bb61016d7c08b5b022d6408b57016d4c0bb51012d3c04b4b012d2804b47012d1804b430229bc07a6d02299c07a6501697c0ca5d02295c08a5501293c04a4702e8fc0ca370225bc0896b0225a40896702258c0996101657c1295d02256c089570225540595301253c0494b01251c0494302e4fd0a13b04a4dc0b9330324ac0c92700e1ac0386900e18c0386100e16c0385300e12c0384300e0ec0383300e0ac0381b00e04c04d6f0135ac04d6701358c0ac6f02f1ac0bc6a02b19c0dc6602f18c04c5f01317804c5d01315c06c5501314c04c5201adbc05b6e01adac06b6a01ad9c08b6601ad8c05b62012d5c04b5601ad5404b4f012d3804b4d0329bc0ca6701297c04a5702e93c0aa4701a8fc06a3d01a8dc07a350365bc0d96b03659c0d96301257c0495b01255c0495302e53c0a94b02a51c0b94301a4fc0693b0264e40693701a4cc069310324ac0c92700e1ac0386300e16c0385300e12c0384300e0ec0383900e0cc0383100e0ac0381b00e04c04d6f0135ac04d6701358c0cc6f02f1ac0cc6702f18c04c5f01317404c5b01315c0cc5501edbc05b6e01edac08b6a01ed9c07b6601ed8c05b62012d7c04b5e01ed3c06b4e01e99804a5e01e93804a3e04a5bc0e96b03a59c1396301257c0495b01255c0495302e53c0c94b03251c0b94301e4fc0793b01e4e40793701e4cc0993101e4940386b00e18c0385b00e14c0384b00e10c0383b00e0e40383300e0c40381b00e04c04d6f0135ac04d6701358c0fc6f02f1ac0ec6702f18c04c5f01316c04c5701314c0cb6f032d9c04b5f012d5c0bb4f032d1c09a6b0269a80ea6602698c04a5e01296c04a530129480ba4e02692c09a4302690809a3b0268e80ca360265bc0596e0265ac0896a02659c0896602658c0596201257c0495e01256c049530125480994f02e5380994b02650c069420264ec0793a0264dc079360124bc0492e0124b40386b00e18c0385b00e14c0384b00e10c0383b00e08c0381b00e0640381300e04404d6f0135ac04d6701358e1646f02f1ac0ec6702f18c04c5f01317404c5b01316804c5701315a14455012dbc05b6e012dac04b6a012d9e13366012d8c04b62012d7c04b5e012d7404b4f848d3804b4d0329bc0ca6701297c04a5702e93c0ca470128fc04a3d0128de1123504a5bc0e96b03a59d8216301257c0495b01255c0495302e53d0914b04a51c0b9430124fc0493b8404e4049370124cc049310324ac0c92700e1ac0386300e16c0385300e12c0384300e0ec0383900e0cc0383100e0ac0381b00e04c04d6f0135b405c6f0171b805c6d01717c05c5e01316c04c5301714806b6f02adb406b6b01ada406b6701ad9406b6302ed8405b5f016d6c05b57016d4c04b4f01ad2c06b47012d0c05a5677c8f80696f01a5ac0696901a59c069630265840595f01656c0595701654c0494f01a52c0694701250c0c93f41c4eccc1370324cc0686e00e1ac0386900e18c0686200e1840386000e16c0385300e12c0384300e0ec0383300e06c038130175bc11d6e0175b40dc6f0231ac08c6703b18c05c5f01716c05c5701714c05b6f016db805b6d016d7c05b5b02ed6405b53016d440ab4f032d2c0cb4a02ad1c0db46032d0c0ca6e0169580ca3e03e5bc0896b02259c0f96301657c0595b01655c0595303a53c0d94b03651c0e9430324fc0a93b02a4dc0c93300e1ac0386300e16c0385300e12c0384300e0ec0383300e06c038130175bc05d6b01759c05d630171bc05c6e0171b405c6702f19405c630171880bc5f02f16c0bc5a02f15c0dc5602f14c05b67016d980bb6502ed7c04b5e02ed6c06b5a02ed5c06b5602ed4c04b52016d3c05b4e016d340596f0165ac0596701658d7015f03656c0d95705654c0b94f02e52c0b94702e50c0b93f02e4ec0993902e4dc0b9330264c40386b00e18c0385b00e14c0384b00e10c0383b00e0e40383300e0c40381b00e04c05d6f0175b40ac6f01b1b40ac6b0131a40ac6701b1940ac6301318405c5f01716c05c5701714c05b6f016db805b6d016d7c05b5e016d6c05b53016d480ab4f02ad2c0cb4a02ad1c0ab4602ad0c0aa6e7109b00aa3e02a5bc0a96b0265a40a96702a58c0996101657c0595b01655c0595303e53c0d94b03651c0f94302a4fc0a93b02a4dc0a93300e1ac0386900e18c0386100e16c0385300e12c0384300e0ec0383300e06c038130135b404c6d0131a404c6501318405b6d016da406b65016d8405b5d02ad5404b4a012d180ca660169580ca3e0265a40996100e1a4038610135b404d6901359404d610171f804c7a0171d804c720171b804c6d0171b004c6a0131a404c6801719804c6582919004c6201318404c6001317804c5d016df40ab75016db40bb6902ad9405b61012d680cb59012d5804b51012d180cb450169d805a6601291807a440328f80f969016584159490125040386900e1840384900e10405d6f0175ac05d6701758c05c6f0171ac05c6701718c0fc5f03316c0dc5703314c0fb4e0169b805a6301698809a5b0269680da5602694c0ca4e02692c09a430269080995f0125780995b01a5680995701a558099530125480994f02e5380994b0265280994702a518099430265080592f0164b80592d00e1ac0386300e16c0385300e12c0384300e08c0381b00e0640381300e04405c6f0171ac05c6701718c05c5f01717405c5b01316405c5783915405c5301314405b6f016db405b6b016d9e0d365016d8c05b5f016d7405b5b830d6405b5782cd5405b53016d460934f032d2c0db47032d0c05a66016959de23e0165bc0596b01659c0596301657c0595b8205640595701654c059515bc53c0d94b03651d411430324fd0513b3284dc0c93300e1ac0386300e16c0385900e14c0385100e12c0384300e0ec0383300e06c038130135bc04d6e0131ac08c6a01b19c06c6601318c06c5701b15806c55016dbc08b6b022d9c05b6301ad7c06b5d01ad6c0bb5901ad5c0ab5501ad4c06b51012d3c06b4b01ad1c04b430165bc0896b02259c0596301a57c0695b0265640695701a54c0695101253c0694b01a51c049430324fd0413b3244dc0c93300e1ac0386300e16c0385900e14c0385100e12c0384300e0ec0383300e06c038130175bc05d6e0171bc08c6b02319c05c6302b17c06c5d02b16c04c5902b15c06c5502b14c04c51022dac08b6a022d9c08b66016d8c07b5701ed5807b5502ad3c0ab4e02ad2c0ab4702ad0c0cb420165bc0896b02259c0596302a57c0a95b0265640a95702a54c0995103a53c0f94b03e51c0e94302a4fc0a93b02a4dc0a93300e1ac0386300e16c0385900e14c0385100e12c0384300e0ec0383300e06c038130175bc08d6b02359c05d630171bc0bc6d0231ac08c6a02319c08c6602f1940bc5f03b1780bc5b02f15c0bc5302f14805b6f016db80bb6d02ed7c04b5e02ed6c06b5a02ed5c06b5602ed4c04b5201ed3c07b4e01ed3405a6e0329580596f0225ac0896701658c0e95f04e56c1395703a54c0b94f02e52c0b94702e50c0b93f02e4ec0993902e4dc0b9330264c40386b00e18c0385b00e14c0384b00e10c0383b00e0e40383300e0c40381b00e04c05d6f0335b805d6d0331bc07c6b01f19c0cc6301717c05c5b01715c05c5301edac0bb6901ed9c0cb6302ed8405b57016d5808b5502ad3c0cb4b02ad1c0cb430169b80ca460325bc0796b01e59c0c96301657c0595b01655c0595303a53c0d94b03651c0e9430324fc0a93b02a4dc0c93300e1ac0386300e16c0585a0161580385300e12c0384300e0ec0383300e06c0381301f5bc08d6e0231bc08c6b02319c08c6302317c07c5b01f15c08c53016dbc05b6e016db408b5f022d7807b5b022d6408b53022d480bb5102ad3c0cb4b032d280ab4703ad180cb430229b805a5e0329180896f0225ac0896702258c0895f01e56c0795702254c0e94f03a52c0e94703a50c0c93f02a4ec0a9370324cc0386b00e18c0385b00e14c0384b00e10c0383b00e0cc0381b00e04c05d6f0235ac08d6701758c05c6f0231ac08c6701718c0ec5f03316c0fc5703314c08a6b0229a808a6603a97809a5b02694c09a5202692c09a4302657c0495e02656c0695a02655c0695602654c0495202653c0b94e02652c0994a02651c0a94602650c0994201e4bc0792e01e4b40386b00e18c0385b00e14c0384b00e10c0382300e06c0381900e04c0381103b1be0646d01f1ac04c6901f19df546503b18c04c6101717c08c5b02315c05c53032dbe0536d01edade336901ed9dc3365032d8e04361016d7e0335d022d6c08b57808d5405b5303ad3c0cb4b04ed1c0cb430169b805a5e7b89181396f01e5ac2f16901e59c139638045840595f02256c0895701654c0e94f04e52c1394703a50c0c93f40c4ecc81370324cc0386b00e1a40386300e1840385b00e14c0384b00e10c0383b00e0cc0381b00e04c04d6f0135b804d6d0131bc04c6d01317c04c5b01316404c5301314408b6f02adb408b6b022da408b67022d9408b6302ed8405b5f022d6c08b57016d4c04b4f012d2c04b47012d0c04a460225bc0896b0225a40896702258c0996101657c0895b02255c0595301253c0494b01251c049430324fd0113b04a4dc0c93300e1ac0386900e18c0386100e16c0385300e12c0384300e0ec0383300e06c03813 18 262143 7 127 11 2047 22 4194303
def cc_41_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xf3f07a457dfd2b613ccf91b1a48bc942dc2caf2fea4b0a012659cd8d72219b87e309d93f712a5a1c65e741524f4d4e91daf3eb18e9a2313289cd0214bc70a9131243d1e084e00042 0x2b5bc08d6b02359c0ad630171bc05c6e0171b40ac5f02b16c0ac5702b14c05b6f02adb805b6d8fcdb005b5f016d6c05b57016d4c05b4f022d3805b4d02a9bc0aa6e02299c0aa6203297c0ca5702a93c0aa470168fc05a3d0168dc0ca3502a5bc0896b02259c0a96303a57c0d95b03655c0e95302a53c0b94d02a52c0a94702a5140a9430164fc0593b0164dc059330324ac0c92700e1ac0386300e16c0385300e12c0384300e0ec0383300e0ac0381b00e04c05d6f0175b804d6b0135a805d6701359805d6301758805c6f0171b804c6b01719c04c6301718805c5f01717805c5d016dbc05b6b016da805b67016d9805b63012d7c04b5d01ad6c06b5901ad5c04b5501ad4c0bb51012d3c06b4b01ad2406b47012d0c0bb410169bc05a6701a97c07a5d01a95c06a5501293c0ca4d01a91c06a4502e8fc0ca370165bc0596b01659c0596301a57c0695b01a5640695701a54c0995101253d7714d01a52c0694701a5140494302e4fd0e13b34c4dc0b9330324ac0c92700e1ac0386301a1780385b00e1640385301a1480385100e1400384b00e10c0383b00e0cc0382b00e06c038130175bc05d6b01759c05d630171bc05c6e0171b405c6702319405c630171880ac5f02f16c0bc5a02b15c0dc5602f14c05b67016d9808b65022d7c04b5e022d6c06b5a022d5c06b56022d4c04b52016d3c05b4e016d3405a6f01699c0ca5f03295c0ba4f02a91c08a3f01e8f408a3701e8d40596f0165ac0596701658c0e95f03656c0d95703a54c0b94f02a52c0a94702e50c0893f0224ec099390224dc089330224c40c92b03249c0386b00e18c0385b00e14c0384b00e10c0383b00e0e40383300e0c40382b00e06c038130175bc05d6b01759c05d630171bc05c6d0171ac05c670331940cc5f02f16c0cc5702f14c05b6f016db807b5f012d7807b5b01ad6807b5701ad5807b53012d4807b4f01ed3805a6e01e95807a4e0168f80596f0165ac0596701658c1395f03656c0d95704e54c0b94f03252c0c94702e50c0793f01e4ec0793901e4dc079330264c40792500e1ac0386300e16c0385300e12c0384300e0ec0383900e0cc0383100e06c038130175bc05d6b01759c05d630171bc05c6b01719c05c6303f17c0bc5b03715c0bc53016dbc05b67032d7c0cb5702ed3c0cb470169b805a6b01698c05a6202696c09a5a03695809a5302e93809a4b02690c09a420268ec09a3a0328d80596f0165b80596b01658c0596202657c0495e02656c0695a02655c0695602654c0495202653c0b94e02652c099430225080993b01e4e80993701e4d80592f0164b80592d00e1ac0386300e16c0385300e12c0384300e0ec0382300e06c0381900e04c038110175bc05d6b01759c05d630171bc05c6d0171ac05c6a01719c05c668f91963745f02f16c0dc5702f14c05b6f016db805b6d016d7c04b5e016d6c05b5a016d5e3d356016d4c04b52016d3e3c34e016d3405a6f01699c0ca5f03295c0ba4f03291c05a3f0168f405a378ec8d40596f0165ac0596701658d7515f03656c0d95750c54c0b94f43452cd114702e50c0593f0164ee3a1390164dc059330164c40c92b03249c0386b00e18c0385b00e14c0384b00e10c0383b00e0e40383300e0c40382b00e06c038130135bc04d6e0135b404c6f0131b404c6b0131a404c6701319404c6301318404c5f01316c04c5901315c04c5301314408b6f02adb408b6b016da408b6701ad9405b63016d8405b5f02ad7408b5b022d5c08b55016d4c04b4f012d2c04b4a012d1c04b46012d0c08a6f01e9b408a6701e99405a5f02295c04a4f01291c11a3f02a8dc0896f0225ac0896902259c089630265840595f02256c0895701654c0494f01252c0494701250c0f93f02a4ec0a93703e4cc0f92b04a49c0386b00e1a40386300e1840385b00e14c0384b00e10c0383b00e0cc0382b00e06c038130175f804d7a0175d804d720135b804d6d0171f405c7a0171d80ac750131a80ac6901319804c610131580ac55016df805b7d012db804b6a012d9804b62012d5805b55884d500ab4e016d3404a6d03299404a5d01296804a560329540ca540168f40ca3503e5640495103e4e40593100e1640385100e0e4038310135bc04d6b01359c04d6301f1bc05c6e01f1ac08c6a01f19c07c6601f18c05c6201317c04c5e02adbc0cb6b02ad9c0cb63012d6c04b57012d4c07b4701ad1407a6e01e99804a5e01295804a4e01e8f807a3604a5bc0e96b03a59c0f96301257c0495b01255c0495301e53c0794b01e5240794701e50c099410324fc0a93b02a4dc0c93301e4a40792500e1ac0386300e16c0385300e12c0384900e10c0384100e0ec0383300e0a40381b00e04c04c5f01316c04c5701314c07b5f03ad6c07b57046d4c04b4f012d1c04b4302a97c0ca5b02a95c0ca5301293c04a4b01291c04a4302a8fc07a3b01e8dc1295f03a56c0e95703e54c0494f01252c0494701250c1193f01e4ec0793703e4cc0c92f02a4ac0a92703248c0385b00e14c0384b00e10c0383b00e0cc0382b00e08c0381b00e04c04d6f0135ac04d6701358c0ac6f03b1ac0ac6703f18c04c5f01316c04c5701314c15b6f03ad9c04b5f012d5c0fb4f02ad1c09a6b0269a80ea6602698c04a5e01296c04a5301294809a4b0269280aa4602690c09a3b0265bc0596e0265ac0896a02659c0896602658c0596201257c0495e01256c049530125480994b01a5280994702a518099430264ec0793a0264dc079360124bc0492e0124b40386b00e18c0385b00e14c0384b00e10c0383b00e0a40382300e0840381b0260680381900e0600981600e04c038110135bc04d6b01359c04d630131bc05c6e0131ac04c6a01319e3846601318c04c6201317c04c5e0131740ab6f03adac0ab678dcd8c04b5b012d6a2f359012d5c04b56012d4c04b51012d1c04b468acd160926f03a99c04a5f01297404a577c095404a4f01293404a4a01291c04a468d8916352440468fc0aa3704a5bc0e96b03a59c0f96301257c0495b01255c0495301253c0494b8d05240494701250c0494103e4fc0a93b02a4dc0f93303e4ac1292700e1ac0386300e16c0385300e12c0384900e10c0384100e0ec0383300e0ac0381b00e04c05d6f0135ac06d6701358c05c6f0171b80bc6d01b1ac08c6702f19405c6301718806c570371580bc55022d9c0db6602ed9404b5f012d780bb5d01ad6c06b5702ed5404b53012d4805b4f016d3404b4b012d280bb47012d1805b45012d1006b430169bc08a6701297c06a5701a93c0ba470228fc0ba370165bc0896b02259c0596301257c0695b01a55c0495301a53c0b94b02e51c069430224fc0b93b02e4dc089330324ac0c92700e1ac0386300e16c0385300e12c0384300e0ec0383300e0ac0381b00e04c0ae7e02f9f406d7d0135e406d750135c405c7e0171f405c6e0231a80ac6902f1a005c6202b18404c5e02b17406c5602b1540ac540131480ab7e02edf61737c016db808b6a022d9805b6202ad580ab55012d3804b4d02a9f80ca7d0329f00aa7502a9c80ca6d0329940ba4d02a9140ba3d0328d40a97903e5c40b94d02a5240a94502e5040f93902e4c40387900e1c40384900e1040383900e0c408d6f02f5b80bd6d01b1bc04c6b0131a406c6701318c04c6101717c04c5b01b15c04c53036dbc0eb6e036db405b5f016d7806b5b022d5c05b53016d4806b4702ad180ab450329bc0ea6e02299c0ea6201697c0ca5d02295c0ca5501293c06a4701a8fc0ca3703a5bc0896b02259c0e96301657c0895b02255c0595301253c0694b01a51c0494301a4fc0d93b0364dc069330324ac0c92700e1ac0386300e16c0385300e12c0384300e0ec0383300e0ac0381b00e04c04d6f0135ac04d6701358c0ac6f02b1ac0ac6702b18c04c5701315806c5502edbc06b6b02ed9c06b63012d5c04b5602ed5615354012d3c04b4e012d340ca6f03299c04a5f01296804a570129580aa4f02a91c06a3f02e8f40ba370328d40d96f03a5ac0e96703658c0495f01256c0495701254c0a94f02a52c0a94702a50c0693f02e4ec0b93701a4cc0c92b03249c0386b00e18c0385b00e14c0384b00e10c0383b00e0cc0382b00e06c0381301717c04c5b01b15c04c53016d7c08b5b022d5c05b53012d3c06b4b01ad1c04b4301697c08a5701293c06a4702e8fc0ba3701657c0895b02255c0595301253c0694b01a51c049430264fc0993b0264dc099330264ac0992700e16c0385300e12c0384300e0ec0383300e0ac0381b00e04c05d6f0135ac06d6701358c05c6f0231ac08c6701718c04c5f01b16c06c5701314c06b67022d9806b6501ad5c06b5601ad5406b4f02ed3806b4d0169bc08a6701297c06a5702e93c0ba4701a8fc06a3d01a8dc07a350165bc0896b02259c0596301257c0695b01a55c0495302e53c0b94b02e51c0b94301a4fc0693b01a4e8099398b84e00693701a4d80693301a4c40c92b03249c0386b00e18c0385b00e14c0384b00e10c0383b01a0e80383900e0e00683600e0cc0383100e0ac0381b00e04c06d6f01b5b806d6d01b1bc06c6d0131ac04c6901b19c06c6501318c04c6101717c06c5d01316c06c5701b15404c53016dbc05b6d012dac04b69022d9c05b65022d8c04b61016d7c08b5b022d6408b57016d4c0bb51012d3c06b4b01ad1c04b430229bc07a6d02299c07a6501697c0ca5d02295c08a5501293c06a4702e8fc0ca370225bc0896b0225a40896702258c0996101657c0895b02255c0595301253c0694b01a51c0494302e4fd0c13b3404dc0b9330324ac0c92700e1ac0386900e18c0386100e16c0385300e12c0384300e0ec0383300e0ac0381b00e04c06d6f0175b806d6b0235a806d6701b59806d6301758804c6f0131ac04c6701318c04c5f01b17804c5d02adbc0ab6b036da80ab6702ad980ab63012d7c04b5e012d7404b4f012d3804b4b01ad2404b43012d0804b410329bc0ca6701a97c07a5d01a95c06a5501293c04a4d01291c06a4502a8fc0aa370365bc0d96b03659c0d96301a57c0695b01a5640695701a54c0995101253c0494b01251c0494302a4fc0a93b02a4dc0a9330324ac0c92700e1ac0386301a1780385b00e1640385301a1480385100e1400384b00e10c0383b00e0cc0382b00e06c0381301b5bc04d6b01b59c04d630331bc0bc6b03319c0bc6301317c0cc5d01b15c0cc5501314c07b6f016db807b6b022da807b6701ed9807b63016d8806b5701ad5804b4f012d3806a5601e93806a3e0365bc1396b04e59c0d96301257c0695b01a55c0495302e53c0c94b03251c0b94301e4fc0793b01e4e40793701e4cc0993100e1ac0386300e16c0385300e12c0384300e0ec0383900e0cc0383100e06c0381302f5e80dd760135b80bd6d01b59404d620371f806c7a0371d806c7201b19806c6501317804c5d01ad340cb450369f80da7201a9a806a6602e9780ba5201a93806a4c01a90806a4101a9000ca3a0328d80597e0365e80d9760165c80696a01a598049620125780a95a0125480c93a0324d80692e01a4b40384900e1040381900e04406d6f0135ac06d6701358c0dc6f02f1ac0fc6702f18c04c5f01b16c06c5701314c0cb6f032d9c04b5f01ad5c0bb4f032d1c0da6e0269ac09a6302698806a5b01a96806a5601294c0ba4e02692c09a4302690809a3b0268e80ca360265bc0596e0265ac0896a02659c0896602658c0596201a56c0695a01a55c0695601254c0994f0125380994b01250c049420264ec0793a0264dc0793601a4bc0692e01a4b40386b00e18c0385b00e14c0384b00e10c0383b00e08c0381b00e0640381300e0440bd7a0375d804d6e02f5b406d650135880dc7a0171c806c6a0131880ac5a0131480db7e01ade80db7601adc806b6601ad9404b5e012d7406b4d026d300ca4d01a8f40ca350365c80696a02e5480693201a4c00c92a00e1040383900e0c406d6f0135ac06d6701358c0dc6f02f1ae3246a8c519e3046602f18c04c5f01317a2f45d01b15e1d45501314c04c52036dbc05b6e01adae2d36a036d9e2c36601ad8c05b6201ad5e2b356874d5404b4f012d3804b4d0329bc0ca6701297c06a5702e93c0ca4701a8fde123d0328de2a2350365bd9e16b64859c0d96301257c0695b01a55c0495302e53d0b14b33851c0b94301a4fe2913b8a04e62713701a4cc821310324ac0c92700e1ac0386300e16c0385300e12c0384300e0ec0383900e0cc0383100e0ac0381b00e04c05d6f01b5b404d6b01b59c06d6501358c06c6701b19806c6501317c04c5e01b16c06c5a01b15c06c5601314c04c52016dbc0ab6d022dac08b67022d9405b63012d7c06b5b01ad5c04b53012d3c04b4d016d2c05b49022d1c04b45022d0c05b410169bc08a6701297c06a5702293c07a4d02291c07a450468fc0aa370165bc0896b0225a40896701658c0d96101257c0695b01a55c0495302253c0894b0265240894702250c0894103e4fc0a93b02a4dc0f93303e4ac1392700e1ac0386300e16c0385300e12c0384900e10c0384100e0ec0383300e0ac0381b00e04c07c5f01f15c05c5301ad7c06b57012d4c05b4f012d2c06b47012d0c07a5f01e95c07a5301693c08a4b02291c05a430128fc06a3b01a8dc04a3301e57c0795b01e55c0795301653c0894b02251c059430124fc0693b01a4dc0493302a4bc0a92b02a49c0a92300e16c0385300e12c0384300e0ec0383300e0ac0382300e06c0381301717c04c5b01b15c04c53016d7c08b5b022d5c05b53012d3c06b4b01ad1c04b4301697c08a5701293c06a4702a8fc0aa3701657c0895b02255c0595301253c0694b01a51c049430264fc0993b0264dc099330264ac0992700e16c0385300e12c0384300e0ec0383300e0ac0381b00e04c06d6f01b5b808d6d01b1bc06c6e01b1b405c5f01316c06c5701314c06b6f01adb80ab6d016d7c08b5b022d5c05b53012d3c06b4b01ad1c04b4301a9bc06a6e01e9b62426c01a99c06a6501a98805a5f02295c04a4f01a91c0aa3f02a8dc0696f01a5b80696b01a5a40696701a58c069620265862316001657c0895b02255c0595301253c0694b01a51c0494302a4fc0a93b02a4dc0a93303e4ac0f92701a1b80386b00e1a40386301a1880386100e1800385b00e14c0384b00e10c0383b00e0cc0382b00e06c038130175b804d6a01359805d6201717404c5901715404c5102adb408b6a022d980ab65012d7408b5a016d6406b56012d5405b5101ad280ab4901ad180ab4101e97407a550329340ca450265640995100e164038510179f808e7a0239d805e7202b5b80bd6d0171f80ac7d0231d80ac7502b1d005c720131b804c6d01317806c5a02b1640bc580131480ac5102add80ab7502adb80bb6d884db004b5e01ad6806b56012d4805b4e016d340ca6d02a9940ca5d0329540ba4d02a9140ba3d0328d40a96903e5840b94d02a5240a94502e5040f93902e4c40a86e00e1a40a86200e1840386000e1240384100e0e4038310175bc05d6e0235ac06d6701758c05d620171bc04c6b01b19c04c6301b17c0bc5e02f17408b6702ad980ab65036d7c0db5e03ad7404b4f012d3806b4b01ad1c04b43012d0805a6f02299c0ca5f01a95c04a4f03293406a4703291408a3f0328dc0596f0225ac0896701658c0d95f01a56c0695703654c0494f01a52c0694701250c0893f03a4ec0e9370224cc0c92b03249c0386b00e18c0d85e00e16c038530361480384b00e10c0383b00e0cc0382b00e06c03813 18 262143 7 127 11 2047 22 4194303
def cc_41_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xef36bb392e7ca7725ad76a73e3fc98c2ff4ebaaa6de19acd5a8b509b8ea4c4489736063f77b3db6d0666e9822f57d194e224a5290052384f8b8d1264fc8130183043c490533c0029 0x4d6f0135ac04d6701358c05c6f0171b805c6b0171a805c6701719805c6301718804c5f01317804c5b01316804c5701315804c5301314805b6f016db805b6b016da805b67016d9805b63016d8804b5f012d7804b5b012d6804b57012d5804b53012d4804b4f012d3804b4d0169bc05a6701297c04a5702e93c0ba4d02e91c0ca4502e8fc07a3d02e8dc07a350165bc0596b01659c0596301257c0495b01255c0495302e53c0b94d02e52d1614902e51c1294502e50c0b94102e4fc0b93b0264e40b93702e4cc099310324ac0c92700e1ac0386300e16c0385300e12c0384900e10c0384100e0ec0383900e0cc0383100e0ac0381b00e04c0ba4e02e9080ca3a0328d80596e0165a8059660165880495e012568049560125480c93a0324d80b92e02e4b40381900e04404c5f01316c04c5701314c05b5f016d6c05b57016d4c04b4f012d2c04b47012d0c05a5f01695c04a4f01291c0ba3f0328dc0595f01656c0595701654c0494f01252c0494701250c0b93f9744ec1293702e4cc0c92b03249c0385b00e14c0384b00e10c0383b00e0cc0382b00e06c038130135bc04d6b01359c04d630171bc05c6e0171ac05c6a01719c05c6601718c05c6201317c04c5e01316c04c5a01315c04c5601314c04c52016dbc05b6e016dac05b6a016d9c05b66016d8c05b62012d7c04b5e012d6c04b5a012d5c04b56012d4c04b52012d3c04b4e012d3405a6f01699c04a5f01295c0aa4f01e9340aa4701e9140aa3f0468f40aa3702a8d40596f0165ac0596701658c0495f01256c0495701254c0a94f02a52c0994902a51c0a9430265040a93f03e4f40a93b02a4e40a93702a4d40a93303e4c40f92b03e49c0386b00e18c0385b00e14c0384b00e1240384300e1040383b00e0e40383300e0c40382b00e06c0381301317c04c5b01315c04c53016d7c05b5b016d5c05b53012d3c04b4b012d1c04b4301697c05a5701293c04a470468fc0aa3701657c0595b01655c0595301253c0494b01251c0494303e4fc0a93b02a4dc0f93303e4ac1292700e16c0385300e12c0384300e0ec0383300e0ac0381b00e04c04d6f0135ac04d670171bc05c6e01317c04c5e016dbc05b6b016d9c05b63012d7c04b5b012d5c04b5301ed3c0ab4d01ed2c07b4901ed1c07b4501ed0c0bb410169b805a6601297804a5601293807a3e01e8d80596f0165ac0596701658c0495f01256c0495701254c0794f01e52c0794901e51c079430265040c93f0324ec0c9370324cc0792901e4940386b00e18c0385b00e14c0384b00e1240384300e1040383b00e0cc0382900e06c0381301317c04c5b01315c04c53016d7c05b57016d4c04b4f012d1c04b4301697c05a5b01695c05a5301293c04a4b01291c04a430328fc07a3b01e8dc0ca3301657c0595b01655c0595301253c0494b01251c0494304a4fc0793b01e4dc139330324bd1512b04a49c0c92300e16c0385300e12c0384300e0ec0383300e0ac0382300e06c038130135bc04d6b01359c04d630171bc05c6b01719c05c6301317c04c5b01315c04c53016dbc05b67012d7c04b5703ed3c0fb470169b805a6b0169a805a6601698c05a6201297804a5b01296804a5601294c04a5203e93809a4b0269280fa4602690c09a420268ec09a3a04a8d80596f0165b80596b01658c0596201257c0495e01256c049530125480994f02e5380994b0265280994702a518099430265080993b01e4e80993701e4d80492f0124b80492d00e1ac0386300e16c0385300e12c0384300e0ec0382900e08c0382100e06c0381900e04c0381101317c04c5b01315c04c53016d7c05b5b016d5c05b53012d3c04b4b012d1c04b4301697c05a5701293c04a470568fc0fa3701657c0595b01655c0595301253c0494b01251c0494303e4fc0993b03e4dc099330264ac1292700e16c0385300e12c0384300e0ec0383300e0ac0381b00e04c04c5f01316c04c5701314c05a5f01696c05a5701694c04a4f01292c04a4701290c0595f01655c0494f01251de512f72849c0385b00e14c0384b00e10c0382b00e08c0381b0135bc04d6d0135ac04d6a01359c05d6601359404c6f0171b804c6d01317c04c5e01317405b6f016dac05b67016d8c04b5f012d6c04b57012d4c04b4f012d3404b4b012d2a5e349970d2004b47012d1a5b345968d1004b43012d0405a6f01699c04a5f01295c04a4f01293404a4a01291c04a46964916582447908fdc92370165bc0596b01659c0596301257c0495b01255c0495301253c0494b01252a571499585200494701251a5514401250c0494104a4fd1113b04a4dc9c1331004ac1292700e1ac0386300e16c0385300e12c0484a00e124038480121180384300e1040383b00e0cc0382b00e06c038130135bc04d6d0175ac05d6901759c04d6501758c05d610171bc05c6e0171b405c5f01717804c5b01715c04c5301714806b6f02adb406b6b012da406b6701ad9404b63012d8405b5f016d6c05b5a016d5c05b56016d4c04b4f02ad3406b4b01ad1c06b45012d0c06a6f01e9b406a6701a99405a5f01695c04a4f01a91c10a3f02a8dc0696f01a5ac0696901a59c069630265840595f01656c0595701654c0494f01a52c0694701250c0f93f02a4ec0a93703e4cc0f92b04249c0386b00e1a40386300e1840385b00e14c0384b00e10c0383b00e0cc0382b00e06c038130175bc05d6e0171bc05c6b01719c05c6301f17c06c5d01f16c04c5901f15c06c5501f14c04c51016dac05b67016d8c07b5701ed540ab4f032d2c0ab47032d0c05a6e01697807a4601e8d80596f0165ac0596701658c0795f01e56c0795901e55c079530265441394f03652c0d94703e50c0c93f02a4ec0a9370324cc0792900e1ac0386300e16c0385900e14c0385100e12c0384300e0ec0383300e06c038130175bc05d6b01759c05d630171bc05c6b01719c05c6302b17c0dc5b02b15c0fc53016dbc05b6704ed7c0db5703ed3c0ab470169b805a6b01698c05a6202696c09a5a03695809a5302692c09a4a02a91809a430268ec0596f0165b80596b01658c0596202657c0495e02656c0695a02655c0695602654c0495202652c0894a02651c0a94602650c0993b01e4e80993701e4d80592f0164b80592d00e1ac0386300e16c0385300e12c0384300e0ec0382300e06c0381900e04c038110175bc05d6e0175b405c6f0171ac05c6701718c05c5f01717405c5b01316405c5794d15405c5301314405b6b016daa4f369016d9c05b66016d8c05b61016d5c05b56938d540ab4f036d2c0ab47858d0c05a6f0169b405a6780c99405a5f01697405a5794895413a4f03691c11a3f02a8dc0596f0165ac0596701658c0595f01656e5115901655c059530165457814f03652c0d94703e50c0f93f02a4ec0a93703e4cc0f92b05649c0386b00e18c0385b0161680385900e1600585600e14c0385100e12c0384300e0ec0383300e0ac0381b00e04c05d6f0175ac05d6701758c05c6701719808c6502b17c0ac5b02b15c0ac53016d9c05b6602ed963f36402ed7c08b5b02ed5c08b53016d3c05b4e016d3405a6f01699c0ca5f03295c0aa4f02a91c08a3f02e8f40ba370328d40596f0165ac0596701658c0e95f03656c0d95703a54c0a94f02a52c0a94702a50c0893f02e4ec0b9370224cc0c92b03249c0386b0161a80586600e18c0385b00e14c0384b00e10c0383b00e0cc0382b00e06c038130175bc08d6e0175b408c6f01b1b408c6b0131a408c6701b19408c6301318405c5f01716c05c5701714c05b6f016db805b6d016d7c05b5e016d6c08b59016d4c05b52016d440ab4f02ad2c0db4a02ad1c0ab4602ad0c08a6f0229b807a6d7109b008a6701e99408a6201697c05a5d01695c08a5503293c0ca4702a8fc0aa370225bc0896b0225a40896702258c0996101657c0595b01655c0595303a53c0d94b03651c0e94302a4fc0a93b02a4dc0a9330324ac0c92700e1ac0386900e18c0386100e16c0385300e12c0384300e0ec0383300e0ac0381b00e04c05d6f0135b806d6b0235a806d6701b59804d6301358805c6f0131ac08c6a01b19c06c6601318c06c5f01b17806c5d016dbc08b6b022d9c05b63012d7c04b5d016d6c05b5901ad5c04b5501ad4c05b51012d3c06b4b01ad2406b47012d0c0bb410169bc08a6701a97c07a5d01a95c06a5501293c0ca4d01a91c06a4502e8fc0ca370165bc0896b02259c0596301a57c0695b01a5640695701a54c0995101253c0694b01a51c0494302e4fd1013b3584dc0b9330324ac0c92700e1ac0386300e16c0385900e14c0385100e12c0384300e0ec0383300e0ac0381b00e04c05d6f0235ac08d6701758c05c6f0331b408c6703319405c6303317c0bc5b03315c0bc5301ed9c07b6601ed7c04b5e01ed6c06b5a01ed5c06b5601ed4c04b52016d3c05b4e01e99807a4e01e8f80596f0225ac0896701658c0e95f04e56c1395703a54c0b94f03252c0c94702e50c0793f01e4ec0793901e4dc079330264c40386b00e18c0385b00e14c0384b00e10c0383b00e0e40383300e0c40381b00e04c05d7e02f5f408d750175c80bd6a03b59808c760231d40ec6e0231a80ec6602318805c5e01717408b4d032d1408a7a0229d80ea6e03a9880ba5e02e94808a4e02293008a4202290408a400328e80ca360225e8089760165c80496e0365a80d9660125880595e02a568059520324e80c9360224b80892d00e1240384100e064038110175bc08d6b02359c05d630171bc08c6b02319c05c6303b17c0bc5b03f15c0bc53016dbc08b67032d7c0cb5702ed3c0cb470229ac08a6a02299805a6303a97809a5b02694c09a5202e93809a4b02690c09a420268ec09a3a0328d80896b0225a8089670225980596302657c0495e02656c0695a02655c0695602654c0495202653c0594e02652c059430165080993b01e4e80993701e4d80892f0224b80892d00e1ac0386300e16c0385300e12c0384300e0ec0382300e06c0381900e04c038110175f80bd7d0235d405d7202f5a80ed660231e805c720371a804c6202b16805c52022dd808b7503adb808b6a03ad9808b62016d7805b5d022d3409b4c03293408a3d0328d40897a03a5880b9520224c8089300324a80384100e0e4038310175bc08d6b02359c05d630171bc05c6e93d1b408c6791919405c630171880ec5f02f16e3245a88115e1f45602f14c08b67938d9a4636503ad7c04b5e022d6e2d35a03ad5e4d356022d4c04b52016d3c05b4e016d3405a6f02299c0ca5f03295c0ba4f03291c08a3f78c8f40ca379308d40596f0225ac0896701658c0e95f58456d5315703a54c0b94f43c52cd414702e50c0893f92c4ee4a1399244dc0893323c4c40c92b03249c0386b00e18c0385b00e14c0384b00e10c0383b00e0e40383300e0c40382b00e06c038130135bc04d6e01b5ac06d6a01b59c08d6601758c04d620171bc04c6b0231a806c6701b19804c6301b15c06c5601b15405b6f022dac08b67016d8c05b5f016d7404b5b012d6406b57016d5406b53012d4404b4f02ad3406b4b01ad1c06b45012d0c05a6f02299c06a5f01a97406a5701e95404a4f01a91c10a3f02a8dc0596f0225ac0896701658c0695f01a56c0995901a55c0695301a5440494f01a52c0694901a51c0494303a5040f93f02a4ec0a93703e4cc0f92b04249c0386b00e18c0385b00e1640385300e1440384b00e1240384300e1040383b00e0cc0382b00e06c038130235bc08d6b02359c08d630171bc05c6e0171b40ac5f02b16c0bc5a02b15c0ac5602b14c05b6f022d7c08b5b022d5c08b53016d3c05b4e016d3408a6f0229b808a670229880ca5f03295c0aa4f02a91c08a3f0228f408a370328d40896f0225ac0896702258c0e95f03a56c0e95703a54c0a94f02a52c0a94702a50c0893f0224ec089370224cc0c92b03249c0386b00e18c0385b00e14c0384b00e10c0383b00e0cc0382b00e06c038130231bc08c6e0231b408c5f02317808c5701714c0cc52022dbc0eb6d022dac08b69022d9c08b65022d8c0eb61032d7c0eb5b03ad5c0cb53016d3c08b4b022d1c05b430169bc05a6e0169b405a5f02a95c0aa5301693c05a4e02292c08a4901690c05a4202a9040aa3f02a8ec0ea3a02a8dc0aa3602a8cc0896f03e5b40896b0225a4089670225940896303e5840c95f03e56c0f95703254c0594f02252c0894701650c0e93f03a4ec0e93703a4cc0a92f02a4ac0a92702a48c0386b00e1a40386300e1840385b00e14c0384b00e10c0383b00e0cc0382b00e08c0381b00e04c07d6f01f5b407c6f01b1b407c6b0131a407c6701b19407c6301318405c5f02316c08c5701714c05b6f016db405b5f022d6c05b5302ad3c0cb4b02ad1c0cb4301e99805a5e01e95807a4e01e91807a3e01e8d80796f01e5ac0996901e59c0796301e5840595f02256c0895701654c0e94f03e52c1394703a50c0c93f02a4ec0a9370324cc0792901e4940386b00e1a40386300e1840385b00e14c0384b00e10c0383b00e0cc0382900e06c0381301f17c08c5701714c07b5f03ad6c11b5701ed4c05b4f022d2c08b47016d0c05a5f02a95c07a5301693c08a4b02291c05a4302a8fc0ca3b02a8dc0ca3301e57c0f95b04655c0795301653c0894b02251c0594303a4fc0f93b5444dc0e9330324bc0a92b02a49c0c92300e16c0385300e12c0384300e0ec0383300e0ac0382300e06c038130235bc08d6e0235b408c6f03b1b408c6b0231a408c6702319408c6303b18405c5f02316c08c5701714c05b6f016db805b6d016d7c05b5e022d6c08b59016d4c05b5202ad440ab4f02ad2c0eb4a02ad1c0ab4602ad0c08a6e7109b00896f03e5b40896b0225a4089670225940896303e5840595f02256c0895701654c0e94f03a52c0e94703a50c0a93f02a4ec0a93702a4cc0386b00e1a40386300e1840385b00e14c0384b00e10c0383b00e0cc0381b00e04c05d6f0235ac08d6701758c05c6f0231ac08c6701718c0ac5f03f16c0ac5703b14c05b6f022d9c0eb5f056d5c0fb4f02ad1c08a6b0229a808a6601698c0ea5e02696c09a5302694809a4b0269280aa4602690c09a3b0225ac0896a02259c0896601658c0995f0125780995b01a5680995701a558099530125480594b01652809947016518099430264ec0793a0264dc079360224bc0892e0224b40386b00e18c0385b00e14c0384b00e10c0383b00e0a40382300e0840381b0260680381900e0600981600e04c038110235be4656e8f15b40ec6f91d1b408c6b0131a408c678891940ec6301318405c5f02316c08c5701714c05b6f016db805b6d016d7c05b5e022d6e46359016d4c05b528f8d440ab4f8c4d2e3034a02ad1e1e34603ad0c11a6f9149ba4426d90c9b008a6770c9964226201697e0d25d02295e0225503a93df32470468fc0aa3703e5bc0896b3d45a40896703e58e4116101657c0895b02255c0595303a53c0f94b54051c0e94303e4fc0a93b02a4dc0f93303e4ac1592700e1ac0386900e18c0386100e16c0385300e12c0384300e0ec0383300e0ac0381b00e04c0dc5f03b16c0dc5703b14c05b5f016d6c05b57016d4c0ab4f02ad2c0ab4702ad0c0ca5f03295c0ca4f03291c0aa3f02a8dc0f95f03e56c0f95703e54c0e94f03652c0d94703a50c0a93f02a4ec0a93702a4cc0c92b03249c0385b00e14c0384b00e10c0383b00e0cc0382b00e06c03813 18 262143 7 127 11 2047 22 4194303
def cc_41_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xac4455a12ad015503aa8054e0e9d154d03a40548f25f99ce8296f8934c61873ea243510025665044e818137531ba00dd006e8037401b40cda006d0034c3940cc4fa2004f 0xfc7ca011c00fb7c01ade006b749fc5f01487c9a41c11e27c4945f01487c9a01c27a16c0521b26706001ada27a13c00e0c006c7801b1d0db47003edf27c3709ec9327917c0521f26507000e100ac16c0521b2640602b49f0b517c0165b004964012570059549dc4d01487c9881c0038180135bc04d6e0135b405c6f0171b805c6d01717c05c5e01316c04c5901314c05c5201314406b6f03edb406b6b01ada406b6701ad9406b63a0cd8405b5f022d6c08b57016d4c04b4f01ad2c06b47012d0c06a6f0429b406a6701a99405a5f02295c04a4f01a91c10a3f0428dc0696f01a5ba8116d01657c0495b02255c0595301253c0594b01a51c049439f84fe7d13b9e04de761330424ac1092701a1ba7006c00e1ac0386900e18c0686200e1866106000e16c0385300e12c0384300e0ec0383300e0ac0381b00e04c05d6f0135ac06d6701358c05c6f0231ac08c6701718c04c5f01b16c06c5701314c05b6f022d9c04b5f01ad5c0fb4f03ed1c05a6e0229ac08a6a02299805a6301698804a5e01a96c06a5a01a95804a530129480fa4e02692c09a4a03e91809a4302690809a3b0268e815a360125ac0496a02259c0496601658c0595b016568069570165580495302653c0b94e02652c0994a02651c0a94602650c099420264ec0793a0264dc0793601a4bc0692e01a4b40386b00e18c0385b00e14c0384b00e10c0383b00e0a40382300e0840381b00e0640381300e04405c5f01316c06c5701314c05b5f022d6c08b57016d4c04b4f01ad2c06b47012d0c05a5f02295c04a4f01a91c15a3f03e8dc0595f01256c0895701654c0494f01652c0694701250c0f93f0264ec0f9370264cc0992b05649c0385b00e14c0384b00e10c0383b00e0cc0382b00e06c0381301317405c5901315405c51016d7404b59016d5404b5101a95806a5502292808a4601a8e806a360425741095505216414851016d2c08b4701292c06a470168fc04a3b0128cc1294b04a51c0593f0224ec089370164cc0492f01a4ac0692701248c108470160fc088370120bc0682704207c10817016d3c04b4b012d0c05a4f02292c08a4701690c04a3f01a8ec06a370128cc0594f02251c0493f01a4dc1092f04249c0584f01212c0884701610c0483f0160ec068370120cc1482f0520ac1482705208c1081b04205c03d6e00f5b004c6f0131b804c6d016dbc05b6e016db405b4f016d3804b4b012d2404b43016d0804b4101a9be7226d01a9ac06a6901a99c06a6501a98c1ea6101693c08a4b02291c05a430128fc06a3b01a8dc04a3301a5bc1096d01a59c0696501653c089470124fc069370424bc1092701a1bc0686e04a1b67106c01a1ac0686901a19c0686501a18c068620521867006001613c0884b02211c058430120fc0683b01a0dc0483304a0bd1b02b04a09ca802304206c108170175b805d620231a808c6601b16806c56016db804b6a012d9805b62012d7805b5a016d5804b5201ad3806b4d0428f410a359b84e4a413100e1340384500e0e40383500e0c405c5b02315c04b5b01ad5c05b4f012d2c03b47012d0c16a5b05a95c05a4f02292c08a4701690c04a3f01a8ec06a370128cc1095701653c089470124fc069370424bc1092700e16c0385700e12c0384700e10c0383b00e0dc0383300e0bc0382b00e09c0382300e06c0381701a4e005d6e0135a405d6201358405a6e0229a808a6601698804a5e01a96806a5601294816a4e46892816a4629c90810a3a0428d80496a012598059620165680595601254a6b14e0725281c9462905081093a0424d80692e01a4b40382d00e0a40382500e0840381500e0466724c998130038400165b004964012570059549904d00381898c05005c5f01717804c5b01316403c5701314c05c5201314405b5f022d6c08b57016d4c04b4f01ad2c06b47012d0c05a5f02295c04a4f01a91c10a3f0428dc0595f01256c0895701654c0494f01652c0694701250e6913f9a04ee651379884cc1092b04249c0385b00e15c0385300e12c0384700e10c0383f00e0ec0383700e0cc0382b00e09c0381b00e05c038130135bc04d6e0135b405c6f0171b805c6d01717c05c5e01316c04c5901314c05c5201314406b6f072db406b6b01ada406b6701ad9406b639b4d8405b5f022d6c08b57016d4c04b4f01ad2c06b47012d0c06a6f0429b406a6701a99405a5f02295c04a4f01a91c10a3f0428dc0696f01a5b81696d9b05b00696b01a5a40696701a5940696301a58a6a1619845800595f02256c0895701654c0494f01a52c0694701250c1693f4604ec169372844cc1092b04249c0385b00e15c0385300e12c0384700e10c0383f00e0ec0383700e0cc0382b00e09c0381f00e06c0381700e04c04d6f0135b804d6d0171bc05c6e0171b405c5f01717804c5b01316404c5301714804c51a8cdbea236d01adae2d36901ad9e22365a7cd8e9e361016d7c08b5b022d5c05b53012d3c06b4b01ad1c04b430429be9d26d01a99df526501697c08a5701293c06a477988fdce237a505be8b16ea285b00696b5785a406967a1058e751629d05867316001657c0895b02255c0595301253c0694b01a51c049434c84fd1713b3644dca01331044ac101279bc1b80386b00e1a4038639801880386100e1800385b00e14c0384b00e10c0383b00e0cc0382b00e06c03813 17 131071 7 127 11 2047 22 4194303
def cc_41_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xdccec039bf81bc86bc80b986b980b28eb280ae09992a8e168316830082817b8e7b807b807709564249994607410a41003f04390c1bbb0e1b0c04009700800001 0x5d6f0135ac06d6701358c05c6f0231ac08c6a02319c08c6601718c04c5f01b16c06c5a01b15c06c5601314c05b6f016db804b6b012da808b67012d9805b63016d8804b5f012d7805b5b016d6806b57016d5804b53012d4806b4f01ad3806b4d0169bc08a6701297c06a5702e93c0ba4702e8fc07a3d02e8dc07a350165bc0896b02259c0596301257c0695b01a55c0495302e53c0b94b02e51c0b94302e4fc0b93b0264e40b93702e4cc099310324ac0c92700e1ac0386300e16c0385300e12c0384300e0ec0383900e0cc0383100e0ac0381b00e04c04d6f0135b405c6f0171b405c5f01316c04c5301edbc07b6d01edac0bb6901ed9c0ab6501ed8c07b61016d7c08b5b022d5c05b53012d3c06b4b01ad1c04b4301a99807a5601a91807a3e01e5bc0796b0265a40796701e58c0796101657c0895b02255c0595301253c0694b01a51c049430324fc0c93b0324dc0c93300e1ac0386900e18c0386100e16c0385300e12c0384300e0ec0383300e06c0381300e06009e782019d29837802add29c1684785800bc78a591d009b781c8dd29a1382b44c29847c02f1c08037c01ade006b74026dc005b6c022d9004b5c01ad528217004a1f01687000e0e006e7c0279e006e741c99c00ab6ca58d800f96004a1b01686001b9f809e7c0135f804d7d0175a404d650171f805c7d0131a405c6501717804c5901714804c51a6cdf406b7901add699371a5cda6953650429f406a750429940697a01a5e006972a045c00895a0165480694a0125092713a2dc4c81092a01a1f81287c00e1e40687200e1c41687000e1a4038114795a8b256601317405c5901315405c51016d7404b59016d5404b51a449aa8e26601a95806a5502292808a4601a8e806a360425741095500e16403851a40daa8d366022d6808b5601ad2806b462b49a92226601697804a5a01295805a5201293805a4a01691804a4201a8f806a3d0424b41092500e0a403821022d528267ca44df2903702c89f006a7801a9d0ad27001697008a5401293006a4404a1f01687000e0a006e7c4799e006e744899c00fd6ca389b28d26004a1b01686001b5bc06d6ea055b53d56c0131bc04c6e0131b405c5b02315c05b6f016db805b6d012d6c06b57016d3c05b4e012d2c04b49012d0c05b42012d0406a6fa4c9b406a6b01a9a406a6701a99406a63a489868f25ba3095c05a4f02292c08a4701690c04a3f01a8ec06a370128cc0696f0425b40696701a5941095701653c089470124fc069370424bc1092701a1ba7106c00e1ac0386900e18c0686200e1866c06000e16c0384b00e10c0383b00e0cc0382b00e08c0381b016d3c04b4b01ad1c04b4301693c08a4b02291c05a430128fc06a3b01a8dc04a3301653c089470124fc0693779c4bdcf12700e12c0384300e0ec0383300e0ac0382300e06c09a480269000b95ca1c5500994804a5100994003f1f00bc7003edf006b7801add27f17c0265c0069380521f26b0709e85b0099600521b01c86001b1e006c7404b1c00ab7ca1cdc28624c9e45f00997001a5001487c0721c0038400139f804e7d0175f805d7d0175b804d6901758804d6103f1f406c7901b1d689471042df406b7501a9fa8127c01a9e806a7901a9e006a7601a9d005a6e0229a808a6601698804a5e01a96806a560129493324e498928da2462d890810a3a0428d80496a012598059620165680595601254a8814e47452a851462a85081093a0424d80692e01a4b40687e0521f00387901a1c8038719a81c00382900e0840381900e04405d6e0135a405d6201358408c6a02319806c5a01b15805b6e012da804b66016d8804b5e016d6805b56012d4806b4e01ad3410a3d0428d68014d9f05140993936c4d40993100e0e403831016db004b5c01a4d0038380175a404d650131a405c6501717804c5901714804c51a08da40fb65042994049650125680594a9fc4f91e13a9e44d8ad1320424a81092600e1a40381900e04406a64 16 65535 7 127 11 2047 22 4194303
def cc_41_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x3c89dcbb1d1a8e1ce2cc8542488da73d13997a2aeba46229a120c4184736102707a0c360e0036 0x175bc04d6b01759c04d630171bc05c6e0171ac05c6701718c05c6201317c06c5b01b16806c5701b15804c53016dbc04b6e016dac05b6a016d9c05b66012d8c04b62012d7c04b5e01ad6c06b5a01ad5c06b56012d4c04b52016d3c05b4e016d3405a6f01699c04a5f01a95c0ba4f02e91c0ba3f01e8f40ba3701e8d40596f0165ac0596701658c0495f01a56c0695701254c0b94f02e52c0b94702e50c0b93f02e4ec0993902e4dc0b9330264c40c92b03249c0386b00e18c0385b00e14c0384b00e10c0383b00e0e40383300e0c40382b00e06c0381301717c05c5b01715c05c53016d7c04b5b016d5c04b5301ad3c04b4b01ad1c04b4301697c05a5b01695c05a5301693c05a4701690c04a3f01a8ec06a370128cc0595f01656c0595701654c0794f01e52c0794701e50c0493f01a4ec069370124cc0a92f02a4ac0a92702a48c0385b00e14c0384b00e10c0383b00e0cc0382b00e08c0381b00e04c04d6f0135b805d6b0175a805d6701759805d6301358805c6f0131ac05c6701318c06c5f01b17404c5b01316406c5701b15404c5301314405b6f016db805b6b016d9c05b63016d8805b5f016d7805b5d012d3c06b4b01ad2806b4701ad1804b430169bc05a6702a97c0aa5e01e976af25c02a95c07a5502a94804a4f01a91c0aa3f02a8dc0596f0165ac0596701658c0a95f02a56c0995902a55c0a9530265440494f01a52c0694701250c0a93f02a4ec0a93702a4cc0f92b03e49c0386b00e18c0385b00e1640385300e1440384b00e10c0383b00e0cc0382b00e06c038130135bc04d6e0131ac05c6701318c06c5701b15405b6f016dac05b67016d8c07b5f02ad7407b5b01ed6407b5701ed5407b5302ed4404b4f01ad2c06b47012d0c05a6e01697806a460165bc0596b01659c0596301e57c0795b01e5640795701e54c0995101253c0694b01a51c049430324fc0c93b0324dc0c93300e1ac0386300e16c0385900e14c0385100e12c0384300e0ec0383300e06c038130175bc04d6b01759c04d630171bc05c6b01719c05c6301317c06c5b01b15c04c53016dbc05b67012d7c06b5703ed3c0fb470169b805a6b01698c05a6201a96c06a5a01a95804a5302692c09a430268ec0596f0125b80596b01258c0496201a56c0695a01a55c0695601254c0994f02e5380994b0265280994702a518099430265080993b01e4e80993701e4d80592f0164b80592d00e1ac0386300e16c0385300e12c0384300e0ec0382300e06c0381900e04c038110135bc04d6e0135b404c6b0171a804c6901719c05c6601318c04c6101715c05c56aa915405b6f016dac05b67016d8c05b5f016d7405b5bac0d6405b57ab8d5405b53016d4404b4f01ad2c06b47012d0c05a6f01699c05a5f01697405a57ab495404a4f01a91de923f74c8dc0596f0165ac0596701658c0595f01656eac15901655c059530165440494f01a52c0694701250d3513f4a84ecde1372ec4cc4312b04449c0386b00e18c0385b00e1640385300e1440384b00e10c0383b00e0cc0382b00e06c038130135bc04d6e0135b404c6f0171b804c6d01317c05c5e01316c04c5901314c04c5201314406b6f02adb406b6b01ada406b6701ad9406b6302ed8405b5f016d6c05b57016d4c04b4f012d2c04b47012d0c06a6f01e9b406a6701a99405a5f01695c04a4f01291c10a3f0428dc0696f01a5b80696b01a5a40696701a58c069620265853d16001657c0595b01655c0595301253c0494b01251c0494304a4fc7113b04a4dcba1330424ac1092701a1b80386b00e1a40386301a1880386100e1800385b00e14c0384b00e10c0383b00e0cc0382b00e06c038130135bc04d6b01359c04d630171bc08c6b0231a808c6702319805c6301317c04c5e01316c04c5701314c04c52016dbc05b6e022dac06b6a022d9c08b66016d8c05b62012d7c04b5e012d6c04b5a012d5c04b56012d4c04b52012d3c04b4e012d3405a6f02299c04a5f01295c0ba4f02e91c0ba3f01e8f40ba3701e8d40596f0225ac0896701658c0495f01256c0495701254c0b94f02e52c0b94702e50c0b93f02e4ec0993902e4dc0b9330264c40c92b03249c0386b00e18c0385b00e14c0384b00e10c0383b00e0e40383300e0c40382b00e06c038130135bc04d6b01359c04d630171bc05c6e0231ac08c6a02319c06c6601718c05c6201317c04c5e01316c04c5a01315c04c5601314c04c52016dbc08b6b022da808b67022d9805b63012d7c04b5e012d6c04b57012d4c04b52012d3c04b4e012d3405a6f02299c04a5f01295c0aa4f01e9340aa4701e9140aa3f02a8dc0596f0225ac0896701658c0495f01256c0495701254c0a94f02a52c0994902a51c0a9430265040a93f02a4ec0a93702a4cc0f92b03e49c0386b00e18c0385b00e14c0a84e00e12c0384900e10c0a84200e1040384000e0ec0383300e0ac0381b00e04c04d6f01359c04d6301f19c06c6601317c04c5e016dbc08b6b022d9c05b63012d7c04b5b012d5c04b5301ed3c0ab4d01ed2c07b4901ed1c07b4501ed0c0bb4101e99804a5e01293807a3e0165bc0896b02259c0596301257c0495b01255c0495301e53c0794b01e5240794701e50c099410324fc0c93b0324dc0c93301e4940386b00e18c0385b00e14c0384b00e1240384300e1040383b00e0cc0381b00e04c04d6f0135ac04d6701358c05c6f0231ac08c6701718c04c5f01316c04c5701314c05b6f022d9c04b5f012d5c0fb4f03ed1c08a6b0229a808a6601698c04a5e01296c04a5301294809a4b02690c09a3b0225ac0696a02259c0896601658c0495f0125780495b01254c0495202653c0b94e02652c0994a02651c0a94602650c099420264ec0793a0264dc079360124bc0492e0124b40386b00e18c0385b00e14c0384b00e10c0383b00e08c0381b0260680381900e0600981600e04c038110135bc05d6e0135b404d6701359404d6301358804c67aa919804c6501317c04c5e01317405b6f022dac08b67016d8c04b5f012d6c04b57012d4c04b4f012d3404b4baa4d2404b47aa0d1404b43012d0405a6f02299c04a5f01295c04a4f01293404a47a9c915e823f7488dc0596f0225ac0896701658c0495f01256c0495701254c0494f01252ea614901251c049430125041293f4a04ec129372e04cc4212b04a49c0386b00e18c0385b00e14c0384b00e1240384300e1040383b00e0cc0382b00e06c03813a709f009a702005f0069780265c00596c0225900495c01a5501487c0721c00381801b9faa167d02f9f004d7e0135f404d6d0175a404d6501758405c7e0171f405c6d0131a405c6501318405c5e01316405c5201314406b7a01ade406b7801add806b7501add2a137101ad9806b65022d6808b5601ad2806b460429f406a750429b410a6501a5fa9b17da4c5f00697901a5d40697203e5c40f970a905a51d16101a1fa7207c00e1e40687200e1c41c87000e1a4038610135bc04d6d0175ac05d6902359c04d6501758c05d610171bc05c6d0131ac04c6901b19c05c6501318c04c6101717c04c5b01b15c04c5301ad9c06b6601ad9405b5f022d6c08b5a022d5c08b56016d4c04b4f01ad2c06b4a01ad1c06b46012d0c0aa6f01e9b40aa6701e99405a5f02295c04a4f01a91c0aa3f02a8dc0a96f02a5ac0996902a59c0a9630265840595f02256c0895701654c0494f01a52c0694701250c0a93f02a4ec0a93702a4cc0f92b03e49c0386b00e1a40386300e1840385b00e14c0384b00e10c0383b00e0cc0382b00e06c0381301b1d004b7401ad329a27c0269c07217c01a5e0099700521f26e0700139f804e7d0175f805d7d0175b804d6901758804d61a851f406c7a01b1e406c7801b1d806c7501b1d008c6a02319806c5a01b15806b7ea84df40ab7c016db804b6a012d9805b62012d7805b5a016d5804b5201ad3806b4d0329f406a750428f410a3501a5fa9917da485f00697901a5d406972a245c683170a804e4aa13101a1f81e87c00e1e40687200e1c66d07000e0e403831 17 131071 7 127 11 2047 22 4194303
def cur_41 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_41_21 (Nat.sub p 672)) (cc_41_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_41_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_41_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_41_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_41_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_41_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_41_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_41_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_41_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_41_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_41_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_41_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_41_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_41_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_41_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_41_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_41_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_41_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_41_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_41_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_41_0 p) (Nat.blt p 32)
def f_41 : Nat → Nat × Nat := unpackForestF 0x156359abd2e558d56ac4ab561590062fd4d19aa669353345a9922d4c524018b752169981b7cc0db6a06fb50139981b1cc0d86604db4e168a55bed344e2956e34c47ca55b4d2cd82956cb3016fa3136d18986906f948370a312dd1a9b28d4c146257980b74c05b2858e34294ea19b850c9328528d301639d9b0d04da6762db3fc709fcbe4ec4fe762773cb709e5264f44f2792f93b1379dc9a4ec4ce602c530161980b04e09b6700d938060980374dc4e6616c33096c9aca74c25866227f3113b999264cc1326226f3193498c0a4c44ce612c1300620062bcaad265d2772ab48955a2caad125548b2aa44954a4caa5225528800c539462aca2956512b200b5f92636c92d9a496ad24a359249dc924e64926e00b5b90636c82d66414dd20a6d9053648298a412c200b578fdb64751963a6ad1d34e8e91ac744e4016a71a4668d1b1c68916344891a149005a7c4f1aa278cf13c6689e2ec5c4e2276d513b6689dab44e8d6272771393989c9b802d2e19ad511a6c88cb043359a216d90cb6b865b5432d9a196930ca5d864a8c3217a190a400b4785db24211be156b908455841b3420d3a1046b08139005a1c11156086cb04359821aac151920869f041590052fc031b6016db00b61805aec02d56012c200a577ee333f6d55fb692fdb457eca480293debad4fb36c7d9b03ec581ebaccfa5707adb3bd6d75eb6a2f5b4d7ada2bd6999eb2bef59537aca880291dd6adeeb56b79cbe3ad59de52a8eb563759b53acd99d66b4eb35677e2abac9b9d64acebd6f75eb5bb45f1d7aceec15475eb1bac4e40147eea4696a6b7b535adcf8e2e7c7073cbe35359dca8b2e623e72a2c394551a9ac6e3e7971f38b531ada98d4e226c6a633384971a98c6d4c5b6a62d37b5a1bd2a0d4c566edbb35314db1aded8d6b6da3836c5f1b1aced9c586ccaa36358db18b4d4a3e6aab7b555adad2f8d55676acaa35558da928200a376862ab42d65a16aad0a556851fb451a1a146e0095f67ca233116d9d2d8cc357660ab3305399828ccc136004adb0b1b5856dac2b6164dbe30ad2d91ae0c2b4761536b195c18d6f8c635161523b155c1894acc2a3f61a3830c5018546e0095760ca22f914d7c2acbe14e5fd262f85197c26cbe12e004a9ac7199798c8b1b6f5d9b22ecd51636c6b1b4958da2ae1191716a8b836958d37ac69156baecb64645ad3f2c68fd698e0b2d765962c2cd19965280b1a3758cb100253d578d6aba6a55d332ae5a9572ccab94e56d262ae5195726cab81a55c0b00252d46ad4aa36c519b5aa35c1514f8a3367519aea8cd45464baa323f52e3028c8dd48496a424351cae28c5a80128ea21444de31a84591376dea01544dd3726e9893d2c09b9664dca726e5193726c9b9344dc9700250d2dade99b7e4ccb925b59d2d6cc96b564bab7a5d59d2d46a0093f4acb29c15bd292aa7056b4613f2309c9252e08c17e460bea405b92124890162460be23c9f1182e48e07c4603f2329c1192f88c072382b3a25161126a88915544ca5224550e0ac68846638235a1d198e08c6864763822da151d8e08a68417c41ab2a0c590e06de8257d381b3a045f101aec7035f3fb3d1fc5b0e06ae7d56f3ecbe1f559ce049c7c565380b79ec4d0e02d47a57d380b39c0598eeaec77d643be3a1dc5f8e02be7015a3a73d1d39d8e92ec70157380ab1c75bce3ad671d6738eb19c04d8e1ade7012e0049d97d5bcda8e46d47036e381b45c8beace5f46a2fa2d1aad98d56b85f36b349b31a4d70be6c667b7633dae17cd6ccd8e065d6532e3417c9bcc9afa5f26731b3d18d180be4ae61d6f30eb397c934bf8be601622fe2b97c9300126e5e165116b79735d8b92aa22d6b2853f1429c8b52e05097e284be95e5b8af2c45786e2bc311425f0ab4f85616c2ac9a1425c8a90f85087e289381445f0a52685117028cb0144050a10e422d67274aa93c5289d2a822d63252b79331c0992f84a5672562f92cd80958ae4a14c115231235d491aca2296f114b51195f48cada46565114b388a59884cec42576216ba10b590858e84217e114af88a5687bcf44017c1ef3b0f75e87baec3e4641ecbb08a55c452ac3ad6f1d6b58eb59c75ac6229361c6b78e45f071ace2292e1a2b78d15ac6c4f83617c1a2b38d2950692a834563114968bf5bc652f82fd6718a328c51545f2dc3046617cab08a0685d0c82356f168b80b41f046ace2c06015a328ad154460dc28c6d1462e8a4180518aa23066132b50995984d0c0264661182b08f17c482d82406011e2b88c0b04502c0093304eb78275ac13ace09d630f2b78795ac3cace1e56304da706b5bc35ad61c17c0d6b386c55035ac609a4a0c6b78651c031ace09a4604cb5026598132b41623e04cab04f5bc27ad613d6709eb182653820ade1056b08cbe04159c212a81056304ca50375bc1bad60dd6706eb182651814ade0a56b05cbe02959c152a80a56304ca10024ac02ade01567009b5004d680cade06567009a50115bc094f804567009a100495803ade0217c00eb38045280124e0003f 10 11
set_option maxHeartbeats 0 in
theorem rc_41 : dagCheckRootsV4 fullMask g_41 ep_41 689 bds_41 (dagTraceF fullMask rootStock 10 f_41) (cur_41 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_21 : treeBlockF 672 689 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
theorem nj_41_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_41_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_41_1 h1 h2)
theorem nj_41_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_1 (fun _ h1 h2 => treeBlockF_at nb_41_2 h1 h2)
theorem nj_41_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_2 (fun _ h1 h2 => treeBlockF_at nb_41_3 h1 h2)
theorem nj_41_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_3 (fun _ h1 h2 => treeBlockF_at nb_41_4 h1 h2)
theorem nj_41_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_4 (fun _ h1 h2 => treeBlockF_at nb_41_5 h1 h2)
theorem nj_41_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_5 (fun _ h1 h2 => treeBlockF_at nb_41_6 h1 h2)
theorem nj_41_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_6 (fun _ h1 h2 => treeBlockF_at nb_41_7 h1 h2)
theorem nj_41_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_7 (fun _ h1 h2 => treeBlockF_at nb_41_8 h1 h2)
theorem nj_41_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_8 (fun _ h1 h2 => treeBlockF_at nb_41_9 h1 h2)
theorem nj_41_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_9 (fun _ h1 h2 => treeBlockF_at nb_41_10 h1 h2)
theorem nj_41_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_10 (fun _ h1 h2 => treeBlockF_at nb_41_11 h1 h2)
theorem nj_41_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_11 (fun _ h1 h2 => treeBlockF_at nb_41_12 h1 h2)
theorem nj_41_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_12 (fun _ h1 h2 => treeBlockF_at nb_41_13 h1 h2)
theorem nj_41_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_13 (fun _ h1 h2 => treeBlockF_at nb_41_14 h1 h2)
theorem nj_41_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_14 (fun _ h1 h2 => treeBlockF_at nb_41_15 h1 h2)
theorem nj_41_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_15 (fun _ h1 h2 => treeBlockF_at nb_41_16 h1 h2)
theorem nj_41_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_16 (fun _ h1 h2 => treeBlockF_at nb_41_17 h1 h2)
theorem nj_41_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_17 (fun _ h1 h2 => treeBlockF_at nb_41_18 h1 h2)
theorem nj_41_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_18 (fun _ h1 h2 => treeBlockF_at nb_41_19 h1 h2)
theorem nj_41_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_19 (fun _ h1 h2 => treeBlockF_at nb_41_20 h1 h2)
theorem nj_41_21 : ∀ i, 0 ≤ i → i < 689 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_20 (fun _ h1 h2 => treeBlockF_at nb_41_21 h1 h2)
theorem nc_41 : ∀ i, 0 ≤ i → i < 689 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 689 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := nj_41_21
theorem lb_41 : LowerBin fullMask rootStock g_41 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_41 kn_41 sub_41 gl_41 rc_41 nc_41

def wg : List Gate := [⟨GateOp.and, [4, 5]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.and, [8, 9]⟩, ⟨GateOp.or, [10, 0]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.and, [0, 9]⟩, ⟨GateOp.and, [11, 7]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.or, [1, 15]⟩, ⟨GateOp.and, [16, 14]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 3907045504) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4007717024 * 2 ^ 32 + 3907045504)) (12 - 1) := by
  rw [show canon fullMask (4007717024 * 2 ^ 32 + 3907045504) = g_41 by decide]
  exact lb_41

end PEqualNP.Outside.L_meta_87997

theorem PEqualNP.Outside.L_meta_87997 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717024 * 2 ^ 32 + 3907045504) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717024 * 2 ^ 32 + 3907045504) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_87997.table2_from_lowerBin (4007717024 * 2 ^ 32 + 3907045504) 12 PEqualNP.Outside.L_meta_87997.root_lb PEqualNP.Outside.L_meta_87997.wg 17 rfl PEqualNP.Outside.L_meta_87997.wfits PEqualNP.Outside.L_meta_87997.weval
