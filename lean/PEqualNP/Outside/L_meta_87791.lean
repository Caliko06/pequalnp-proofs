import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_87791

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

def m_0 : Nat := 0xa0a00000a0a
def s_0 : List Nat := [0x20200000202, 0xa0000000a, 0xa0a]
def g_0 : Nat := 0x20000020a
def ep_0 : Nat := 0x20800000000000000000000000200000008000000000000000000000002000002000000000000000000
theorem epk_0 : ep_0 = edgePack 0xa0a00000a0a g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0xa0a00000a0a &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xaa000000aa
def s_1 : List Nat := [0x2200000022, 0xa0000000a, 0xaa]
def g_1 : Nat := 0x20000002a
def ep_1 : Nat := 0x2800000000000000000000000000000000000000020000000800000002000000200000000000000000
theorem epk_1 : ep_1 = edgePack 0xaa000000aa g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xaa000000aa &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xaa000000aa0000
def s_2 : List Nat := [0x22000000220000, 0xa0000000a0000, 0xaa0000]
def g_2 : Nat := 0x20000002a0000
def ep_2 : Nat := 0x28000000000000000000000000000000000000000200000008000000020000002000000000000000000000
theorem epk_2 : ep_2 = edgePack 0xaa000000aa0000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xaa000000aa0000 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xf0000000f000
def s_3 : List Nat := [0x500000005000, 0x300000003000, 0xf000]
def g_3 : Nat := 0x100000007000
def ep_3 : Nat := 0x600000000000000000000000000000000000000000000000000000001000000020000000100000004000
theorem epk_3 : ep_3 = edgePack 0xf0000000f000 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xf0000000f000 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xf000f000
def s_4 : List Nat := [0x50005000, 0x30003000, 0xf000]
def g_4 : Nat := 0x10007000
def ep_4 : Nat := 0x60000000000000000000000000000000000000000000100020000000000010004000
theorem epk_4 : ep_4 = edgePack 0xf000f000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xf000f000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xff000000000000
def s_5 : List Nat := [0x55000000000000, 0x33000000000000, 0xf000000000000]
def g_5 : Nat := 0x17000000000000
def ep_5 : Nat := 0x600000000000000120000000000000014000000000000
theorem epk_5 : ep_5 = edgePack 0xff000000000000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0xa0a0a0a0a0a0a0a
def s_6 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_6 : Nat := 0x20002000a020a
def ep_6 : Nat := 0x80208000000000000020000020002000a0008000000000000000000020002000002000000000000000000
theorem epk_6 : ep_6 = edgePack 0xa0a0a0a0a0a0a0a g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_6 : KnownBin bds_6 := by
  intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_6 : ∀ b ∈ bds_6, 0xa0a0a0a0a0a0a0a &&& b.1 = b.1 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_6 : Nat → List (Nat × Nat) := fun _ => []
def f_6 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 m_6 g_6 ep_6 0 bds_6 (dagTraceF m_6 s_6 4 f_6) (cur_6 0) s_6 4 = true := by decide +kernel
theorem nc_6 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_6 g_6 ep_6 bds_6 0 (dagTraceF m_6 s_6 4 f_6) cur_6 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_6 : LowerBin m_6 s_6 g_6 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def m_7 : Nat := 0xf000f000f000f000
def s_7 : List Nat := [0x5000500050005000, 0x3000300030003000, 0xf0000000f000, 0xf000f000]
def g_7 : Nat := 0x1000100010007000
def ep_7 : Nat := 0x600000000000000060000000000000000000000000000000000010001000100020001000100010004000
theorem epk_7 : ep_7 = edgePack 0xf000f000f000f000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_4, s_4, 4, g_4)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
  · exact lb_4
theorem sub_7 : ∀ b ∈ bds_7, 0xf000f000f000f000 &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_7 : Nat → List (Nat × Nat) := fun _ => []
def f_7 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 0 bds_7 (dagTraceF m_7 s_7 4 f_7) (cur_7 0) s_7 4 = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_7 g_7 ep_7 bds_7 0 (dagTraceF m_7 s_7 4 f_7) cur_7 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_7 : LowerBin m_7 s_7 g_7 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xaaaa0000aaaa
def s_8 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_8 : Nat := 0x20000222a
def ep_8 : Nat := 0x222800000000000000000000000200000008000000020000000800000002000022200000000000000000
theorem epk_8 : ep_8 = edgePack 0xaaaa0000aaaa g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_1
theorem sub_8 : ∀ b ∈ bds_8, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := fun _ => []
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xaaaa0000aaaa0000
def s_9 : List Nat := [0x2222000022220000, 0xa0a00000a0a0000, 0xaa000000aa0000, 0xaaaa0000]
def g_9 : Nat := 0x20000002a0000
def ep_9 : Nat := 0x280000000000000000000000020000002a0000000200000008000000020000002000000000000000000000
theorem epk_9 : ep_9 = edgePack 0xaaaa0000aaaa0000 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_9 : ∀ b ∈ bds_9, 0xaaaa0000aaaa0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_10 : Nat := 0x4440000444c
def ep_10 : Nat := 0x400800000000000000000000004000000008000004000000000800000000000000000000044400004440
theorem epk_10 : ep_10 = edgePack 0xcccc0000cccc g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_10 : KnownBin bds_10 := by intro b hb; simp [bds_10] at hb
theorem sub_10 : ∀ b ∈ bds_10, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp [bds_10] at hb
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_10] at hb
def cc_10_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_10_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_10_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_10 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_10_2 (Nat.sub p 64)) (cc_10_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_10_0 p) (Nat.blt p 32)
def f_10 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 64 bds_10 (dagTraceF m_10 s_10 5 f_10) (cur_10 0) s_10 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_0 : treeBlockF 0 32 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 64 (dagTraceF m_10 s_10 5 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_1 : treeBlockF 32 64 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 64 (dagTraceF m_10 s_10 5 f_10) cur_10) = true := by decide +kernel
theorem nj_10_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 64 (dagTraceF m_10 s_10 5 f_10) cur_10) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_10_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_10_1 h1 h2)
theorem nc_10 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 64 (dagTraceF m_10 s_10 5 f_10) cur_10) i = true := nj_10_1
theorem lb_10 : LowerBin m_10 s_10 g_10 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xf0f00000f0f
def s_11 : List Nat := [0x50500000505, 0x30300000303, 0xf0000000f, 0xf0f]
def g_11 : Nat := 0x5070000070f
def ep_11 : Nat := 0x20800000000000000000000000200000008000000000000000000000002000002000000050400000400
theorem epk_11 : ep_11 = edgePack 0xf0f00000f0f g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_11 : ∀ b ∈ bds_11, 0xf0f00000f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := fun _ => []
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xf0f00000f0f0
def s_12 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_12 : Nat := 0x105000007070
def ep_12 : Nat := 0x602000000000000000000000004000000000000000000000000000001000000020200000105000004040
theorem epk_12 : ep_12 = edgePack 0xf0f00000f0f0 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_12 : ∀ b ∈ bds_12, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xff000000ff
def s_13 : List Nat := [0x5500000055, 0x3300000033, 0xf0000000f, 0xff]
def g_13 : Nat := 0x570000007f
def ep_13 : Nat := 0x2800000000000000000000000000000000000000020000000800000002000000200000005400000040
theorem epk_13 : ep_13 = edgePack 0xff000000ff g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_13 : ∀ b ∈ bds_13, 0xff000000ff &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xff000000ff00
def s_14 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_14 : Nat := 0x150000007700
def ep_14 : Nat := 0x620000000000000000000000000000000000000004000000000000001000000022000000150000004400
theorem epk_14 : ep_14 = edgePack 0xff000000ff00 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_14 : ∀ b ∈ bds_14, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xff000000ff0000
def s_15 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_15 : Nat := 0x170000003f0000
def ep_15 : Nat := 0x2800000000000000000000000000000000000000060000000c000000120000003000000014000000000000
theorem epk_15 : ep_15 = edgePack 0xff000000ff0000 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_5, s_5, 4, g_5)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
  · exact lb_5
theorem sub_15 : ∀ b ∈ bds_15, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xf0f0f0f0
def s_16 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_16 : Nat := 0x10307070
def ep_16 : Nat := 0x60400000000000200000000000000000000000000000103020200000000010004040
theorem epk_16 : ep_16 = edgePack 0xf0f0f0f0 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_16 : ∀ b ∈ bds_16, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xff00ff00
def s_17 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_17 : Nat := 0x15007700
def ep_17 : Nat := 0x62000000000000000000000000000400000000000000100022000000000015004400
theorem epk_17 : ep_17 = edgePack 0xff00ff00 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_17 : ∀ b ∈ bds_17, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xff00ff00000000
def s_18 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_18 : Nat := 0x17005700000000
def ep_18 : Nat := 0x40000000000000000000000000000600020000000000120002000000000014005400000000
theorem epk_18 : ep_18 = edgePack 0xff00ff00000000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_18 : ∀ b ∈ bds_18, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xffff00000000
def s_19 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_19 : Nat := 0x155700000000
def ep_19 : Nat := 0x4200000000000004020000000000001002000000000000155400000000
theorem epk_19 : ep_19 = edgePack 0xffff00000000 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_19 : KnownBin bds_19 := by intro b hb; simp [bds_19] at hb
theorem sub_19 : ∀ b ∈ bds_19, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_19] at hb
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_19] at hb
def cc_19_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_19_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_19_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_19 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_19_2 (Nat.sub p 64)) (cc_19_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_19_0 p) (Nat.blt p 32)
def f_19 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 64 bds_19 (dagTraceF m_19 s_19 5 f_19) (cur_19 0) s_19 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_0 : treeBlockF 0 32 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 64 (dagTraceF m_19 s_19 5 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_1 : treeBlockF 32 64 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 64 (dagTraceF m_19 s_19 5 f_19) cur_19) = true := by decide +kernel
theorem nj_19_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 64 (dagTraceF m_19 s_19 5 f_19) cur_19) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_19_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_19_1 h1 h2)
theorem nc_19 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 64 (dagTraceF m_19 s_19 5 f_19) cur_19) i = true := nj_19_1
theorem lb_19 : LowerBin m_19 s_19 g_19 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xffff000000000000
def s_20 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_20 : Nat := 0x1517000000000000
def ep_20 : Nat := 0x2000000000000040600000000000010120000000000001514000000000000
theorem epk_20 : ep_20 = edgePack 0xffff000000000000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_20 : ∀ b ∈ bds_20, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xaaaaaaaaaaaaaaaa
def s_21 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_21 : Nat := 0x20002002a222a
def ep_21 : Nat := 0x282228000000000000220000020002002a0008000200020008000800020002002022200000000000000000
theorem epk_21 : ep_21 = edgePack 0xaaaaaaaaaaaaaaaa g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 5, g_6), (m_8, s_8, 5, g_8), (m_1, s_1, 4, g_1), (m_9, s_9, 5, g_9)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_6
  · exact lb_8
  · exact lb_1
  · exact lb_9
theorem sub_21 : ∀ b ∈ bds_21, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x9991898164606052503b0e01 0x3a9070b1420204086a0e940ea8184056808900caa104c3840750a827c84b608e210ce08801f 8 255 3 7 10 1023 15 32767
def f_21 : Nat → Nat × Nat := unpackForestF 0x113c897f50f28111e6812404aa213088601f 3 10
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 11 bds_21 (dagTraceF m_21 s_21 6 f_21) (cur_21 0) s_21 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21 : treeBlockF 0 11 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 11 (dagTraceF m_21 s_21 6 f_21) cur_21) = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 11 (dagTraceF m_21 s_21 6 f_21) cur_21) i = true := fun _ h1 h2 => treeBlockF_at nb_21 h1 h2
theorem lb_21 : LowerBin m_21 s_21 g_21 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xcccccccccccccccc
def s_22 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_22 : Nat := 0x4040444040c444c
def ep_22 : Nat := 0x840080000004000004040000000400008000804040400040c000800000000000000000404044404004440
theorem epk_22 : ep_22 = edgePack 0xcccccccccccccccc g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 6, g_10)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_10
theorem sub_22 : ∀ b ∈ bds_22, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 6 f_22) (cur_22 0) s_22 6 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 6 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xf0f0f0f0f0f0f0f
def s_23 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_23 : Nat := 0x5070507050f070f
def ep_23 : Nat := 0x80208000000000000020000020002000a0008000000000000000000020002000002000504050405000400
theorem epk_23 : ep_23 = edgePack 0xf0f0f0f0f0f0f0f g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 5, g_6), (m_11, s_11, 5, g_11), (m_0, s_0, 4, g_0)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_6
  · exact lb_11
  · exact lb_0
theorem sub_23 : ∀ b ∈ bds_23, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := fun _ => []
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 5 f_23) (cur_23 0) s_23 5 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 5 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xf0f0f0f0f0f0f0f0
def s_24 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_24 : Nat := 0x1010105010307070
def ep_24 : Nat := 0x20602000000040000060400000004000200000000000000000000010101000103020201010105010004040
theorem epk_24 : ep_24 = edgePack 0xf0f0f0f0f0f0f0f0 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 5, g_7), (m_12, s_12, 5, g_12), (m_16, s_16, 5, g_16), (m_4, s_4, 4, g_4), (m_3, s_3, 4, g_3)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_7
  · exact lb_12
  · exact lb_16
  · exact lb_4
  · exact lb_3
theorem sub_24 : ∀ b ∈ bds_24, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_24_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe5fb8b60ea1cc598330641c8188710620c4170ee05c0b43682c0d80b0160291d20a4148290520948a4419801 0x2f45e2e4522c1521f14a0393a1a1222b05e2a05a26056220520383a038362102e080221f01d160540603405034040340d0440303418034161401404c13044120340f0340d0300b05c0a05409034061420513a0404a030321d2521c24a1b15a1a1421905e1705a15056110521004e0e04a0c046080420383d0383a038360703502034df34fd634bbb3479a3439624f912478823f7c2377414b6a1435e13b4d1330492b4704b3f0433003b1e0330382b010130001f 11 2047 5 31 11 2047 20 1048575
def cc_24_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c118211401801001d1ba0740e05b0b60644c8098120240480710e01c0380700e01062004008004608010001 0x331348c0523048e80d3902c9c073603480073304a800cbe45ef514bc15a7c50bb05ee016b7056d4148383d0e0e83836d00d72034c40b8e0227c076d1349c052925ca05427050940d2402c8c0720134 11 2047 5 31 11 2047 18 262143
def cc_24_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xf37a2e83a0e4790e0780e0380d4f41d0322c8311c423e8c23080e008013d4c121444f23c0f03840e 0x3425a9e908263aca57b115ac255b0152094e825369e4b4e021be0647011a44d2c924b64d2c950ae4d2b12caa062812ca450a813aa04d2ea529e92ae15eb456ac156a8548253d094e82536a64d689349e4b67019100466234964e1183880549e14a074e8d92294139c04a921195042070e81c36900b8b82280075384082072084a5a0ca08348056961428c139a84a8a1191042070f41c3a070da2035860d2102e2208a001d 10 1023 4 15 10 1023 18 262143
def cc_24_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xec3d82f65e0bc1706e05a1ac5581b83606c0d81b0360606c0170ae021e400610c018018c3006000600000000 0x7f3508745e8645a82456804527e2567d24e7d23e0494904941038490384103829561386d12c6d1426913a7b4597a4516c2526824a7914e6214a781465a1420493d0493a0493677135761346c12d75019170117024c591406f0406d23473459724516c25a5d24204a3a7114e6014a6e146541420493a049366c12d1d0216b019110116913456124672445614866048641345912c63018 11 2047 5 31 11 2047 20 1048575
def cc_24_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xa60a60a609c567b6606606224ac4a04a04624602ec2e02e02e02a22a02a02432210ac0a00a00a00a00a0043040002000 0x2323c039289e1249d0289c024b345db145ab8456b5455b435eb335db234eb134d8a23db023aaf236ae235ad2347a15972151aa13aa9139a8138a6136541313d0492e041a103aa00399f0389b036220318525c980508734d99349973458a34192256922468923e04949049410384903841038297f234941389535d8f35982355933519225e9224e7e23604959049510492903859038518525c8e1507f2348c1388b038852449035e8f35a8d3568a3528925e7d2467d23604939049310492903839038318525c84150830507f23481038 12 4095 5 31 11 2047 20 1048575
def cc_24_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc198311357680d0181300600b09602c0580b01129a4340680d01a02484809012010a2004008010001000000 0xbd34eb9342d445eb245dd535eb435dd534ed4349b8342b5341d325ed225dd125c82255d0252ce15e62159cb152ca151c8150c405e38059bf052be051bc050ba35cb9050b735cb61507f234ac13804934a503803834ab128a7124a40289e024ac238ab234a30389d0345623c04928a7124a20289c024a5238a4234a3138a2134 11 2047 5 31 11 2047 20 1048575
def cc_24_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xe43c0751e43c8190320621861005f0b646c0d8162ac044a88110185300600a1140280500528a014028050005 0xba344b73548525c59150270507f2345613823038d8034de45edd45dd4455b1452dc356d4355db34eb134d8f23dda2357b15973151d91395a131d70392a031bd050c9150cf15ccd150c705cc30508525c0495ccc1500385cc20505945ccf15c04950c605cc1050c945ccd25ccc250c505cc0050c9349b63412745cc715c03950c605cc5050bd35cc325cc2250c115cc0150 11 2047 5 31 11 2047 20 1048575
def cc_24_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x2208820180010 0xe2134db45eb345dde35add359d5356b3351d5346dc3458724de3245e114960141e0049350413e0392f031 10 1023 5 31 11 2047 20 1048575
def cur_24 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_24_7 (Nat.sub p 224)) (cc_24_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_24_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_24_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_24_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_24_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_24_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_24_0 p) (Nat.blt p 32)
def f_24 : Nat → Nat × Nat := unpackForestF 0xe048bc44d380a4f00490169faf17b5e2eebb56d769dae8d75c9cec034d707202d2ef1a75e349bc4bd78976f12e5e252cf2b97857b312e66250bc2a57854725a4de150c52b98a17314285e05ec04b98094300ae60150bc0a578146f5a75e0500168f72d72e4284dc56b66b96c5426e2acdb5e9b6bb36d3a6da6cda3a9b46d368d66d1a55a38ab469364ea6c9ccd938a7249364da891c51234a2271444d26c1d4d8399b0713849270144e0249b06c02d0e5da4cc0509768a0293e49aeca138926a3249380523c4b5e896b51c54225ab459388b07112d4a252f00a3f7d8bcfb16a0d2e41950830a0fb15a041c3ec527f6a0fa959f51f00a37758b2eb145d4a73a9467526aea4d1d40c8094b6b8b2d7145aca737a4c6f080d6519b51a3592d6b0320250da49a2fa5a66488cc1217caf3193463030be5697cab2f9525f032024ed39292715e5b2689c56964a82715655268aa4b1540c271524e26aa4509389a281344e25a9c0640499a5a344b2709013920232402e010968013900232003540068800b9041a2001d0108663178c6291895a310bc720d0e4161885a310ac6c0d0c4291883533094620d0c4170083b1f8bc3f148b49a0f9521f0bc3e1689d2e13950270a03e1588c1a1182c230383e1487c17101341f03a020cc09290124a022b404508082f0c034020b42c500082b0904c12088240d008290104e0f06804128341801046090b812150241a010420206a065080c9d0184a03064040d004098001f 8 11
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 228 bds_24 (dagTraceF m_24 s_24 7 f_24) (cur_24 0) s_24 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_0 : treeBlockF 0 32 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_1 : treeBlockF 32 64 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_2 : treeBlockF 64 96 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_3 : treeBlockF 96 128 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_4 : treeBlockF 128 160 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_5 : treeBlockF 160 192 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_6 : treeBlockF 192 224 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_7 : treeBlockF 224 228 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) = true := by decide +kernel
theorem nj_24_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_24_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_24_1 h1 h2)
theorem nj_24_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) i = true := block_join nj_24_1 (fun _ h1 h2 => treeBlockF_at nb_24_2 h1 h2)
theorem nj_24_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) i = true := block_join nj_24_2 (fun _ h1 h2 => treeBlockF_at nb_24_3 h1 h2)
theorem nj_24_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) i = true := block_join nj_24_3 (fun _ h1 h2 => treeBlockF_at nb_24_4 h1 h2)
theorem nj_24_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) i = true := block_join nj_24_4 (fun _ h1 h2 => treeBlockF_at nb_24_5 h1 h2)
theorem nj_24_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) i = true := block_join nj_24_5 (fun _ h1 h2 => treeBlockF_at nb_24_6 h1 h2)
theorem nj_24_7 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) i = true := block_join nj_24_6 (fun _ h1 h2 => treeBlockF_at nb_24_7 h1 h2)
theorem nc_24 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 228 (dagTraceF m_24 s_24 7 f_24) cur_24) i = true := nj_24_7
theorem lb_24 : LowerBin m_24 s_24 g_24 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xff00ff00ff00ff
def s_25 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_25 : Nat := 0x170057003f007f
def ep_25 : Nat := 0x2800280000004000000040000000000000000000060002000c000800120002003000200014005400000040
theorem epk_25 : ep_25 = edgePack 0xff00ff00ff00ff g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 5, g_13), (m_18, s_18, 5, g_18), (m_1, s_1, 4, g_1), (m_15, s_15, 5, g_15)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_13
  · exact lb_18
  · exact lb_1
  · exact lb_15
theorem sub_25 : ∀ b ∈ bds_25, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x9991907b6a686160593c0e01 0x3a7074a19181d488098a910c122a343468cd1112a1d28204948fe51dba37146674e8e95001f 8 255 3 7 10 1023 15 32767
def f_25 : Nat → Nat × Nat := unpackForestF 0x63f18ee04c18dcb4458d0a5438d082418cc01f 4 10
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 11 bds_25 (dagTraceF m_25 s_25 6 f_25) (cur_25 0) s_25 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25 : treeBlockF 0 11 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 11 (dagTraceF m_25 s_25 6 f_25) cur_25) = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 11 (dagTraceF m_25 s_25 6 f_25) cur_25) i = true := fun _ h1 h2 => treeBlockF_at nb_25 h1 h2
theorem lb_25 : LowerBin m_25 s_25 g_25 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xff00ff00ff00ff00
def s_26 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_26 : Nat := 0x1500150015007700
def ep_26 : Nat := 0x620000000000000062000000000000000000040004000400000010001000100022001500150015004400
theorem epk_26 : ep_26 = edgePack 0xff00ff00ff00ff00 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 5, g_7), (m_14, s_14, 5, g_14), (m_17, s_17, 5, g_17)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_7
  · exact lb_14
  · exact lb_17
theorem sub_26 : ∀ b ∈ bds_26, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := fun _ => []
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 5 f_26) (cur_26 0) s_26 5 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 5 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xffff0000ffff
def s_27 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_27 : Nat := 0x15570000777f
def ep_27 : Nat := 0x622800000000000000000000004200000008000004020000000800001002000022200000155400004440
theorem epk_27 : ep_27 = edgePack 0xffff0000ffff g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 6, g_10), (m_19, s_19, 6, g_19), (m_11, s_11, 5, g_11), (m_12, s_12, 5, g_12), (m_13, s_13, 5, g_13), (m_14, s_14, 5, g_14), (m_8, s_8, 5, g_8), (m_1, s_1, 4, g_1), (m_0, s_0, 4, g_0), (m_3, s_3, 4, g_3)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_10
  · exact lb_19
  · exact lb_11
  · exact lb_12
  · exact lb_13
  · exact lb_14
  · exact lb_8
  · exact lb_1
  · exact lb_0
  · exact lb_3
theorem sub_27 : ∀ b ∈ bds_27, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_27_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x89810635ea8bd407a02eb25d6036d0671ace0184630806082c0057e0ac4e42d885010809f083d046b3cbc697802e045c00b6096c023a81ab402c8001 0x1ad484469408a5e02d290169283e48c04a3d01cad022558072941e14601c9e822158118be08c57045ad01ad485069408a5a1392502257c112b608957044a982652c4628e0493d02c98874484110ac0485402d340129900f4881b16c02cb40485900b2c0111440d0360131780b8ba1835d025aa812978074b204a5201d28826940092bc0595d034a70165080b274101360240b01f168098ac07b56025a700e924074820595a03cab0125380b29a0392e01c910120580b8bc05c5d0a9ae848d54074b203a51024ae8165240b2820593a03c9b012058090b805b5004ca801b178268b41245603629044d580b69c03a4901d208268e40b2b41015602c9c8264b80b24407c5f0ca2b81ed7c136b609b5703da9826d2c1368e04a5f02d2d816968094ae1725602d2981692c0b49404a470b1230128fc1347c05a3b0251b8168cc0b4640595f034af01656c0b2b4059570a0ab01654c0b2a40594b02ca501651c1e28c0593f01c9f0164ec0b26e0593301c990120980902c070200252e0349401449003a30024ae0165400c2600c05c0291800e5300f8bc0a34503d2d0129580948a04a3e0211901a5780f2b407956034a90125140727c0393203c2b01e968094ac03a3e01d190165680f2ac0494501c9f00e4c80925c0592d03c2b0120b80a4700704c029a201ed78076a403b4a031a30129780d4a40424a0252300e8f40946a0395a03cab00e5280628c0393e01c9e8124b80725a078560241701f17c0f8ae07b5f03dad81ed5c0f6a609b4b059a381297c094bc04a5b03d2d01295c094ac04a530352901292c1249404a47025230128fc0747c04a3b0251b8128cc074640495f024ad81e568092ae04956024a981252c1029404947024a30124fc0927c0493b0249b8124cc04264078560241701207ab269f4c347a3927d1892e7e48f322439511dca08de4629f2214b8d8a3c3850e0c277041377f897be84adf224ee21236f027ae411c6e06e2902f0e01383807c0202e0001f 15 32767 6 63 11 2047 21 2097151
def cc_27_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb72adc0b702dc0b606c84a82a12484021007c21f00712da48690174c5d017405c056c14b4092717343c80f003810c0810802080800200002 0x3b5805a5804a54442344215c039584115403950401443f01406a3c06a4e06a3e0482d0482506b5e06b4e3d34906b423c3413b25e3a246392440483d04835b645f06c5eb445bb245aab4579c4569445306c52903568b25f8a25b852577e2537b24f7424b03a49712476e24303a416915f6815b631575c1535914f0494d5214b059494f147049454c143059414912f4612b451273e1233805603b6808b443626c03a682d26403a602c2443506c03c5d3335d03a5d06a4e03a4203a3a2b23605951099500392d0492508c5a08b5603a5a08a5603a4d05941059290392103c5e03c5d3035d2d35503a4903a4103a3a08a360495d05959049550595103b500995006c5e2e45a2d45606c522c35603b4e03a5a2b25603a390494d05949049450594109939099290392108c5f3445703b5b03b5a3235603b5303b4b03b4a3134603a5f06a5e03a5b03a5a03a572f25603a5303a5203a4b03a4a03a472a2460895f0995b09957089530994b099470393f0993903933039310392f0392d0392b059290392704925039230392108c5e08b5a06a5e08a5a08a5606a5225145221310492d0592904925059210885608b5a03a5a08a5603a3d059310592903921088562113003a482001004b58263502534803a500493c059301f1202405c2124404a34212382004c 14 16383 6 63 11 2047 20 1048575
def cc_27_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a50c9cd3726e0c9579ae15c0b45592a146e8c1181e53c0744d19a032249c9011118a1981982100400000000 0x125302ca00494c0b280129702d286215c0b2b1845502ca860144be279784d2e80a099480928816d72d91c5a234b02b0125504d1c4e134aa248164c04c945514c0b28016502c12e05a50092a95c512b09e54134a60281717289ae0494c9a2814017270a605a589a4a8125701d2003b50964b80e962512a03a500b2b0125501ca003b58094b81694240ae47154136b026d401d280495c0b2a1104804d244314c07280264a01d1c43124 11 2047 4 15 11 2047 19 524287
def cc_27_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xe2771dc334c0ef1bc2e1b0ab195a509421484201789e0709c070148398e0344d02c8380c02100800 0x3b508425c03a588325403a508224481128801247f02409a4803b5c7a2587d1387c13470234099387712403a30099287724c03a4003a407a35c03b507924478128761247502403c5c7335c6f2407205c7024c03b586f35403a500495c04c5c6d4586c45404c506b3540494c059406a05405a5804a540795c0595807954059500493405948049446746c04c6804c64664606526c642600594804944059400493c05930 10 1023 4 15 11 2047 20 1048575
def cc_27_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xf41d8aa8d40a4348290520a4148204c00801001652c0504a01401e528a500a01402422144006108210010801 0x9f1509e050aa45e9945da935ea825e03a59a625203a5103a50a315e0495d0495c0595904955a015205951059509d05e9b35c06d6c9a564924649935c982389723496138951343c06406b5e06b4e9334906b42923410493d049359105e3a046390440495c059508f4588e4548d35403a408c05403b5808a5c03a5808a5403a5003a488946c8846003a488716c8616003a4003a3003a4003a40 11 2047 5 31 11 2047 20 1048575
def cc_27_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xe006e0b587a03b66b0ad800c00562aa0528a8833441a00d006803401a00d004492200f0860630010208004001430a0050000a000 0xbe35c03a5007924088240781403a50059500385003b6004a6c05a6007a34bf16c03968bd164039600695cbc1540883407824bb014dd35fdc35dd83579c35506b4fd634dd3347d034508a5fce25b03a5908a57cd25303a5106a4f08a4b08a4706a43c823b08a370795f0495dc615b059590795704955c5153059510694f0794b0794706943c013b079370792f0892b07927ba1230685e0684e380360882607816b546806c60b3454b8354b70549b354b556caa5649346406b5c3d06403a500495c05950b3356aa35503a3903a310493d05939049350593106c6caa4589a450b136cb026caf260ae16cad160ac06ca7250a215003c5ca515ca1150a735ca415c099509f05c05c5ca515ca4150a235ca125c09a500495c9e05c 13 8191 6 63 11 2047 20 1048575
def cc_27_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xab451123951c08c0c505f0ef806e3b701b80c85620b0053929c04621f10f807c03e01e04b105802228c145822c01408904012000 0x6b5f06b5d06b57e035506b4f06b4d06b47df34506a5f06a5b06a5706a5306a4f06a4b03a4906a4706a4303a4108a3b08a370695f0695b06957069530694f0494d0694b05949069470494506943059410793b079370792f0792b07927079230685606846a9364d23540684c3b034d5356a934603a4903a41cc2390494d059490494505941c4139a735ca235cdb46ca935c08a6cda2600796cd9160d406cd745e06c5d06b460685e0684e0882607816d535c06b4cd406c0684c3a0340683c06a4c06b5ed234e08a3507935d105e0684e39034088260781608b6c03b60cf2540882403b6808b64088340682403950cc46c03b68cb26c03a68ca26403a6008834c902407a6c05a6004964c71540781405a6807a640496c07824068140494404b5c05850c446c05a6804a64c316c05968c21640596007824c1014 13 8191 6 63 11 2047 20 1048575
def cc_27_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f81133226041cc77b0d85db0032cd6484bc35760a9d44a269401221a44035cc6b00d601a4233066600ac815802b005600ac0119009681200163800b 0x6c5e08c5a08c5606c5208b560595a089560394905939fe04d470450982d09b4a05a5a08a560695e0895a0895606952fc14a471460392e088560582e07c5f08c5707b5209b4a04a5f05a5b05a5a04a5708a5605a5305a4b04a4704a3d0695e08956fd1460392e0785f08857460470983d0582f04827fb01507c5f07c5707b5a06b5209b4a07a5a0495f0495b0795a0495704956049530494b049470393d04921f21200785f07857450470983d0481f0481703b6008b4404a6c05a6007a4407a34f816c03968eb164039600695cf0154ea14404a440702406c5208b5608a5e05a5204a4d0395a089560394df604d0582d060250381de70152002404c5e06c5207b5604b4e07a5e03a5203a4a04a460395a079560494e0394d0392e0392df404d048450382d1f0250381de601507b4f07b4706a4209a3a0394f0394b0394a0394707946039430393b039370392d0784f07847440370982d0381f0381708a34079340792403c5e03c5df135deb35507b4df034506a5e03a5903a5203a5103a5006a4e03a4903a4203a4103a3a08a360695e0495d04955059520694e0594905942059410593a079360392d0492507924ef05dbd0550784dbc0450382d088250581d0781503a50ec05c03b5003a500595006c5eed45aeb45606c52ea35603b4e03a4903a3905939e904d41045400350382d1e0250581d0301503b4ae734605a4ae62460695ee515abd15606952e414a411460393ebb0563f0460383e0582e0381e07c5ff745707b5e03b5b03b5303b5203b4b03b4af534604a5f08a5e05a5b04a5705a5305a5205a4b05a4a04a47f324603a3f03a3d04a35f22340395f0695e0395b0395a03957ee15603953039520394b0394a03947e81460393f0393e0393d0785fba0573e0470383f0383d1d0350582f0582d04827020250381f0381d03817e3015e145e06c5d06b5e06b4e08a35079350684606b5e06b4e03a5903a5108a350495d0595904955059510793506846 15 32767 6 63 11 2047 20 1048575
def cc_27_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xfcc3f903dc5ed3ada01a24b4406802bf456566ac7d580a225440284148227278e401a8835006418c7058e02e4e46d87e3ca369440202240005e8802f 0xd69e07b4701d2780e92c0748e03a4301d1d80e8dc0929e0494e024a581251c09286069420249d8264e80926e0493601c9780e4ac072540392701c9300e48c0d09e078473201b80e0bc0704e0481f04c0e81205c0902a05c5d339aec74d54074b203a51024aec344e80926c0485603c23012058098be04c5e02e2e812d7e406ba04b57025aa81ad3c0f68e04a5f0252f47c970094b603a590252b81294c094a403a518f12801a93c0f49607a47035218268ec1146e0495f024af0125740929e0494e024a58125240928606942024a08124ee18274049370249b0124bc092560892a02493812498092460485f8e02e81215c090aa0684f03c2398c0dc1305e088270240f85c0740902e048150262f01ad780d6ac05b4e01d2480e9041147208a3502cad01a5580b292059390249a81e4b80b2451a04d308229800d40929805940025a781ad1c0d68606a4f0352581a91c0d48608a3f0451d8228dc114660494f02ca58165280928e0694602ca18164ec0926e059330249781e4b80b2560492702c918164880d09e068478c01fc5c0dc1105e0882702c0f81205c0d69e06b4701d2780e92c0748e03a4301d1d80e8dc0929e0594b024a381650c0b2760493701c9780e4ac0724e039230342781a11cbe06e0382f01c1381607c0902e06b4f035a381253c0b2960594a024a381a5180b2860593b0249b81a13c0d08e5e03702c0f81205c0b4b406a5603d1f0168c8092bd1314a308a300e4f8072640592e0342f01a158ba08c0883e0441b0160b80904c0581e024a60165000d69e06b470352781a92c0d48e06a430451d8228dc0929e0594b02ca501251c0d28c0594302c9d8124dc0925e0792e02c9581249c0b246059220242781a11c0d0871103b8801b8220bc11056088270441181607c0902e058130362f81b15c0d6be06b5b035ab81ad4c1169608b470252f8129740b4b605a5a0252b81a958094aa05a4b025238128fc0f47c05a3b0251b8168cc0b4640495f024af0125740b29a0594b02ca501651e3228c059458b0a20164fc0727c0593d8a89e0164ec0b26e059358a09a0164cc072640592f02c970164b40d0be068572e0238220fc1106e0582f0241381607c0b03a0581a02c0b81605a2402b0f0140262f017174094bc03a590252900e944134a00495e02cae81a5380b284049358682e8121540b03b0901502e2f017174074b203a51024ae8165240b282049358582eb081540b03a0781504d2801696a124ac09a3e02d1901a57a102b4c2156034a900e4f807264c105604c1f0160b80b03c07b5f04dad826d5c0f6a604a5f02d2d816968094af0c25602d298129140947e09a3e02d1d8128dc0b46605a3202caf81a5780b2b60595a02cabc285580b2a605952024a28164fc0727c0593b02c9b8164cc072640785f6002b8260fc1306e0582f02c1681209c1004a0581f02c0e81605e0e02a06c5e03e2d01f1580d8a407b5601d2480e9040f2b404956024973d04880f0bc0484612013012058098be04c5e0262d81f168098ae04c560262981b1480f6ac04b4e03d2f81e96c0f4ae07a530252781292c0749204a470252180e904092be0495b03cad01255c092ac049530249c8124bc0925c0492b0249381248de62440785f03c2b81213e0a09a04847024228260bc4604e0481f0b00e81205c0902a06c5e03e2d01f1580d8a407b5601da700e9680f4ac03a4901d1c8124d40925203921818269281141303a0481501dad01ed580d4bc07a5a03d2b01a94a024944a24601d1f0265280928c0493901c9881e1580707c0382e0240b01f17c0f8ae03b5b01dad01ed58076a603b4b01d2f81a978074b603a5a01d2b81e958074a603a5201d2580e9280748f0224601d1f80e8f80747a0495f024af01256c092ae0495303ca901252c1329404947024a30124e4072660393103c2f81e15c9208e0383f01c1780e0b40704f000250240f8260740902e04815 15 32767 6 63 11 2047 21 2097151
def cc_27_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xe101b04b6006bc1ca37824ad8b5b00ad255a02b20cf9b85e70b02005c0007a18f305e6038d05e4eaf353c8a780479e8f0100793b20c6c18001a5800d 0xd6bc06b5601da700e9680d4ac03a4901d1c8125340b2920494502ca081e4e40f26a0792901c90cf81350608a8203501d2001ad1c0d68603a4b01d2501a9180748603a3b01d1981a53c0d29606947034a181e4fc0f2760793703c9980e4bc0f2520392301c9081a13c0d08f3c03f9d81b80e0bc0f03e07817035a781ad1c0749603a4301d1d81653c0b2960594702c9d8164dc0725e039230342781a11d0206e0382f02c0f81605c0d69e06b4701d2580e9280d48c03a4301d1d81252c0928e049430249d8124dc0725e0492901c9180e4840d09e068474001b80e0bc0903e0481701dad01ad5a6e4948324601d1f01e4e4072620492d02c948124940b2420685e0342b1fc1180707c0382e03c0f01e0580748006b4f035a380e92c0749406a4601d2180e8ec0d28e069439a89dcd04dc0725e039230342781a12c0d08e0684303c1d81e0dc0705e0782901c1180e0840f03e0781b03c0b81e04c0d8be06c5701dad80ed680d6ac03b4b01d2680e92c0749403a479e92300e9167448803a3f01d1f00e8f40d2be0695b034ab81a54c0f2960794701c9f81e4e4072660393101c9780e4b4072560392a02c94ce44a00724e0392602492ce049007246039210342f81a15cfc08e0383f01c1780e0b4070540382701c134d8096660480781f03c0b80f174074ba06a4e01d21016544132a00392d02492cc41740705b2d02501e2f00f1740749203a41024ae816564092aa059519782eb281540705a0882504ca800ed6a5a6ac06a5e9612d3289580d4a40993901c988124b40b2520492502c90b241580707c0382e04c0f00ed6c076b53035601da980e97c0d4bc03a5b01d2d00e95e5c4ac03a5301d2902257c132b609957044a980e4fc132720393301c9880e4bc0725a0392b02c9480e49c0924a0392301c9082217d900ae0383f01c1e89c0d40705e0382d01c13cac0941303e098170362f023168118ac06c52045ab0229680929a05949024a2816505ec2420885e0600b0231680d8a408b560452d02257c112b608957044a98125340b282f51210442f82215e5209a3102d04c0f82c05c0b8b204b5e035a700e964074a208a35024aa81a5280928c049350249702248a4e0ba6c0553581a81717a4a69a6c34501d2480e9040d2b404956024a28124b8112440685e024271a80d81104c048160262f817178098ba06b5f035ab812d3c0969a04b47931a281a97c0d4b606a570352981293c0949603a490252381290c0748208a3b0451b81256c0d2b404959024ab812558092a604951024a38125180928a0493b0249b8124bc0925c0492b0249381248c112440685f0342b81213c0909a04847920229a40dc1105e088270240f81205c0d8be07c57035af81ed6c0f6ae06b5304da5822d1c094be06a5e0252e81295c094aa05a5302d2901692c0b49404a4703d230128fc0b47605a3a0251b81e8d80b46604957024ab0125540b2960594a02ca381e5180b27e0393e02c9d8164dc0b2660393202c978164b80b25a0685f03c2b9a011c1307e0883702c178160b40904e0782502c0f8160740b02e0781502e2d01ed580968c03a4901d208125340926a6704d908228600740902a06a4f03d2381253c0929604947024a18124ac0924e0684f03c2399409c0903e04817 15 32767 6 63 11 2047 21 2097151
def cc_27_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e96f5a1ea03c447688ed01d02b8c56f88d529aa035016982cc1d435a8404a9895011261d54245a48007e48c8d10a221003048018 0x35ab00e924074820494d02ca48125140b2820685e034270220980f02c06b56035a301a97c0d4b606a570352981a93c0d49603a490352381a90c074820695f034ad81a55c0d2a60694f024a681a52c0b29206947024a281a50c0b2820792f03c9581e49c0f2460685f0342e81a15dac0aa0684f0342681a11eb408a0882f0441381e07c0f02e08b6c01db05609501148803b68045b2022d100d48807a6c02d30012592aa2a80794402d3401e9900f4880496c034a201ad713a0c8d10444881a00e964074a20495d02cac8125540b2a29d0566a0230d40b83403c9f05c4f02e5411b1aa6d808a6ca793001e5b29c2c09d05c035af01ad38114bf5725b01d2c82295eac4a603a510352782292c1148e06a430451a81e57c092bb5415b02cac81e55c092ab5315302ca881a53c0f29607947034a181e4d40f25e0892b03c93bdc48ea40bf5105da682ba701540d09ee004d69823b401152006a3402f0441386407c0f02e03c59035a701a928092ba05959024aa8165440f26a07921a582ea381551a06a03c5ea49a6a38d140d4b40494d02ca48125140b282079210342f2300d80f02c03c5e035af81ad5e9468a06a5a034af81a56c0d2ae0695302ca48125140f2760793703c9081a17c0d0af480454581b81e07c0f02e06c5f0462b81ad78076a603b5201da580ed281168c03a4b01d2500e91c1148c03a3f01d1f00e8f40d2be0795b03cab81a54c132960794701c9f80e4f40f26a0393301c9780e4b4072560592901c9381249407246039210342f82215d1408e0383f01c1e8220d40705e0382d01c138220941303e0781701e2d022d580929a05949024a28165051209b450451981680ed3c0969604b47025a181293c0948e06a3f03d1b81213c0908e0683f03c1ba1c09c0d69e08b47035210268e80b29e0394b02ca381650c0b2760593702c9681a13c1108e8603704c1681607c0b02e03c5d449aed04d56624740495d02cac8125540b2a20884601e2ed10d740d69e08b47035214c08e8092bb4315c02ca8d085400d29e0794b03ca381a50c132760793703c96d001740d09e088474281b8c80b41303e07817 15 32767 6 63 11 2047 21 2097151
def cur_27 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_27_10 (Nat.sub p 320)) (cc_27_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_27_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_27_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_27_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_27_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_27_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_27_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_27_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_27_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_27_0 p) (Nat.blt p 32)
def f_27 : Nat → Nat × Nat := unpackForestF 0xad04500b4fac254a6a5ba6a53aa954a695ba6953a685fa685da746ca7260a7160a685700b47a585da4345a4b4da404500a4f00a4ba2845a035da015ca0150a0b55a005d00a479f04d99a469d83f9d83799a4499928999249ba4a998259a13b9a1379982400a439885d95b569785d95a56963569625a9582500a3b9484d00a379385d9234592b4d920450094f0094b908458e35d8e25c8e2508eb558e05d009478d04d879468b83f8b837879448793c879348994a878158803b8803787814009438685d83a568585d83956842568415a838150093b8284d009378184d8024680a4a800250092f7f04d7d9467e14a7d8150092b009277c16c71c577b04d71b467a04d71a4671a3477b5d77b457785d7195674c5a7605c74c5674b567484d7194672346722467215a7214a718150092370c5e6fb556fb450084f5d35f5d35d6cc6c6ca606c9605d3576bc5e5d34d6a35c6a06c5d34768b4e6885e5d34567a545d25b5d25364c6c64a6c64a64648245d23b639545d15b5d15360c6c6096c60964608145d13b5d96c5f35c5d9645d9545d8145d123008475bb545b8541c45f5ad6c1c45b59b561c45a5636c5626c562605616c561605606c1c4574ec5e4eb5e4ea5e53b5c4ea525215c521504e95e50b5c50a5c4e9524f1504f0504e85e1c4564db5c4ad644ab5c4aa384aa344a9384a9341c45348b4948b414885e1c356464584645446354460541c25f1c25b4346c434604316c431601c2573fa5c3fa543fa443f9283f9243f8241c2533e1383e1341c24f3ab5c3aa443a9283ba4c3a9243a8241c24b3935c3905c1c2473824c37b541c243354583545435354350541c15f1c15b3246c324603226c322601c1572e95c2e9542e9442e93c2e9342e8141c1532d2382d2341c14f29a5c299442993c2a94c29934298141c14b2835c2805c1c1472714c26a541c1432525c252541c12f2395c239541c12b1c1271fa34219241f95c1f9541f9441f8141c1231cb491cb411ca5e1ca461ca441c056008371aa6c1a86c1545719b5d15356153461835d1525615c5a15c5615b5615a56152460082f0eb4a0ea4a12350123481205c0e9470f34a102381004c0f2460f1460e921008270d16c0d06c07c570c35d07a5607a460ab5d079560845a084560835608156079460081f062500605c01347053450124a0114a0384c01b4602b4401a4a0194601132008170001f 9 11
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 347 bds_27 (dagTraceF m_27 s_27 8 f_27) (cur_27 0) s_27 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_0 : treeBlockF 0 32 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 347 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_1 : treeBlockF 32 64 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 347 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_2 : treeBlockF 64 96 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 347 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_3 : treeBlockF 96 128 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 347 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_4 : treeBlockF 128 160 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 347 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_5 : treeBlockF 160 192 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 347 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_6 : treeBlockF 192 224 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 347 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_7 : treeBlockF 224 256 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 347 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_8 : treeBlockF 256 288 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 347 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_9 : treeBlockF 288 320 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 347 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_10 : treeBlockF 320 347 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 347 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
theorem nj_27_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 347 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_27_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_27_1 h1 h2)
theorem nj_27_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 347 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_1 (fun _ h1 h2 => treeBlockF_at nb_27_2 h1 h2)
theorem nj_27_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 347 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_2 (fun _ h1 h2 => treeBlockF_at nb_27_3 h1 h2)
theorem nj_27_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 347 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_3 (fun _ h1 h2 => treeBlockF_at nb_27_4 h1 h2)
theorem nj_27_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 347 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_4 (fun _ h1 h2 => treeBlockF_at nb_27_5 h1 h2)
theorem nj_27_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 347 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_5 (fun _ h1 h2 => treeBlockF_at nb_27_6 h1 h2)
theorem nj_27_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 347 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_6 (fun _ h1 h2 => treeBlockF_at nb_27_7 h1 h2)
theorem nj_27_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 347 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_7 (fun _ h1 h2 => treeBlockF_at nb_27_8 h1 h2)
theorem nj_27_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 347 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_8 (fun _ h1 h2 => treeBlockF_at nb_27_9 h1 h2)
theorem nj_27_10 : ∀ i, 0 ≤ i → i < 347 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 347 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_9 (fun _ h1 h2 => treeBlockF_at nb_27_10 h1 h2)
theorem nc_27 : ∀ i, 0 ≤ i → i < 347 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 347 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := nj_27_10
theorem lb_27 : LowerBin m_27 s_27 g_27 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xffff0000ffff0000
def s_28 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_28 : Nat := 0x15170000153f0000
def ep_28 : Nat := 0x280000000000000000000000020000002a000004060000040c000010120000103000001514000015000000
theorem epk_28 : ep_28 = edgePack 0xffff0000ffff0000 g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_15, s_15, 5, g_15), (m_20, s_20, 5, g_20)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_9
  · exact lb_15
  · exact lb_20
theorem sub_28 : ∀ b ∈ bds_28, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := fun _ => []
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 5 f_28) (cur_28 0) s_28 5 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 5 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xffffffff
def s_29 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_29 : Nat := 0x153f777f
def ep_29 : Nat := 0x624000000000002a000800000000040c000800000000103022200000000015004440
theorem epk_29 : ep_29 = edgePack 0xffffffff g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 5, g_16), (m_17, s_17, 5, g_17), (m_4, s_4, 4, g_4)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_16
  · exact lb_17
  · exact lb_4
theorem sub_29 : ∀ b ∈ bds_29, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := fun _ => []
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 5 f_29) (cur_29 0) s_29 5 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 5 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xffffffff00000000
def s_30 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_30 : Nat := 0x1517155700000000
def ep_30 : Nat := 0x40000000000002004200000000040604020000000010121002000000001514155400000000
theorem epk_30 : ep_30 = edgePack 0xffffffff00000000 g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 6, g_19), (m_18, s_18, 5, g_18), (m_20, s_20, 5, g_20)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_19
  · exact lb_18
  · exact lb_20
theorem sub_30 : ∀ b ∈ bds_30, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := fun _ => []
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 6 f_30) (cur_30 0) s_30 6 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 6 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def g_31 : Nat := 0x15171557153f777f
def ep_31 : Nat := 0x286228000000400000624000020042002a000804060402040c000810121002103022201514155415004440
theorem epk_31 : ep_31 = edgePack fullMask g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_27, s_27, 9, g_27), (m_24, s_24, 8, g_24), (m_21, s_21, 7, g_21), (m_25, s_25, 7, g_25), (m_22, s_22, 7, g_22), (m_30, s_30, 7, g_30), (m_29, s_29, 6, g_29), (m_23, s_23, 6, g_23), (m_26, s_26, 6, g_26), (m_6, s_6, 5, g_6), (m_17, s_17, 5, g_17), (m_18, s_18, 5, g_18), (m_28, s_28, 6, g_28), (m_7, s_7, 5, g_7), (m_1, s_1, 4, g_1), (m_16, s_16, 5, g_16), (m_20, s_20, 5, g_20), (m_9, s_9, 5, g_9), (m_15, s_15, 5, g_15), (m_4, s_4, 4, g_4), (m_2, s_2, 4, g_2), (m_10, s_10, 6, g_10), (m_19, s_19, 6, g_19), (m_5, s_5, 4, g_5), (m_13, s_13, 5, g_13), (m_14, s_14, 5, g_14), (m_12, s_12, 5, g_12), (m_11, s_11, 5, g_11)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_27
  · exact lb_24
  · exact lb_21
  · exact lb_25
  · exact lb_22
  · exact lb_30
  · exact lb_29
  · exact lb_23
  · exact lb_26
  · exact lb_6
  · exact lb_17
  · exact lb_18
  · exact lb_28
  · exact lb_7
  · exact lb_1
  · exact lb_16
  · exact lb_20
  · exact lb_9
  · exact lb_15
  · exact lb_4
  · exact lb_2
  · exact lb_10
  · exact lb_19
  · exact lb_5
  · exact lb_13
  · exact lb_14
  · exact lb_12
  · exact lb_11
theorem sub_31 : ∀ b ∈ bds_31, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_31_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa600a306a300a1049f839f809b889b809984980398009800958594039302930093008e898d038d008d008d008d00870c66424fad4d844a072e3810bb00a00001 0x3ece80791b004524003a4400b09001211003db6006a600192c000e1800e2bc005d68036ac80175e002eba0195680074f80229c0084b800a87c00b0e001edb00353000c9600070c005d5a00b2b2007b5c028af801f5e003eba01357001268801716003db200835401b8d801ed7007ab500e56601b8bc013174025a3008a4900948201612402420805d6800f6b8012d3005a3500a46600b8b2024d98025af00834e0114b20229440451c80585900b0a20160d41b2b783456b066ad40c159c10ab301d5630348de0131ac0c233804c6300b8be01717802e2e81536f0246ce044d7c03dae81035700f6aa012d3c069a680c34700e68a00e9bc04535803a670114c600e97c01d2e808a5b00d4b200e95c01d2a808a530114a200e93c04525808a4900748e01290c04520808a3b00746e0161bc02c3580586700b0c601217c0242e80385b0070b201615c0242a8058530070a201213c02c2580584900b08e01210c02c2080583b00b06e0160bc01c15803827013ade0275ac04eb3809d6300f8de01f1ac04e35007c6700f8cc01f18c03e2f804c5e00f8b603716803e2b807c5600f8a601314803dab005b4e0074de0229ac01d33808a630074be02296c01d2b808a5300f49601a92403d1c80586f00b0d601619c02c3180585f00b0b601615c02c2980384b0070920160e402c1780382b00704e0129700352c00ba540094a002e9f00353c00ba7400d4e00425c00343e00587001dade0115ac01ab380ed6301b8de03719c06e2f80dc570076de00edac045b5003b670076cc00ed8c01daf803b5b0076ae00ed4c01da5803b4700d4de01a9ac03535006a670174cc01a98c0352f804a5e00d4b601a9680352b80ba5600d4a601294803525806a4a00d48e01e91802c3780586b00b0ce01618c02c2f80585b00b0ae01614c02c2580584700707600e0e801c1c80383700706c00e09c01c13003825156ade2955ac49ab388c56310e8de20119c3d22f86d4570076de022dac01db3808b630076be022d6c01dab808b5301169600ed1c02cb780596b00b2ce01658c02caf80595b00b2ae01654c02ca580594700b27e0164f401c9d80393a00726e00e4d802c9a80586f00b0d60161a802c3383806600b0c601617c0242f00585b00b0b401615c0302b0058530090a401612c02c2500584700a08c0160fc0101f00583d00703e00e07801c0eeed45fdbe8b772d15edca29da035fab86af4bcd3e779a3ce825f9a64b728895e49929c8724f87c49707c91e03921bd123b78646eefc17dbc82db1c05761c0a6bc813d47025a280473e20867800ecc881b93202f22c0562bc09c0081180003f 16 65535 7 127 11 2047 23 8388607
def cc_31_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa1027839c0a7009c0248a55f5540520d4414f08f523d00f403424d003400d00310cac62b00a0328008c523008c023007c41c0c05b0100001 0x5c6409688325202eb0109600faf8f95e03eba3d57078ac8131e0523a3b4640f6e8e8d902eb785d6e0badbb11bf5a36e846b098d39519d0a32e0463098c375176d22dd84579a8ab30dbc3db6cb3670f6cb24d7641abc43557e69ee4d1c453586a69074ce2298c453088a5b114b20e95c452883a4f114960e91c452188a3b0746e0e1ac1c34858670b0c60e1842c2d858590b0ae161442c278584b0b08e1610c2c1d858370b05e160b41c158382a0704e0e0982c12b557836ac8dd19102323567c5ece8715b4cab29b4665e8ca171682e2b0f35d166aa1ed343da283a4d114920e91445208484d0b092121142c20af5683eac0c91f189be03a7c114e0425c0543e03870504c0985802c3007b6c544d83698128b00f86c0b0c01b5b1513003860506d836d8120b00686c0b0c098db129b0242600b0c00f5b07d30069605eadc795b572372d46d586dc1edb43db607b65566c438d3451a2a926e074da1a9a41d32a72620d4c21a98118b10c960440dc161b41c34858650b0c40e1841c302046c 14 16383 6 63 11 2047 19 524287
def cc_31_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xea0d4bd40d02c27c20acbac0ac0aa1aa0a81a42a409a59a098163b5c35445214093843803803801af1a01a018116100b 0x5f56e098d213186da2ade355114b2161642c168382a0704c1609426b010960b8af8135c02e3e04c78368e8131c2da3204e7c0bcf0179d027385946c098c00e9f0453810970150f8161c2b1a212960a22c01618026b012a6ca24c13c1b02c304f06009adc175a426b105d6109ac15d178262cd5452098a350db5e1b2c334d7668b4c9b84534d2262114c34058884b04e06e0b0d2161882c308582d070540e0982c1285d680f6e918d906ebe07b6c074f8229c084b00dd6e948aa22964451c858590b05a0e0a81c13058250bcf01edb01d3e08a700bad31d1b5e232c635e7468d149b845348da62114c2161a42c308582d070540e0982c1287b6c09ac0135e072ba43564848f8131e20a3a04c70808c81edf0452403a44 12 4095 5 31 11 2047 19 524287
def cc_31_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xd40f3c5cf030cc93c23c48d0a0ca83020038001f047c01d867409c436140c312b147cc1e04741191064019003ca0f003420d002830124001 0x1fc1f0703a43064130f8161e2083a05870800c9f11aa0a3304c5a096ac0e934352483a4509482121341c248484507082139ebf33b04d7afaaec13198262b03b5d096b422d6445ac04b56076aa0ed5025a88495d0b2b21655424a88593d072740e4d82c9a8587a7e0ec121b824368486c090d4121982c328d064090c412178242e8485c090b4161642c2c048560b0abec150242904851090a0360f82c1e8381e0703af81702c2c098540b0a00e9b0343603b7c116e0429c034be05970f00f8161e03c3a05870780c812173b02a07844e80f8281d1d83207844116e1c81f03c3a3a06409098241102eb604b5c074d83258034363e56adeacc131641d2e86a59074aa1a944451c8585d070b2161541c288582d070540e0982c12f967aeecedd55eb9abb71476098dc131781db688b69076ca22d8445a48596d0b2d2165942cb0859450b27a0e4e81c9b059350b0f4e41db80370586ddc0d8161a82c34858680f0cc161943c32058620b0c216180242f0585d090b816168602b058550e0a8121482c22878441b07c160f41c0f0381d09af8175a3523c2e474ae8c8175a82eb35c46ab28ccb9158da2a87b5d0f6aa229644528858590b0a39115084b06a57c09ae06d1d34a3204e7cceaf8b91b31a306637c074f8229c084b80a87c070e1911b311a204c68c48c95915026bc63574aaac8b51f02e326134411490425202c2410948 14 16383 6 63 11 2047 19 524287
def cc_31_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x91012106343c6808b870742081c0828100fe11e462e795c80b31966028d05180943ceaf9d4035946b00c0591d9238042147c20f411d842e340170000 0x4f05405e7c9e27c0aa709d17005878220744e05405e7c04d6c9b17004d6d04d6504c6904c6107b6d07b657f34d7434503a6d06a6903a6506a610586d038690586503861961600686c058600ba6c0386009b6c962601696c0386005e7c1957c5947c09b7c982702926c972601197095160038702206c0586004e7e04e7d04d6904d61a347d774757e45d73455a237e03b7d03b7c08b7903b75a137208b7108b709f27210a709c17e0597d0a97c05979059750597205971059700593d0393a03936059359a07e0587d9907c0587a05879058789407605875210740587205871058700586d0586a58066058654d0640485e0585a18056048520584a098460303e0583d0381e0381d9205c05858078540585005848078440593d0393a03936059350485e0485a04856048529004e0584a07846058420e83e0583d0381e0381d04d6504c5e04c5a04c5604c5207b4d07b458e24a06a490384a038490582d0382a038260582504e7504d6e914558f45408b5908b5803b5503b5410a580595905958059550a9540593d0393a03936059350486e0486a04866048620585905858058558d0540584a098460e83e0583d0381e0381d03b7c08b7010a700697c059708b07c0587816074058704a0648945d04c591645504c5106a5908a39038590582d0382a038260582504d698a56508b6903b6508b4905969059650593d0393a03936059350587549074058690586805865880640485e0585a15056048520d83e0583d0381e0381d470741406c05868860640586008e7c05878078744505405e7c03a6c0686c1446d04c698246504c617234603a6d06a6903a6506a610586d0386905865038618557d04d797757504d71714568437e03b7d03b7c08b7903b750db7208b7108b700597d0597905975059710593d0393a03936059358307e0587d8107c0587a05879058780787605875078740587205871058700586d0586a4806605865440640485e0585a12056048520d83e0583d0381e0381d 15 32767 6 63 11 2047 20 1048575
def cc_31_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xec00ea04e883e409e400e400db12db00db00d904c528ab34a1938b2d6eb94e414e004a87448c371b3700320a32002f85269210ac10010d060987058804820009 0x5d1b42f8d60076a8b713004d2c01e8e16c04007b6801db22e4d600f69003a6c055302d44c1780d8058605d22eae51541d6d403b6601dae80ed54074ac03a5503d2501e9180747403a36034330161940b0ba0585502c16816094074b80aa505b02e0161401d8b60ec57075abadcd3d6a68e03a5b0752d00e95c074ac03a4f01d2580e91c0748603a3b01d1b83256c1d2ae0e94f064a583a51c192860c93b0749b80e4ac0b0ae0685602c2a81613c0b0960584702c218160ec0b06e0382f01c1700e0ac0704e0382301c1101607c1dad60ed6707633af517d768ae03b6b01db380ed7c076b6b835a01dab80ed58076a603b4b04da500ed1c0768c03a6b0753500e99c074cc03a5f01d2d80e95c074a603a4b01d2380e8fc0747c03a3d01c992d04c00b0ce0686602c3281617c0b0b60585702c2981612c0b08e0383f01c1f0160f40705e0382e01c1580e0a40704e0382301c110160840badc05d6d0363701b1881f69a0fb450552d00e9580749a03a45034b701a5880728c0394503c9d01e4d807254039260343101717c0b8bc05c5d035af81ad6c0d6ae06b53075a583ad1c0d4be06a570752383e8fc1f46e0395f01cad80e564072ae0395301ca880e52c152940394701ca300e4fc072760393701c9980e4ac0724e0685f0342f01a16c0d0ae068530342903212c1d08e0e83f0641d83a0dc190660c82b0741380e06c0bade05d6e02eb681b1bc0d8d606c670363183b16c1d8ae06b6f035b383ad5c1f69e0fb4701d3580e9a4074ce03a6301d3080e96c074b203a5701d2880e93c07496b224a01d2380e9180748603a3b04d1d00e8dc0746c0396f01cb700e5ac072d20396701cb181a588072c20395b054ad00e55c072ac0394f01ca580e51c072860393b01c9b80e4bc0725c0392d0343100e089620400ed6f892b5c3159c1dac60ec6f83233c0117de48ae03b6f01db5bb0da8076ce03b6601db180ed7c076bc03b5b6a1ad00ed5c076ac03b53025a900ed2da669403b4701da300e9bc074d6d126a01d3380e998074c603a5f01d2d80e95c074a603a4b01d2380e8fc0747c03a3d01c992fc4c00d0de0586b5983501a19d600cc058630342f81616c0d0ae0585302c2581a11c0707e0383e0101e80e0bc0705c0382b01c1480e08c070440582101db6022d80bc0e8ae06c02c3401e1900b0c005c5d0262c86d154098a207b5d03daa81a964070b20582d01c1500e0980b04a04d7954ab2ab5194116d203b6502cb48165940b27a0393a01c9b0164d40b0ea5d07402c348161a00b0caac0640242f016168340ac0485202c250261181d07c0583d01c0f00e074076f808b700853801a5f00b2e0aa07c02c3c06c1d00b0e05b0645402e0161600f0a80585003c220135b409aca05c6a0da33013168098ac04b5d3b1aa81ed340f68a03a4d0352480e914094820484d01c248121140708204e7d0273aaa55d809aea04c6d3aa328131754e8aa03b5d045ac80ed54096a20495d02cac816554092a20593d01c9d00e4d80b26a0587a2d03b0121b8090d40486602431012178090ba0485c0242d0161640b0b00485602c2aa98150090a404851024280161281308c0403e02c1e80e0780703a05b6c03c3e0161e1480e8058702a03201612011cf812a704f0be0165c00b0f0290742982a00edf1404e00a97c02cb80161e12e0e8520644c01a1441912c06812b7c501b82745f00b2e09b07c02c3c2541d00b0e050064 16 65535 7 127 11 2047 21 2097151
def cc_31_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xef12ed04ed00ed00ec81ec80e294df86df80de03ba48a13297937d357b046d1c6d005d205d005118510051004518430440064000400040003e832d2318a90031 0xe045ddf4550ea66dc2650ea560ea5507a4a07a4603a3e03a3a03a3603a321492a0c9280682d05829068250582103d7c0ed6cdc2680ea600ec6cdc56e0ed6d03c6e03c6d03c6c03c650ec5ddb45507b6d07b65da34dd934503a6d03a6903a6503a610686d04869068650486107b540fa640aa4c03a44058280682403d64d646407a480ed6f0ed6e04d6beb56704d630ed620ec6fe746704c5fe645de5457e245503b6f03b6bd236a03b6703b6603b6303b5f03b5d03b5b03b5703b5503b5303b4b03b470ea6fe126bde26add267d82660ea6303a5703a5603a55d724b07a4ad524707a4603a3f03a3e03a3b03a3a03a3703a3603a3303a320686f0586bb806a06867b2066058630485f0685d0585b0685706855048530584b068470383f0383b038330682f0682d0482b048290682706825058230482109d6f09d6b09d6709d6307c6e07c5603b6f03b6b09b6a03b6703b6603b6303b5f03b5b03b5703b5303b4507a6f07a6b07a6a07a6709a6607a6307a5f04a5e07a5b07a5a07a570fa5607a5304a5203a4503a3b03a3a0686f0586b0986a0686709866058630685f0585b0685705853068450383f0383b038330682f0682d13c5d13c5503b5603b5507b4a07b4603a6603a650aa5d0aa550aa3d0aa350a92a0e86a0a8660685d068550683d068350ed6b0ed670ec6713c5f13c5703b6b03b6703b5f03b5bd235a03b5703b5603b5303b4b09b4a03b4703b4603a6703a6603a650aa5f08a5b0aa5708a5308a4b0aa4703a3f03a3e0aa3d03932c01300a92a0586b0e86a068670a8660685f0585b06857058530584b068470383f0383e0883d0682f0882e0582b058290682705823088220582103a4c08a400684c0584004d6d04d650ec6604c6504b5dc535504b4dd03450ea6a03a6603a4d03a4903a4503a410495d0e9550494d0c9490e945049410e86a0e8660484d0584906845048410382e0382204d6e04d6d04c5904c51ce36dc6365ca34dc434503a6d03a6903a6503a610ea5a03a560e96e0e96d0e96c0c9690e965119620c9610c9600e94d0e9450686d0586906865058610e85a0e8560382e03822cc46d04c69c646504c61c334603a6d03a6903a6503a610ea5a03a560e96d0c9690e9650c9610e9350686d0586906865058610e85a0e8560382e0382204d6aca56604c6ac946604b5604b4613a6a03a6603a4d03a4903a4503a410494d0c9490e94504941b706a0f8660484d0584906845048410382e0382203a4c08a400684c0584003a6c08a600e96c0c9600686c0586003a5c13a500685cc756ac6566c546ac4466c336604b5e04b4e13a6a03a6603a5e03a5d03a5c03a5903a5513a5203a510aa5003a390e95d0c9590e9550c951b506a0f8660f85e0685d0685c0585906855c20520585105850068350382e038220ec5b0ec570eb5713b4f13b4703a5703a5603a550aa4f08a4b0aa4708a4308a3b0aa370c95b0e9570e94f0c94b0e9470c9430c93b0e9370a92b0a92a0585b0e85a068570a8560684f0584b06847058430583b068370682f0882e0582b0682705823088220681f0ec5fcf45bcd4570ec530eb5fcb357c834fc134703a5f03a5bc025a03a5703a5603a5303a4f03a4b03a4703a4303a3b03a370e95f0c95b0e9570c9530e94f0c94b0e9470c9430c93b0e9370392b0685f0585bb405a06857b1056058530684f0584b06847058430583b068370382f0382e0382b03823038220681f 16 65535 7 127 11 2047 20 1048575
def cc_31_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xec0f88ae203784de03684da03545d30b3c4c332ec87cfdf007619d417501b4838d4d043304cc03300b071f34607180060004500040000000 0x7a300c9200582003b7c07b7803b74fe37003a7c08a7010970c61300687c05870fc35804b5007b48c5130df378fa37007b48c413007b78f8370e434804b40c313003a6c04a4803c6007a600c96005860ee26af526603a5e03a3e03a3a03a3603a32068450682d05829068250582107b6803b64e335807b4803a6c13a60c21300686cff67afd676fb57af9576f747604c6e04c5eed37a03b7603b6e03b6d03b6c07b6a03b6907b6803b6603b6503b64f636203b61f436003b5ee535a03b59e235803b5604b5203b5104b5003b4907b4813a7a03a7603a6e03a6d03a6c03a6903a6513a6203a610aa6003a4903a3e03a3d03932c1130bb07a0f8760f86e0686d0686c0586906865f30620586105860068450383e0d83d0382e038290382205821e026804a6004a5cf12580ea5404a5003a54ef6780ea6c07a6807a64ee260df25804a5007a480ed6b0ed670ec67f045fed45703b6d03b6b03b6703b6503b5f03b5b03b5703b5303b4b03b4703a6703a6603a650ea5f04a5e0ea5bde25a0ea570ea560ea5304a520ea4b07a4a0ea4707a4603a3b03a3a03a3703a3603a330686d0586b06867068650685f0585b06857058530584b068470383f0383b038330682f0682d06827068250582303a7803a74db2641297003a54ea57c04d70e4454e927c07a7807a74e827004c5613b6a03b6603b5d03b55e026ada26604a560fa55ba06a0f8660485d0685504c5c03b6c0ab6003a6407a440686c05860e446604c5e13b6a03b6603b5e03b5d03b5513b5203b49df26ad926603a55d6245b906a0f8660f85e0685d06855e3052068450eb7cdc3740ea6412928 14 16383 6 63 11 2047 20 1048575
def cc_31_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x9512c36e60b210580814338709bb10c5b0539ea9c01441498143f991fc00f80c79853c019ac68a268510026c3934049706421315d68ae00540627851380878480a64000a 0xec5b0762b83ad5c2769e13b4701d2d80e95c0749e03a4b01d2380e90c0747603a3701cad83253c192960c947064a18324ec1926e0392f01c9580e49c0b0b60585702c2781612c0b08e0584302c1d8160dc0705e0382701c1181606c0b02e0581301eb780f5b807ada0ac6f0763682b1ac098d20ac670563282b18c098c20ec5b0762b82adbc0f6da0ab6703db283ad5c2769e13b4701d3780e9b4074d603a6701d3280e974074b603a5701d2a80e93c0749603a4701d2180e8ec0746e0a9628f0b00161ac0b0d20586702c318161840b0b60585902c2b8161440b09e0584b02c2381610c0b0760583701c178160b40704e0382501c1183b5b636aca0ac660563280f168078ac07b4d03da280e9340749203a4501d208121340b0920484502c2080f5e007ae91b56801d3e02a9c0212e00ad6f056b5c715a815ace0ad66056b183b1bc098d71a4670263180f17c078bc03c5d075b784ed9c156be07b5d055ab81ed540969e13b4701d3780e9ac074ce03a6301d2f80e974074b603a5901d2b80e954074a603a5101d2780e9340749603a4701d2280e90c0747603a3702c378161ac0b0d4058670543301618c090be0485d02c2d8161640b0ae0485502c298161440909e0584b02c2481611c090860584102c1d8160dc0705e0382701c11826da8136cc07b5603daa80e8d40b0d40986602c1c8275bc13ad609d6704eb181f1bc0f8d609c6a03e3381f1980f8c607c5f0262f01f16e308b407c5703e2b01f14c098a407b6e03dab00ed38074de03a6b01d3380e98c074be03a5b01d2b80e94c0748e03a4501d1a8161bc0b0d60586a02c338261980b0c60585f02c2d81615c0b0a60584b02c248160e40705e0382701c1183b5be60ad72b567076b183b1be528cf2645f9022b80edbc076d603b6701db180ed7c076b603b5701da980ed2c0768e0596f02cb58165a80b2cf1f16602cb181657c0b2b60595702ca981652c0b28e0393f01c9f0164f40726e0393501c9980e4c8070de0386b01c3500e19e3a0cc0386301c2f812178070b60385a01c2bc64158070a60385201c2580e1280708f1704601c1b80e0d80706a0381f02c0f00e074076b807b5801daa454d400f69003a5c045283404c00d0b8058500262ebf11541d6d403b660753500e998074b403a5603d2501e9180747c03a3a01d1b00e8c81d0d40e866034168120a40904a048210273e8139d41daec04d7502636bed194098bb14455075bd00edd8076dc04b6a01db3012d88076bc03b5d01dae012d68076b31335801dab00ed54076a804b5201da8812d401369403b460753d00e9d8074ba03a5901d2a80e9440747c03a3d01c9933c4c01d0f40e8760242e8161640d0aa0485101c1f0100f40705c0382901c11016084076f91137801dba01edc00f690ce13001d3a36c9901d4a81497008c9400e9f0292e01192082a2ebe91541d6d403b660253500e998074bc03a5203d2501e9180747c03a3a01d1b00e8c8292440c9200743503a1980707c0383901c190160c40d05a058290341281608409cfc04e7d026b4813586208fafd4758222ebe5154076fc03b7d01dbe43cde8076f2de37801dbb00edd4076e90e37201db8c34dc01d6d403b6601daf3acd68076ac04b5204da500ed18074fa03a7901d3a80e9c41d4d403a6601d1f00e8f4292e41297001c993344c00d0fa058790343a8161c41d0d40e86601c1f00c0f40705c0382901c11016084076d90b36801db23a0d81d46b004b506609800e9f00f4a00c95002c283e11581d6d403b660252f3a096a104ac04a5201d1f00e8e80746c03a320743503a1980707205831034168160a40d04a05821852be8135e5faaea04d717ba2b00edf8076fa03b7c03dbd00ede40f6f003b7601dba80edd2126e403b71839b803ada8076cc03b5e739ad00ed58096a403a7d01d3c80e9d4074e20ea6a01d3300e8f80747a039326589801a1f40b0f20687502c3883a1a81d0cc0383e06c1e80e0b8070520382202c10b80de20a6e0ca13001dbe3c4de0076e809b706489800f1b0098ac13b6a01db33c49aa044cc03a5601d1f00e8e80746c03a325f03503e1980707205831034168120a40904a048210273d4119d809af50357602633013159e06f403b7601db7012da8076d2e636801db3012d88076c204b6001daf00ed74076b804b5a01dacc04d60076ac03b5501daa012d48076a204b5009d3d00e9d8074ba03a5901d2a80e9440747c03a3d01c993204c17a0f40f8760242e8161640d0aa0485101c1f0360f40705c0382901c11016085de6f003b5c04dac00ed51dc6a003a5c0452831c4c00d0b805850 17 131071 7 127 11 2047 21 2097151
def cc_31_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x98434c2025d092e809700cac1a5209228d80e13de51c05ec92e555ea9c1d205c8d8545c222a090d106cb43542150b4a80052041d970e0186712330119408c40c2f66002f 0x1b5e017ae93f5680bcb801a1f00b0e13d56805eb20229a0074c806c5805ebe01f5e00fae93b5709d23e0131c00dad007b5c01d360229800d8bc06c5d03dae81ed54074cc03a650452e822954112540385d01c2a81a1340d08a0bd6f05eb5d095a817ace0bd6605eb1d011bc098d73e4670263181b17c0d8bc06c5d9e1b7ce4d9c176be07b5d05dab81ed540969f3834701d378229ae6e4d403a6705d3302298c074be03a5d02d2d816964074ae03a55045298169440749e08a4b0452480e91c0948608a410451d80e8dc0d0de0586b0343381618c0d0be0385d02c2d812164070ae03855024298121440909e0684d02c2581a11c0d08a0484302c1d81a0dc070560382702c118275a813acc09c6e04e3101b1780d8ba08a6a04d3300e974114b203a5504528822924114820685d0242c81a154090a20684d034228275bc13ad609d6704eb181f158076de08b6b045b500ed9c136cc08b6301daf822d6c076ae08b530353781a9ac0d4d406a6704d3301a98c0d4be04a5e0352d81a9680d4af35256035298129480d48a06a3f0451f01a8f40d0de0586b0343381618c0d0be0585b0342b81614c070760383702c1981a09c0d04c0682504eb78275ac13ace09d6303e3781f1ac138d407c6703e3301f18c0f8be04c5e03e2d8371680f8ae07c5603e298131480d69c03a6f045358269a8074ce09a660453180e97c114b603a570452981692c0b49207a39034378161ac0d0ce058630342f81616c0d0ae0585301c2380e1140d06a0382b01c1381608f1eadf8d56bbe2b3ddd58eea8df72467b7a2fd9d15c076de08b6bb21b500ed9eba6cc08b6301daf822d6c076ae08b53045a580ed1c174de06a6bab13502e99e964cc06a6305d2f8129780d4b74325a05d2bcd89580d4a604a5203525cd09281748f3324602d1f8168f80b47a0686f02c3581a19c0b0c60685f02c2d81a15c0b0a60584b0342380e0ec070740583901c1b80e0d80b0660583101c1380e0980704a0695c02ca802a170070b00785401c2801e11009cfa04e75076bb0135d4098db234650262ecc5154076ba03b5901daa80ed440b2f40e976024ae8165640b2aa0495101c9f0164f40726a0393201c3d03a1d8090dc0386a0243300e188090bc0385d0242e00e168070b2038580242b00e154150a80385201c2880e140070940984601c1b00e0d40b03c0381d03c3e00e1e0150e80387003c2200edf0294e0038780543a00f9f0292e003e7c8dabe03b1f0074f803a6c055300465c0292c004e7e0273e8135a409ac32f47d9223aca1176448aa03b7e01dbe80edf0076f203b75971b900edc4156e014a72085380165f40b2f20597502cb88165a81d2cc0393e02c9e80e4d4072652d07e01c3e82a1f0070f40387901c3c4b01d8070ea0a87401c3900e1c4070e00386a07433012178070b51a05601c2900e1281308c0383601c1a8160780703a0a86c01c3402a190070c12a57d026bcc915d409ae32145601dbf00edf4076f803b7901dba84edc8076e20ab7002cbe8165e40b2ea0597102cb503a5980727c0593d01c9a80e4c8270fc0387d0543e00e1e8070f20387803c3b00e1d40f0e80387201c3880e1c0070d40e8660242f00e168270ac0385201c1b00e0d40b03c0381d04c3e00e1e0150e8038700273d4a19d809af52757602633013158076ba04b5a01dac82ad60076ac03b5501daa00ed440b2f413976024ae8165640b2aa0495101c9f0164f40726a0393201c3d04e1d8090dc0386a0243300e188090bc0385d0242e00e168070b2038580242b00e154150a80385201c2880e1400706c0383502c0f00e0740d2b8059500542e00e160130a80385001dbe022dc0214e00697c02cb802a1f0070f00787401c3801e1100f0880ab700543e01e1d24acf52467691abd4895da428ec04c6e0262f00edb4076d203b6501db080ed240b2f41397609cb70165b4152d80596902cb28165880b2c20596002ca280e4f80b27a0393501c9900e1e8270ec1386e01c3682a1b0070d40386901c3401e198070ca0786401c3100e184070c00485e01c2d04e158070a40384503c2200e0d80706a0581e01c0e8175bc0badc05d6d0563781b1ac0d8ce0ac630762d83b15c156de06b67075ab84ed3c2768e03a6f01d3580e9a4074ce03a6301d3080e96c074ae03a4f01d2580e91c0748603a3b01d1b82a588070de0a86e01c3680e16c070ae0384f01c2580e1280708e0a84601c2180e0ec070740383704c1b00e09c0704c03825 17 131071 7 127 11 2047 21 2097151
def cc_31_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc8b49c2843ce0a9c01380248a40e16962c4398802f865e82b4256412c805708ad055029c77360a6618cc0164d2c805900928057402a005000028000 0x7af15f5700352c01e9500f47003d6f01eb70235b4078de03c6b01e3380f18ec68b76245701db780edb8076ce03b62b09abd80d3ebc68e03a6f01d3702e9b40d4b60ba5705d2781a92e8e4940ba4705d2301a90c0d47609a3a05d1b8268d8070de0386b01c3480e19c070c60586102c2d81a15c0d09e0584b0342381610c0b0760683701c1380e0980704a04a6cad1320129700d4b00ba54025280464a0094f806a7805d3a0129c0094b9592540a4b80464a00d0f80587005eb502f59ab48d5594660362f01b1740f6ba07b5501d2e822964074aa08a51045248229040d0ba048590342a8121440d09a0684508e2d84715c1b6ae0db4f06da382296c074ae03a4f0452580e91c1148608a3b01d1b82e56c1929e0c94b064a383250c192760c9370449181616c0d0ae0684f02c2581a11c0b0860583b0341b80e0ac0704e058230340fd715aeb6ace0dc6706e2f83715c116d603b6701daf822d6c076ae08b53045a580ed1c0d4ce0ba660353281a97c094bc06a5b0352d01a95eb04ac06a530252901a92c0d49406a4703d2301a8fc1147c06a3d0349555c4a00b0d6068670342f81616c0d0ae0585302c2581a11c070760383a01c1b80e0d80b066068270341301a0940dad406d66aa235549198178ac0bc5503dae81ed54114b208a510342e81a1540b09205841aa2be0135c00d8f804c7805e3a0131c00b0c004e7c0373c02f9d009ce15246c026300525c00d0f8058700373c01edb29e8f804c7805e3a0131c01929007d7c05ebc01f5d29aae007b7c036b781b5b80dada0bc6faaa3682f1ac098d20bc6705e3282f18c098c35345ba8a2b82edbc0f6da0bb6703db2d40d5e9c69f4c34702d358169a4074ce08a6302d3082296c114b203a570452880e93c1149603a47045218228ec0746e0686f01c368161ac070ce038650342e81616c0d0ae068550342781612c0d08e0584302c1d81a0dc070560382a01c1380e0980b04608b6801db25189d00d4d00ba640353c02e9d28a4c8179700343e0161c007adc08d6d01db700ed88074dc06a6da413602e9180d48a06a3a03d1b01a0980d04a06d6e036b682f1b4178cb4645da2a2a81edb40f6ca08a6904530822964114a20686d0343281a1740d0ab4a56f026b5d2559c09ac60dc6f06e3381317c1b8ae03b6f045b5822da8076cf47366045b180ed7c116b603b57025a9822d2c0768e06a6f0353581a9a80d4cf442660353181a95c174ac06a550352581a9280d48e07a460351f8228f80d47a0686f02c3581a19c0b0c60485f02c2d81a15c090a60584b0342380e0ec0706e058330341381a0980d04b4156d9fab282f198178ca06c5a0362b01ed340f68a03a4d0452480e914114820684d0242481a1140908341578036b402f590114d003a64 15 32767 6 63 11 2047 21 2097151
def cc_31_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0857d1293a50c6a181420664844df860ef365da33b0161d2c3017e2256a478c86250a0a10141047e10f811273238442141ba82c2030a04080410002 0x6008f2fe0497e27805d3a0425c00d0f804e7e0273e8135a409ac38c47db6a3adc5176d68aa03b7d045bc80edd4116e36536ab11b362c9f8174fa0ba7cc513d01a9e40d4f18927605d3a82e9d3104e406a710353856c9aaa24cc04a5ea492d4f8958094a409a4a04d230168f80b47b841720bcb86041f80d0fa0687c02c3c81a1d6fa0e40587102c3800e0e80b0720383602c1880e0980704a0ba5c0352c01e9500d4a007a4803d220464a0094bc04a5a0252b01294af449c07a4a03d235e49080b47c05a3d01c1d0160e40706c0583101c1300e09409cea04d6ebda2ade1150116b208b5801daa80ed50094dc04a6a025330129880d4b206a5805d2a82e9501349409a4602d1f0168f42f2b00585902c2c01a1540d0a80383a02c1c80e0d80b0620382601c1282e9f00d4f00ba74035380425c00d0f805870026b4dd9594116d208b6801db280ed901169206a690353402e994174c804a5e06d2d4f0958094a405a3e02d1e8161a40d0ca0383a02c1c80e0d80b0620382601c1282e9b00d4d00ba6403530012972744a806e7cba2be8135e6daaea04d71b522b00edf4116f203b75045b8836daac26cd7327e05d3e82e9f00f4f406a790353c01e9d8174ea07a7406d3901a9c40d4e00da6aa81330129781b4b539256025290168f80b47a0687d02c3c81a1d40b0e20383a02c1c80e0d80b0620382601c128269f00d4f00ba74035380139eae2cec04d7ab82bb013198098ac0db7ab01bb00ed74116b203b55025a88369ea9c4ec04a6e02535012998094c404a5e0252e812970094b406a590352c012958174aa0ba5402529012944094a005a3e02d1e8121740b0b2068550242880e0e80b0720383602c1880e0980704a03b5c045a802e9700d4b009a540352800edf0116e00ba7c0353c01e9d00d4e0109700343e0161c00f49007a480353c01a9c011ad807a6803d3201e8e00dad804b54b733d5b59dad8af56b576b523b0131b8098bc0db7aaf1bb5a4db8076da03b6c045b480ed941b6c408b61045b0022d241b4f54c276b413702e9b4174d807a6a0353481a9a00f4cc0ba6503d320369880d4c206a600252f03696a704ac04a520352481e9200b47c05a3d034368161a40d0ca058610342280e0e80b0720383602c1880e0980704a06b5805daa02edf00d6e0149700343e0161c2ccad76556706e3383717c1b8ae08b6d035b5822d9c116ca08b5f035ad822d68116af37356035a981ad2c1169408b4704da300e99c074cc03a650452f82296c114ae08a530452582291c0b47605a3a0451b8168d80d4660892a02c3581a19c0d0be0585b0342b81614c0b0960684701c1b80e0d80706a0682f02c158220a80b052068270441301608c0b04206a4805d2202e9f00d4e0129700343e0161c0174f806a700352402e9101348807a38 15 32767 6 63 11 2047 21 2097151
def cc_31_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xb7976f02da15b01aa3154029e2d04e88630629c32b5ca58cc7eccf4217db2c0e2ab84a288c20d121220201040006860d000e30181028200140000000 0x78bc08c5dcf9a30229ab364cc03a5e0452e812938094840685d01c2a8135801368809c60046b70235b73a8da04c69cc232813184138bb9c45504db7026d180d4d208a620353081a980114b208a510452566c9180d0da038690343280e1840d05a0682503db601a980192c00686c01c306655ab30acc08c5e0462e80e9740d4b203a5503528822924114820685d01c2c81a154070a209d6fd1ab5e8559c13ac7a045601db7826db8116d603b67045b1822d88076be08b5b045ad00ed5f3c6ac08b53045378229ac114d408a67cd13302298c114be04a5e0452d822968114af97256045298129480d47e06a3e0351e81a1bc0b0d60686702c3181a17c0b0b60685702c2981a0fc0d07a0383b01c1b81a0d40705603829035ab01ad540747a03a35034330161940b0ba0585502c1e8160d413ad609d670363381b17c138b79545a0362b827158138a609b5602da70269ac134ce0ba5f0552d82e95c154a609a4f01d2681a92c0d48e03a4504d2181619c0d0cc0586502c2f81616c0b0ae0585302c278261380b09a0582f02c1581609c0b04605d6e02eb681b1b80d8c406a6e0352301a9140725a03925034310175bc0badc05d6d0363781b1ac0d8ce06c6304e2d82715c0d6b606b59035a881ad3c0d6979334a035a381ad180d68606a6e04d230168f80d2de0696b034b381a58c132b609957054a782a52c1528e0a9430349f80e4f40d2760693701c9a81a4cc0d0c409d6fef2b5f5959c13ac606c6f04e35f551a80d8cfd046604e3181b17c098bdcf45be122d01b15f828adbf453026296f8d580b69c09a6f05535ed499c134c7af25f0552de9495c154a60aa4f01d2681a92e6849206a4701d2282a90f2c4820686f02c35e501a80d0cf9206602c3181a17c0b0b60685702c298160e40d05e0582b0341381608c174d806a6803d3201a98009af203565c8232822da4116d003b6501db201a9a40d4d00ba6505d3201297a944b540256025290269281348c05a3e02d1e8161a40d0ca0383a02c1c80e0d80b0620382601c1280ed70116a00ba5c0352c01e9500d4a007a480273e8139d406aec04d7502636db1194098bb8e455b31bd58cdd8076ba08b5901daa812d46b84f553276025370129a8094cc04a620252f012974094b804a5a0352c81a960094ac0ba5505d2a012948094a204a5004d250269180b47c05a3d0242e8161640d0aa0485101c1d0160e40706c0583101c1300e0940f4f806a7805d3a01a9c00f48806e7c0bcb802e9d28a4c95925404d222608f30c2e0119280343e5f81c00dcf93f57ca923e0465c02f2c00387cc183602e180174f98517004d222588f30e24817a7cc313c05e9d30a4e18207c084385fd5b0072c805e7c034bc60c5d0072c982070 15 32767 6 63 11 2047 21 2097151
def cc_31_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x93ca93018f878f018514848184808480800967b16505628562016102581242ab3f073e813b073b003904330c2f082e812b0711b311800d880d80090900120000 0x7d6f03eb581f59c0fac609c6f026358271a8138ce09c660263181adbc0f6d609b6a035b381ed980f6c604b5f025af016d6c0b6b206b5703da9812d480b6a204b50025a7812d380f69607b49035a3812d0c0968407b41025a00269bc134d609a6704d3181e97c0f4b607a5703d2981293c15497a62470252181e8fc0d47607a390351b81e8cf404620686f02c358261a80d0ce0986602c3181a17c0f0bc0585b02c2c81a15c0b0a60785202c2881213c0b096068470242181a0bc0b0560682702c11816d100d8d9bd468036326dd183728b004c5003db600e140138ac08b6a045b3012d7b6e6b5bb356025a9016d24154b403a560351d00e8e40746c03a3104c350261980b092038390341680e094076a9b957c026b801f1f3706f803b7801dba6dcdc01147003a3401f3f0279f778afa03d7901eba8135c4078fc06c7d0363e00f1e8078f203c7801e3b00f1d4078e803c7204e38ee91c0138d409c660262f6d9168138ac04c5201dbf01edf0136ac05b4e01d3480e984154b403a5601d2681a9280749209a4801d2300e9140748803a410343e80e1e4070ea0587104c350261980b0720682d01c1281b1f3648f006c74076380425c00f8a803b5cd91ac026d50076a00c9380363601a980098adb236ad89b3012d78096b404b56025a9016d24094b403a5601d1e80e8e40746a03a3105c3502a1980b0920383901ebd6d15d809adc03d6dd9a3d02b1d8098dc04c6a02633013188078bc03c5d01e2e00f168158b3b045801e2b01b1540d8a803c5201e2880f140096cc03b5603daa016d38094d403a6901d3300e984074ac03a5501d2680e9240748a03a4105c3d02a1d8070ba058590342a80e1440b073ad4780362e03b1600d8a9ab4500342e016140076a9ad67804db600eda0076c9ab36001d1e0228c0098c006a60064b000e1834e8adab36ad51b3012d78116b408b56025a900e8f40747203a3501d1880e0e40d6d803b6801db2022d801147003a34034360161800968004b60035ae69cd40096819f2300342e0161435ccf403e7601eb702b5b7588f40ac7601e3701b1b40d8d803c6a01e3480f1a0078cc03c6501e3200f188158c3a94600262f6a1168158ac04c52d31ab016d38154f403a7601d3700e9b4074bc03a590252900e9440749c03a4d01d2600e9240748a0aa4201d20e78900170f40a87601c3701a1b40d0d80386901c3280e1880b0c20586002c1c8271900f8a808b5801daa012970114b1a425402528027150076f808b70d113e0229e3304e808a70ce13205e5c0138d409c6604db7022d880f6b407b56045a567cd18114d409a6603d2f01e9480949c04a420351f01a8f40d07a06835 16 65535 7 127 11 2047 21 2097151
def cc_31_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xf9d5ee17d61f74eee03db07ac2f094cc55719eb6b52919c251d6dd59b0e76180bf117e02ec45d80b02d5822b0056009c412e2a4c431e035b84e70027 0x4e7d0273a8275d809aea09c7a04e3b0131b8098d404c6602631013178098ba04c5c0262d027167be8b004c560362a81b150098a404c5102628012d98136c804b5603daa016d38074ba0aa5901d2a8129440749a09a4901d22e8c904130f4098760242e8161640d0aa0485102c1c81add38c6c809b54ed0b80464e0138a806b7cec8b8027158138a804b6a025b3012d78096a403a3d0451c80e8d4114620986a04c330161240b0721b93404e2a0271f3b48f009c74eca38026d50138d409c660262f739168138ac04c5204dab016d380749a09a4901d2285e9042129a0994904ca28325041326a0986a04c330160e409cfc04e7d026b4813584138fc06c7d0363e7751e8138f3c947804e3b01b1d40d8e9dc47204e38f6d1c0138d409c660262f735168138ac04c5204dab026d500b69c03a7d0553c80e9d4154e203a4d04d2480e91742483d8172eb8b801a1f40b0f20687502c388261a8130cc0583904eb582759c138ac06b67035b301ad94136be04b5e04dadf24d68136ae09b5604da9812d48134d609a67d992f82a96f584ae0aa5304d1f80e8f41347608a3904d1b80e8d41346608a310343681a19c0d0ca0685f02c2d81a15c0b0a60682f02c1581a09c0b04609d6a04eb30271a8138cc06c560362a80e974114b203a550452882a934154920aa450552081a174090b2068550242881a1340b0920684502c2082716c138ae09a5b04d2b82a93c154960aa470552181616c0d09e0584b0342381610c0d05e0582b0341381608c138b609c5703da302296c114ae08a4f0452582291c114860585b0342781612c0d08e05843034178160ac0d04e0582304e2d82715c134b609a570552782a92c1548e0aa4304cad83253c192960c947064a182a4bc152560a9270549181616c0d09e0584b0342381610c0d05e0582b0341381608c0d03e06d6f036b70275b40d8de06c6eea236f4d1b00d8d604c690363381b1940d8c606c6202630813180138b609c57035b701ed180d4de06a6e01d3680e9b00d4d606a690353380e9940d4c606a6204530f48980134b609a570552782a92c1548e0aa43034b17445800d0de0686e0343681616c0d09e0584b0342381610c0d05e0582b0341381608c13cfc09e72036bf0275e80daec09d72026b701b5b40dad806d66036b281b59009ac407c6603e32017178136f409b76035b301ad94096bc04b5d025ae016d240b6900aa5d0352c81a954154a203a3d0551c80e8d4154620987a0343b01a1b40d0ca058490241c826de00d6e9c6364e70b80271f38e8e809b64e609c026d9b8e6ca09b5604daa80e8f41147203a3504518f284e81927005839036be0275b38e6d009b60e3ab70275b4138dc06c6d0363601b194138bbc645501d368229a4074ca08a61034368121a40d0ca04861055b2022d301549003a4402c1c01f1601169803a3c055180275bc13adc04d6be6ab381358c13ac409b6fe59b5f24dab906cfc536604db181ad5c0d6ac06b5504d3782a9af6c4ce09a630252f82a96f504ae04a53e211f80e8f41547608a39e191b80e8d41546608a31034378161af2a0d406867c983301618c090be0685d0342b81a154090a60483b0241c81a0bc0b0560682702c1181b5bc0dad609d6a036b381b5980dac609c6f0263582719c098c606c5f0362f7011740d6bc09a6f04d3582699c134c606a5f01d2e81a96c0d4b206a5701d2a81a94c114a204a4f0552582a91c094860686f02c358261a80d0ce0686602c3181a17c0d0bc0685d0242781612c090860682f02c1581a09c0b04609d6e026b1026da8136cc04b56035aa80e8f41147203a35045188261a80d0cc0485d0342a8279f809ce406d7e04ebd01b5d813ae404d6e026b68135b009ad404d66036b281b590098cc07c6402e2f012de8136ec04b6e025b681ad78096bbc035c025a2816d10154ba06a590352a82a9440747a0aa3901d1a8128c4130f4068760243681a1940b09205839 15 32767 6 63 11 2047 21 2097151
def cc_31_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd40dd62aeb017580b982da05aab4b383b8f9944c620d32f42569a12d0f9424c9e854f40276093904990742151c694bd4c578e2bc0154147b5e3a861b4407ac00b64000b 0x2e95007c7c02ed920127c01e9e20027401e9c1ff26404a5c0058287f809004c6002e9b1fb26006a5b0058600135b804d6d0131a404c6501318404c59013145fc36d7e8d940ba6d05e9a40ba6505e9840ba5d02e9540586901619405861016164058510121280484601316c04c57046d5c04b4f012d1c11a5b02e95c04a4f01292c04a4701290c12a3b02e8dc0495b01253c0494701250c0c93b0324dc0c92f02e4ac0b92703248c0585b01615c0484f01212c048470160ec058370160bc0582b01609c0582301606c0581701604c04d6f0135b804d6d0131ac04c6901319c04c6301318404c5b01316404c570131460b36f01edb60836701ed9605357012d3c04b4702e9bc03a6d8109ac08a6902e99c03a6580c98c08a6102e9760225b02e95c0ba5501293c04a4b01291c04a437f48ec0ba377e4589f81600161ac0586901619c058630161840585b016164058570161440484f01212c0484a01211c048460160ec058370160bc0582b01609c058230135bc04d6b01359c04d6301f1bc07c6b0271a807c6701f19807c6301317c04c5e01edb807b66012d7804b56012d3809a6f0269ac09a6702698c04a5f01296c04a5701294c07a4f00e93407a4b01e92407a4700e91407a4302290407a3901e8d40586f0161ac0586701618c0485f01216c0485701612c058490160e4058350160bc0582b01609c0582300edb403b65012d6804b5601ed2807b4600e99803a6501297804a5a01295804a5202693807a4a01e91809a4202a4a8109280160f4058350160b4058290160940582101f1b809c6201315809b6e026d8804b5a012d5803b4d01ed2807b4600ed1409a6a02699804a5e01294803a4e00e93407a3e01e8f40a92a0424a00583d0160d40582901608404c5f01316c04c5701314c07b5f026d6c07b57026d4c04b4f012d1c04b4302697df525b02e95c09a5301293c04a4b01291c04a4302e8fc07a3b01e8ddf423301617c0585b01615c0585301213c0484b01211c0583b0160dc058330160bc0582b01609c058230135bc04d6b01359c04d630371bc0dc6701317c04c5700edbc08b6b022da803b6702ed9808b6300ed7c04b5e012d6c03b57012d4c04b52022d2c03b470229bc08a6b0229a808a6702e99808a6301297c04a5e01296c03a5a00e95c03a5601294c04a5202292c07a4a02291c07a460128fc04a3e0128f40586f0161ac0586701618c0485f01216c0485701612c058470160fc0383b0160e4038370160cc058310160bc0382d0160ac0582900e09c0382501608c058210135bc04d6b01359c04d6388d1be1846701317c04c5702edbe1736b02ed9e14363012d7c04b5b012d5c04b53830d2c0bb470165bc0596b01659c0596301257c0495d01256c0495a01255c049560165540594b01651c0593f0164ec059370164cc0486f0121ac0486a01219df706601218c0485f0121780485d0121340484b012128048477d8118048457cc1100483f7c80f80483b00e0e80483700e0d8048330120c80481f0160780481d0139f404e750275d804d7500ed740ab5900ed5404b510165e80997601257405959016554049510165140587a0261d80486e0121a8048660121880485e0121740485c01216805859016160048560161540f854012148048510121400584578c0f80383a00e0d8058320271f1ee07c0161e1ec0740161c005e7c7b85c009b6c05a5b005e7c7995f009c7c026df009b6c0465c1ec1600139f804e7d0135a404d610271f807c7c00edf40ab7900edd40ab717bc9c810a700165f4059790165d4059710165a809966016515ed07e0161f40f87c0161e8058790161e1eb0760161d40f8740161c8058710161c00586a0261980485e016169e5056012148058457880f80383a00e0d8058320175bc05d6e0175b40fc6f01b1ac06c6703f18c09c5b02715c0aa6f01a9ac06a6702a98c09a5b02695c0ba4f02a92c0ba4702a90c0f9620161bc0f86e0161b40585b01613c0584b0161280584703e118058430160d40582f0160ac0382a01609c0382601608c05d6f0175b805d6d0271bc09c6d0271ac04c6902719c0fc6502718c04c6102716c09c570269bc03a6d0269ac08a6902699c03a6502698c08a6102696c09a5702e93c13a4b02e91c13a4301616c058590161440584f01612c0584701610c0582f0160ac0582701608c09d6d79959409c6603f19405c5a01715803a4d02292403a450229040484d0161240484501610405d780175d1e656801edf0109700275bc0fd6b79d5a80fd6703f59809d630271bc04c6b79519c04c6301717c05c5e01717409a6f04e9ac0ba6702698c0ba5f00e9740fa5b0229640ba5700e9540fa5302294404a4f04e92c0ba4701290c0586f0161ac0586a01619c0f86601618c0485f0121740484f01612c0584901210c058410160d40582f0160ac0582701608c03b5c012d4004a5c0229600ba5401294007c7c00edf008b7002e9f008a7802e9d008a700425c009d6f78d5ade256702758c03b6f022dac08b6a00ed9c0bb66022d8c03b5f02ed7808b5b00ed5c08b53022d4808a6f0229ac08a6a02299c0ba6602298c08a5f01297808a5b02296808a5702e95808a5301294805a3f0168f805a3d0161bc0586b01619c0586301617c0585b01615c0585300e0ec0583900e0dc058330160c40382700e09409d6f7c15adea56702758c09b6f04edac0bb67026d8c0bb5f04ed6c0bb5704ed4c0596f0165ac0596a01659de916601658c0595f01656c0595701654c059450164fc0593b0164dc059330161bc0586b0161a8058677a01980586301617c0485e01616c0585a01615de405601614c048520161140583f7840f80583b00e0e80583700e0d8058330160c809b6a026d9804b5a012d5803a3d0228e403a350228c40986a02619804839 17 131071 7 127 11 2047 22 4194303
def cc_31_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xa91951069634f8d9e833035ff8b1b95b20aa3118f22c14388801ce081bc137805e445d80b0216002a0840508001000191c2630307019203000210001 0x8805780595d016554059520121aa0706687c15804855012114078440160780481d01e0d005e7c8751f004c700121e00787401e0d006c6e0131b404c6501318804b4601a1980486501216a060560121380484d0120d4078340139f004c6d0131a404c6501318404b4600e9b408a6900e99408a610161b405869016194058618895f804d7d8795f004d790135d404d720135c404d7001315803b7d02ade403b7502adc61c17e0165f61b17c0165e4059750165c8059710165c00495d012568049560165561a07e0121f61907c0121e8048790121e0078760121d4078740121c8048710121c00486a8141980485e0121740484501e1100d83e00e0e8038360120c80581e01207403c7d00f1d404c6a0131980ac5a02f15803b7600edd404b6e012da804b66012d880ab5a04ed580aa3a0428e00496d0125a8049660165940594d0165140593d0164e4059350164c40487a8081d80486e0121b40485d01216809856012155f50540221380484d0221300384a00e1180484500e110048420220f80483d0220f00483a0120e40483802a0d80483503a0d0048320120c4048300160780481d01296804a5601a4880485e0121740484d01212809846012114098440220f80383a00e0d80483201a0b80482d00ed9404a5e01e92807a460228f803a3a00e8d804a32012168048560160a80582900f1d404b6e012d9813b5602ad380496d0125a804966016594059390164e0059358584d00486e0121b40485d01216809856012154098540221380384a00e118048420120e4048380120d6150340160780481d02e95003b6484c1900783c83c0d003c7c0261f0048788001d0048707fc190078440131580ab6a02ed9804a5a012958069220121a9fe0660121780485d012114078440220f80483201a0b80482d02e9520f46e0131580ab6a02ed9803b458389aa0026601297804a5a01295804a5200e91403a3a0160b405829016094058218495f804d6602b1e80bc7600f1540ab7a844dd804b6e012da804b66012d8803b550125b40496a012598059650164f40593a0164e40593802a4d8059358404d0059310121e9fd0760121b80486d012154078540221380384a00e1180484201e0f80483d01e0f00483a0120e40483802a0d8048358340d0048320120c4048300160780481d01edd1fc17001edb1fb1608295f20747c0131c007b6c02e9f2092700425c1fa1608181f0058700139e20747c0131c007b6c0465820607c0161c00bb7c022dc003a7402e990179700424a008b7802edd00bb6400e9f004a6405e5c00582800edf008b7000e9f004a7800e9d004a7000e990119700424a003b6c03258004d60 15 32767 6 63 11 2047 22 4194303
def cc_31_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xd101c29da0c49d869d809a869a809a01930e763a748372847280718271806f056f006a0a532e5281508435b6173d170016811680108c04190106010000810001 0x8a600235b808d6d0b51b403c6906d19403c618f8db807b6d01edb007b65036d880db5d036d5406a6902298806a6101a98008a5902294408a4a8dc91808a3a0368d80686d00e1a40686500e1840682d01a0964256f0135ae4156701358c0dc6f03719c04c5f03715c03b6f8fcdb808b6b00ed9c08b63022d8803b5f022d6c08b5a00ed5e36356012d4c08b4b022d2803b47036d1808a6f0229ac08a6a02299e3d26602298c03a5f00e97805a5b01696808a5701695804a5300e94808a4b01e92808a4701e91806a3f01a8f806a3d01a1bc0586b01a19c0586301217c0585b01214c0584b01a11c0683f01a0f40383b00e0dc068350160cc0482f0120b40382b00e0a4068270120940582300e0840ec6c01b1a006c640791800684c0161023a46c00f1a003c6407918003a4c0229023846000f17804c5d036d7403b55012d340db450229aa3726600e97808a5d00e93803a4201a174038558ed9e803e768e55e80ad7600f5b806d6d01b5b003d6a00f5a403d6800f59803d6500f59003d6201758405d6000f1b804c6d01717804c5d04edb403b6504ed740ab55012d3413b4502a9e803a7600e9b803a6d00e97803a5d00e97003a5900e9540aa5200e9463625000e93803a4901290803a4102e1e80a87600e1b80686d01a1b00386900e19403862016184058600121780485d012138058490121080484101a1d22e06c012130109700121f00487001213006d7c8c95c005d6801ed723006c016180048408b95a806d660131a804c66016d7805b5d012d2404b4101a5640a9518d15ac06d670131ae3346701717c05c5e0171763136703ed7c09b5d01ad5c09b55012d3e2f34702a9ac0ba6702a97c03a5d01a96c06a5700e9540aa5301293c0aa4b02e91c04a4302a8ec0ba3701619c068660161940585f8b41780585d01213c0484e01612c0584701210c048420160ec058370160bc0582b01609c05823012d8004e7c0139c004b608ac1c005d6f0175b805d6d0131ac04c6901b19c06c6301318406c5b01b16406c5701b14406b6f01adb804b6b012da406b67012d8c06b62012d8404b60012d6e2a357016d3c05b4e016d3406a6f01a99c0fa5701a93c09a4d01a91c06a450128fc0fa3701a5bc0696b01a59c0696302a56c0a95701a53c0394d01a52c0694700e514069430124fc0a93b02a4dc0493302a4ac0a92701a18806d6fa355ae8656a01b59e815669f958e7846f0131ae6346701318c05c5f01717805c5d980dbe5b36703ed7e5a35d01ad5dc1355012d3e4e34792c9bc0aa6b91099c0aa6302a97c03a5d01a96d4325901a95c03a5502a94e3c25101293c0aa4b8d491c04a4302a8ec13a3701a1bc0586b8b01a8068678a41980586301217c0485e0121740484f0121380584b01612404843012108058410160ec0683701a0bc0582b01a09c0582389c98004c59898d5803a5d02296403a55022946132398945480c9500161640484a01211804d690135940ab6900ed96123490165a4059650125740495a012558059550121a404868012196240640121780485d012114078440360f80383a00e0d8048320160780481d0135f21d17c0165c00487801e1d00784488411005850 16 65535 7 127 11 2047 22 4194303
def cc_31_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xb227620ab444c69815eff0dec4bcc37980ed19da03b407488e805ca1b8835b58ae21522a29f3738671cbe417c02f804b5025c8441078406240a08005 0x4c5e01716805c5601314a5135600e93408a4900e91408a418c81a80f8660121780585901214805851012134058490121140584101b1d007b4401b5b005d6801b59005d600171700586801a1900484003f5f806d7d01b5f007d7a03f5e407d7801f5d806d7501b5d25f57203f5c65e5709755a80fd669711f404c799611d404c7101717805c5d940d1803a7d02a9e403a7502a9c403a5d03696403a550369440687d0161e4068750161c63106a03e1980485e0121740484e0161240484201610409d6f0135ac09d6701358c07c6f01f1ac07c6a01f19c09c6601f18c05c5b01716807b6e01ed5806b460269bc09a6b02699c09a6301297c0aa5b04e95c04a5301e93c03a4d01e92c08a4901e91c03a4501e90c07a4101a1bc0586b0261a8068670261980586301217c0585b01214c0484f0121340683501a0bc0582b01a09c058230271b00684c01610006d7c0175e006d740175c003a7c02a9c01097001a1f00587002292003a440325225457495d1b005c6801f1925646001ed325446801ed32531700161c00484001f1e2514700120c005d6801ed700686c9659ea586769555e80fd760175a805d690175a004c7a9491d805c5e01317650376012db80fb5e01ed7004b4e00e9b40aa6900e9940aa6100e9740da5900e9540da5101293413a4502a8e62f07a03e1d80f86e01a1b40686c0161a64f062016184058600121780485d01213805849012108048410121000683501716807b4d01ed1403a4d00e92403a4500e9040484d0175e003a5c9009400687c0161c00ad699355a006d6501b59004c6993119405c5e01717413b65026d7409b5500e9e403a6500e97803a5d00e97003a5900e9540aa5200e9463f2500161a40586801a194068640121780485d01213805849012108058410231a808c6600f17805c5a00f15803c5201ed3407b4502a96803a5601a92803a4900e91803a4102a8e803a3602e1a80a86601217805859012148058510121340384900e1140384101a0b40382501b1f003c7800f1d008c7091cdf008a4800e91003d6c00f5a003d6401758005c5c0161a0068640121024746a02b19807c5e9191680ac5601f14805b4e016d3403a4d00e92403a4500e9040b86a02a1980484e0121340483e0160e4048320160c403e7e02b9f403d7e01b5f406d7c00f5e803d7900f5e003d7600f5d403d7400f5c80ad719295c24956a02b59a4847d00f1e403c750131c405c5e01717403b7e04edf64537c00edd403b72026d7409b5500e9a403a6100e97406a5a00e9654725800e95803a5500e95003a5102a92803a4602a8e803a3601a1f40387900e1d40587102e1a80a8660121780485d012138058490121080584101a0b40382501ed7008a6890c99003b7c022dc00ea7c0169e01b2740229c01797001a1f00587001a1b240455036d5408a5552095006855 15 32767 6 63 11 2047 22 4194303
def cc_31_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xcb83203c803143c503005a27a7849c0a70093264c0892a240870a1c083120c07e15f807a118d763018c05e1578059149f22118705016c001 0x6e7501b9d2705750175b805d6d01b1ba8046c01317805c56026db406b6503ed140aa6d01a9a406a6502a9840aa4902a92003a459fc9100687501a1d00486e0121b40485e01616404852016144058490161200484501211006e7401a1d0048500135967c46501a19406d6c01f5a006d649e9580048409f55e67b5780175a405d6801b59406d640131e404c6501717804c5d9e4d9409b5d026d540aa6900e99403a5d52896403a55908944058690161a00686501a1900485e0121740484e01612404842012104048400131e26b17001a1f00587001b9d00687c01b19675455012d76543559b458a6806e01a1b40686599418805e7c9c55f27347c026df003a7c2609c0119709a85800686c0161827146c01a1f26f57801b5d007d7001ed7005d789a95d26d56899c1f010870026db003a6c2589801696c9ad5aa6a56601717804c5d026d7409b55012d365334500e97417a5900e95417a51042574109550325441086a8ac1980485e0121740484e0161240484201210405e7c0171e006c749a1162670700175e005d749955a01097001a1f004e7e0139f405d7a0175e405d789c95d806d7501b5d005d719dd5aa765699d15a2725669c158404c6901318405c5e0131766e37d960dd409b5d026d5404b4d948d1403a7d02a9e403a7502a9c403a5d52496403a559049466c1729a45c26607e01a1f40687c0161e4068759901c8058710161c23306a8a81980485e0121740484e0161240484201210405c5a00e93408a4900e91408a4101213405d7801ed701097001a1f00587003f5a66256801b59406d640131a66146501717805c5d03ed7807b5c02a9a403a6500e9740da5900e9540da5102a8e4058690161a00686501a1900485e0121740484e0161240484201610406c7c 14 16383 6 63 11 2047 22 4194303
def cc_31_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x9bc04d21a640b30049643cb2025013280093c0c9416156aeeb86bd735611a212b04248de9eeb0f40679023c409e200ec0a74832d1a94a3c883a381813d0832d80e16000e 0x7d7ca815e006d74a7d5c29e46401edd00bb7c022dc003a7402e99010928022de00bb7400e9f00582800edf008b7000e9f005a7800e9d005a700424a00ad7c022de003b7403a9f006a7803a9d008a700160a29902400edb007c7ca5c9f007a78a589d007a700175bc05d6e0175b6b346fa151b404c6babd19c06c65ab517404c5baad15ea7455a98dbc07b6da8cd9c07b65a84d5c04b4fa74d1c0ba6f00e9b69c26b0229a40ba6700e9969b2630229869a25b02e95c04a4fa6092c0ba4701290e9523b02e8dc0486b0121a40586701618c0486101616c0585901615c0585101213c0584701210c0583b0160dc0582f0160ac0582701608c06d6f01b5ae8056a01b59c06d6601b58c04c6f0131ac04c6701318c0fb6f03ed9c06b5f01ed7406b5701ad5404b4f012d1c0aa6f02a9ac0aa6702a98c06a5f00e97406a5b01a96406a5700e95406a5302294404a4f01292c04a4701290c0aa3b02a8dc0586f0161ac0586a01619c0686601618c0485f0121780485d01213c0484e01210c048420121040583b0160dc0582f0160ac0582701608c09d6f0135ac09d6701358c07c6f01f1ac09c6a01f19c07c6601f18c07c5701b15807b56016d3809a6f0269ac09a6702698c04a5f04e96c0ba5701294c07a4f00e93407a4b01e92407a4700e91407a430229040586f0161ac0586a01619c0986601618c0485f01615c0485301212c048490160e40582f0160ac0582701608c08b6800ed9008a6802e99008b7800edd00ba7c01a9e00ba740229c01097002a1f005870a455bc04d6ba4159c04d630371bc0dc6701317c0dc5700edbc08b6b022da803b6702ed9808b6300ed7c08b5b022d6803b5702ed5804b53022d2c03b470229bc08a6b0229a808a6702e99808a6300e97c03a5e02296c06a5a02295c0ba5601294c03a5202292c07a4a02291c07a460168fc05a3e0168f40586f0161ac0586701618c0485f01615c0485301612c058470160fc0383b0160e4038370160cc058310160bc0382d0160ac0482900e09c0382501208c04821bbd5bc04d6bba559c04d63b951bedd46701317ed345702edbed136b02ed9ecd363012d7ec735b02ed5c04b53afcd2c0bb470165bc0596b0165a805967ad05980596301257c0495e01657405957016554049530125480594b01651c0593f0164ec059370164cc0586f0161ac0586a01619e9406601618c05857a4c1580585501612c0584a01611e920460160fe8f03e0160ec0383a0160dc038360160cc0583201207c0481e01207406e7d01b9f006e7601b9d406e749f55f6765750175b805d6d01b1d806c7501716805c560131480fb6d01ad940fb4d03ed140aa6d01a9a406a6502a98403a4d02a92403a4502a9040687d8d01e80687601a1d4068740121b80486d01217805859012148058510121380484d012130048458d01080584101610006e749d55d005c5803f1d007b5401ed300ac740231728934402a96003a5402317003a4c02a9027b56d0135ae775679d159406c6701b19806c6501716c05c5aa3115c05c5601314e5d367012d7e55357a2cd3c07b4da28d1c07b4502a9ae4926701297c0aa5b8e495c04a53a2093c03a4d02a92c08a49a1c91c03a4502a90c08a4102a8ec13a3701a1b40586b01a19c0686501217c0585b01214c0484f01213406847012114058430160ec0683701a0bc0582b01a09c058230175a804d660131aa7346601ed7407b5500e97408a5900e95408a5102a92404a410121640485101213407c5f01f15c07b5f01ed5c04b53012d2c09b4701e97c07a5b01e95c07a5302692c09a470128fc0aa3b02a8dc04a3301a17c0685701614c0584b01a11c0483f0160ec0483301a0bc0582b01a09c0582301316c98457036d5c04b4f036d1c08a5b02295c04a4f02292c08a4701290c08a3b0228dc0585b01a15c0484f01612c048430160ec0683701a0bc0582b01a09c0582301316c11c5703ed5c04b4f03ed1c0aa5b02a95c04a4f02a92c0aa4701290c0aa3b02a8dc0c95b03252c0c93b0324dc0a92f02a4ac0a92702a48c0585b01a15c0484f01612c048430160ec0683701a0bc0582b01a09c0582301a07c06d6f01b5ba8056d01b1bc06c6ea151b404c5b9c915c06b6f01adb807b6da10db006b6701ad9406b6203ed5c04b4f03ed1c06a6f01a9b803a6d00e9b006a6b01a9a406a6700e99406a6301a98808a61a0c9800aa5b02a95c04a4f02a92c0aa4701290c0aa3b02a8dc06962a085800686f01a1b80686d01616c0685701213c0584b01210c0583b01a0dc0682f0160ac0682701608e7156501b19405c5a01ed3407b4500e93408a4900e91408a4101a1940484d01717805c5d00ed7403b5900ed5403b5102697406a550121780485d0121380584901210805841 17 131071 7 127 11 2047 22 4194303
def cc_31_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa1f913c81e40ea274078097d1be0542d2de8834402201082687340170cb804c4260130098028912089004801440a00110080001 0x135f2b607c01a11004e7c0139c004c600425c2bc47c0131c2bb07c0161c00783401b5e2b957001a150078340175b805d6d0131a404c6103edb406b6501a9a40aa6101a1b80586d01a118058450160e80983600e0a80382603207805d6e0175b6b636d01ad9407a4d01e9140696902a5840394d00e514068620175bc05d6e0175b6be46f0131ac04c6901b19c04c6301318404c5baf515c0fb6f01ad9eba357012d3eb834702a9bc06a6b01a99c0aa6302a96c0ba5701293c0aa4b02e91c04a4302a8ec0ba37adc5880586fad41b80586d01616c0585701611c068460161140583b0160e8058370260d80582f0160ac0382a01609c0382601608c05d6801b1d2aa46401b1b2b257c01b1b2b137c02e9f2b02700425c2ac07cab95b804c5501616404e740425c2ac07c0161c005d69aa917804b4da78d16a9162aa01b8058690161880586101edd2a557ca911f004c7001edb005e78a891f004c7001edb00c948 13 8191 6 63 11 2047 22 4194303
def cc_31_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xcb2369b6cc1d941ad95590ab205583a9875206905476b8a90dde1b41b34d6116a76d481a9004d929b01187943c27824b108c290061f823e04589002c 0x6c6d0131a406c65013186d834600e9b408a6900e99408a610161b4048690161940486101616abb05601213804842b915fae357db855f004d79b695d6e05720135c404d70b5d15803b7d02ade403b7502adc40597d0165e4059750165c40596aae85980495e0165740595501254adf07e0161f6de07c0161e8058790161e0078760161d4078740161c8058710161c00586aa841980f8560161540d83e00e0e8038360160c80481e0120740695c0165400985401a152db57c00edf00ab700429c00697c0165c00687c0161e0068740161c29e06401e11004c70b601f0078740175b00686401e0d00986c01b5aad55660131640695a01a158058550121180584500e0a803826b719eada6760135ead9576b5d1d804c6e01317803b6d02ada403b6502ad8413b59012d46c53490165eab8176b585b80596db505b005965016588059610165800495e01257405955012548059450161ea9d07601e1980586501a190048560161540584501e1100d83e00e0e8038360160c80481e0120740696c0165800686c0161a0068640161800883c00e0d003c7d00f1d40ac6a02f1980ac5a02f15803b7600edd404b6e02adaad2366012d880ab5a04ed580aa3a0428e00597a02a5d80496e0165b4059650125880594d0165140593d0164e4059350164c40587aa681d80a8660161940585a0261580884e0161340884c00e12803846016114038440161080883e0160f40883c0160e8058390160e00a8360160d40e8340160c8058310160c00481e0120740696c0165800686401297804a5201a488068560161540584a0261180883e00e0e8038360160c80682e0160b406a5601e92807a460228f803a3a00e8d805a32012178048520120a80482900f1d404b6eb40d9813b5602ad380496e0165b405965012588059390164e005935b3c4d00a8660161940585a0261580884e00e12803846016108058390160e005835b380d00481e01207403b6402a1900383400f5f00597801a5d2cb07c00e1e00e8740161c00883c00e0d00ab6a02ed9ac926a01a99804a5e012948069220161aa99066012158058550220f80583201a0b80582db319f804e720135b413d6502b1e80bc760131b803c6d00f19404c6202adeaca37600ed9803b6502ad6813b56012d3804b4d0165e80a9760125b80496d016594049620164f40593a0164e40593802a4d805935b204d0059310161ea9807601219805865016168138560221380584d0221300384a00e1180584500e110058420220f80583d01a0f00383a00e0e40383800e0d80583500e0d0058320160c4058300120780481d00ed9003b6c012d700783cb080d003c7c0261f005878a581d00587001a5b00596001a1b00586801a190058600129300c928b091580ab6a02ed9ac126aa5899804a5e01a96806a5601294803a3a0161a80a866012178048520160b40482901609404821b195fac556602b1e80bc7600f1540ab7ab10dd804b6e02adaac3366012d8803b550165e80a9760125b80596d016594049620164f4059390164d4059310161ea9507602a198058650221380384a00e1180584201e0f80583d01e0f00583a0160e40583802a0d805835b000d0058320160c4058300120780481d 15 32767 6 63 11 2047 22 4194303
def cc_31_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x840dbfc49f512fa807d403c251a47aca10600a27d092d22812b315e98210b6164b9f24c211c148e0044851f46096c847081f090e0303e641b080a0704c08083c01060001 0x4d6901359404c690131a004c65bfd19004c5e01317413b65012d3409b4500e9e403a6500e93403a4900e91403a41012528119480161a40686501216805859012158048510121180a8450235a804d6600f17403c5900f15404c5101ed7407b5500e96403a5101a1740385900e154038510161240484101a0b40382500f9f008e7800f9d004e70becdb003a7c0229c00686c01618004b6abecd9807b5e012d6afa356012d4804b4e012d3403a3d00e8e403a3500e8c40493a04a4e00484a016124048460121040483602a0d403e7e02b9f404d7d00f5e403d750135c403c7e0131f6fd47c00f1e803c7900f1e003c7600f1d403c7400f1c804c710131c004c6abf119804c5e01317403b7e04edf6f937c00edd403b72012d3409b4500e9a403a6101296803a5600e93404a4a00e926f724800e91803a4500e91003a4102a8e803a360125281294800e1f80687d01a1f00387900e1d4038720161c40587001216805859012158048510121180a84501a0b40382500f5b808d6d00f1a404c6100edb803b6200e9b808a6d00e92803a4601e8e807a3601a1b40386501a0b4038250235b808d6d00f1b404c6900f19404c6101317404c5501edb407b650129a404a6102296408a5101a1b40386901a1940386101a0b4068250135bc04d6b01359c04d630371bc0dc6701317c04c5700edbc08b6b022da803b67bdcd9808b6300ed7c04b5e012d6c03b57012d4c04b52022d2c03b470229bc08a6b0229a808a67bd899808a6301297c04a5e01296c03a5a00e95c03a5601294c04a5202292c07a4a02291c07a460128fc04a3e0128f40686f0161ac0686701618c0485b01215c0485301612c0684701a0fc0683d00e0ec0383701a0d40583301a0bc0682d00e0ac0382901a09c0682501608c038210131b404c6901319404c61012d1803a6d02a9a403a6502a9841196d0325a4119650325840686d0161a40686501618404c5f01316c04c5701314c11b5fbd0d5c04b4f012d1c11a5f02a96c12a5702a94c04a4f01292c04a4701290c0aa3b04a8dc1195f03256c1195703254c049430324ec1593702a4bc0c92b04a49c0a92301a17c0585b01a15c0585301212c0484701210c0583b01a0dc0682f0160ac0682701608c0681f0135bc04d6b01359c04d630131bc04c6b0131a804c67c2119804c6301317c04c5e0131770636fc04d9c04b5f012d5c04b4f012d3404b47c00d16fe26f02a9aef826702a98c04a5f01296c04a5701294c04a4f00e93404a4bbd492404a4700e91404a430129040aa3b04e8dc0494abcc5200686f0161ac0686701618c0485b0121680585901215c0485601214c0485101211c04846a4c1140583b01a0dc0682f0160ac0682701608c0f86c0161a00786401618004c590131440695201a1780585d012118058450160e80983600e0a8038260135e404d65bc51940ab6900ed96cc359012d44059690165a005965bc05900495e0125740595501254805875ab41d0058690161a005865a14190048560161540584a02611a9103e00e0e8038360160c80481e0120740787c0161e00f874016122ec17c0165c0058789a81d2a90640179f2ec1700161e006874aa015004d6d01359404c69013184068660161940585aab0158048460161140a82e01608804e7e0139f404d69013586ee47db691d404c5db6515403b7d02ade403b7502adc6ed2720429c2eb17e0165f6ea17c0165e4059750165c8059710165c00596aaf45980495e012574059550125480587d0161e8058790161e2720760161d4068740161b40586aaac19805865a9c190048560161540584a02611a9003e00e0e8038360160c80481e01207410a7001a5f00597001a1d004c590131440695201a1780585d01a1180584500e0a80382601b15403a5d02296403a55022944048590135a6e856502ada403b65b18d24059690165a005965b9c5900495e01657405955012548058690161a005865b981900f8560161540d83e00e0e8038360160c80481e01207404d7c0161e00787401e1500596801a5900495001a1b00586801a190058608841700596aaf05980595d01656ae21560165540586aa881980585d01616807856016154068540120780481db6d5f00587801e1d005e7c 17 131071 7 127 11 2047 22 4194303
def cc_31_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x96d28e237ff97d0b765b734c6c1d6b046a4369835f2a5d475560497044d24052399b394138443783378035c7283725c91f991f411bce1ac419c40e2f02ae000a 0x9c6a01317b2045a02715804c52026d5809b4e00e93409a4900e9140aa410165ab1f15e032548099390324a81292601a1372a45bca515f27357c94d3f2334702a96c12a5704a93c0aa4b04a91c0aa4302a8ec12a3701656f2214f03252f2114703250c0c93bc784dc0a92f0324ac1292702a48c0585b01a13c0584b01a11c058430160ec0683701a0bc0582b01a09c058230175bc05d6e0175b77846fdc91b406c6b0131a406c67a05197704630131876c45bd7915c0fb6fd74db406b67740d9756357d50d3f5134702a9bc03a6d01a9ad5626901a99c03a6502a98f4b26102a96f40257cf093c0aa4bce491c0aa4302a8ec13a37cac58b1d16001616c058590161440684f01612eb404a01a11e2904601610c0583b7a40e8068376480d80682f0160ad1f02a01a09cb002601608c04b5e012d4803a5601e92807a460128f804a3d0160b405829016094058210131b803c6d00f19404c6200ed9803b65026d6809b56012d3804b4d0165d40593d0164e4059350164c40486ec54198138560221380884c00e118038440220f80883c02a0db1b03401607804b5a012d5803a5e01e92807a460228f80aa3d0161940482d0160a40482501208403c6d0131a804c6600f19403b6e00edb404b5a026d580ab4e012d3404a3a0428e0059750124f4059390164d4049310121b80486604e1580884e0221300384600e1100483e0120f004836c640d00581e02edb008b6000e9900ba54022da00bb6400e9b003b6c022d8003a64026d7c07b5d026d5c07b55012d3c09b4d026d1c09b4502e97c03a5dc5c96c08a5902e95c03a55c5894c08a5101293f1524b02e91c04a430268ec09a3701217c0485d01616c0585901615c0485501614c0585101213c0584b0161240584701210c058410160ec058370160bc0582b01609c0582301ed5807b5500e8f408a3900e8d408a310160e407c5f01317807c5bc4d16807c5701f15807c5301314807b5602e97c13a5b02e95c13a5301e93c03a4d01e92c07a4901e91c03a4501e90c08a4101617c0585b01615c0585301612c058490160e40582f0160ac0582701608c09c5f02715c03b5f02ed7808b5b022d6803b5702ed5808b53022d4808b4b022d2803b47026d1808a5f01297808a5b02296808a5702e95808a5301294808a4b01e92808a4701e9180585f01616c0585701614c0584b01611c0583f0160f40383b0160e4038370160d4058330160c40582f00e0b40582b0160a40382700e0940582301608409b4f026d1c0ba4f02292c0ba4702290c08a3b0268dc0584f01612c0584701610c0583b0160dc0582f0160ac0582701608c09b4f026d1c03a4f00e92c03a4700e90c03a3b00e8dc0584f01612c0584701610c0583b0160dc0382f00e0ac0382700e08c09c5f02715c0bb5fc68d6c0bb57c60d4c09b4b026d1c0596501657c0595b01655c0595301652c059470164fc0593b0164dc0593301217b14056c4811b1103ec400f003836c3c0d00581e01edd00fd7c01edb00687c0161c008e7c02a9e003a740239f00ad7cc28df003a6c02a9800687c0161c004d6f0135b804d6d0131ac04c6901319c04c6301318404c5b01316404c570131470d36f01edb70c36701ed9703357012d3c04b47c2c9bc03a6d02a9ac08a69c2499c03a6502a98c08a6102a96efc25701293c04a4b01291c04a4302a8ec13a3701a1bc0686d0161ac0686701a1940685d01616c0685701a1540484b01212804847012118048430160ec0683701a0bc0582b01a09c058230131a403a6d0229a403a650229840aa3901a1940484a01211804d6901359404c690131a004c65c1d19004c5e0131740aa6900e99403a4d03692403a450129040aa39012528119480161a40686501216805859012158048510121180f8450135f004c5d01316404c5501314403a5d02296403a550229440685d016164068550161440584901210404e7c01edf00686c01618004c7801f1d007b4401a1f004d7d0135e404d750135c70547e0131f70447c0131e804c790131e007c760131d407c740131c804c710131c004c6ac0d19804c5e01317404b56012d1807b4400e9f40aa7900e9d40aa7100e9340da4900e91404a4101252af414803e1f80687d01a1f00587901a1d7020720161c40587001216805859012158048510121180f84501f5bc07d6b0275a807d6701f59807d630131bc04c6b01319c04c6301316c04c5901ed9804b5e012d3809a6f0269ac09a6702698c07a5f00e97407a5b01e96407a5700e95407a5302294404a4f01292c04a4701290c07a3901a1bc0586b01a19c0586301a15c0685501212c0484701210c0683501a0bc0582b01a09c058230131a407b6d01ed9403a6d00e9a403a6500e9840686501212804846 16 65535 6 63 11 2047 22 4194303
def cc_31_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xe218db0ebcbdae9caa888eb883178085721d72006e086d816c82678a6780658465806580638442c239922e962e80269026801d921d8012960992001300000000 0x175b805d6d01f1b409c6901f19409c61012db404b69012d9404b6100e9b403a6900e99403a6102a588129600161640585101e128078460120e80483600e0a80382600f1a80ec6601317803c5d00ed2803b4601296804a5600e91808a4500e1340684500e0a8038260179f805e7d0135f404d790135d404d7102b1f803c7dcfd1f003c7a00f1e403c7801b1d803c7501b1d003c7200f1c403c7000f1a80ec6601317803c5d04edf40ab7500ed3403b4a00ed1809b45cf8d1003a7e00e9f403a7c00e9e403a7502a9c803a71cf49c004a5a00e96403a5600e94403a4600e9140a97204a5c0058690161840485a0121580384d00e128058490161200384601a1140684400e1040b83a02a0d80382a00e09805c6a00f19804c5e02316808c5601314807b4d01ed140aa6a00e99803a5e00e96404a5200e94403a4d00e92403a4500e9040b85a02a1580384a00e1240384600e1040b83a02a0d80382a00e09803d6c01b5a003d640235800ac5c0229a003a6401290005e7e0179f403d7e00f5f403d7c01b5e803d7901b5e003d7600f5d403d7402b5c803d71ced5c00ed6a00f59b3a47d0131e40ac750131c403c5e02b17413b7d02add409b5d00ed5403a7d00e9e403a7500e9c40aa6a00e99803a5e00e97403a4e00e92404a4200e9040a97204a5c0058690161840685d00e1680385900e1600385600e154038540161440b84a02a1180b83a02a0d80382a00e09805d6a01759b3546accd19806c5601b15409b5d026d5403a5d02a96403a5502a9440aa4902a90404959cc05372e1450121640585101a1340684503e0e80683601316809c56012d040484a01211804d6acc959804c6a01719804c5e01317404b4d012d2804b46026d173734402a96404a5100e9340aa4900e91404a410125772d1550325240485d0121680485601a154068540121280584901211804841cd55f004d700171f004c7801b1d004c70016120068440565b009b440565b004e7c0179e006e740179c33346ccc91801597c0425c00687c0161c33057c0135c006c7401a11004d78cb91f32d47001a17005d6f0175b805d6d01b1bf3846d01b1ac06c6901b19c06c6501b18f36461cd116f3145701adbc0fb6d01ad9c06b6503ed5c0fb4f03ed1c06a6f02a9b406a6b01a9a406a6701a99406a6302a9840aa5b02a95c0aa4f02a92c0aa4702a90c0aa3b02a8dc0595bcbc53c1094bcb051c1094303e4ec0f93702a4bc0a92b02a49c0a92301616c058590161440684f01612eb704a01a11c0684601610c0583b03e0e80683701a0d80682f0160ac0a82a01a09c0682601608c04d6501319404b5d026d5404b4d026d1403a4d02a92403a450129040494d032524119450125040484d0161240684501210404d6e01316409b6d026d9409b4d026d1403a6d02a9a403a6502a9841596e0465b41596c0165a4119650465880c9610325800686d0161a4068650161872846d0131a409c6501318409b4600e9b409a6900e9940aa610465b4059690265940c96101a1b40586901618404d6a02759804c6a02719804b56012d1803a4d02a92403a450129040494d032527261450125040484d0161240684501210409d6a02759809c6a02719809b66012d7804b4e00e97409a5900e9540aa510268e72415d026564099550325440993501a1740585901a1540585101a0d411c6601317804c5d012d3409b4500e9340aa4900e91404a410125680c959012558049510125180c9450324eb1f13601a11411d6a0331780cc5d026d7409b5500e9740aa5900e9540aa510165a80495e0125740494e032524049420325040c92a04a4980685d 16 65535 7 127 11 2047 22 4194303
def cc_31_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xf039dc28dc00d887d880d880d880d507c226bc8ba3b2979896827bb67b0178067800730a669949ba4901440a438143013e0a3b853b8030963001290e09400012 0x4e7e0139f404e7c0179e805e790179e27267601b9d406e740139c805e710139c004d7e0175bb6b46eda91b76946c0131a672465da118804c6101318004c59026df409b75026db409b65026d3409b4500e9f40aa7900e9d40aa7100e9b55b26900e9974d261d1495766172d905c331162ca45836107e01a1f40687c0161e406875d7c1c8058710161c005859af412a2a0460260e80983603a0a80e8260175ac05d6a0271ac09c6701f17c07c5d01f16c04c5901f15c0fc5501f14c04c5101ed9806b5601ed3809a6b02699c07a5f00e97407a5b02296407a5700e95407a5301e94413a4f02a92c13a4702a90c07a390161ac0684f01612c0684701610c0683501a0bc0582b01a09c05823d715f35847c0131c32817001a17005850af01235a57c0175e007d74d655c35847c0131c007b5c0179e805e790179e005d6ed6d1f404c790271d404c71d5d1b404c6903f19404c61026db807b6c026d1803a7d0269e403a7502a9c403a6d0369a403a6503698413a5503e58b271600261f80687d01a1f0058790261c8058710161c005859ae81280f84603a0a80e8260175a804d660131a809c6601315403a5d02296403a550229440485901214405e7e0179f404d7d0135e404d750135c404d6a0275980fc7e0131f75547c0131e804c790131e006c760131d406c740131c804c710131c004c6a02719809b7e01edf004b56012d1803a7d0369e403a750369c403a4d02a92403a450129040f972c945c0058690161840485a0121580484d012128058490161200484601a114068440121041382a03e09809d6a02759805c6a01719804c5e026d9804b5e026d1804b4400e93408a4900e91408a410268e6b905a03e1580784a01612409846016104068350260d01382a03e09806d6401ed9005e7e0179f409d7e01f5f407d7c01b5e809d7901b5e006d7601f5d406d7403f5c809d71d4d5c009d6a02759b5247d0131e40fc750131c409c6a02719806b7601edd009b66012d7804b4e00e9f40da7900e9d40da7100e97409a5900e9540aa510268e40f972c8c5c0058690161840685d01e168058590161600785601a15406854016146b804a03e118068350260d01382a03e09804a4000ed7004b5001297008a58d4095004a5000edf008b70d389f005a7806c9d008a700169901497001a1f0058700795a81b56602317808c5d01ed7407b55036d340db450229ab4226601297803a5d01a96403a5502294806a5101a94004a4e02292404a420229040685d00e1640685500e1474f56bd3559c0dc6703717c0dc57022dac08b6a00ed9f4136600ed7f3d35e022d6c03b57022d4c08b52022d2c03b470169ac05a6a02299c05a6602297c04a5e02296c08a5a02295f4c25602294c04a5202292c07a4a02291c07a4601a8fc06a3e01a8f40586b01a17c0585b01a15c0585301612c0684701a0fc0683d00e0ec0383a00e0dc0383601a0d40583300e0ac0382a00e0a4068270220980582300e08407b44d295f006d7801b5d02d570d1d1f004c7004a5c00685c0161400b84803252003c54d215f003d7800f5d02d570d1d1f004c70d10df003a5c0229400aa480139c004d700175801297000e09005d6e0271b407c6902719407c61d10db404b6902ad9404b6100e9b403a6900e99403a6102a588129600161640784e01e1080b83a02a0d80382a00e09a3846000f5b803c6901318403b6e00ed8803a6e0229b408a4ad0891807a3a01e8d80686d00e1940382a00f9f806e7d01b9f003e7a00f9e403e7800f9d803e7500f9d003e720179c405e7000f5f805d6ed251f403c7900f1d404c71d191b404c6902b19404c61d1515403b7e026df74337c00edd403b72026db409b6504ed5403a6e00e9b403a6c00e9a403a6502a98803a61d0498003a5902a92803a460268e803a3602a5881296000e1f80687d01a1f00387900e1d4038720161c4058700161640b84a02a1180983a0260d80682d00e0a80382600e094038240175a803d6601317404c5901315404c5101ed7407b5500e97403a5900e95403a5100e92403a4100e1640385100e0a803826 16 65535 7 127 11 2047 22 4194303
def cc_31_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xfd19d2a39c271c7c7f158de4f8c94292031f163e04607716cc96529aa3c5470285249fb1285220c38306430c801414280016e82c0050205140a00005 0x1f19809b6601ed5807b5501e92403a3d0228e403a350228c77f13a0324e0058390275ac09d6701f19c06c6601f17c04c5e01f16f7e45a01f15c07c5601f14c04c5201ed9807b56016d3809a6b02699c0ba5f04e96c0ba5704e94c07a4f00e93407a4b01e92407a4700e91407a4302290407a3901619c0585f01616c0585701614c058390160bc0582b01609c0582301297008a5802e95004a5002e9f006a7802e9d008a700425c00a87c0161c37c56bded59c0dc6703717c0dc57022dac08b6a00ed9c0bb6600ed7c08b5b00ed5c08b53022d2c03b470229ac06a6a02299c0ba6602297c04a5e02296c08a5a02295c0ba5602294c04a5202292c07a4a02291c07a460168fc05a3e0168f40586701617c0585b01615c0585301612c058470160fc0383b00e0e80583900e0dc038360160cc058310160bc0382d0160ac0582a00e09c0382600e097bd56bee159fb3467ec117fad457eb0dac0bb6702ed7fa835b02ed5fa4353e74d2c0bb470165b4059670165940595f01656c0595a01655e2c15601654c0594b016528059476505180593f0164ec0593a0164dcb31360164cc05867e6c1980586501617c0485e01616c0585a01615f8005601614c0485201612c0584a01611f7d0460160ff7a03e0160ec0383a0160dc038360160cc058320179f805e7d0135f804d7d0135f005d6a01759806c7a0131e406c7801b1d806c7501b1d004c71dbd1ab6b46601b15806c5503edf406b75026d7409b5502a9f406a7901a9d40aa7100e9740aa5900e9540aa5102a9240aa4101a5cb381700161a405861012166be0520161440585001a136be04a01a1180684501a1100f83a01a0d80a82a01a0980fc5401ed9007b5c0235b00ac5402a9a003a6402a90008d6c01b1b004c60dd0db003a5c02a9400aa480175ac05d6aacd59c05d660131af6d46ada919f6946601b15c06c5601b15757367ddcd7c07b5ddd8d5c07b55012d3f5234702a9af46267dd497c03a5d02a96c08a59dcc95c03a5502a94c08a5101293c0aa4b02a9273a24701290c0aa4102a8ec13a370161ac0485b0121640685701614c0485101213c0684d01612c0684701a114048430160ec0683701a0bc0582b01a09c058230175b805d6d0131b404c6901319404c5a02715807b6d01ad9409b61012d040aa6d01a9a406a6502a98406962cdc580058590161440484a0121180783a01a0d80a82a01a09805e7e0179f404d7d0135e804d790135e006d760135d406d740135ab6856601b1f804c7da151f004c6a01719804c5e0131740fb7d01add404b4d012d2804b46026d177134402a9f406a7901a9d40aa7102a96404a5100e9340aa4900e91404a4101a5cb361700161a4058610121740485a0121580685501a1500484a016124058480121180484103e0e80683602a0a8068260135f004c7801b1d33517001a1100aa600131976e45601315407b5d01ed540aa490129040484d01a11405e7edbd5f804d7ddb55f004d790135d404d720135c404d7001359405c7e0131f405c7c0131e804c790131e006c760131d406c740131c804c710131c004c65026df409b75012d7409b55012d3409b4500e9f55c27900e9d74f27100e9340aa4900e91404a41cd05cb2a1700161a40485a0121580484d012128058490161200484601a114068440121040983a0260d80e82a03a09804e7c01b9d004c6cccc5800687c0135d004d640131a36517001a1f0058700135b806c65aa915407b4d01ed140aa6902a98767162d8c1b80686d01a197600620139f004e749cd1b009b44cc85800687c0139f005e789a99d004e70d9d1b004c6005a5b011960d881f0108700175bb6546d0131a66a46501318409b6d026d9403a6d0529a403a6505298412a5505a5b81096d05a5b004969042594109620325840c9600161641084a8ac1180983a0260d80e82a03a0980c81e0320481685c0179f005d7801b5d36335cd881c005e780179d36046c0425c00687c 15 32767 6 63 11 2047 22 4194303
def cc_31_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xfd33331b0720ae82020808201ec77a05cc77301b466c05ac1602d80060016c55a0564157095424e1d24545111013c20ec13b00d0700d0000 0x9c56026da809b6601a9a806a6601297b9f25ae0895804a5200e8e80582d01609409d660271e809c7600f15409b7a026dd804b6e026daba2366012d8803b550165f4059750165a80a96600e528039460164f40593a0164e4059380264d805935e804d0059310261d8058750121b80586ae0419804862016154078540221380384a00e1180584201e0f80583d01e0f00583a0160e4058380260d805835e780d0058320160c405830026d3c09b4702a93c0aa4b02a91c0aa430268ec09a3703253c0c94b03251c0c9430264ec0993702a4bc0a92b02a49c0a92301613c0584b01611c058430160ec058370160bc0582b01609c0582301b1be8546d01b1ac04c6901b19c06c6501b18c04c6101adbc07b6d01ad9c06b65026d3c09b4701a9bc03a6d01a9ac06a6901a99c03a6501a98c08a6102a93c0aa4b02a91c0aa430268ec09a3701a58b9c16001613c0584b0161280584701a118058430160ec0583a0160dc068360160bc0582b0160a80582701a0980582301b5a39a47ce64df00ba7ce609c010970e501f0058480131979645e01317407b5d01ed540584901210404d780135a004c680425c39407c0161c0058600175b004d6e0171a67545901ed3407b45e4858b9106e0161a40586201618405860e3d5f007d7801b5d38e57001ed5007b640160e38b46c01ed7005d6801ed7008b6800ed900ea6c01a9a00ea640229801092802edb008b6000e9900ba54e1409008b6802ed9003a6c0424a008a5000edb008b6000e9b005a6800e99005a600160a38502400ed1007c6400edb008b60e0c9b007a68e0899007a60a315ae8056ae5d59c06d660131af9546ae4d19f9046601717c05c5e0171778d367e30d7c07b5de28d5c07b55012d3f89347e209ac0ba6702e97c03a5de1c96c08a5902e95c03a55e1894c08a5101293f8424b02e91c04a43e048ec0ba3701619c0485f012174058570121540585301213c0584b0161240584701210c058410160ec058370160bc0582b01609c05823 14 16383 6 63 11 2047 22 4194303
def cc_31_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x968a89b4878887808645838b7636758273c77381710a686365ca62cc576e570151d544f4363b348630122b921e361c47185013d2067606400487044100500001 0x1316807b4d01ad1403a4d00e914058650121780485201a1380584d0139d404d750131b409c6501317409c5500ed740ab5900ed5404b510165d40496a0125980495d0125680595901656004956016557be1540125440594a0265180593a03a4d8058750121b80486d0121b00486a01219805865e54190048620121780485d0121700485a0161640585801215805855a00150048520121440485001612809846df00f80383a00e0d805832eec5f0059700121f0058789a81d004870012173920540179f3bb1700161e006874e4411006b6d01ed9403a6d00e994068660161940585501612b9404602a0b8058220139f804d690271f409c7502717409c5500edf40ab7900edd40ab71ef09c810a70ee85f80597dee45f0059790165d4059720165c4059700165940595a8cc5580594a0265180593a03a4d80487e0161f40487c0161e8058790161e2720760161d4068740121c8048710121c0058650121780585d0121700585ae4c15805855e401500485201612809846dec0f80383a00e0d8058320171700c95001a5b005960016563b70640161600485001e1100986c01b1b7b5465026d1803a6d00e994068660161940585501213804842ed95f404d790275d404d7102715803b7d026de403b7502adc40997e0165f7b417c0165d4059720165c4059700165940595a8c45580593a03a4d8078760161d4068740161940485e01616b8d0560121480584501e1100d83e00e0e8038360160c804c5a012d5803a4d00e914068660161940485e0121480684e01613404d6a02759804c6a01b19804c5a012d5803a4d02292403a450229040484d01211404e7a0279d804d7a0275d804c6601315803b5d02ad6403b55012d440597d0165d40496a0125980495d0125680595901656004956016557b21540125440593a2f44d8098760161d40486e0121a8048660121880485e0121740485c0121680585901616004856016157b1054012148048510121400d83e00e0e8038360160c80585801b5a806d660271a809c6601316409b6600e97408a5900e95408a510268e7af15a0325600585d016168078560161540584a8c01180582a2f009809e7a0279d809d7a0275d809c760131b804c5e00edb409b6900ed940ab61026d240597d0165d40596d0165a8059690165a007966016594099640165840595a8bc558059450265100593a2ec4d8098760161d40986e0161b7ae06c0161a8058690161a00786601619407864016188058610161800485e01616b890560121480584501e1100d83e00e0e8038360160c803c7502b1a80bc6602716809c5600edd404b6e02ada80eb66012d8809b5a026d580aa3a0428e0059750165a80a966016568099560165340394a00e5180594503a5100593d0164e8059390164e00a9360164d40e9340164c4058750121b80586ae2019804862016168098560221380584d0221300384a00e1180584500e110058420220f80583d01a0f00383a00e0e40383800e0d80583500e0d0058320160c40583001a5f00597001a1f00587801a1d00587002ada80bb6600e96803a5601e92806a4600e8e803a3601a4881092001a1980586501616b850560220f80583201a0b80582d02ada80bb6601a9a806a6601297803a5a00e95804a5201e92807a460128f803a3a00e8d804a320161680a8560160b40582502b1e80bc760131b803c6d00f19404c6202adebab37600ed9803b65026d6809b56012d3804b4d0165f4059750165a80a9660165680a95600e528039460164f40593a0164e40593802a4d805935ea84d00593102a1d8058750121b80586ae1019804862016168138560221380384a00e118058420220f80583d0220f00583a0160e40583802a0d805835ea40d0058320160c40583001a5f0059700121f00487801a1d00487002a19004a5a01295807a4a01a91803a3a00e8d8068660161940485e0121480584a03e1180883e0160c80682e0160b404a6a01a99803a5e01296804a5600e94807a4a01e91808a3e00e8e803a360168c80586d0161940584a02a1180482d01209403c6d0131a804c6600f19404b7ae9cdd803b6e00edb404b5a026d580ab4e012d3404a3a0428e00597d0165d40496a0125980595a02a5580394a00e5180493d0124e8059390164e0049360164d7a61340124c40a8760161d40486e0121a8048660121880585a04e1580884e00e128038460161080483e0120f40483c0120e8058390160e0048360160d7a50340120c8048310120c00596801a593a306c0161a3820640161800784402609009c56026da809b66e8496806a5600e8e806922042480068660161940485e0121480883e0160c80682e0160b406824 16 65535 6 63 11 2047 22 4194303
def cc_31_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xb2c9b281b049aa97a612a600a24fa201a182a1809bd7916a843577346da66c456bc261e8586657055700538e47ef3ea53d843bc7306e23f2196a1160066c0019 0x138c801f1500252e3df25800d4a801294008c9000485c0090a003248004e2a006a7c7ac4f001a9d1ee93801797002324001a1f002c38009c6a0138cc026da804db3007b5e00f6a40269a803533006a5e00f4a4012938025210069220130d401a1980342f00785200909c0121080341f00883200d05c01a0b401eb7008d6d0076dc026d1801d37003a627ae49401a918034910119200070dc00e18804c2d00685600d09c02e1080341700682d0138ac01a99803532804a5e7ac4b4f6495802529008a3e00747400e8d80451900686d00d0ca01a0b40341280682401925001a090055b53d73667ac4d4f549980352b006a5501147c00e8e801d1b008a327420d401a1980242f00685d00d0aa0121480341680482a00905201a0980341280682400904202717c08e2d811c570138a600e97c0452d80aa5a0074ae04695804529803a4f01149600e91c0452180995f0192b603255c04ca980c94f01929603251c064a180892f00725600e49c0449180685f00b0b60421680342b80685600b0a601a13c02c2580684700b08601a0bc0341700382b00b0460220880340f809d6f7bcad6f7159c04eb1bdb4560076de022dac055b5003b677b46cc022d8c01daf808b5b0076ae022d4c03537806a6b7b04d401a99c03533006a6300d4be0129780352dbd425a00d4ae01a95803529804a5200747600e8e8034913d312000d0de0161add003500686700d0cc01618c0342f80685e00b0b601a15c02c29a1005200d07e01a0f801c1d80583301106401a0bc0341700682d013adf0155adfeab3809d637f68dcfe915801db7808b6b7f26d400ed9dfc1b3008b630076be022d6c01dab808b5300768a0269bc03d35bf526a0134cefd099803d31bf325f0094bc01e96df812d3ef2577c04ac01e94c02529003a450130dee741ac054338098630150beafc16c0542ba0c05301107e00e0ec01c1b80883300f05e4d00b40541580582901504ef4809403c11805821009cfa0139d404ebb004d750138f400f1d801e37004c6a0078cc01318801e2f003c5d0078b801316801e2c80dc580078ac00f15401e2a004c520078a201314001da7009a7a0074ec00e97401d2c803a550074a200e8e40242e8058590150aa012145e302680384900708a01610401dba3ca3640136a80525c008c9c003b7c0292e00139f80273e804d69009ac200f1f801e3e803c7c79e8f400f1e406e3c003c760078ea00f1d1e7239003c7101b8e00271a801e33003c5e7968b400f15802629003b4e0074fa00e9e401d3a803a710134d400e99801d1c8149720252e002a1f402c3c80a87500b0e2f1413401c2480384500b0820275ac04eb3803b670076cc00ed9404daf804b5e0136b6036d6804dab809b560136a6012d4801d36803a670074ca00e97c01d2d803a570074a60261ac04c3381385f0170b604e15c05c2980983f00d07a0260ec02c1c80983700d06a0260cc02c1880382f00705600e09c01c11804d600076f000edd1e51b201297001badc0275b401e36803c650138baf2915401d36803a690074ca00e9840343680586900d0ca01618404eb7804d6b796ace01358c04db780db6b01b6d4036d9de49b3009b630076ae00ed5801daa803a6f0074d60369a801d33803a660074c600e97c01d2e803a570074aa00e94c01d24803a3b0074720261bc05c358138670130c601217c05c2d8138570090a60360fc0341e80b83b00b0720360dc0341a80b83300b06200e0bc01c158038270070460275ac04eb3803c670078be00f16c06e2d003c570078ac00f14c01da7003a670074cc00e99406d2f808a5b01b4ae02294c01d27803a4e01b49a0364a804c358098670150be02e16c0542b80b85300709e02a13401c2580384700708a00e10c0441780a82b01504e02208c0262e006c580178a801314005e3e006c780178e801b1c0094b800687c00b0e00275bde32b5bc5567013ac601b1bc03635806c6a00d8ce02f19803631806c5f0098bc01b16c0362d006c570178ac01b14c02629003a6f0074d602a9a801d33803a660074c600e97c01d2d803a570074a600e92c01d2480686f00b0d601a19c02c3180685f00b0b601a15c02c2980384700708c00e11401c1580382a00704e00e09801c11809d6f7a0ad6f3559c04eb1803c6f0078d6f311a801e33803c660078c600f17c01e2f003c5b7908b400f15c01e2b003c530098a400ed3801d37803a6b78e4d400e99c01d33003a630074be00e96c01d2b803a530074720261bc05c358138670130c604e17c05c2d8138570170a600e13de202680384b00709200e11c01c2280384300b08200e0bc01c15803827007046026dbc03db6809b6700f6ca012d3c04da6809b4701368a03a9bc01d3680aa6b0114d203a99c01d3280aa630114c201293c0552580ea470094860268ec04d1b80686f00d0da0161ac0243480686700d0ca01218c0243080484f00d09a01612c034238068450090860160ec0341b80682f00b05601a09c02c11807c6f01f8da01f1ac02634807c6700f8ca01f18c02630807b4600f4de00e9b403d35807a6900f4ce00e99403d31808a6101d49e02a92c0752380aa4300d0ce01a1940342780584b00d08e01610c0341a80682f00b05601a09c02c11809c5f0138ae00ed7c045ad808b5a0076ae03ad58045a9808b4b01169400ed1c04da3008a5f0094bc02296c0452d008a5701d4ac02294c02529008a4b00f49402291c03d2300685f00b0b601a15c02c2980584b00d08e01a0fc0341e80383b00706e01a0d402c1980682f00d05a00e0ac01c1480682700d04a01608c01c10804c597848aaf04d5404da7809b477804b200e9540752780aa4b01d48e02a90c04d1d809a3700b0d2e6c1540342780584b00d08e01610c02c1d80683700d05e0160ac03413805823 16 65535 6 63 11 2047 23 8388607
def cc_31_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d49c92b2440b1599786537699954cc1925a0da7aad14527726390519468986439261c010c43862002e8517400b8044f1a278013c00941442101b8b0cc205e10015c0001 0x138ac026da804db3003b450134d40269980252f009a5a7cc4ac01294801d2280992d01925204a49404c9080982d00b05205e09402c10804e7e009cfa0135a4026b0809c7e00f8f802715804e2a003b7d0116f200edd4045b8809b6a0136cc00ed160213f009a7d8064f80269e803d3c807a788044ec0269d5f413a009a7200f4e201e9c004d35009a660094bc026969f292b004a5200748affc5c9ff0b800a87d00b0f202a1d402c3880982d00b052f7009402c10803b6d0076ca01e9b403d328149627f88aa00ed5401da7808b4b00768e022d0c03d32803a550074a801e93c03d25807a4700f48602a13d6302580a8474240860220fc01c1d80383701106601e0bc03c1580782700f04601f5bc03eb5807d6700fac60271bc02635809c6a0138ce02719802631803b6f0116d6026da801db3809b660116c600ed7c03daf003b5d00f6b600ed5c01daa807b5300f6a400ed3c045a5803b4700968601e9bc03d35807a6a00f4ce02699803d31807a5f0094bc00e97401d2e007a5b0074ae00e95402529804a5200949e01293803d26804a4c00f49601e91c03d22804a430094840261bc04c358098670130c601e17c03c2d80785700f0a601213d6282580a8470090860220fc01c1d80383701106601e0bc03c1680782b00f04ef6c09403c11809d6b013ace027158045b6808b670116ca022d7c03dad808b5a0116aef90d5803da9803b450074ce00e99801d32808a5f0114b602295c04529808a450112540261ac04c3380a85f0150b602a15c0542980783f01107a0220ec0441b80a83500f0660220bc0441580882701104600f5bc01eb7008d6d0078de00f1ac01e33803c630138b602715c01db7009b460074de00e9b804d36807a5b01349e01e92c04d25009a477c648c01e90c01d1a80386f0070d600e19c01c3180985b0130ae02a13c05c2580a84701708601e0bc04c1680982b01304ef6809403c11809d6a013acc0271a804e33007c5e00f8ba00e9740452c803a550114a20229240452080685d00b0b201a15402c2880a84901508202716c04e2b803a5700749e02292c01d23808a430132b603253c064a580c94701928602248c04c2d80985701509e02a12c0542380a84301105e00e0ac01c1380882301503e02a06c0540b80a813013ad602759c03e2b003b670076be022d6c01dab808b5300f4ce02699803d32807a5f0094bc01e96c03d2d007a577ee4ac01e94c02529007a4500f47e0228f803d1e80792a7ec2500261ac04c3380a85f0150b602a15c0542980883f00707600e0dc0441980782f00d05a01e0ac02c1480782700d04a01e08c02c10807d6f00fadc01f5b404e37809c6d0138d60131a404e33be84650138c601318404e2d809c570136dc00edb004da3008a5b0114b202294401d27808a4b00748e02290c04c3780686d0130d60161a404c338068650130c601618404c2d80985701509eb1012c05423a1104301105e00e0ac01c13808823009af40275d8026b7004d6d00f8fc01319803e32004c560078a8022de804dbb008b690096c200ed5401da2809a7e00f4f40269d803d39004a6a00f4d201e9a002533004a620094c20129800252b007a557e44a800e9140242e8058590150aa01214403c1680a82901504a01e08404eb5009d660114d402699801d2e804a4100d0ba0161640342a8058510138be01316c04e2b804c530074be02296c0452d003a570134ac02294c01d27803a4700948601a57c034ad80695700d2a601253c034a580694700928601a4bc01c9580392700d24601a04804eb7804d6b013ace01358c01db7808b6b0116d400ed9c04db3008b630076be00ed5c025a9807a6f00f4d601e9a803d33809a6600f4c601e95df912b007a5500f48a01e8fc0451f007a3d0130de0261ac04c338098630090be02a16c0542b80485301107e00e0ec01c1b80883300f05e01a0b403c1580782a00b0520160a003c1380782600d04afc409003c11805821013cf40279d803eb7007d6d00f8fc00f19801e32007c5600f8a8022de804dbb003b6d0116b2022d4401da2809a7e00f4f40269d803d39004a6e0094da0129b00252f007a5a00f4b201e96002529007a5100f4a000e914054368058690150ca01618403c1680a82901504a01e08404f3e3ea674013adaf9d59404e333ea46500f8b401f15801d26808a4900748a0229040342680584900d08a016105f52b4009d600138f800edf1f60b8009b6c7d4adc0275b404e37009c6d0136dc00edb001d36be91620192c001a1b402c3480686500b0c201f5e004eba3e756800f6f8f985c003e2f007c5d0074cc00e9940452e80892a00d0ba01a15401eb7008d6d0078dc00f18801db7003b6200f69c01ed3401d3700684d00d08a02a5b002cb00068640150a80165a0054b200686c00f0880275bdf72b5bed56a7d6acefa159804eb1809c6f0098d6f9519c02631807c5f00f8bc01f17401d37808a6b7c84d400e99df1933008a630074be00e97401d27808a4b01149201290c0452080986f7440d602a19c04c3180a85f00d0baf8816c02c2c80a85700d0aaf8414c02c2880484f58609602a11c0242180882f00705600e09c04411804824 17 131071 7 127 11 2047 23 8388607
def cc_31_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x9744c846e3d0b1e018c063fcc9fb06fb847c03bd811ec00f60077c6bb611d50ccd3b5b172b841247089913a159ac4892882abd1285840a81d06080d02438100406040006 0x1e2c808a590094940129180451c80685d00b0b201a15402c28804d69009aca022da401db2803b5d0096b4012d5801daa808b490094eb0589d002534804a680094cb07899001d2f003a5d01b47c0128f40249501192800b0d202a1940241680582901f04a0120840473e004a7800f4e904c95003d1a004e7c0098da00f1a402632803c610074da0229a401d32808a6100d0da0161a403432805861009afa0135e4026ba804d710098ad070df801dbe803b7c0116f200edd406db9008b710116e000ed74025ad004b560076ab06c9f80253ec1a27c0094f40129e40253c007a760094ea01e9d002539004a710094e00129b4025354152660094cb04899001d2f003a5d00948a01e91006d1f004a3d00925502c4a00543e8058790150ea0161c40241680582901f04a012084026b4007b748286c80375f003db6003a7c0114e00375b80262c808a590094940129180451c80a855009cf001edb001d3e008a70009ad20131a402630c1435e00968d04c9b80453480da620114c20129280252300a86d0150ca02a5f002cb80068740150c80165e0054ba00a96400d0f80121900441e004d6f009adc0135b401e35803c690098ce01318c01e30804c5b0098b201315c02628c1836f00f6db05cd9c03db2c1635d82a6af048d54025a7804b470114d60229a401d33808a630114c202296c0452c803a570114a200e93c02525804a4a00748e0129180451d803a370150de01a1b6088358058690150ce01a196080318058610150bae9c16c0542b80a85500909e01212c0242380484302707602a0dc0441780382b00704e02208c026b7804d6b009ace01358c03e37807c6b0138d401f19c03e33007c630078be00f17803db3004b5e00969c00e9bc04535803a670114c600e97c0252d803a5700f49601e92403d1c80986f0130d602619c04c3180485f0090b601215c0242980784f00d09a01e12c02c2480784700d08a01e10c02c2080783501105e00e0ac01c13808823011adc0235b401e36803c650098ba01315403db6807b650074d200e98401d2c803a5100d0da0161a403432805861009ade0135ac026b3804d6301b8de03719c0262f804c570076de00edac045b5003b670076cc00ed8c01daf803b5e0076ba00ed5c01daa803b4b00768e0229bc04535808a6a0114cf03499804531803a570074ac00e95404525807a4a01148e01e9180543780a86b0150ce02a18c0242f80485b0090ae01214c0542580a84700707e00e0ec01c1b80383301105e01a0b40441580582901104e01a094044118058210098da0131a402632804c6100968c00e9b404534803a650114c20465b4064b48119650192c202a1b402c3480a86500b0c201317c0262d804c570098a6046d7e059ab804b4f00968e00e97c0452d803a570114a600e93c02525803a4701147600e8dc08caf80c95b0232ae03254c01ca180c93b02b26e02248c0542f81085b0150ae04214c0242780484b00908e01210c0841d80a83701105e00e0ac01c1380882301503e04206c0540b80c81300d4cc01a9940252f004a5a0094ac01294803d25007a4601147c00e8e801d1b008a3200d0da01a19407c2500684600905a012094026b7804d6b009ace01358c07e3780fc670098be01315c01db7808b6b0076ce022d8c01daf804b5b0076ae022d2c01da3806a6f00d4d70249a803533806a6600d4c600e97c01d2f004a5b0094b401295c0252b004a530074a401a92c03d25006a4700d48c01a8fc0351f003a3b00747400e8dc01d1b006a3301146401a1bc02c35ba606a00d0ce01a19802c3180485f0090bc01216c0242b8048530090a401612c07c2500684700d08c01a0fc0341f00383b00706e0160cc0441900482f00905c0120b4026b7804d6b009ace01358e0ea37c194670098be01315c01db7808b6b0076ce022d8c01daf803b5d0096b6012d6801dab804b560076aa022d2c01da3804a6f0094d60129a802533c0f2660094c600e97c01d2f003a5d00949601292802523c0e24600947f0308f80251e80492a81425002a1bdd203580a8676300c601217c0242d8048570090a604e12c0542380883f00707600e0dc0441980482f00905a0120ac02c1480482781004a01208c02410809c6a0138cc0131680262b009a6a0134cc00e9340342680584900d08a0161040273e804e75013aec0135d402633009c640098ac01f15004dbd009b760076ba022d6401daa804b5100768a0269e804d3b004a6e0094d401299802531004a5e0094ba0129700252d007a5900f4b001295804d2ac062540094a401294402528003a450090ba0161640542a80485101305a0160a5ef01280582100fcf8026d12008b8004d6d009aca0131a402630809b4601368800e99404d2d009a5600d0da0161a40343280586100fcf8f9d5f004e3e003b7c0136d80465c2000b0009b440076d80665b004e3e009c548024f80269e20013a009a70 17 131071 7 127 11 2047 23 8388607
def cc_31_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x825eba8d5d400e6877104b8011c000dd856bc62fac97c02b5915943278a50d5e85034044a0200fb0c7d803e411f200f60679833c809d028bd565c8422979061c3d8c003d 0x2422b7804d6b8f8ace01358e3ca37c754670098bf1b515c01db7808b6b8d66d400ed9e321b3008b630076be012d7801dae803b570076aa012d4c025a9008b4b00768f1889bc04535c6026a8b64cf12099804531803a570074ac00e95404525bf024a01b48f11c9180251f804a3e00947a02a1bdd403580a8676340c601217d6382d80a8570090a604e12c0542380883f00707600e0dc0441980882f28605a02a0ac02c1480a82787e04a02208c02c1080ed6d009ad603b59e1d2b2803c670078cc00f1940762d808c5a01d8ae03b1580262980eb670096bf0b0d5c075a7807b4d01d68e01ed1401d36803a6b0074ce00e99401d2f803a5b0074a600e93c01d26803a4700748a00e90c01d1d803a370170d603a19c0242f80b85b4760ae01214c0742780684d0170960161240742380684501708601610405c1d9ae03700705e00e0ac01c138038230076f8022dc001d3a43c26401d4a80525c008c94003c6501d8aa012d76159aa803a6e0074da00e9961c13101496201baf000f5d003eb8007b5c011af000f5d21c2b4003a7c0292e003b5a801eb3003c5e0098ba0129a801d33003a5e0114ba00e93801d2100385900b0a20139f80273ec3b57a007af20235e001ebb003d75007ae800f5c4076b5003d69874ad000f59801eb0804c690098c200f1780262ec3937d85c6ea026d7401daa804b4d85468a00e9f801d3e803a7c0074f200e9d61b939003a7186c4e003a9a801d33003a5e0074ba00e93801d24804a420074820525c8094b800a87d00b0f202a1d402c38c2105d0070b200e15402c28803c7c0098bc0231680462b004c528526ac03a9a801d33003a5e0094a400e93401d24803a4500748201a13402c2480684500b08200f5b003eb4003d64011ac00229a001d32003d7e007afa00f5f003ebd003d7900faf000f5d801eba803d74868ae400f5c619ab800ed6a007acd0c91f40263cc2e4750098e200f17806e2ec283460074fa00e9e401d3a803a7101d4d400e99801d2f003a5d00749c00e92402521003a410150fa0161e40543a80587101f0ba00e16401c2a805851013ade0135ac04eb3804d6300f8de01f1ac03e35007c670138cc01f18c03e2d807c5a00f6dc01ed5801da3003a6f0074d60269a801d33803a660074c600e97c01d2d803a5300749e00e93401d1a80986f0130d602619c04c3180485f0170b604e15c0242980784f00d09a01e12c02c2480784700d08a01e10c02c2080382f00705600e09c01c11809c6c00749802290001ebe007d78007ae80235c001d3e008a700252e002a1f002c3842b57401d8d801f1a003e3242d46000f6990ad1a003da6007c788528e0012dc003eb4007b5c0074d802718001e2f004c5d0114d509899801d2f008a5d00749c0224a80542e80385585ecf50b99da162bd003d7600fad400f5a403eb4004c7a8548ec00f1780262ec283760096dc00ed7803dae004b4e8464f400e9d801d37003a6d0074d800e9a613931003a6184a4c000e97801d2e803a4e00749201290801d20803a390150da0161a40543280586101f0ba00e16401c2a80585100909a04e114d301a807d6800f6b803a9b004530003d6b007ace0131ac07633803c5f0078bc023174075b3803b5f0136ba00ed5c01daa804b4f84668e00e99c01d33003a650074be00e9780752e804a4f00949c02292c07523804a430094840228ec06d1b80e92a0170d602a19c01c2f80a85d0070b600e15c01c2a80385300909e02e12c0542380484301707602a0dc0441780a82b01504e02208c05ebe006d78017ae801b5c0094b800687c00b0e001b5bc036b5806d6a00dace02f598036b180ec6f0098d708519c02631806c5f00d8ba01316c0262c806c570178aa01314c0262880eb6f01f6ce01ad7c035ae806b5700f6aa012d3c07da3803a6f0074d602a9a801d33803a660074c600e97c01d2e803a5b0074b200e95c01d2a803a530074a200e93c01d25803a4300747600e8dc0343780686e00b0d601a19c02c3180b8620070ae00e15801c2a80484f00b09602e128034238068460090860160ec05c1d00683700d06c00e0bc01c1580382a00704e00e09801c11803d6f007ad70f55a801eb3803d66007ac603b1bc02635c354670098c600f17c01e2f40c45d01d6df0c4d9c01dafc3035d0076ae00ed54025a7c243470074de00e9ae11135003a670074cc00e98c01d2f803a5e0074ba00e93c01d27003a4b00749200e90c02521003a4100747600e8dc0743780b86b6720ce02e18c01c2fc2005d0070b600e16401c2b8038550070a60161440242780b84b46a08e01210c05c1d9a503700705e00e0ac01c13803823 17 131071 7 127 11 2047 23 8388607
def cc_31_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xb582b580b4039e2c9c839c809b03990499009900990099009489940193029202918191808e868e808c058a046fb558ae588054885401500846143d1223340046 0x8b700114f00139f0046be45d27c011cfc0239f401ebe804d79007aeb17d5b62f2b280dc7d01b8ea012de8025bc804b788b86ec00edd401dba004b710116d4022da4045b445c3660116c2012d7801dae803b550096a40229a804534808a680114c202298001d2b003a550114940369180251f004a3d0150fa0161e40543a80587101105a02a0a405412808821011ad000f1d22b23245956e0098aa02296401f3a003a7c0114e00525c0046b4c5645e00969b134d162a937008a698a84c4022986298b1007b7401baf801edb003f3c007b6c01929001f5f0076bc003d7489cae113519003dba00a97c00b2e001a1d00543244b04400b2f002a5d00343e00883c011ade0235b8046b6c5a46f0078da0131ac01e33803c658b08ba01316e2ba2bc524558a26de01edb6281b3807b6589e6ae012d3e261a3804a6b0094d200e99c04531804a610114b602296401d2b808a5100749e00e91c02521808a3b00746e02a1bc03436c4a06b00b0d202a19c03432c4906300b0c2eac16c0542b80484f59409602a11c0242181383b01506e0220bc01c158038270110460275bc026b5809d67009ac601f1bc03e35809c6a00f8ce01f19803e31803c570078ac01ed5803da7003a6f0114d60269a801d33809a660114c600e97c01d2b804a5300949601292403d1c80986f0130d602619c04c3180485f0270b602a15c0242980784f00d09a01e12c02c2480784700d08a01e10c02c2080882f00705600e09c04411808b680076c91189a003532003a580232400161a00343200c92000d4f803a9e001d3a44427002f2e004648002c3c006874007adc0235b401db7003b620074dc00e98801d25003a4600f47401a8d8034910119200070dc00e18805c2d00685601709401a1180341700682d00d4cc01a9940252f00ea5a01d4ac01294803d25007a4601147c00e8e801d1b008a3200d0da01a1956482d00685600d05a01a09408e2f804c5b0238ae01314c07daf80fb5700969e03ed1c01d2f808a5b0154b400e95c08d2b008a5300749e00e91c02521808a3b00746e03257c064ad80c9570192a601253c064a580c9470092860324ec0649b80892f00725600e49c0449180685f00b0b60421680342b80685600b0a601213c02c258068470090860160ec0341b80682f00d05c00e0ac01c1380582301104401a07e22ab7804d6b886ace01358c07e3780fc670098be03f15c01db7808b6b0156d400ed9e211b3008b630076be00ed5c025a9808b4b00768e01a9bc03535c4126a00d4ce01a99803531804a5f0094bc01a96c01d2d003a570074ac01294c02529006a4b00f49401a91c03523004a3f00947c00e8ec01d1d003a3700746c01a8cc0251900692288024001a1bc02c35baa06a00d0ce01a19802c3180485f00b0b6b201680342b8068560090a601612c0342380683f00d07c00e0ec01c1b80583301106401a0bc0341700682d 16 65535 7 127 11 2047 23 8388607
def cc_31_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xee8bc65f2996404c48f7066d435a41ac232fa6581c8c99181200e40047828d86f0add822df55988b3016212c015608a228e581c02293c31840578002 0x95be47f3700294f000e9d229932004c5d8e48aa052da8095b3004b5e0076ba00ed54025a9014a6a0294cc00e95801d2a809a4a01348c0128f80251e81292d01925203a4940bc1680582902f04a0160840273f004e7d009ad20135864123ec734750098bb1c5156409bf003b7d0076f8022de401dbac803720116e2022dc2361b546a3660096bc00ed7401daa804b520074fb0ec9e80453c808a780074ec00e9d401d3a46326d8764d515c99a2f132c522640074ac00e95404d25009a4600947c0128f63f0b947d1700150fa0161e40543a80587129205a0160a6218128058210076f8022dc001d3a0129700078aa0129640451c80685d00b0b201a15402c28804d698f6aca022da4045b4003b650076c8012d7801dae803b550096a4022d2404534808a6801b4cb1e899001d2b003a5500947c0128f402c3480a86501b05a0160a407c128058210116d000ed9001d36007a680074c80229800473e003c6d0098d200f19402630c703460074da0129a401d32804a6101b4b51a495802527004a4200d0da0161a4034328058618f0afa0135e639aba804d718de8ac00edf4045bc803b750116e2036daa341b3004b5e0076ba00ed54025a947727e01b4fb1d89f003d3d008a7900f4f001e9d806d3a807a7401b4e40229c40453800da6a89e4cc00e95801d2a804a3e00947a02a1f402c3c80a87500b0e20360b402c1480f82500b04200ed70045a8009a540076f8022dc001d3e007a780074e80229c0094b800a87c00b0e113499003d224721708e04f801e9d0046b6003a6400f4691d19ea39b3b004d7a8e2aed1bd1d802637004c5e01b6f5198dda371b7003b6d0076d800ed9406db1008b610116c0012d7801dae803b550096a4022d2406d3d44c2760074cc00e99401d32003a560074aa03691403d22004a3e00947a02a1b402c3480a86500b0c204e1640242880a84501b05a0160a407c128058210074f80129c00252e014970009ad71b159c06e33804c5f01b8ae022db4045b5808b670116ca00ed5c01dab003b55011696022d28045a3809b460074ce00e99801d32804a5f0094bc0229740452d808a570114aa01294c02529008a4b01148e0128ec0251d008a3700946c0228cc0449500a86b0150ce01217c0542d80a8570090a602a12c0542380883f01107a0220ec0441b80a8350110660220bc0441580882701104600f9f002738004c600252e11a49f004538007a34007af119d5c001d2a007a34009ad401359801e2c803c510114d517499801d23003a4501505202208401eb7803d6e011ada00f1bc01e35803c690078ce00f18c02630804c5b8d48ae00edbc01db7003b670076c51a0d5c025a7c663470074de00e9ba32936808a5b8b84ae00e91c01d23003a450114760268e806d1b809a360070de00e1ac01c338038630170b602a15c0242780b84b01508e01210c05c1d80a83701105e51c0b40541580a82788404a02208c045b843c2648c6aea0135a401eb280dc650116f2022de0025b4804b680076ca00ed90025af003b5d0076aa012d480453c808a780114cb03499001d2b003a550114940269180251f004a3d00b0d202a1940441680a82901504a0220840262d811c5701b6ae012d3c06da3808a5b0074ae00e93c01d23804a4301147600e8dc064ad80c94b0192760324dc0449180a85b0150ae01213c0542580a84700908602a0ec0541b80882f00705600e09c0441180a81f01503602a05c05409804d6b876ace03719c0262f80dc570116d600ed9c01daf803b570096a6022d2c01da3808a6781a4cc0229940452b80ea560114aa02292c03d25008a4700f48c0228fc0451f008a3d0112551844a00543580a8670090be02a16c0542b80485301509602a11c0441f80383b00706e0220cc0441780682d0110560160a404413806825011046016084045b4008a68 15 32767 6 63 11 2047 23 8388607
def cc_31_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xbb505a272a1614792a0474c67a3165110f84093e479df26e21b67d2acce56502ac0d550228e351a5a743235c8964947084193e0c8005c100f3e0701028200a14000a0000 0x7c5f0098bc01f16c06e2d007c5700f8ac01f14c02629007b560074be02296c01d2b808a5300f49601e92403d1c80a85f0270b602a15c09c2980784f00d09a01e12c02c2480784700d08a01e10c02c2080882f00705600e09c04411809b4f01368e00e93c01d25803a4700748600e8ec01d1b80c94f01929603251c064a180993b01326e02a13c0542580a8470150860260ec04c1b80382f00705600e09c01c1180a81f01503602a05c05409809c5f0138ae00ed9401daf803b5b0116b400ed5c01dab003b53007696022d2801da3803b460074ca02297c0252f008a5b0114b402295c0752b008a530094a402292c03d25008a4700f48c0224aa4e89400a85f0150b602a15c0542980984b01308e00e0fc0441e80383b00706e00e0d401c1980882f00d05a0220ac02c1480882700d04a02208c02c10809b4f01368e00e93c04525803a470114860228ec01d1b80584f00b09601611c02c2180583b00b06e0160bc01c1580382700b04601a9580352a807a4a00f48c0228f801d1d003a360114640121780342e8068550090a40120a802414809b4f01368e00e93c04525803a470114860228ec01d1b80c94f01929603251c064a180993b01326e0224bc01c9580392701124601a13c02c2580684700b0860160ec0341b80682f00d05c00e0ac01c1380582301104402717c04e2b803b5f0116b600ed5c045a9808b4b00768e01a97c0252f006a5b9344b401a95c0352b006a530094a401a92c03d25006a4700d48c01a8fc0351f003a3b00747400e8dc01d1b006a3301146401a48a4c89000685f00d0bc01616d6782d00685700d0ac01614d0b02900584b01309401a11c0342300683f00d07c00e0ec01c1d00383700706c0160cc04419004a5e00d4ba01a9540252900695600d2aa02652804ca300893e00727400e4d80449900492e00925a01a0880252e804a5a0094ac01a954024af00495d00929a01252804ca30049450132880224f801c9d00393600926401a4b80249680682201369e026d1c01d27808a4b00748e02290c0451d803a3700d29e01a52c034a380694300d27601a4dc0349780692e00725600e49c0349180892202309e04612c08c238118430130760260dc0441780382b00704e02208c04da7809b4700749e02292c01d23808a4301147600e8dc034a7c9714b00d28f25850c04c9d80693700d25e00e4ac01c9380892392a02402717c04e2b803b650076be022d6c01dab808b5301169600ed1c0252f49f25693c48d2708f80542facd05b0150ae85014c04c2580984701107e00e0ec01c1b80883300b05326c0a24c012c940240098b601315c075ab804b4f00968e00e96c01d2b803a4b00748e00e90c01d1d803a370072b601253c024a38049430192760324dc01c9780392b00724e02e16c0742b80484f00909601211c0242180b83b02106e00e0bc01c1580382700704603207c05c0d80c81701702600f5bc01eb7003d6d0098d60131a402633804c630098c201316c0262c804c570098a203adbc03db680eb6700f6ca03ad5c025a7804b470074de00e9b401d35803a670074ca00e97401d2d803a570074aa00e92c02525003a4700748c00e90c01d1d803a3701d2c52485800743780686d0170d60161a4074338068650170c601618405c2d80e85700909e01212c024238048430170766d00dc01c1780382b00704e00e08c01ebe004c5d0098b201315402628804b460074ba00e96401d2a803a5100d0ba0161640342a8058510078f001f1d003da2003a7c0078d403b1980262f003c5d0096ac00ed1803da2004a5a0094ac00e918045228058490070820135f4026bc804d75009ae32411f801e3ec8f47c0078f400f1e401e3c007c760078ea01f1d001e39003c710078e000f1a807633004c5e0078ba012d5801da3007b440074fc00e9f401d3e003a790074eb2389c801d38c8d2700094b400e96401d2b003a5100748c00e9140543e8058790150ea0161c401c2680584901f08a00e10403eb7807d6b013ad401f59c03eb3007d630098de0131ac02633804c630098b601316403db7007b660076bc012d38025a3003a6f0074d600e99c01d31803a570074aa00e92c01d23803a4300747200e8d404c3780986b0130ce02618c03c2f80685d00f0b601616403c2b80685500f0a60161440242780484b00908e01210c03c1c80783500705e00e0ac01c138038230138d402719802e2f005c5d0096aa012d24025a0803a4d00748a02a528094a400785a00b0b201e15802c2880784600f08a01f17c04e2d807c570138a6012d7c025ad804b570096a6012d2c025a3804b430074be00e96c01d2b803a5300749e00e92c01d23803a3b00746e00e8cc04c2f80b85b67c0ae02614e4502780784b00f08e02e10c0241f80483b00906e0120cc01c1780382b00704e00e08c026b7804d6b009ace01358c03637806c6b0178d401b19c03633006c630098be0131780262d804c5a0098ae01315802629804c5201d6de03ed9c025af804b5700d69e01ed34035a3806b450074de00e9ac01d33803a630074b600e95c01d29803a4f00749a00e92c01d24803a4700748a00e90c01d20803a3b00746e01a1bc02c3580b86a00d0ce01a19802c3180485f0090bc01216c0242b8048530090a400e13c01c2700384d00b07601a0dc01c1780382b00705400e09c01c13003823009ade0135ac026b3804d630078de00f1ac01e35003c679228cc00f18c01e2f804c5e0078ba03adbe461b3804b5f0096ae00ed3c01da6803b4a00768e00ed1a459a2c893440074de00e9ac01d33803a630074b601296801d2c803a570074ac00e94c01d28803a4700748c00e91401d1d803a3701d0de02e1ad9e03380b8630090be01216c0242b80485300709e00e13401c2580584900708f22011401c218038410170766bc0dc01c1780382b00704e00e08e43136007a6800f4c8022980026bc804d6590a8ca022da4045b4003b650076c8012d7801dae803b550096a517c9d62c13a008a690114d000e99401d32003a560074aa02692804d23004a3e00947a0161a405432acc0590090a25280b402c14c4502500b04200edb003d3e008a789064e801e9200473e003a780074e9154950094b8008b780076e9150d9001d3e47f170 17 131071 7 127 11 2047 23 8388607
def cc_31_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xfb21e44ba68f4c0de2fbc03760e9d4c53b89070a26140c2818016fc15f41b79d4a967a6cbce7fe0fd09c8cb8825768a8194239af618f42d10541802a 0x2632807c5e0098a4012d9403daf004b5a0136ac012d4801d1e803a3900746a00e8c40241e80583901506a0120c4026b7009c6d00f8d202719403e30804b5900f69c01ed0801d36803a690074ca00e9840a4b10129600150da0161a40543280586100f8bc01317403e2e004c550098a4012da804db3007b560096aa012d38025a6803a3d00746a0120f402c1c80a8350090620275b404eb2804c6e0098da01f16804e2b007b6e00f6da01ed38025a4807b4200968200e9b401d32803a419762c404a580054368058690150ca01618403c26cb80450178c00275a804eb3005c5e00b8bb2e4d74025ac80ab550096a201ed365c1a2803a5d0074aa02a548094a800785e00f0ba01e13802c2480784200b08201f16c04e2bcbe35b97a6ae01ed3e5e1a5cba34700f68600e96c01d23803a4300747e00e8ec01d1b803a330170b6d0c15c03c2780b84b96e08e01e10d7c81f80b83b48a06e02e0cc01c1780382b00704e00e08c064a44b557c00f6f800e970045284b357c00faf001f5d2592b8007b5c009ae0026d1004e30003d6e0078d201318401db7007b6c01368c00e9b804536808a4a95e48c00e1a402c3080682d00d04a01f9e801f3c807e78007add2d11f40263c809c750098e32c51b401e34803c650098c32c115401db7007b6c01368c00e9f801d3e803a7c0074f20269c801d38cae2700074b31a092801d2300a87d00b0f20261d402c3880f86d0070d200e19402c308138552c205a00e094046b5004d660098d402719801e2a809b5e00968c00e96401d2880685d00b0b201a15402c28803d6e011ada00f1a402630803b6e00f6d8012d1801d37008a6d00748c00e1a402c3080682d00d04a00f9f804f3e804d7d007af200f5d4026b8804d6a013acc00f1f80263ecac47c0078f400f1e401e3c003c760078ea00f1d001e39004c710098e00131a804e33003b7e00f6f8012d58025a3003a690074c201296801d2b003a4d00949400e92655924003a4600748a00e91001d2080f87d0070f200e1d402c3880484d00b09202a1140242096002d00704a00e91004d1c009d6a013acc0231a804633003c5e0136cc012d78025a746725a0074ac01e92801d24803a4600748200e8e404d1c4a914a01929001a13402c2480684500b0820260d4af816803825007ac801ed9001f3f009e7d007afc01f5f403ebe003d7a007af200f5e001ebb003d75007ae800f5c804eb8ca8570013ad402759a53a3e803c790078ea0131c404e35009c660076fc01edf004db3004b5e00969c00e9a401d30803a5d00f4b400e96404d2c003a560074aa00e95001d28c6624a00748c00e8e404d1c00f87d0070f200e1d402c3880a85d00b0b202615402c288098352bc05a00e0940363e004c780178e80131c002426004840017cf801b9e005f3a006e700252e001a1f002c38006d6f00dada01b59c05eb2806c6f00d8da01b1ac02634806c670178ca01b18c02630ca545b9488ae01adbc035b6806b6700f6ca03ed5c07da780fb470074d600e9a401d33803a630074c200e96c01d27803a4b00748e00e90c01d1d803a370070ce00e19801c3280585b0170b401a15c0342b00684f00d09c01612c034238058430170840160ec0341b80382f00705600e0a801c1380382600704600f5bc01eb749c56d0078df3311b401e35803c690078ce00f19401e31804c619928b730915c01db7803b6e97e6db2d8db001db3803b650076c52b4d5e551a7ca63470074b600e96401d28803a4f00749719092801d23803a4600748600e8edfc11d003a3700746c00e1be5183680386b0070d200e19c01c3280386300b0c202e16da002baf804f01709691011c05c2180b83b36a06e00e0bcae81680382b00704e00e09401c1180a96c00b2c001a1900542a0059680152c801a1b004daf807b5d0136ae01ed54025a7809b4d01368e026d1401d2f803a5d0114b602296401d2b803a550114a602294401d27808a4b01149200e91c02521808a4101147600e8dc0542f80685d9420b60161640542b8068559400a601614402427ad004b01508e01210c04c1d80983701105e00e0ac01c13808823 15 32767 6 63 11 2047 23 8388607
def cc_31_38 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e5346f0a2525079683c03fe41ed24eb966d11b40516c6899b94bc225c052c0495814982a3e1ce96c7009350613adc970c450d22409081484003b8d0f1d876042b20002b 0x275ac04eb3803c670078cc01f17c0262f007c5b01b8b401f15c03e2b007c530098a401ed9803da7003a670074be02296c01d2b808a5300f4720261ac04c3380a85f0270b602a15c09c2980784f00d09a01e12c02c2480784700d08a01e10c02c2080882f00705600e09c0441180ed6b01dace03719c06e2f80dc570076da00ed9c01db2803b5f0116b6022d6801dab80eb560116a6022d2c045a5003b4701b68c00e99c01d33003a650114be03a9780452d808a5a0114ae03a95804529808a520114960229280452380da460072d603a57c074ad80e95701d2a603652c06ca380a86b0150ce02a17c0542d80a8570150a602a12c0542380883f01107a00e0ec01c1b80a8350110660220bc0441680882b01505202209c0541280882301104202a07c0540d80a81701502601359402632804b5d0136aa012d3404da2803a4d01149200e9140252080494d01929203a51401ca080484d00b09202a11402420804d6e0098b2026db404db2809b4d01368a00e9b404534803a650114c20565b8074b681596c0072d203a594074b100c9610192c002a1b402c3480a86500b0c33691b402634809c650098c2026d1801d36803a650114c203a5b401cb48099650192c202a1b402c3480986500b0c20135a804eb3004c6a0138cc012d58025a3003a4d01149200e9140252080494d019292066514024a080484d00b09202a11402420809d6a013acc0271a804e33009b660096bc012d3801d2e808a590074aa0229440451c81995d0132b2026554064a88099350150ba01616404c2a80585101306b37116e6da2bcd93579b069f35cd1c01d2b803a4f01149600e91c04521808a3b00746e00e56c0cca780c94b03328e03250c0649d8199370210b602a15c0542781084b01508e04210c0841d80a83701105e00e0ac01c1380882301503e04206c0540b80c81301f8ba03f1540753500ea6600d4ac01a95403d25007a4601147c00e8e801d1b008a3201d0d401a1980342e80685500d05a0120a40341280482101dad603b59c0763380fc5f01f8ae00ed9c01daf808b5b0076ae022d4c045a5803b4700d4d600e9a801d33803a6600d4be0129780352dcd525a00d4ae01a95803529804a5200d49601e92803523806a4600747600e8e801d1b803a3600d4660161ac0743500686700d0cc01a17c02c2d80685700b0a601612c0342380683f00d07c00e0ec01c1b80583301106401a0bc0341700682d9cead739559e71a33ce245f9c28ae00edb401db3803b650076be022d6e359ad003b578446ac022d4c045a5bf934a00768ef1cd1801d33803a660074ca03a97c0252f008a5b8c04b403a95e6f92b008a530094a402292dfa92500da479bc48d3744aa6b0943ac06b0150ce02a17d6882d80a85742e0a604e12c0542380883f2c807a00e0ec01c1b8d10350110660220bcab01680a82b00b05202a09e6a01280882300b0420239d00752a4c423c02525004658268a2a007b6400f6b80175b005e2a00b86800d0c802e10002eb6003c6c0098c004a5800342e00b8500170913495ac046b545a56781aacc0131ae65a354c846798e8cc00f15c01e2b003c559626cf340d7c03daeccf35700f6aa012d3e539a3803a6b0074b600e96401d2b803a530074a200e93c01d26803a4b00748e00e91401d21803a3b00746e02e1ada4833cce05f00d0ba02e16c02c2cccd05700d0aa02e14c02c2880484f01709602e1252402380484301708202e0ecde01b80382f00705600e09c01c11804c6501d8ac01315403dae807b5500749a00e91402c24804841007adc00f1a402630803b6e0076c400e9b804536803a4600f47401e8d803416806825007cfc00f5f8026beccb57c007af200f5d401eb9004d71009ae001359401e3f004c7d81a8f800f1e801e3c803c780078ec00f1d401e3a003c720098e20131c002632803b7e0136fb2f8df001dba803b720096ba026d54025a6809b450074d201296801d2b003a4d00949400e92665124003a4600748a00e91001d20809a3a00746d2941f401c3c80387500b0e201213402c2480a84500908258c0b401c12803d74009ac80131a001d3e4c42700252e00135b801e32c5645500f69a01ed1401d37003a6d0074cb3189880a4b101296000b0d20161840a4b0008e78007ce93191b001d3e014970007add3111b401e32803b6e0076c400e9b804536807a3a00f46c00e1a402c3080682d00d04a00f9f801f3e803e7c876cf400f9e40473c003e76007cea00f9d002739003e71009ce00135f801eb7003c6e9908db31d1b001e34803c650078c401318402630004c590136fa026dd401db7009b6d97a6d800ed9401db14b035501369a026d1401d3f003a7d0074f800e9e401d3acc52720074e330c9c001d2cc6a24a00748c0268e801d1b0149720252e002a1f402c3c80a87500b0e32901b401c3480386500b0c2d14154b10168038250076d80275b403e37007c6d0076dc00edb003dab004b4e0074da00e8e6608b100c96000d0da0161a40343280586100f06a01f5ac03eb5009c6b0138ce01f17c03e2e807c5b0098b201f15e6022a807c530098a201ed9801dab007b4e00f68c00e9ac01d27803a4b00748e00e90c01d1c803a350130d602619c03c2f80685d00f0b601616403c2b80685500f0a601614409c2780b84b02708e02e10c03c1c80783500705e00e0ac01c13803823 17 131071 7 127 11 2047 23 8388607
def cc_31_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xd684d0d7c7e4bb72b654ab2daa82a594a541a540a4c2a3859aa48e32836b763575047386692a67475f60546c4e1940b63f453178304427251b300db60d020034 0x3d3000c96000d0d8016180046b7008d6d9648da00f1a67f232803c610136dc01e9a404531007a6100f4c002296404528808a4a84c48c01a1b402c3480686500b0c20261740542a80882d01504a02717c0262d811c570098a600e97c0452d803a570114a600e93c04525803a470132be03256c064ab80995300929e03252c064a380394300f24602617c0542d80a8570130a601213c0542580a8470090860220bc01c1580382701104602a07c0540d80a8170150260275bc026b5cff567009ac600edbc04db7008b6b0076ce022d8c045b1003b5f0116b6022d6801dabc253560114de0229ac04535008a679fa4cc02298c01d2f803a5e00f47e01e8f803d1e80892a9f82500261bc0543580a8670130c601217c0542d80a8570090a60220fc0441e80383b00706e02a0d40441980882f00d05a0220ac02c1480882700d04a02208c02c10807d6e013ad401f59804eb1009c6a0138cc01ed98025af004b4e0254ba01e96403d2a80aa5100f47201654403c9a80585900d0aa0161440341a807e7e013cf401f9d804f39009d7a013aec0175b802eb6805d6c0138f40271d80262c807b760096dc012d78025ae004b4e0274da01e9a403d3280aa610074ba03696401d2a80da5100f47203e56a7d0ac00987e0130e401e1a802c3480786800f0cc01a1940343200586100f0ac01e1556b02500f84600d06a01e0d009c1500f8260192c001a1b0036b7006d6d71e8da0131a67c232804c610074da0229a401d32808a6100d0dc01a1b40343600686500d0ba01a1556a82500684601505401a098064a800c9589ea2a93d95f27a0b801195800d0f80161c004e2f804c5b0238ae01314c04d2f80aa5b0154ae02694c0252780aa4b01548e01290c04caf80c95b0192ae02654c024a780c94b01928e01250c0549780a92b01524e02a48c0342f80585b00d0ae01614c02c2580684700908601a0bc02c1580682700b04601a07c036b7806d6b00dad401b59e7bab3006d630138de0131ae79a33804c630098b601316404d3780aa6b0154ce02698c0352f803a5d00d4b60229640352b803a5500d4a601a9440252780aa4b01548e01290c034ad4f215800d0de01a1b802c3580686700b0c60261880342b80685600d0aa01612d6a02500684700d08c01210c0341780582b01505401a09c0341300582300fcfc0279e803f3b009e72013af40275d803e3b004c6e0098bc02edb403db4807b650276c201ed2404cbf00597200b2da0165a802cb480596800f2cc01659403cb200595a49e2ac01651403ca200593a1e626c0161e804c3b00786e00b0da01a1b00242f0058450090880360f801c1d00383600b06401607802c0e807d6f013ad74b95a803eb3d29566013ac60271bc02635d2846aa428cf42119802631d053660096bc012d3804d37ce126b94c4ce02698e8212f803a5d00f4b6fc096403d2b803a55a044a73ec94402527c6d24b84848e01290dfd11c80986f75a0d6d4419c04c31cf905f9e20ba01e16c02c2c8078573820ab3c014c02c2880484f5a609693811c024219be0352ce05e4800ac7901386d02300bcf80465a005c3c00687400bcf802f1f001d3e24027000d0d802e18004db7807b6d0136ce01ed94025a7809b4d01368e026d1401d37803a6d0074d600e9a401d33803a650074c600e98401d27803a4d00749600e91c01d22803a4300747600e8de7703780686d0170d60161a6768338068650170c60161840242780b84b49808e01210c04c1d80983700705e00e0ac01c1380382300f8ac01f15401d2a80685d00b0b201a15402c28807c6f9d68da01f1ac02634807c6700f8ca01f18c02630807b460074ce00e99401d27803a4b00748e00e90c01d1a80786f00d0da01e1ac02c3480786700d0ca01e18c02c3081384f01709604e11c05c2180382f00705600e09c01c11806c5f0178ba01b16c0262c806c5700d8aa01b14c02628806b5f00f6ba01ad5c035aa809b4f01368e00e97c01d2e803a5b0074b200e95c01d2a803a530074a200e93c01d25803a4700748600e8ec01d1b80684f00b09602e1280342380684600b0860160ec04c1d00683700d06c00e0bc01c1580382a00704e00e09801c11804c599d88ab3a8d5404da7809b470074d200e95401d27803a4b00748e00e90c01d1d803a3700b0b33a41557f02780b84b49608e02e10c04c1d80983700705e00e0ac01c13803823009cea0135d402636809c650098ba02715401dba804b6a0096cc00ed74025ad008b590116b0012d5801daa803b540096a2026d2804da3003a750094dc0129b402536004a6a0094cc03a99407532004a620074bc00e97401d2e004a5a0114b20229600252b003a550074a801294802528804a50013494026918074954dc1280090ba0161640542a8048512cc07a03a0d4ae01680582901d04a016084045bc003b7401d6a800e9f00a4b8004e7e009ad20271f404e3a809c5d0138aa03adf801dbe803b7c0116f200edd6731b9008b710116e000ed96361ad00eb56013694026d180253f003a7d0074f90ec9e80453c808a780074ec00e9d401d3a004a720094e20129c001d32804a5e01d4ba0129721d92d00ea5601d4aa03a95002529009a4a01348c0525c80a4b800e92a9b625002a1f402c3c80a87500b0e25940f40741a95b02d00b05203a09402c10803b6c0116c003a9926d0944e457d009af20275d4026b8809c560136fc00edf401dbe003b750136e4022dc4045b8003b6501b6b403ad5801d3b003a750074e800e9940252f00da5a01d4ac01294804d22807a4401b2553644a00543e8058790130ea0161c406c1e80e83501b05a0160a407412805821009cf40279d8026bd009d760098cc01315801dbe803b750096d4012d9801dae804b5a0116b2022d60025ab003b550076a8012d4401d3b003a750094dc0129a802533004a620094bc0129740252e004a5a0114b20229600252b00da5501d4a801294802528804a5001b2553604a00242e8058590150aa01214406c1e81383501b05a0160a407c12805821013cf40279d804ebd009d760138ec0131b80262f003b7d0076ea00edb403db5008b690116d001ed9801db2803b640116c2036d6a119ab008b4901369000e9d801d3a809a6e01b4da03a9b003d35008a6900f4d001e99804d32807a640134c402298404530004a5e01b4b538095802529008a4900f4900364aa6b89400a86d00b0d202619402c3080984501b07a04e0d406c1680582901f04a01608403eb4007b5c01dad600f5a801eb3803d660098d603b1a80763380ec660118be0231780462e80eb6701d6be01ed74075ab807b5500969f380d1c01d33803a5f0074ba00e95c01d2a808a5300749e02292c04524803a470094860229040451d803a3701d0d602a19c0542f80685d01d0b60161640542b80685501d0a601614402427ad204b01508e01210c09c1d80a83701105e00e0ac01c13808823 16 65535 6 63 11 2047 23 8388607
def cc_31_40 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e0b1c0238047008b0d140a2804500839b07020a1414080890101fe13fc07f80fe05ec43d807a82f3099f22f5256a074e49358d54045a08000c10006 0x44d26400f4a801e9128c0b851f128856af801f1f003dbe51d170a380f946c1c003d24517170009adc0135b404e2c809c510136dc026d58025a7518269a2e4c20268e68a836d0d06501306a01edb28a8b829e06400f0a801e1128981650e160a160c14389812a2be007c7c00f6f94449f28813850f170a1a2c14281828593050a17400f0880135bc026b7004d6d0138b602716404e28809b6e0136ac012d3a90137d1e26ba344cf46498c04d2d809a5701349e01e92c03d23809a4301347345858a8a037d1206ba180cf42418c04c2d80985701309e01e12c03c2380984301306a5ac0bc910158f90270e60460271a804e33008b6a0136cc01ed7803da9004b4e00968401e97803d29004a4e00948401e8f803d1e80a83901106201a0b403412807c6900d8c2012da4025b0809b5a0136ac0229a40353080686600d0ca0261680342b00684e00f0840120f802419004c6b0098d201f19c03e31804c6100f8b601f16403e2b807c5100f6de01edb8025b5804b6900f6ce012d8c03db1004b610096b6026d6804dab809b5600f4de01e9ac03d34807a6700f4c741c98404d2d809a5700f49e01e92c03d23807a4300947f1bc8ee1411b804a3300f0df4181b403c3580786700f0ca01e18c04c2d80985700f09e01e12c03c2380784300907eb5c0ed2801b8048332d405e4840ac7b81387102300fcfc0279e803f3b009e72007af40275d803eb7003d6d011ad80271e804e3b004c5900f6ec012db801dab004b5400969c00e9f804d39007a6a0074d201e9a001d33003a650074c800e98401d2b003a558dc49400e91801d1c807a380270da01e1a403c3280b8610070ba01616407c2a80385100f06a5a40b401c12807d6e013ad401f59804eb1009c6a0138cc01ed98025af004b4e0074ba01e96401d2a807a390072a201e4d40542e80785900f0aa04214403c1a807e7e013cf401f9d804f39009d7a013aec01f1d802637004c5e0136fc026dc801db6807b6a00f6d201eda003db3003b6500f6c8036d6a139ab007b4900f6900269e804d3b003a6e0074da00e9b001d2f004a4900949001e8f803d1e80d92aa0625002a1b403c348078650270c201e11406c1e81383501b05a0160a407c1280582101925140449003e3e003b7c0116e003a9f2800b8011928 15 32767 6 63 11 2047 23 8388607
def cc_31_41 : Nat → List (Nat × Nat) := unpackCursorV4 0x8680868086028408840084008400838283027ae171276c9260715c8f50ef44723ae6380b33d12d1b28d11c721364128312801184118011800b59006c00010000 0x29f23653d260a86af95091f003dbe54127ca804e14fc5c29e0b0537060a728d94e09829d2be537174009ade0135b8026b6804c6fab68dc0131b40262d804b46ab44df5589aea8133d4f2630134b602695c02527804a4b00948e01290ea58b154906fa880d74ec19e9b03180985b0130ae01213c024258048470090865c40bc940159040270fc0460135bc026b7004d6d0098b601316402628804b460134de00e9b404d35808a690134ce00e99404d31808a610134b602695c02527804a4b00948e01290c04c3780686d0130d60161a404c338068650130c601618404c2d80985700909e01212c024238048432e005e49c0ac8181387d023011adc0235b401e36804c690078ca0131840262e804c550136dc012d1802534804a610114b20229440343680586900d0ca016184026b7804d6b009ace01358c0262b003b6f0116d6022da801db3cab3660116c600ed7c025af003b570096a6012d4804537808a6b0114d402299e99933008a630074ae00e9580251f804a3e00947a0261bc0543580a8670130c601217c0242d8048570090a60220fc01c1d80a83900706e0220cc0441880882f00d05a0220ac02c1480882700d04a02208c02c10806c6600d8ca0131780262d004c560098a4012d5801d26808a4900748a0229040343680686500909a012114026b7804d6b009ace01358c03637806c6ba628d401b19c03633006c630098b6013168025ab009a6f0154d602a99c04d31804a5f0094b601295c02529806a4f00749a01a92c03524806a4700748a01a90c0452080686f00b0d6ec81a80343380686600b0c601217c0242f00485b0090a60121480242780484e00909a01a0bc02c1580682700b0460135bc026b5804d6a009acf4d5598026b1804c6f0098d60131a802633d344660098c6012d58025a3009a6f9c44d72a899c04d31804a5f0094b601295c02529804a4f00749a01292e99124804a4700748a01290c0252080986f7600d6d5019c04c3180485f0090b601215c0242980484f00909a01212c02c24804847a6008a01210c0242096f02f24c05640009c3d011809d6d013acf49d59403e33807c6600f8ca0269ac04d33804a5f8e84b70bc95c02529809a4f00749a02692c04524809a4700748a02690c0452080986b0130ce01217d6e02da590570090a602613c0342680984b00b09202611c0342280984300b0825b80bc928158ff0270f20460131a801d2e808a590074aa0229440342e80585900d0aa0161456d8248048410098b602296c0452b804a4f01149602291c0252180985b0130ae01213c0542580a8470090860220bc0441580882701104601316c04d2d809a5700949e04a92c09523804a430132b603252c0649780c92b01924e03248c04c2d80985700909e04212c0842380484302105e0420ac0841381082301903e03206c0640b80c81300d8be01b15c035af804b5b00d6ae012d4c025a580695f00d2b601a55c034a980994b01328e0124fc0549d80a93700926601f5bc03eb7009d6d00f8de01f1ba96a36804c5b00f6dc01e9bc03d37003a6d0074d801e9ac03d34807a670074ca01e98c03d31008a61a584c002696c04d2b804a4f8e64970b891c02521807962a562c001e1bc03c3700686da540d801e1ac02c3480786700d0ca01e18c03c3100586100b0c002616c04c2b80484f5b409696011c0242196d02f2480563f409c3b811807d670098ce02719802632804c5f0138bc01317404db3004b5e00969c0269ac04d33809a5f00f4b601e95c04d29804a4f00949601291c02521809a390130d602619c04c2f80785b00f0ae02614c0242780484b00908e01210c04c1a96c02f2460563ec09c3a811809b6ea4c2c5490582932b4004c680136f8012d3004eb5009d69a48ad002758402635009b660096bc012d3801d2e809a590074ab40094639124804a4101347348c57404caa80c9519e80ba01616404c2a80585100909a94c11404c1a804e7e009cfa0275a804eb4d27568013ac20131a802634804c680098c2026df803dbe009b660096bc012d38025a6003a7d01b4f200e9d406d38803a5d0134b200e9567f928804a4d8e24930a891402520809a39a4a2e54885c007c3e80587901f0ea0161c67982e8058590130aa01614402426ad90494a408a01210404c1a807b64 16 65535 6 63 11 2047 23 8388607
def cc_31_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc3cd851567453a01d00e807403221900c80640320190098c4812401200900249120080440020010008002081000410200004000 0x6d7c009af001f5d007eb856047cabe8e0016142b12be807d7900faeb5855c403e2b00bb7d00f6f201edd409db880597d00b2f40165e402cbc00797600b2ea01e5d002cb50099666042bc01654803c3f00587d00d0f801217802c2d55e0560090a40360f801c1d00383600b06401607802c0ed9f46fb1c8da01f1ac02634807c67a528cb63518c02630d8b45bb088af414d1abf137803a6d00f4d6fd49a403d33803a65af04c75c89867192dcad25791849f1d492e18923c19243ad40df58c1b403c3580586900f0ce740196ae8318058617660b6d5815d80827add04b4b608e86010cb901792902b20c04e20008c026b7004d6da9c2c55201a69d030d59264ab04a95345c2ab89455557caa88f801edf2a98b855207caa20e15305c0026b7004d6da9c8dc0131b4025a354d269a984c35281b69e032d4a170a90af951c192a302a54502ca7c2c14e41829e8b0538060 13 8191 6 63 11 2047 23 8388607
def cc_31_43 : Nat → List (Nat × Nat) := unpackCursorV4 0x91471926224444088810a1dcf1b981708ae101b6331954d589a0120521c9438087010e020072fc24a549209105220044007e2856a061202280208001 0x7e7e007cfa0239f2c1a3e807c7900f8eb6091c401e36804c69afe8ca00f18403da3007a7a0074f201e9e001d3b003a750074e800e9c401d33003a650134b400e95801d2741c2420270fa01e1e403c3a80b8710070da0161a407c3280386100705221008403e2a008b680076c800e9b00253400ea640114c0012972bd92a008b580076a80129b2bd132003a5c0114b003a95002528003d7c009af001f5d0076b857b47caf48e001e942beabe807d7900faeb5f15c403e2b003b7d00f6f401ede403dbc007b760076ea01edd004db5009b6691c6bc036d4801d3f003a7d0074f801297806d2d5792560094a401e8f803d1e80a87d00f0f201e1d409c3881383901b0620360b402c1480f82500b04201290004e32007c540076b8012d42bb92a007c7c0138a800edf0045b857527c0292e10b55aa7f2b3008c5e0118ba0229aa57933004a5e0074ba01e96401d2a808a5200f4a201e94002527008a490094840229040342e80585900d0aa016146bb2b5d74567a0e8ac022dac045b5003b6795c6cc00ed7e469af008b5b0076ae022d4c045a9008a5f0094bc02296c0452d008a57ae64ac02294c02529007a3f00f47c01e8f40543580a8670150be02a16c0542b80a85301107e00e0ec0541c8038370110660220c40441780682d0110560160a404413806825011046016084026be005d78ae2ae801b5c00263c56d47400f6880161600342a21d040009af15b15d00363e004c78adc8e80131c00242800584800d0880139f002f3c007e74adcce15b51b2b623000787c00bcfc0179f402f3e57047d00f8f201f1d6b7a3880fc6d0098d35ad19402630807b460274fa01e9e403d3a80aa710074da0369a401d3280da6100f0f40161e403c3c00787600d0ea01a1d002c3880786600f0ca02616804c2b00f84e438084a815b67c2b2806c6e00d8da00e9b404534803a650114c201a1b80343680686c0090d201a1940243100486176a0b401a1580242700684d00d08a012108024365684740136a801ed1002426004840acccf8026d12b28b800687c00b0e001b1bc03636806c6b0098d201b19eb4a32806c630098c359d16eb222bd0634600d4de00e9b403535808a6900d4ce00e99403531806a610154b602a95c0552780aa4b01548e02a90c0343380686600d0ca01616dda02d00685700d0ac01a13c0342700584b00d08e01610d0d82100682f00b05601a09c02c1180596801f2c80165400343600486801f0c80161800242e56005400f8c801258002cac00f9540090d957c1900242e00585801f0a801214002c20004850 15 32767 6 63 11 2047 23 8388607
def cc_31_44 : Nat → List (Nat × Nat) := unpackCursorV4 0xf113c01f003b04e813a00e7078c4de17741d61f580cf1f3c0ce07245a0a5f637815620550d40550012c54b00ed0188c40807241c00700007 0x8d6cb028a96749a001d32599254b3a6d8022d8001d3259c128011ad801edb001d2e598250b324b8022da2cc1b2003a6caf64a80175b2b6a2a59506800d0c8880102c882a59516c00b2c0016560034320058580090a001e11002eb6007c6c0098c164c5800342e5900505c409164417002cb459016400b2a001a1b2b002a004c6bb188d562919ec4a33007c5700f8ac01f15672135cb4267b3c4be00e976cd92d808a59b344ae00e956cb929808a5100949f1e092e19123804a4376c0d6d6c19ecb02f80685db280b6016166c902b806855b1e0a601614402427ae304b5c209297011c02421a1e0412e805e4a80ac85013885023009afa0135e8026bc804d7800faec0135d403eba004d6a013acc01f1f80263ed2d47c0098bc013174025ab007b5400968d6089f403d3c807a75af84e200e93406d24803a450094835bc1f403c3c807875ac20e2b801640242880484d00b09203e11402420804c650138ac01315402c24804841013afc0135f6c62be004d75009ae40135c4026b8004d6500f8ec0131d403e3a004c650096ac026d50025a3007b440074fa0269e401d3ad7627100749a03692401d22804a41ace0fa0161e404c3a80587100909a01612407c228048410098d001edf2c30b8004d6e0136dd62058802c34805861009cf96211b002630009b7c0136896191b402634804c6101368c00e9b404d34803a650294c20465b4024b48099650192c35941b402c3480986500b0c20139f80273e804e7c009afc0271bac5236d8946c0098d202718802630804c600098b2026df803dbe009b4601368800e9f406d3c803a7501b4e200e9b404d34803a65ae84c32c0956c38b958517001f0fa0161e407c3a805871ac80da0161a404c32805861007af80235e006eba003d700098f16051d006d2c003a54009af16015d001e3e004c7801b8e800f1c003daa00da480074880139f00473c007e7401bce16051b2c0230003a7c 14 16383 6 63 11 2047 23 8388607
def cc_31_45 : Nat → List (Nat × Nat) := unpackCursorV4 0xd2a58876ec951b09a25157e1e342c48112ee51dc03a847482e805c4338806f86df01b6234896900d201a0132c5563e9850ed11acb2ba835884498022 0xed3c01da5803b4700768601293c02523803a3f00746e01213c0242580484700908600e0fc01c1d8038370070660260ac04c13804b4f00968e01293c02525804a470094860268ec04d1b8049430132760264dc0749780c92b01d24e03248c0242780484b00908e01210c04c1d80983702f05e03a0ac0741381082301903e03a06c0740b80c81300969e012d1c02527804a4b00948e01290c04d1d809a3700909e01212c0242380484300b0760160dc02c1780582b00b04e01608c0262f804c5e0098b60131680262b804c560098a6013148025af804b5700d69e01ed34035a3806b450094be01296c0252b804a5300d49e00e93403525806a4900d48e00e91403521808a410134760268dc0242f80485e0090b60121680242b8048560090a601214802c1d80983a00d06e01a0d80341780682e00b05602a0a80341380682600b04602a088025a7804b4b00968e012d0c02527804a4701347e01a8dc024a780494b00928e01250c0549f80693b00d26e02a4cc04c95809927009aca013178025af804b57b9468b704d100252f804a5b0094ae01294ee0124dbf24800748b6f891004d1d809a37b7a29001217c0242d8048570090a6016126de0245bb045b740880260ec04c1b97702f01d05603a09c4601180eb7c0116e000e9d00752a014970023250022de0075ba003a7c0292e003a9b40a53480ea650294c20528e6da036810869b580ca04218402527812a4b01d48e01290c0649780c92b01924e03248c0242781084b02108e01210c0841780e82b01d04e04208c0640f80c81b01902e03204c02f3e5b4170b640f001a1d2d48320058600214e16c85f002cb8006874b620a80460b2d68b000686cb540c001edb0075365ad26002d2d80179f2d7a3e007b7c01d4f96b89c008cb85ac16000d0d96a0182d51305a906c0214e00165e2d40ba00687c00f08803a9bc01d36db826b0114d203a99c01d32db72630114c201293e3d92580ea47009486ff08e6db0b15b5160b660de01a1b6d8035805869b560ce01a196d383180586100909eba012d308238048432ec05e03a0ac0741388a02300749e02292c01d23808a4301929e03252c064a380c94301509e02a12c0542380a84301105e00e0ac01c1380882301503e02a06c0540b80a8130076be022d6c045ad003b5701d6ac022d4c0452f804a5e0114b60229680452b80ea560114a6012948044955a51280150be02a16c0542b80a85301107e0220f401c1d80383701506a0220cc0441780682d0110560160a4044138068250110460160840362b006c550074ba02296401d2a808a5101549202a9040242c80684d00d08a02a93c0552580aa4701548603253c064a580c94701928602a4bc0549580a92701524601a13c02c2580684700b08601a0bc02c1580682700b04601b17ed1a2e806c5b0098b201b15c0362a806c530098a201a97c01d2e806a5b00d4b201a95c01d2a806a530114a202a93c0552580aa4701548601a54ad10a800684f00b096b9c1280342380684600b08601a0bc02c1580a82a00d04e01a09802c11804c59b4c8ab69096401d2a80ea4f8f249603a91e0e921bfb23900b0b368415583027ae504b4c008e88c10cba81780e82b01d04e21c08c026bf004d7d009af801f1e80263c807c7800f8ec01f1d403e3a004c710138d402719803e2b007c5500f68c01ed12c193e807a7900f4eb5f49c401d2e80da590074aa036946b803e80787900f0eb5881c407c2e80585901f0aa01614572024a22041 15 32767 6 63 11 2047 23 8388607
def cc_31_46 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c0133166604c42988131025c1cb8097012e025c04b80948b2902308c6008a870e1dc952bf545c88b011211e113c007800ce899c02c9c425c2580012 0xbc08d977cdb2ef1b05d9160ba80d94e0d36859a2dda360bb24c174c1b2eb9365d6260baa2d9750582e98305e956ebd0adb79d1baf3236de536ebc66c54dcd36851a2de126e2fc4d377498aee130ddb260bb02c57481b802c36dd106cb9e2e00161e00343a00bb7c0116e002e9f00453c003a7400d4e00425c00273f004e7d009ad2013586fca3edf5475a6c8bb42515405dbedf33790176eb7c4dc6f8139010a7000b2fa0165e802cbc805978bd42ec0165d6e80ba00596a6be2cc016569320ab17d13e00b2657381f802c3e80687c0090d40121980242f00485200b09402611ae681f00383a00706c0160c802c0f00581d009ade0135b8026b6804c5b0098b20131476d1b7ed936dda26cf4a4d96c21ab804b4fa6a69b484d1e841a2eca26f0074dbae49ae30134ea52670074cba5c98f4b130ce525b9844ae01293e3e125c35247009486ff48ede691be7b162cf02c19981bf32836e4f06b00b0d37ec19d40832dcc06300b0c2ee016daf02b80484f5d209698c11c024219ea03b3ac06e5f00bc9581590c02712604601317c0262f004b5e0096ac01297c0252d804a570094a601e93c01d26807a4b00f49201e91c01d22807a4301148201e8e403d1a80485f0090b601215c0242980784f00d09a01e12c02c2480784700d08a01e10c02c2080783900f06a5ec0bc0741580e82712204772496002528004c5600769a01ed2803da3003b450094bc01294801d27003a4d00f47c01e8f40a4950119282f205a0160a6e40128058210098ac012d78025a9005b4e00b69a00e8f6e311c803a352f24637144e808c9c00784a00b09201e11802c2080783600f06a01653402ca500794600b28a0121780242900784e00b09b70c0f801c1d00383600b06401607802c0e804b4f00968e012d0c02527804a4b00948e01290c0751f807a3b00f46f71c8cc0242780484b00908e01210ee201f80783b00f06f7080ccbc01780e82b01d04e23c08c0262f804c570076be012d78025ad804b5a0076ae012d58025a9804b52011696022d2801da3809b460094be0129780252d803a5a0074ae00e95802529804a5201149601e92804523807a460090be01216c0242b80485301309602611c0441f80883d00707602a0e401c1b80a8350110660220c40441780682d0110560160a404413806825011046016084025a7804b4700949e01292c02523804a430114760268dc0242780484b00908e01210c04c1d80983701105e02a0ac05413808823 15 32767 6 63 11 2047 23 8388607
def cc_31_47 : Nat → List (Nat × Nat) := unpackCursorV4 0xd806a0b20cd6f6a03111880c406202b195029844a09c24c865c22e0140ca004c11838c0060028214008084000c5060000c000000 0xbfc2c005a1b002f3e005d6c4d08f8d8cdf2ff8b85fd06000bcfc0179f402f3e64e57e4eeafa9d15f0026b7004d6dc988fcda91f5b4a3e004c590098a3924df804dbee4837c0136eb910dcb211b6e3e365a7669b430d171c93f003a7dc6c4f86289e401d3ae31272c604e38ac9c31393680aa69c3c4ca02a9870c0b9615170c242c5800582fe03f5ce07dbf80dc01a1b403436005869bd40c4016186e8030005978bf42e801a1f003c225f857c0176f97dcdc0085385f617c01f0f800e0800851c17e13c00b2617d00d002d1800594000b2717c84d00442600384400d07800e0e00741a00583000b2f17b45d2e783e5ee16000d0d97b89800b4b65ec06cbd80a00179f132abe36047cbde4e17b4582f583e00686cbc86c1780982ef9305d706cbc88d97889b2ef1305da160bac0d86015b2f11305d506c 13 8191 6 63 11 2047 23 8388607
def cc_31_48 : Nat → List (Nat × Nat) := unpackCursorV4 0xc2cc20c20c20be2ba2a89a809c67d07c07826696416025a35a05a05a05a04c74c04c0444440440440386380342058002 0x6e7c007cf000f9d00db3862537cc486d800e9b31113061f1700252c001a1f002c3800686cbb40c001a1b2ec830005e7cc3aaf98711f30d9be61a3700294f98649c0034365d80600254d802a9800d4b600c96000d0d8016180026b7004d6d0098b20131470b9b6e16365a7e69b43cd140953680aa690254ca02a98402cb480686d00b0d2016186ff0365ee06000bcf89b55f1b3a3e61437c0294f984c9c00b4be5fd06cbda0c1834d83061b0606260c124d98149800b4b660d56cc188d8026db30413660426002d2d982c1b04b2b660926cc104c005a5b30323660536cc086c000e9b00b4b65fe06ca7a69b438d1708ab726b56dc208dcd951b7079b7009b6dc1c6d8026d97051b153c34da1a68b81c9b801d36812a6c30c4d200e99701931602261c024c005a5b80b4b681696cbfa0dd73c1b402eb65fe060 12 4095 5 31 11 2047 23 8388607
def cc_31_49 : Nat → List (Nat × Nat) := unpackCursorV4 0xeaaea0ea0e81e23ceace0c45a31a209e29839237cb66b6606606605c53353013003002652601c51251200a40a00a0005 0x179e003db664027c0154e18dc9b31613063f170c2c2c001a1f002c38609160c102c001a1b2f1030005e7c130af98f51f31e1be63b27cc744e00525c3038b000686cbc20c002b5b001eb001296000d0d801618001eb6803d69007aca00f58402637004c6d009692012d071c136e37265a8247b4448d40a4b101296000d0da0161a402c30e06160bc00c1814580034365df060c082c001a1b2ef030005e7cc6aaf98d11f3199be6323700074f98645c3018b05ff07c00d0d9774183141be008b78c446e8022dc001d3e005a780364e80229c3010b800687cbb80e18b89b00453062d16000d0d8016180026b7004d6d0098b2013147179b6e2c365a8069b440d1714136805a6904e4ca022987098b1601160bfe0dc01a1b403436005869bde0c4016186ed830006a30c54cf98a4df001d3e6282700252e18995b003eb0003a6cc464c004a58006eb6007d60c422c001a1b002c3062336cc402c001a1b002c3062136c0074d9880980074b600c960 12 4095 5 31 11 2047 23 8388607
def cc_31_50 : Nat → List (Nat × Nat) := unpackCursorV4 0xb02ab04aa0a906a4028829c1a700922a249890224089020c673412e841290403728dc03700b891c486c119085c20c2c30007141c0040c004 0x851c005938cbe26802213001c2200683c00707003a0d002c1801482c0070900161031501a01482ccb40d80161832c8be0059704d40e8aa4191c902a65c024bd80c996805002f3e65917000d0e97ac1915402a391044cae0cc016196e88322ac05600b0aae5011802c2280a82e00b044016074045bc00bb740074f801a9e005d3a008a700212e002a1f002c3800ba6cca64c005a5b0064b065206c00b0c00135b8026b6804c590098a3950db7289b2d4534da2668a02e9b40a53480ba650294c20325a402c3680586500b0c20139f80273e804d69009ac39911f73023ad4445da248aa02edf72f1bc80bb75cba6e396c9c80853865817e00b2fb9585f002cba80597200b2e20165c13903b00587500d0e8aac19802c32aa70647260ac016155c802a00584a01308d9540f801c1d00383600b0640160b72801600581e00b03b9355f3259be647370c7a4f98d49c30e8b86111604d00f801a1b2f483064d57cc946f9918dc31e13e634270c382e1840581b183e00686cbce0c00179f325a3e64a37cc764f98cc9c30d8b860f16000d0d979418002eb4809d6500fac20131b802636807b5e00f6a4012d24025a0e2926d0154d389099405530e14162c1c2c001a1b402c34805861c1a2c1830582f2030005d6cc160c00179f323abe64647c0136f98e89f31913861a170c142c19141f0034365e3060c86cf801edf31c13e62f270c2e2e19055a003d2e01295000f6d804a9b31693001696c 14 16383 6 63 11 2047 23 8388607
def cc_31_51 : Nat → List (Nat × Nat) := unpackCursorV4 0x9203210e3c1b83e7000ce49571a9c45380a7014e028854c92990132025054a0093051642203440088011001c5723d411d81c1834105840a040248001 0x9b7ccd22f80165c13503a005a78cd00f80421c0026b7804d6e009ada01316c0262c804c51d2a6dfa48db7469b3e87365b0e6ae012d3ea59a6d25347a2c68a0529bc09536e8626bd064d205299c09532e82263cfe4c205296c0a52b804a4f8fc49605291c02521bff23b02946e01256c08c9de7e13702925e0464ac0a493811923cd60df99c1b72d835810869c240cf800196f80318108617780b6d9815c02427aed04b4d808e01210cf781d9d803730805e0520ac0a41389f02302303f9f406f3e00b8118130138d59e916804da7003a4d01349200e9140952080496a0132720324a80949301084d00b09202611402c208098350210320320440262dd8535700969f488d1c0a52d812a5700949f1f492c09523804a437fc47604a8dc024ad80c93bcf226e04a4bc0649581292701924604216db202b80484f0210969a411c0242181083b3ae06e05e0bc0841581282702104603207c0840d8108170190260179e003dba00586800d0c99d99f33a93e00aa70ce82e00161c00373e003e78154ce800f9c33713c003a7400b0d001a1904f0105f467cce26f99c05c00343e005870009ac19b8df0045b80aa27c0114f000e9d002d3866d264cd42e00179f32c83c5fd074009ada01359402634804c610136da026d96a51a6d153450074db9a89a401d3298526100b2d37f419935032bbb05a6c40acbb01293382318202e13a0459a406b3400b005e7e00bcfa0179f0026bf004d7d009ada01359402634804c610098b20131473b9bee733750136da026d96a49a6d14345ce44fa02a9e73793a80aa710074db9b09a401d32988261cd62e599c5c32c03d005879cac0f17f01d80343a80687400b0e37f019939032bba05a6c20acbac1293302318102e1380440135bc026b6806d67009aca0131ac02634806c670098c60131840262d806b6f00d6da01ad9c03db280fb5700969e03ed1c03537803a6d00d4d60229a403533803a6500d4c601a9840552d80aa5700949e02a92c05523804a4301547602a8dc0343380686600d0ca01616ddc82d00685700d0ac01213c02c25aea04a00d08e01a1180242180583b00d06e01a0bc0341700582b00d04e01608c0541100f87400b0919500b00342a007844ca605994807331abe00bb7ccc46e00429c3308be00597000d0e801e1132881617f02c 15 32767 6 63 11 2047 23 8388607
def cc_31_52 : Nat → List (Nat × Nat) := unpackCursorV4 0xea1fa80ea03a80db3f585cd268ea6dd9ac26a05a02593d60157055c056053884e013804e013804e00d592f18bc02f007911b0c681170c017 0x8e7c870af93191f35013e003a6c0292c1a7c1c001eb700ed6d0078dd3111b401db7003b620074dda749b74e1360039620070dc00e1a401c31005861d360c000edd22a1b200eb540074f9a045c001d3e005a7800d4e803a9c04c11868017002324001a1f2f9038004e7e009cfa0135a4026b0ea447dd428eb53d1768ca2a803b7dd326f4022de4045bc69e3760076eba68dd2731b54c53669006b50dcd5801d3f003a7d0074f80129a802533003a5e0094a402692804d2343b23ed3247ba085cb3f8b800a87dcba0f202a1d6f883892e0391420626200b402c14e9802500b0420135ac06e33804c5f01b8ae022dac045b5003b679866cc00ed7c045ad808b5a0076af0d8d58025a9808b4b00768e0129ac02535008a670094cc00e97c01d2f008a570094a600e94804525807a4a01148e01e9180451f808a3e01147a02a1ac0543380485f0150b602a15c0242980a84b01508e0220fc01c1d80a83900706e0220cc0441880882f00d05a0220ac02c1480882700d04a02208c02c10809b7401368803a49004db601696c009ada026d9804dab009b460074dba509a401d32809a610134720264d404c36805869d260ca01618404c1c809b6c0134b8026db2932be58847c0136d80529f34893869017cd1e0f9a381c004eb7009d6da48ad80271bac3236809b6e0134dc00e9b409536009a690074ca02698b46130e8b2600132dda285b40d4b600986ed120dba201b002c348098650130c401618408430014b7cd026e000e9d22993200ea5401d2495351768c22a814a66d0a4ca03a9580752a809a4a01348c0528fb4091e80e92601d24a03a490c3016805829d0804a016087409bc014b740074f803a4d04b11801692c0192415311768ba2a814b6a0296cd1fcd680a5ab004a6a0094cc00e97802529009a4a01348c0528fb4091e81493d02926a00e4a40a41c8a003130a05a0160a740012805821 14 16383 6 63 11 2047 23 8388607
def cc_31_53 : Nat → List (Nat × Nat) := unpackCursorV4 0xf717dc0f11b850da1eca8a04a6c597125c0940e28a8a022808a021067441ac96b01985554554055014053b5432f081020008000c50204002 0x296f8022dc001d3a6bf26401d4a800e9b00453001996c0192c002a1b008430004d6e009ada01316402628ebd36dd786cb55cd368f9a2803a6d0074ca02298401cb480a86d0210d202a19408430806a7c01d4f000e9d002d38684170cbe0f001a1d00273f004e7d009ad20135876423eec6475aac8bb479157629bf003b7dd866f800edd74c9b9008b710116e000e9d801d3a803a748ae4cdb049962913200ea5601d4aa03a95004d25009a46d8047da648f7430b9683170d7c255aec4a00543ee5e0790150eb7cc1c4c5016805829d7404a01608403eb4809d6500fac20131b802636807b5e00f6a4012d24025a0803a6d0074d200e9840a4b1012960ce20da02e1a71283280b86101bcf801edf3590b86ac07cd520e001edb3588b000a86cd500c1ad55a003d2e6b005000fcf001edb001d3e6b62700252e1abc5835a03e00b870d560d9a9c18001d366b126001d2d80325835803600b860009adc0135b40262c804c51d646dbabcd96a99a6d1d3450074da00e9a401d3080c969ce00da02e1a70f83280b86100dcf80179e005f3a006e700252c001a1b005c340068640170c002f5b0036b000396c0152c004a180036b700bd6a017acc01b5880262f004c5d009692012d075612eeab255aa447b4708d401cae8039590072a205214809428003a6cd504c004258007c36005860009adc0135b40262c804c51d526dba9cd96a89a6d1b3450074dc00e9b401d36003a69d3e4c400e9874d9300149620212c00161b402c3480586500b0c200f9fa1db3e808e7c007afc03b5f61d2be004d6e009ada00f1fa6423ecc747c0098b201314401dbf009b7dd706f800edd401db96b736dd666cb540d368d1a2803a7e0074fa00e9b801d36803a6c0074d3a7898801d30e9a2600072e5ab85c00a4b10129600070fdab41f75503e0038790070ea00e1c802c38ea6070cde0da02e1a70f03280b8610116f000edd001d3e007a440076f9a8c9f00a4b800a87cd440e005254001d36014960 14 16383 6 63 11 2047 23 8388607
def cc_31_54 : Nat → List (Nat × Nat) := unpackCursorV4 0x9503222244046887dbed3a1905b0865a9aa931482a64b461a63a4c6017c42f805f00b4294881454270448188820d101418260824a048003180018000 0x26d1004e2a6d037c0116e000e9d36f13200ea54d282e00464a002f3c6dc46c0136d8026d13498b801196000d0f97e81c0026bf004d7d009ada01316402628809b7600f6e8026d9804dab009b46013689b3c9f76413ceb7275d484e200e9b76e934803a650134c20268e74a8b9692170cee0fb9901e72103adf90710130da0161a76d8328058610130720135bc026b6804c5b00f6cc01ed5803da3007a6f0074da01e9ac04534807a670074ca01e98c03d30809a5b0134ae01293e41125c3924700948601e8e403c3780686d00f0d60161a403c3380686500f0c601618404c2d80985700909ebb812d3702380484300f0726300bc9781591002714604600f5a80262f004c5d009692012d040a4a9012950cea0ba02e1672002a80b85100f8f9b38df0045bc6b63740074f9a305c0026b7004d6d0098b201314404db7007b6cd9c4dba4458b458b000a86dcc40d202a196fb830804d6e009ada01316402628812a6d0294d204a9940a530e7406d0210d38fc19408430805e78d122c19841a0034325f6060becad40131780262e804b49009683b34574054aceb41550152a3a3c14b44028004d6e009ada01316402628809b6e00f6d802e9b76393480ba65d444c3a38588084b000586d013afc0275f693abe004d6e009ada0271fac523ed8947c0098b201314404dbf009b6e00f6d80269f801d3eed827c0134f200e9d404d396d7271dac4e1b309b763134eb3265d424c20265cb6a8b868d162d0e2c00261fb6a03eed307c00b0f20261d404c39005871da40e19cc1b730034e3e065bea0c201f9e003dba6d02680074c80379f367138012970d9a0f802e1c00373e005e7800dce802f9c001d3601297000d0f802e1c36033f003e7d011cf80135f8026be803d6d009aca0131a401e30804c590098a3b3cdf7661ba803b6d0136cb568d36901a2ec527a0074f3b0c9e001d3b003a750074e800e9c401d33003a6501d4b400e95a40925003a460292e404a5c33903e80b879c4e0ea02e1c401c36805869d960ca00e18401c148a20210076d9b249d003d246bd12800f4880424a001dbe008b700074e801e9100a4b86bc1280150f9b1c1c00473e003a74d404c91549500752201497002925000e99b62132e9c26401d4adb089540752300ea450292540160a402c10ec237c0116e003a9522a11e685170d7e25000edd001d3e014970 15 32767 6 63 11 2047 23 8388607
def cc_31_55 : Nat → List (Nat × Nat) := unpackCursorV4 0xe8bfb5730f75adc9edd24663063f1c7d82fb01f40bcc77980f109da230ea4dd067d067a0033 0xf8ae01f15403da3007a5f0074ba01e96c03d2c807a570074aa01e94c04528804a4f90a49603a91c0252180785f00d0ba01e16c02c2c80785700d0aa01e14c02c2880484f5e20969e411c0242199002f01d05603a09c56811804b4f01368e00e93c04525803a470094860228ec01d1b80494f01929603251c01ca180993b01326e01213c0542580a8470090860260ec04c1b80882f00705600e09c0441180a81f01503602a05c05409804c5f0138ae00ed7c045ad808b5a0076ae03ad58025a9808b4b01169400ed1c04da3003a5f0074bc02296c0452d008a5701d4ac01294c01d29008a4b00f49402291c03d2300892ade225001217c0542d80a8570090a602612c04c2380883f01107a00e0ec01c1b80a8350110660220bc0341680882b00b05202209c0341280882300b042012d3c04da3804a4f01549602a91c02521809a3b01346e01253c064a580c9470092860264ec04c9b80a92f01525602a49c0549180484f00b09601a11c0242180583b00d06e01a0bc02c1580682700b04601b17d42a2e804c5b0098b201b15c0362a804c530098a201ad7c03dae806b5700d6aa012d3c04da3806a5f0074ba01a96c0352c806a570074aa01a94c04528804a4f01549602a91c02521809a3b01346e01a54b778a800484f00b096bc0128034238068460090860160ec04c1d00683700d06c01a0bc02c1580a82a00d04e01a09802c11804c69dc68abbc8d54025a7809b47de04b200e95402527c8424b01d48e01290c04d1d809a3700b0b3bb815402427aef04b4f008e01210c04c1d80983731e05e03a0ac074138ab0230136da026d94025a6809b4501d4da0529a407532814a61b9e0da0421a53503281086100969e012d1c02527804a4b00948e01290c04d1d809a370132760264dc0649780c92b01924e03248c0242780484b00908e01210c04c1d80983702105e03a0ac0741381082301903e03206c0640b80c813dcc0c8016180085386ea17c00b2e001a1d3748326e805402305860098373036010a7000b2f1b945d00343e009b6f00f6da026d9c03db2804b4f00969a012d1c04da280ea6f0074db0ec9ac0453480ea670074cbb0098c04530804a4f00949601291c02521809a3b01346fbb058b758b05ce06f00d0dbb9c1ac02c34a7206700d0cbb9018c02c3080484f00909601211c0242180983b01306e00c0bc0741580e82715204601359c03e33807c6600f6cc012d78025a7009a6b0134ce01297c0252d804a570094a601e93c01d26807a4b00f49201e91c01d22807a4301148201e8e404c358098670090be01216c0242b80485300f09e01a13403c2580584900f08e01a11403c2180584100f06a6380bc9881591402714e04601359c06e33804c5f0098ae022dac045b5003b679946cc00ed7c025af004b5b0076ae012d4c025a9008b4b00768e0229ac04535008a6781a4cc01297c0252d803a5a0074ae00e95804525807a4a01148e01e9180251f804a3e00947a02a1ac0543380485f0090b601215c0242980a84b01508e0220fc01c1d8038370110660220bc0341680882b00b05202209c0341280882300b04201359c03635a8046a00d8ce01b1980262d804c5a0098ae0131580262980fb670096be012d5c035a7807b4d00d68e01ad140553580aa670094be01296c0252b804a5300d49e00e93403525806a4900d48e00e91403521808a4101547602a8dc02c35bbe06a00d0ce01a1980242f80485e0090b601215c0242980485200909e0121380242680583b00d06e01a0bc02c1580682700b0460135b4026b3804d650098cfb8d19802632d8b3670096be012d74025abd2835500969e012d34025a3ee23459ce4d732499c0252f804a5b0094ae01294c02527803a4d009497b8492402523803a450094860129060291dbd023777a0d6db019c0242f80485b0090ae01214c0242780484d00909601612402423ee0045009086012104f801d9de03731a05e4c00ac890138a5023 15 32767 6 63 11 2047 23 8388607
def cur_31 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_31_55 (Nat.sub p 1760)) (cc_31_54 (Nat.sub p 1728)) (Nat.blt p 1760)) (cc_31_53 (Nat.sub p 1696)) (Nat.blt p 1728)) (cc_31_52 (Nat.sub p 1664)) (Nat.blt p 1696)) (cc_31_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_31_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_31_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_31_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_31_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_31_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_31_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_31_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_31_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_31_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_31_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_31_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_31_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_31_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_31_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_31_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_31_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_31_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_31_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_31_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_31_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_31_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_31_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_31_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_31_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_31_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_31_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_31_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_31_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_31_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_31_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_31_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_31_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_31_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_31_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_31_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_31_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_31_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_31_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_31_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_31_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_31_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_31_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_31_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_31_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_31_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_31_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_31_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_31_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_31_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_31_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_31_0 p) (Nat.blt p 32)
def f_31 : Nat → Nat × Nat := unpackForestF 0x377355de24a377259dde5437705500317f72162dc85837417cdd019374054dc81af7306cdca5d372063dc119b70345dc09277004500316f6f264db69a76e46cdb6196e636fb98db76927cda49c769270da45c36907dda41f369070b98d9f68268d96df766a70d9a1f365b75d96196e626fd929d35d47dd8e1c35d475d74dfb62265d74df36137cd749975d23ed7e9935d12ad78db75e365d744a35d025b989af5337cd4cdb75a270d6b5a35a07cd4cd9757b6dd609835806cd5ed9753170d4c1f755a5dd569575307cd4edb754260d4ed9753070b9899f4c47dd449f351070d311d74fa7cd3e1c34c376d369b74da6cd361834c374d308f74c025b9898ee6261cf8dbf49a69d261973e36dd1c9c34717cd1c1f347070cf8d9f44261d109834416dd101b74406ccf8d973e26bd0899742025cf89a73e263d008f740025cf89873e137cf806f3e017b9858b3d45acf24dee6160ccedf73a67cce89f33a170ccedd733a7dce0df338170cce9d736b7ccda99333a69cce5cb34269cd006b34016cce5c2e606fb981b72847dcc35f330b70cc25f328475cbe4d328379ca0dc72e024ca09cb2d014cb25c32817ecae19b2817cca00fb28b6dca49832906cca2d972802cb981aefe57ec9b5f2fe47ec951f32537cbf8dfafe37cc8b5f322c7cc8a1f2fe372c879f2fe36dc835a31fa7cc7e5c2fe365c751f31d37cc749f31d270bf89fb1ba6dc6e996fe27cc655f31947cc64df319370bf89cafe271c58db716a6cc5a58316365bf89c31467cc50df314270bf89b71356cc3edf30fb6cc46db30fa60c40db310260c3e5c2fe265c335f30cc7cc32df30cb70c329c2fe172c2cdb70b365bf85c309b7cc269c2fe162c035bb00c6ec02dbb00b6cc175b305c6cc161b300b62c109b304260c029bb0246cc08db302360c0298b00a61c02982fe160bfa5c2ff160bfa182fe06eb9819efd174b9b1f6fb57cbecdc2fb17cb9b1d6fa034b9ade6f9134b9adc6e6a72bd69c2f7260bd6582f6050bd61f2e6976ba35bae8d6dba31bae8c6dba2dbaf246cba2d8af1260ba29baef46cbbcdb2ef360ba298ae8a61ba2982ecb60bb2982e8962ba69b2e9a60ba65b2e9960ba6182e886eba21b2e6974b9e5c2e687eb9a0fae606300315edd345b92962e4025b848cee2a39b8a4eae103fb860fae1033b74d12dd249b74922dd244b74522dd048b74116dd04400314ed3a6bb4e98ed3962b4e582da170b4e1bed897cb62152d386bb591f2d6270b5a982d6160b4e19ed4a60b521b2d4174b4e18ed0c55b4a4a2d0a59b45176d1150b4215400b5fabb1bec7a5fb38db2ce128b1e96ec7a57b32972cc364b1e94ec785fb2a5b2c785bb26582c7857b22172c8164b1e14eaec6dabb18ec657cabb16ec2c6db0b1b2c446cb0a5cac346db0a5c2aec57aff1f6bfc71b011b2c0460aff196aea6faf35f6bcd71af51f2bd470af295aaea63aee952b9d6baea9f2b9d67ae695aaea61ae35d2b5c7dad71c6b6670ad91b2b6460ad7196ae86fac9196b4474ac916eb2e7caca5c2b2457aba1b6af57dabd5c6afc7cabf1c2af056aba18c00b57a6d1ba9b26faae992aba54aae4a29b26baa35f2a8c7caa25c2a887caa21c29b267a6c98ea646ea989a6a6261a6c58aa5170a6c1bea2d7ca8a192a2854a8a0b29b06ba795f29e47ca789f29e270a785c29ec6ca7a9829e160a6c19e9bd7ca711b29c260a6e5d29b063a6159a98466a6699a98249a631aa98045002d3e7856aa551b695260a545829506c9e159a7846aa455a293568a445ca91d68a46576911709e119e84a6fa3e4a284a6ba365c28d87ca361c284a67a1298e8ba69a2e98684962a2a5c28486fa260b28486ba1a9f286a70a1a5c287260a1a58284867a1698285174a1218e78466a0c9868306d9e0d9a7825fa064a278253a02492801709f959e7f4659f899a7e1289e09467d1589e017e7c4659e559a7a57c9ea5527a1709e519e791589e017678053002d1e7686f9da19e74c559d71b674b559d215400a5f9a95ae733729a959e7257d9a919e6a45f9a915e703479a895a6a2469a84aa6bc5b9af15e6d46d9aed5e6bb4f9aed1e6a1289aa96a6a02500296e66d6b9a315266b5f99ad5e6685f99a15e51c6d9955f26524894716e61c6d9871b26346c9869ca6246d9869c251c5798258a60455946db65bb5b96ed5e5bb4b97658a5bb47970d765c34596e11e51b6c96b5f25747d9655f25957095d1b65745595e91a57270946d5e55c7c95692251b4f95252a53d7094f1f651b4794916e524579461b400a5794016e5005392895a4a24693a4a24a23e9280a24ca5a9324824a02592a52e4a94392a04a4a02400294e4916091119a46c7e91b1f246a7291a9c244367910d164504f910d124404500293e4326c90b1961fd6f9069d23ec7d8fadfa3eb728fedc23e9728fa5c21fd678f55963d26487f1be3b57d8ec9fa3b27c87f19e3767a8dd9da391708dd5da3827c8dd1da3736e87f15e3656787edaa32c578d29f232b578cf5c232b478ca9b61fb668c75d61fa6f8c24a21fa6a8b95b62e5658ba9f22e36687e99e24c6f8b35ba24c5d89315e29c5e8a69ba29a628a658a24c55892dbe24b67892d5e26d7089b19224b478961122486b89218e1fa6687e91a232688815be2227088159e203668809aa2012087e09400a4b8415aa1e26486d5ea1b56886cdf61c56886c9ca1b27084119e195728655c21947d840d9e1035d84b9ea12e7685b18212d7a8571a212c768531c212b7684a98a1326684a98210347846d1e1026a84319e1005d00291e0f2648111be0d37e8349fa0d27c81119e0836f820d9e0835d820d5e09b5e8269ba083558201ae0806381099a0424681a99a0423e816d5e041288129aa0402500290e032547a55adff27e7fc9f1ff2768009f2002747fc5c9ff1707a559dfe4557a51b9e94567a4da9e93667ec959fb1287a49a9e92667a497df8a567e2091e925a7a495df0d6b7c35a9f61707c359df4d6e7d2589f0d667cd5a1f31707c319df0a6a7c2999f085b7c214de92567be961e9d6b7ba9c1e9d677a7159e9b667b2959e9a6a7aad99eaa6a7aa999e9a5a7a6481e90250028ede256b79d1e9e747278959de246a79359de5455792d99e245a7889a9e2d6b78b59de204d0028dde0455780d55e025900217ddf1546f55addca727765c1dc97e7725f1bd56776e191da57d76b195da17c6f519dd8954762151bd45f75e569d706c6f515dbd36b752dd9d49347520d1bd35b74add9d293474a0d1bd3537461b1cf366742969cf13473e969cf0346f4d2dce1606f4199cc47c730df1cc27070359dcb45e7031a9ca07c70319dc89627221b9c0c6671d5f1c7570702d9dc0b5f7171b1c0b57702d1dc0a6b70296dc0a5370a091c0a4b7049b1c12647028edbd0566fe4e9bf45a6f4119bdd6b6f759dbd03e00216d8ec6f6e6d7db9b576e697dba36c6e695d8ec6d6e2d118ec636db5f9b74566db5f18ec5b6bf1b9afc6d6bf1b1afc626cf1b1af9726cb1b5af9706c4d71b10706be1f9b046c6be1c98ec5763adb5ae57c6af1f5ac57c6b15c1ac47c6af1b58eb576ab1f18eb4f6a55c1a947d63ad1da82546995ada727c69959da625663a985a557c6831f5a3d7c68f1f1a0c6d683155a236d682df1a12466829818ea5767b1f19eb4467a9c18ea4f6755c19d47d63a91d9646d66ed119646166b5f19645b6651b19946065915d9857c65853d96c7c65b1c19614763a5898f45b63d15d9446d63cd5d9314563cd3d9215d63cd1d8f14f63c51d8fc5a63e5798f13763a580008576360d187b5b6320d187b5362a96d8aa5362a92d878566271698784661e0f98783c61e0d000853612dbd84b676129bd8537c61299d79c6660f19179b6f6051f98147c605199810725e6d9d79b455ff19179a6f5f31f17cc665f4d997d3565f2df179a675ecd997b2665e69257a3575e65200084f5e11957816451f5bd7547d5d49c9761705d45f97517c51f59d735655cc5917306451f1bd6f57e5bd5f5711565bd5f16f5725bc1f96f07c51f19d6a67a5b75f16a6765a95d96c07c5a91d96a16e5ab5996a16c51f15d6936651edad6736659c4d16703451ed8d6467e5961f1643765929a96413451ed6d6057e58159960376580d9960c565829a96003451ed2d5ac6f56b15d5dc7c5761f15ab575735c15ab4756a5895b36d56a1b94796652b1bd5857c560df15827052b19d5756e52b1755607c52b15d5445e5505895406e52b1554ab6f5495f15247c52ad9d5147c52ad5d4f57853d5c14f46452ad1d4aa6b52a98d4aa5b5320914aa4b52c9f14b27452a8ed4786651e159478465215bd4856751e0f80084b4535ad43c5750ed3d43b47512d1143a4f50e91d14d6a5051b54136c504981411604535993fc6c4fe91114d634f35e53e4654f35e13d5604f2d9514c6f4c95a9325694eb155325684e71f1325664e31b1325614df5e13237d4db5a1321724d55a9355664c85c133c584ce1c13207e4cb5a13207245319d30d684c319514b6f4b95c92e5704b95a92e47d452d9d14b5d49f9e927e764ad1b12b46049f5e929c684a65c127c764a31c127b7649e18914b474995a1264654529bd22d7048b5a922c7d48d1a92345a48adf114a674869911ed6f47b59d2045547adb91f36e47a99914a5146d9e91d46c46d5e91c46046e9991b25045291d16d6b45b19d1957045ad9d1806c45ad1d1756a45a1791486a4561c1153574521980084744e98112b5644a549120643e51bd0cd7e4421110f95e43e1590cd7c43b1f10c97e4325f10c87e4321f0f94673e4dad0a93442a0d0f936342619106d7e41add90693441d1b90726a41a0d0f934b3f0dbd04d7c4129c0fc36740d1f10307c3f0d5cfc26b3f098cfc25b3fc9f0ff2743fc990ff0243f08ecfd36d3f6980fd3653f0588fc1603e4198f90463e896cfa2333e4110f903e00210cf0d6b3d69c8f71703d61f8f61603d61d8f0d673c2598f08663cb5a8f35683cb19cf08563c55acf15673c20f80083b3bf160c956b3af1e8ebc723af1c0ecc783b31c0eb9723ae5c0c95673251a8e8c6d3a31b0e8a603a2580c946632516ce717038759ce6138386dace513a386da8e1b6738d5b8e3455386d98e1a3f3868dcc945a325158e035c32514cc935637b1a0db57d376d58db47036f5f0dbb7c36edc0db45a32499cd85763611e8d8b6a362d98d845832497cd367a35b9e0d347a354da8d536634d180d345a34ed40d335632495cd225432f5acd127c32f59ccbc5633ed18cbb563371b4cdc55336918cba663315a8cc56632e958c924132b168c906a326d28c90660020dcc84652675bcc74552675acbec7d2fa9f8bea7a2fa9d8bea7230e490c2a7830a9c0be9723045d0c10702fa1f8bfa3c2fe090bf2782fa1c899d672f1154bca4e2f2908bc45426758cbb5652671bcb9d7d2e69f899c672e19d8b857626717cb467a2d19d8b457a2d15d8b44762d0db8b426e26715cb2d6b2cb59c99b6a2bd16caf4572bcd5caf34f2bf5c0af347266d98abd6b2af59cacc6a2b3198aba562ae4a099a6a2991b4aa57c29916ca946c29915ca635729f1f0a634f29b5c0a6347266998a256f28959ca426c288d98a2c5d28b154a22662669689bd6a2835e09bc6f27f5a09bc6727b5a09bb6f2755c09d47c26ed9c9bb4726e9a899a5626a95899a4a2669180082f2631548bd6b2591f4963722581f89607622f59c9557d22f19c93e7624f5d88bc5f2439e890e762435e890d762431d88bc5722e5988f16022e1988d56a2375a08d46722e1588c45a22e1180082b22ad4089c55226d605856b222de086c7d21ade886b7221adc058567216da083d7d20edc88425620edc05846720adc080e762035d881266202d605845f1e79e87f3701e79d87e3581e75e87d3701e75d87c3701e71d879b621ea99879b601e6188584571e296076c5f1dd9e0772601db15c5836a1ab59c7457c1d09f0742701ab19c6ac5d1ab15c71c661c61486ac551aa9ac6fc5d1bf1546aa6a1aa99c6cd6e1b31546cb4d1b2d146aa661aa92c6b4641aa91c5835a160d286935a1609a86834518116c6736d18115c6646d180d5c64d661931986034f1855a8615661851a861466184d9861052180d1c6025a1604c05f35816917c5e06c16915c5cc5d1731545a35a16ad3c5b05c16ad1c5a1301601a858a4a1620805806600209c5706c159194560640055bc5507c14d5d85405c14d154530540055ac520741291f44a37e128dc8503701289c84ea7c13a5c04a17e1365c04a07e1281f04aa7012a9804b26012a5804a07600559c4905c11b1544804e11b1504724a11a150015631161f044565113174440640051bc430641035f440b7e1021f8414651021f0014670fe1f03de760f75d83e46a0f61500145f0dd9e83c07c0dd9d83b0540dd5e83a07c0dd5d83907c0dd1d83706e0df5983706c00515c1cc6f0731b434d7c0d31901cc6b0cd5f03337c07319c3246c0c35d0314640c2d101cc630bd5b82f3550731742dd7c0b71901cc5b0b31b01cc5709d1782b34409d1482736d09c9b8272620a29802716209e1802706e0731541cb6f072d9c25455072d741cb5708b1b422b5e08a9b81cb550815902047c0811d020464072d3c1d5780755c01d5640751901d364072d1c0106606f19003d6f06b9f003d6b00f5a818c7c062df003d670455b81146e0451b41136e044d88152600449b81436c0449881236c048d80122600445881106e00f5981046c03d9d00f46c00f58c0dd7803759003c6f0335a003c6702d5a00b56400edbc09d7c0275c003b6700ed7c03b5701d5a80756600ed3403b470111a804466010d980434e00ed140105600411801d6b00759c0103e00208c0003f 11 11
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 fullMask g_31 ep_31 1779 bds_31 (dagTraceF fullMask rootStock 10 f_31) (cur_31 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_22 : treeBlockF 704 736 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_23 : treeBlockF 736 768 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_24 : treeBlockF 768 800 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_25 : treeBlockF 800 832 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_26 : treeBlockF 832 864 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_27 : treeBlockF 864 896 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_28 : treeBlockF 896 928 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_29 : treeBlockF 928 960 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_30 : treeBlockF 960 992 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_31 : treeBlockF 992 1024 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_32 : treeBlockF 1024 1056 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_33 : treeBlockF 1056 1088 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_34 : treeBlockF 1088 1120 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_35 : treeBlockF 1120 1152 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_36 : treeBlockF 1152 1184 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_37 : treeBlockF 1184 1216 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_38 : treeBlockF 1216 1248 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_39 : treeBlockF 1248 1280 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_40 : treeBlockF 1280 1312 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_41 : treeBlockF 1312 1344 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_42 : treeBlockF 1344 1376 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_43 : treeBlockF 1376 1408 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_44 : treeBlockF 1408 1440 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_45 : treeBlockF 1440 1472 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_46 : treeBlockF 1472 1504 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_47 : treeBlockF 1504 1536 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_48 : treeBlockF 1536 1568 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_49 : treeBlockF 1568 1600 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_50 : treeBlockF 1600 1632 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_51 : treeBlockF 1632 1664 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_52 : treeBlockF 1664 1696 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_53 : treeBlockF 1696 1728 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_54 : treeBlockF 1728 1760 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_55 : treeBlockF 1760 1779 (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) = true := by decide +kernel
theorem nj_31_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_31_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_31_1 h1 h2)
theorem nj_31_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_1 (fun _ h1 h2 => treeBlockF_at nb_31_2 h1 h2)
theorem nj_31_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_2 (fun _ h1 h2 => treeBlockF_at nb_31_3 h1 h2)
theorem nj_31_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_3 (fun _ h1 h2 => treeBlockF_at nb_31_4 h1 h2)
theorem nj_31_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_4 (fun _ h1 h2 => treeBlockF_at nb_31_5 h1 h2)
theorem nj_31_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_5 (fun _ h1 h2 => treeBlockF_at nb_31_6 h1 h2)
theorem nj_31_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_6 (fun _ h1 h2 => treeBlockF_at nb_31_7 h1 h2)
theorem nj_31_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_7 (fun _ h1 h2 => treeBlockF_at nb_31_8 h1 h2)
theorem nj_31_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_8 (fun _ h1 h2 => treeBlockF_at nb_31_9 h1 h2)
theorem nj_31_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_9 (fun _ h1 h2 => treeBlockF_at nb_31_10 h1 h2)
theorem nj_31_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_10 (fun _ h1 h2 => treeBlockF_at nb_31_11 h1 h2)
theorem nj_31_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_11 (fun _ h1 h2 => treeBlockF_at nb_31_12 h1 h2)
theorem nj_31_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_12 (fun _ h1 h2 => treeBlockF_at nb_31_13 h1 h2)
theorem nj_31_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_13 (fun _ h1 h2 => treeBlockF_at nb_31_14 h1 h2)
theorem nj_31_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_14 (fun _ h1 h2 => treeBlockF_at nb_31_15 h1 h2)
theorem nj_31_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_15 (fun _ h1 h2 => treeBlockF_at nb_31_16 h1 h2)
theorem nj_31_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_16 (fun _ h1 h2 => treeBlockF_at nb_31_17 h1 h2)
theorem nj_31_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_17 (fun _ h1 h2 => treeBlockF_at nb_31_18 h1 h2)
theorem nj_31_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_18 (fun _ h1 h2 => treeBlockF_at nb_31_19 h1 h2)
theorem nj_31_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_19 (fun _ h1 h2 => treeBlockF_at nb_31_20 h1 h2)
theorem nj_31_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_20 (fun _ h1 h2 => treeBlockF_at nb_31_21 h1 h2)
theorem nj_31_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_21 (fun _ h1 h2 => treeBlockF_at nb_31_22 h1 h2)
theorem nj_31_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_22 (fun _ h1 h2 => treeBlockF_at nb_31_23 h1 h2)
theorem nj_31_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_23 (fun _ h1 h2 => treeBlockF_at nb_31_24 h1 h2)
theorem nj_31_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_24 (fun _ h1 h2 => treeBlockF_at nb_31_25 h1 h2)
theorem nj_31_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_25 (fun _ h1 h2 => treeBlockF_at nb_31_26 h1 h2)
theorem nj_31_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_26 (fun _ h1 h2 => treeBlockF_at nb_31_27 h1 h2)
theorem nj_31_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_27 (fun _ h1 h2 => treeBlockF_at nb_31_28 h1 h2)
theorem nj_31_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_28 (fun _ h1 h2 => treeBlockF_at nb_31_29 h1 h2)
theorem nj_31_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_29 (fun _ h1 h2 => treeBlockF_at nb_31_30 h1 h2)
theorem nj_31_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_30 (fun _ h1 h2 => treeBlockF_at nb_31_31 h1 h2)
theorem nj_31_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_31 (fun _ h1 h2 => treeBlockF_at nb_31_32 h1 h2)
theorem nj_31_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_32 (fun _ h1 h2 => treeBlockF_at nb_31_33 h1 h2)
theorem nj_31_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_33 (fun _ h1 h2 => treeBlockF_at nb_31_34 h1 h2)
theorem nj_31_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_34 (fun _ h1 h2 => treeBlockF_at nb_31_35 h1 h2)
theorem nj_31_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_35 (fun _ h1 h2 => treeBlockF_at nb_31_36 h1 h2)
theorem nj_31_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_36 (fun _ h1 h2 => treeBlockF_at nb_31_37 h1 h2)
theorem nj_31_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_37 (fun _ h1 h2 => treeBlockF_at nb_31_38 h1 h2)
theorem nj_31_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_38 (fun _ h1 h2 => treeBlockF_at nb_31_39 h1 h2)
theorem nj_31_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_39 (fun _ h1 h2 => treeBlockF_at nb_31_40 h1 h2)
theorem nj_31_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_40 (fun _ h1 h2 => treeBlockF_at nb_31_41 h1 h2)
theorem nj_31_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_41 (fun _ h1 h2 => treeBlockF_at nb_31_42 h1 h2)
theorem nj_31_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_42 (fun _ h1 h2 => treeBlockF_at nb_31_43 h1 h2)
theorem nj_31_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_43 (fun _ h1 h2 => treeBlockF_at nb_31_44 h1 h2)
theorem nj_31_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_44 (fun _ h1 h2 => treeBlockF_at nb_31_45 h1 h2)
theorem nj_31_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_45 (fun _ h1 h2 => treeBlockF_at nb_31_46 h1 h2)
theorem nj_31_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_46 (fun _ h1 h2 => treeBlockF_at nb_31_47 h1 h2)
theorem nj_31_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_47 (fun _ h1 h2 => treeBlockF_at nb_31_48 h1 h2)
theorem nj_31_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_48 (fun _ h1 h2 => treeBlockF_at nb_31_49 h1 h2)
theorem nj_31_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_49 (fun _ h1 h2 => treeBlockF_at nb_31_50 h1 h2)
theorem nj_31_51 : ∀ i, 0 ≤ i → i < 1664 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_50 (fun _ h1 h2 => treeBlockF_at nb_31_51 h1 h2)
theorem nj_31_52 : ∀ i, 0 ≤ i → i < 1696 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_51 (fun _ h1 h2 => treeBlockF_at nb_31_52 h1 h2)
theorem nj_31_53 : ∀ i, 0 ≤ i → i < 1728 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_52 (fun _ h1 h2 => treeBlockF_at nb_31_53 h1 h2)
theorem nj_31_54 : ∀ i, 0 ≤ i → i < 1760 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_53 (fun _ h1 h2 => treeBlockF_at nb_31_54 h1 h2)
theorem nj_31_55 : ∀ i, 0 ≤ i → i < 1779 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := block_join nj_31_54 (fun _ h1 h2 => treeBlockF_at nb_31_55 h1 h2)
theorem nc_31 : ∀ i, 0 ≤ i → i < 1779 → (dagCheckNodeV4 fullMask g_31 ep_31 bds_31 1779 (dagTraceF fullMask rootStock 10 f_31) cur_31) i = true := nj_31_55
theorem lb_31 : LowerBin fullMask rootStock g_31 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def wg : List Gate := [⟨GateOp.or, [2, 1]⟩, ⟨GateOp.and, [3, 5]⟩, ⟨GateOp.and, [2, 1]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.or, [1, 9]⟩, ⟨GateOp.and, [6, 5]⟩, ⟨GateOp.and, [10, 3]⟩, ⟨GateOp.and, [8, 9]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.or, [14, 12]⟩, ⟨GateOp.and, [15, 0]⟩, ⟨GateOp.or, [13, 16]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (3941132968 * 2 ^ 32 + 3938486400) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (3941132968 * 2 ^ 32 + 3938486400)) (12 - 1) := by
  rw [show canon fullMask (3941132968 * 2 ^ 32 + 3938486400) = g_31 by decide]
  exact lb_31

end PEqualNP.Outside.L_meta_87791

theorem PEqualNP.Outside.L_meta_87791 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132968 * 2 ^ 32 + 3938486400) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132968 * 2 ^ 32 + 3938486400) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_87791.table2_from_lowerBin (3941132968 * 2 ^ 32 + 3938486400) 12 PEqualNP.Outside.L_meta_87791.root_lb PEqualNP.Outside.L_meta_87791.wg 17 rfl PEqualNP.Outside.L_meta_87791.wfits PEqualNP.Outside.L_meta_87791.weval
