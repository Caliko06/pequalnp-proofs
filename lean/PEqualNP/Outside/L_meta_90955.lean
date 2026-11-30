import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_90955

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
    (Bool.rec true false (dagPartF st.2.1 goal (Nat.xor mask goal)))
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
  have hdp : dagPartF st.2.1 goal (Nat.xor mask goal) = true := by
    have heq : dagPartF st.2.1 goal (Nat.xor mask goal) = dagPart st.2.1 goal (mask ^^^ goal) :=
      dagPartF_eq st.2.1 goal (mask ^^^ goal)
    rw [heq]; exact dagPart_live hgm hlive
  rw [hsp, hdp]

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

def m_1 : Nat := 0xa0a0a0a
def s_1 : List Nat := [0x2020202, 0xa000a, 0xa0a]
def g_1 : Nat := 0x2020a
def ep_1 : Nat := 0x2080000000000020008000000000000000000000000000202000000000000000000
theorem epk_1 : ep_1 = edgePack 0xa0a0a0a g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xa0a0a0a &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0x30303030
def s_2 : List Nat := [0x10101010, 0x300030, 0x3030]
def g_2 : Nat := 0x101030
def ep_2 : Nat := 0x10200000000000100020000000000000000000000000000000000000000000101000
theorem epk_2 : ep_2 = edgePack 0x30303030 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0x30303030 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xaa00aa
def s_3 : List Nat := [0x220022, 0xa000a, 0xaa]
def g_3 : Nat := 0x2002a
def ep_3 : Nat := 0x280000000000000000000000000002000800000000000200200000000000000000
theorem epk_3 : ep_3 = edgePack 0xaa00aa g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xaa00aa &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0x33003300
def s_4 : List Nat := [0x11001100, 0x3000300, 0x3300]
def g_4 : Nat := 0x1001300
def ep_4 : Nat := 0x12000000000000000000000000000100020000000000000000000000000001001000
theorem epk_4 : ep_4 = edgePack 0x33003300 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0x33003300 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xaaaa
def s_5 : List Nat := [0x2222, 0xa0a, 0xaa]
def g_5 : Nat := 0x22a
def ep_5 : Nat := 0x28000000000000020800000000000002200000000000000000
theorem epk_5 : ep_5 = edgePack 0xaaaa g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xaaaa &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0xcccc
def s_6 : List Nat := [0x4444, 0xc0c, 0xcc]
def g_6 : Nat := 0x44c
def ep_6 : Nat := 0x48000000000000040800000000000000000000000000000440
theorem epk_6 : ep_6 = edgePack 0xcccc g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xcccc &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0x33330000
def s_7 : List Nat := [0x11110000, 0x3030000, 0x330000]
def g_7 : Nat := 0x1130000
def ep_7 : Nat := 0x120000000000000102000000000000000000000000000001100000
theorem epk_7 : ep_7 = edgePack 0x33330000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0x33330000 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_8 : Nat := 0xf0f0
def s_8 : List Nat := [0x5050, 0x3030, 0xf0]
def g_8 : Nat := 0x1070
def ep_8 : Nat := 0x60000000000000000000000000000010200000000000001040
theorem epk_8 : ep_8 = edgePack 0xf0f0 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xf0f0 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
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

def m_9 : Nat := 0xff00
def s_9 : List Nat := [0x5500, 0x3300, 0xf00]
def g_9 : Nat := 0x1700
def ep_9 : Nat := 0x60000000000000012000000000000001400
theorem epk_9 : ep_9 = edgePack 0xff00 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0xff00 &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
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

def m_10 : Nat := 0xaaaaaaaa
def s_10 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_10 : Nat := 0x2022a
def ep_10 : Nat := 0x2280000000000020028000000000002020800000000000202200000000000000000
theorem epk_10 : ep_10 = edgePack 0xaaaaaaaa g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_3, s_3, 4, g_3), (m_5, s_5, 4, g_5)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_0
  · exact lb_1
  · exact lb_3
  · exact lb_5
theorem sub_10 : ∀ b ∈ bds_10, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_10_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0158025f32648f247823c0ed97223711ac6ce46703381944ca04cca4111088233d21d0cd886c03601a08d006803210ce4070001 0x1f0301c1407a746d082c9d0a420b1e838e81c6c0e35071a405380a94054678a1034f82a7a0d2e0696830e550621429301087075d0321c150808a85003a680c44061a164c03a4814340a1201d25b68206496920875340a94054602a2815103a7c99320e9714488089c1c4d641f030e8186c80326017050a8284c2822020f0107542801d340222010d092601d240a1a050901a680434020a28d001a680444020a220b028480f4e59a1038e554621d4e4ca1074f41a740d36069a834d03a5c4122482701128088c8042061f070f4f05c142a0a1304088183c0c1d2ca0074900888042424980749018680c240a920109008285a400a92011100828152406120305094601524061a0305060780c340c26011102c9c6a420b1f188c83a9c51420e9f104c83a5a152a0a93054942a48384e0225011185084203e061d030d82064142e0e1685078283a0e3f031d818de8466153f029d814de4266152f06958349dc2461c3f021d810dd70661c2f06158309ce0461c1f0a0d8505c1026000f 13 8191 5 31 10 1023 17 131071
def cc_10_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208205194844804801790e4083004000000 0xf4d03a501d180e8a07440327039340c7c063d02a4ce5041a7319310a96d44a42a4af1210224b61041872b0310e16d20a4384a80218920058d01a880d3403a4ced042c9a064a0323019140c88163e8519015382a9b313e069d034d9e264052e029681125a082142934108707650321c151408c49002c680544029a038d00a68052489a0038d00a880524 12 4095 5 31 10 1023 17 131071
def cur_10 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_10_1 (Nat.sub p 32)) (cc_10_0 p) (Nat.blt p 32)
def f_10 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 43 bds_10 (dagTraceF m_10 s_10 6 f_10) (cur_10 0) s_10 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_0 : treeBlockF 0 32 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 43 (dagTraceF m_10 s_10 6 f_10) cur_10) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_10_1 : treeBlockF 32 43 (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 43 (dagTraceF m_10 s_10 6 f_10) cur_10) = true := by decide +kernel
theorem nj_10_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 43 (dagTraceF m_10 s_10 6 f_10) cur_10) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_10_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_10_1 h1 h2)
theorem nc_10 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_10 g_10 ep_10 bds_10 43 (dagTraceF m_10 s_10 6 f_10) cur_10) i = true := nj_10_1
theorem lb_10 : LowerBin m_10 s_10 g_10 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0x33333333
def s_11 : List Nat := [0x11111111, 0x3030303, 0x330033, 0x3333]
def g_11 : Nat := 0x1131333
def ep_11 : Nat := 0x12200000000000120020000000000102020000000000000000000000000001101000
theorem epk_11 : ep_11 = edgePack 0x33333333 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_2, s_2, 4, g_2), (m_4, s_4, 4, g_4), (m_7, s_7, 4, g_7)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_0
  · exact lb_2
  · exact lb_4
  · exact lb_7
theorem sub_11 : ∀ b ∈ bds_11, 0x33333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_11_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0258025f32e093249823c8ed97603b01d04e047003611a46ca44cca6013009424a025012048844021e8ce486c33220ce4070001 0x320018c01a80f93403a746d2a168c07420725409182c7c0e3d0aa53c5181a7c0d3d0697054a41a440d2106903a0f4387240350e18830b5104a141d180a83d001c601c40401205d002a601c40140a07d380e9ada4d0724a89141c82063d691ab25342a9259450aa0814f5826a044e0226810f8387204320218810c0385478260e0d08059529815400320018c0388080340b1805480386018140718014c00a4006400318035010268074e59a528d180e840e4a4d23078f81c7a913d0a9c904d42a620d2d449287128f08c0c3e061e830b838520c22061083080383410163126039009690074002a0014c038802834069803480386018240b18010c008400540029805100506815200610030401a600d200a18060900c9c6a4a2d23019081c7c523a211b038c82a9439460a9d0c4d83a5c152d0e2508118387410360a17050b4283c1c190a09050442820063f071dd08dc0c66053f0a9dc84dc0a660d2f0a95b849c1a46043f0e1dae0dc08660c2f0e159c09c1846141f0e0d8205c2826000f 13 8191 5 31 10 1023 17 131071
def cc_11_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f826ccc08891009c92024038832003 0x3d380e9a064e0326818f81c7206320318818c2a29a154984a2855040a7b31350696c0496909a1c49502287104087ad0350616a60941e800e300aa03e4902e9c074d9d2683926148a0e41031ecc8d40a9c054d029f054e40a6405310298054a9e24d284d0e24961143882043d601a85074702b104c0e20019000c6015407c9a038c00a600520 11 2047 5 31 10 1023 17 131071
def cur_11 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_11_1 (Nat.sub p 32)) (cc_11_0 p) (Nat.blt p 32)
def f_11 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 43 bds_11 (dagTraceF m_11 s_11 6 f_11) (cur_11 0) s_11 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_0 : treeBlockF 0 32 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 43 (dagTraceF m_11 s_11 6 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_1 : treeBlockF 32 43 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 43 (dagTraceF m_11 s_11 6 f_11) cur_11) = true := by decide +kernel
theorem nj_11_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 43 (dagTraceF m_11 s_11 6 f_11) cur_11) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_11_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_11_1 h1 h2)
theorem nc_11 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 43 (dagTraceF m_11 s_11 6 f_11) cur_11) i = true := nj_11_1
theorem lb_11 : LowerBin m_11 s_11 g_11 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xcccccccc
def s_12 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_12 : Nat := 0x444044c
def ep_12 : Nat := 0x80000000000400048000000000400040800000000000000000000000004440440
theorem epk_12 : ep_12 = edgePack 0xcccccccc g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_12 : ∀ b ∈ bds_12, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xf0f0f0f
def s_13 : List Nat := [0x5050505, 0x3030303, 0xf000f, 0xf0f]
def g_13 : Nat := 0x507070f
def ep_13 : Nat := 0x2080000000000020008000000000000000000000000000202000000000005040400
theorem epk_13 : ep_13 = edgePack 0xf0f0f0f g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_13 : ∀ b ∈ bds_13, 0xf0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xf0f0f0f0
def s_14 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_14 : Nat := 0x501070
def ep_14 : Nat := 0x10200000000000500060000000000000000000000000000010200000000000501040
theorem epk_14 : ep_14 = edgePack 0xf0f0f0f0 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_14 : ∀ b ∈ bds_14, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xff00ff
def s_15 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_15 : Nat := 0x57007f
def ep_15 : Nat := 0x280000000000000000000000000002000800000000000200200000000000540040
theorem epk_15 : ep_15 = edgePack 0xff00ff g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_15 : ∀ b ∈ bds_15, 0xff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xff00ff00
def s_16 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_16 : Nat := 0x5001700
def ep_16 : Nat := 0x12000000000000000000000000000500060000000000000012000000000005001400
theorem epk_16 : ep_16 = edgePack 0xff00ff00 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_16 : ∀ b ∈ bds_16, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xffff
def s_17 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_17 : Nat := 0x177f
def ep_17 : Nat := 0x68000000000000060800000000000012200000000000001440
theorem epk_17 : ep_17 = edgePack 0xffff g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5), (m_6, s_6, 4, g_6), (m_8, s_8, 4, g_8), (m_9, s_9, 4, g_9)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_5
  · exact lb_6
  · exact lb_8
  · exact lb_9
theorem sub_17 : ∀ b ∈ bds_17, 0xffff &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_17_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0258025f32e093249823c8ed97603b01d04e047003611a46ca44cca6013009424a025012048844021e8ce486c33220ce4070001 0x320018c01a80f93403a746d2a168c07420725409182c7c0e3d0aa53c5181a7c0d3d0697054a41a440d2106903a0f4387240350e18830b5104a141d180a83d001c601c40401205d002a601c40140a07d380e9ada4d0724a89141c82063d691ab25342a9259450aa0814f5826a044e0226810f8387204320218810c0385478260e0d08059529815400320018c0388080340b1805480386018140718014c00a4006400318035010268074e59a528d180e840e4a4d23078f81c7a913d0a9c904d42a620d2d449287128f08c0c3e061e830b838520c22061083080383410163126039009690074002a0014c038802834069803480386018240b18010c008400540029805100506815200610030401a600d200a18060900c9c6a4a2d23019081c7c523a211b038c82a9439460a9d0c4d83a5c152d0e2508118387410360a17050b4283c1c190a09050442820063f071dd08dc0c66053f0a9dc84dc0a660d2f0a95b849c1a46043f0e1dae0dc08660c2f0e159c09c1846141f0e0d8205c2826000f 13 8191 5 31 10 1023 17 131071
def cc_17_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f826ccc08891009c92024038832003 0x3d380e9a064e0326818f81c7206320318818c2a29a154984a2855040a7b31350696c0496909a1c49502287104087ad0350616a60941e800e300aa03e4902e9c074d9d2683926148a0e41031ecc8d40a9c054d029f054e40a6405310298054a9e24d284d0e24961143882043d601a85074702b104c0e20019000c6015407c9a038c00a600520 11 2047 5 31 10 1023 17 131071
def cur_17 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_17_1 (Nat.sub p 32)) (cc_17_0 p) (Nat.blt p 32)
def f_17 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 43 bds_17 (dagTraceF m_17 s_17 6 f_17) (cur_17 0) s_17 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_0 : treeBlockF 0 32 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 43 (dagTraceF m_17 s_17 6 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_1 : treeBlockF 32 43 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 43 (dagTraceF m_17 s_17 6 f_17) cur_17) = true := by decide +kernel
theorem nj_17_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 43 (dagTraceF m_17 s_17 6 f_17) cur_17) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_17_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_17_1 h1 h2)
theorem nc_17 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 43 (dagTraceF m_17 s_17 6 f_17) cur_17) i = true := nj_17_1
theorem lb_17 : LowerBin m_17 s_17 g_17 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xffff0000
def s_18 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_18 : Nat := 0x5570000
def ep_18 : Nat := 0x520000000000000502000000000000000200000000000005540000
theorem epk_18 : ep_18 = edgePack 0xffff0000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_18 : ∀ b ∈ bds_18, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xffffffff
def s_19 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_19 : Nat := 0x557177f
def ep_19 : Nat := 0x12280000000000520068000000000502060800000000000212200000000005541440
theorem epk_19 : ep_19 = edgePack 0xffffffff g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 7, g_10), (m_11, s_11, 7, g_11), (m_17, s_17, 7, g_17), (m_13, s_13, 5, g_13), (m_14, s_14, 5, g_14), (m_15, s_15, 5, g_15), (m_16, s_16, 5, g_16), (m_12, s_12, 5, g_12), (m_18, s_18, 5, g_18), (m_1, s_1, 4, g_1), (m_9, s_9, 4, g_9), (m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3), (m_4, s_4, 4, g_4), (m_6, s_6, 4, g_6), (m_8, s_8, 4, g_8), (m_7, s_7, 4, g_7), (m_0, s_0, 4, g_0), (m_5, s_5, 4, g_5)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_10
  · exact lb_11
  · exact lb_17
  · exact lb_13
  · exact lb_14
  · exact lb_15
  · exact lb_16
  · exact lb_12
  · exact lb_18
  · exact lb_1
  · exact lb_9
  · exact lb_2
  · exact lb_3
  · exact lb_4
  · exact lb_6
  · exact lb_8
  · exact lb_7
  · exact lb_0
  · exact lb_5
theorem sub_19 : ∀ b ∈ bds_19, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_19_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xccc3e522b29019382c94163826e66d7300b50957c5abe015b08986ac41061a0d0d0084c3c200e0811038181413f825c66cb9d353d224aa8fd50594b1d1f0532c01500001 0x1a9800896001a1a0068600021701b05400e0d005a6c01a9800296c0225800086c0021a0038640021800085c06815004c5001a54000c5001a5401c36c012d801b3540029b000a6800e99000a600029701a25403f1a81e46600716801c56002db80fb6a074d9800b62036d7801b5a006d580db5201ad3806b4d01a92406a4100a8f402a390168d402a3100a5780895200a5240294100a4f40293900a4d40293100a4b40692a00a498029250021b80686a064198008620361780185a0061580685201a1280684901a1200f846012108068410121000f83601a0d40383400a0b80282d00a0780681d01317800c5d006d7401b5505c97804a5d00293804a4900290800a4101a5640695100a4b40392500a1640285100a0f80b83201317800c5d006d7407b59006d5407b5100297404a5900295400a5101292400a4100e5740695900e5540695100a1740285900a1540285100a0f80b832050db004b6004a9b004a6800e99004a6000a4a00392400317c0bc5b00715c00c53002d7c04b5b012d6804b57058d5800b53012d3c01b4b006d2801b47006d1804b4300297c00a5e01296c04a5a01295c1525600294c00a5201293c07a4e00692c01a4a00691c01a4601290c04a420128fc04a3e0128f40095f01a56c1315700254c0b94f00652c0194701a50c0293f0124ec069390124dc049330124c40292f00a4b40292b00a4a40492700e4940292300a4840085f00a16c0285700214c0284f00a1380184b00611c0284302e1080283f00a0ec0283900a0dc0283300a0c40282f00a0b40282b00a0a40282700a0940282300a0840281f00a06c0281700a04c00c5f02716c01c5700314c00b5f00ed6c03b57002d4c03b4f006d2c01b4700ed0c00a5f01a96c06a5700294c06a4f00692c01a4701a90c03a3f00a8ec03a3700e8cc0095f00a56c0295700254c0294f00652c0194700a50c0293f00a4ec0293700a4cc0292f00a4ac0292700a48c0085f0021780385b00e16803857026158008530021480384f01e1380184b006128018470061180384300e1080383700e0d80383500e0bc0682e00e0b40281f00a0780381d0021b00b0640120f0008380020d0008300071b00ec600169b002a6000a5b00596003c1b00484c01a0e006830002d8006a600225800386801a1800085c0281500483c00297006c5000294000b6c012da000b64002d800b358002d4003a6c03e9800a2540031b81046a03919800c6203717801c5a0071580dc52034da80c366006d6801b5601ad3806b4d01693402a4900a91402a4101a8e406a3100a5780895200a5340294900a5140294100a4e40293100a4b40692a00a498029250021b80686a024198008620361780185a0061580685203e1380684d0121300f83e00e0e80683900e0e00683201a0c40683000a0b80282d00a0780681d00317c09c5b00715c00c53002d7c00b5e00ed6c09b5a00ed5c03b56002d4c00b5200ed3c03b4e006d2c01b4a006d1c01b4600ed0c07b4200297c03a5b02696803a5700e95800a5300e93c01a4b00692801a4700691803a4300e8fc03a3e00e8f40095f01a56c0995700254c0d94f00652c0194701a50c0393f0124f40293b00a4e40293700a4d40293300a4c40392f00e4ac0392900a49c0392301a4840085f00a16c0285700214c0284f00612c0184700a10c0283f00a0f40283b00a0e40283700a0d40283300a0c40282f00a0ac0282900a09c0282300a0840281f00a06c0281700a04c04c5e00317401b5d01ed6401b5501ed4400b4d02ed2401b45002d0400a5d01296400a5500294400a4d01292404a450029040095d01a564009550025440094d01a524069450025040085d00a164008550021440084d00a124028450021040283e0220c801b4f02ed2c01b4702ed0c00a4f01292c04a4701290c04a3f0068ec01a370128cc0094f01a52c0694701a50c0693f0064ec0193701a4cc0492f0124ac0492700a48c0084f00a12c0284700a10c0283f00a0f80183b0060dc028330220c80282f00a0ac0282700a08c0281f00a06c0281700a04c00b4f01ed2c07b47002d0c00a4f01292c04a4700290c04a3f0128ec01a370128cc0094f01a52c0694700250c0693f01a4ec0193701a4cc0492f0124ac0492700a48c0084f00a12c0284700210c0283f00a0ec0183700a0cc0282f00a0ac0282700a08c0281f00a06c0281700a04c00c5f02f16c01c5700314c00b5f012d6c04b57002d4c04b4f006d2c01b47012d0c00a5f01a96c06a5700294c06a4f00692c01a4701a90c04a3f0128ec04a3700a8cc0095f00a56c0295700254c0294f00a5380194b00651c029430225080293f00a4ec0293700a4cc0292f00a4ac0292700a48c0085f0021780485d0021700485b0121680485701815804855014150008530021480484f01e1380484d0101300184b0061280184700611804845006110048430121080483f0120f80483d0120bc0682e0120b40281f00a0780481d00317c0cc5b00715c00c53002d7c0cb5b032d5c00b53036d3c01b4b006d1c0db4300297c05a5b01695c00a5301693c01a4b00691c05a430168fc05a3b0168dc05a3300257c0595b01655c0095301653c0a94e00652c0194701650c059420164fc0593b0164dc0593300a49c0292600a4940085f01a16c0685a01a15c0c85600214c0684f00612c0184701a10c0683f01a0ec0683701a0cc0282f00a0b80282d00a05c028160020540081400317c7f45b00715c00c53002d7c7d35b1c0d5c00b531b8d3c01b4b006d1c6934300297c06a5b19c95c00a5303693c01a4b00691c06a431948fc06a3b1908dc06a3300257c0295b00a55c0095300a53c0294e00652c0194700a50c5814200a4fc0293b00a4dc0293300a4bc0292d00a4ac0212a00a49c0292600a4940085f0021780685b15c168540570d0158008530021480d84f0c01380184b006128018470061180684307c1081803f0480f80683b0440e80803701c0d80683300c0c80282f00a0b80282d00a07c0281e00807400b4ffb4d2c01b47002d0c00a4ffa092fcf24700290fc723f0068ec01a37e908cc0094fe6452f5e14700250f5013f0064ec01937c2c4cef812fb7c4aec2127a3848c0084f9c812c0284700210c0283f0060ec018374c00cc0282f4600ac0282727008c0281f20806c0281700404c0001f 17 131071 7 127 11 2047 22 4194303
def cc_19_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x82c2c0e11fc16fd027e803ec11f404f9027bc1b988d75aeb7865bc02ca2912a68508428020e0d05047b8e3d809de1ccd446680334019a00c70c608626540e2a049500049 0x76a00694014a80585070060131402520069506e060071b03e3003b6c096c0fc9b025343e264094c002971e92a36040036a836d10262806950740b8320500d2002940094601a50025a8382546e4881b178062e81b5d766b406d580daa81b540169a02d2805a301b450368812964252880a4d7248a068e5b11882959012a21a52404a0819390d26222174442a8084d1108a060f8141e8881d0b03416058440a8c814018be1b178062e81b5f036bb4cd6c3dac81b57036ab48d4c3da880b4f0169a02d2c05a381b45016874497c1d2ecf25b094b33495c1d2ac8253094a20293c052680a4b0148f089140521c023f03476068dde1198095f012ba0a56c14ac80957012aa0254c04a88094f012961a52404a38094301282324fc0c9d819370d266324bc34958c9270d2460217c042e8285b050b20215c042a80853010a20213c0425828490108e0210c04208283f0507c060ec0c1b828336a0640a0bc141582827050460a07c140d8c81a0502e0a058040987a5c034a81e930252409a44094801f1a00e320db6c076d00ed903db03216c0d2c00a1b0443000c5f038b61f1680e2b81c56018a602d7c05af07b5b0f6b41ed5c6dab00b53016a406d3c0da706b4d014becc96d892b80a530349e1e9340d2581a470348a0690c3d1f83a3d0f476128e43d1b83a350f466128c404af8695b1b2ae0254c0ca78194b032920651c0ca1869410327e064f40c9d819390326e064d41499829311b25e1a4ac6c9386923010be0a16c142b808530309e0612c0c2481847030860a1040c1f8183d03076060e40c1b81835050660a0c414178282b0504e0a08c140f8281b0502e0604c04362a064090980e110241e0683813068120c1702a250440704803140052801c6c0f8c0b49b035300296c112c0b01b01c34038640d0c002171482a0483c070680e970262801b5c0f6a09457034a80285c110a01b178062e80b5d036b202d5405a880b4d0369206d1405a083a5d094b20e954252880a4d54492a491405208095d0d2b20255404a88094d0d2921a51404a08085d050b20215404288084d050920a114042081b5c0f6a09457034a80285c110a01e93005220692801248220a0041200b4f0369606d1c0da1a724f4c4969091d192181a3f03476068dc0d198094f0d2961a51c34a18193f03276064dc0c998692f0d2561a49c34918084f050960a11c14218183f03076060dc0c198282f050560a09c14118281f050360a05c0c0980b4f0369606d1c05a180a4f094961291c052181a3f03476068dc0d198094f0d2961a51c04a18193f03276064dc0c998492f092561249c24918084f050960a11c04218183f03076060dc0c198282f050560a09c14118281f050360a05c0c0980b4f0369606d1c05a180a4f074960e91c052181a3f03476068dc0d198094f0d2961a51c04a18193f03276064dc0c998392f072560e49c1c918084f050960a11c04218183f03076060dc0c198282f050560a09c14118281f050360a05c0c0980c5f038b60715c062980b5f5e6b6acd5c05a981b4f0369606d1c0da180a5f0d4b61a95c052981a4f034960691c0d2186a3f0d4761a8dc35198095f052b60a55c04a98194f032960651c0ca18293f052760a4dc14998292f052560a49c0c918085f010bc1a174042e0685b0d0b41a15d402b06855440a80214c04290184f0309c1a134341f8483e0d07a840f0341d8383a0d06e0e0d8341aa00340d066120c834178682e0d05a0a07c140f0681d 17 131071 7 127 11 2047 19 524287
def cc_19_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc70dc583c580bf8cb3199cad735350c54d8649092db72b05280625062481228421821c8a1c801c801b821b80158c15801501148114011400061c0581000b0000 0x71b03e306126c0d4c1805b03cb00c924be0d81a181c82a0184417078060503528380546e08970929c12301a3e034640a4a414908783d0f06a1e0b43c128781d0f02a1ed6ae9ab01b4e0369a1a8e435188794d0f28a0a4f4149a8792d0f24a22169b02b0484e090841e0f43c1d078361106b6c0d014170282d030340605805a781b4b1969406d1c0da300b430149e3292c652380a430347e068ec0d1b81a330129e1652c2ca3809430327e064ec0c9c81937032660a4c42c978592b0b24e1648c04278684b110942211c6423008430307e060ec0c1b818331105e1a0ac4413868230b03e16078440e80c5f038b78d1680e2b81c56018a602d7f11adde357016a606d3c0da581b490368e06d0ed1a080a5f0d4b63695c052981a4f03496069240d2381a430d482368fc351d8da370d4660257c3cad88957012a60653c0ca70294d1127e1e4ec449b879330d25e224b43c958592a1124e164984492d9124032460217c342d8885a110aed415804298184f1109a0612c0c25018470308c061140c22018431107e2e0f8341d888370d066220c814178282e0505a1e07c2c0e8181b030340605c0c0b01815030280604c062f80c5b018ae0314c05af80b5b016ae02d4c6da781b4b0368e36d0c052f80a5b014ae0294c352781a4b0348e1a90c351f86a3b0d46e1a8cc04af8095b012ae0254c14a78294e032960651c14a1889420527e0a4ec149b829330525e0a4ac3495029270524c0248c042b808560d0aa1a13c3c270184b030940611c0c23068430d0841a0fc241f0683b070741a0dc1c1b06833090641a0bc34170682d0503e0a078340e8085c090b00215004281c03c070681b5803530089600d0d01a180042e1b03c140683207036b700d6d038da371a40e328dc61018ba07156b1b68fb691c6ca3ed8405aed5355014da0a9a4053280a610d4b20294404b682969012ca0258414ac809510529c2250814968692a0524c0a49404370086d010d802178042d068590d0b0021480428808501b09c061280c23068423207c1a0e8481b068320505c0a0b4140f0681d19038071b03e3001b641b6a8ec1003e3401c64038a806db005ae01b54098d81b160062850268074c91c95259225036c096c00e990d12a03a5c984a0135b05a3601b6c9c6c00e97251280c96c052c00a1b044304c350964b812da251b246354074d802970352a4924c034881a4a00492088280104802490362e0285c098bc1b164262906c51098a006d740daa80a5e014bb1c9382524c6242094831457834acc41520d2a21a54064968c925050bc0a1661829028510507ce40c8640d02816078a01f1a00e3201c54176d80eda05db203b60016b904d501d3604a60 16 65535 7 127 11 2047 19 524287
def cc_19_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9880c4cf21f0f0f8083c840e22050501827ec43ec15f10aed9676c03a81d8c90c208521e290013d169e0146d09c4e4dc0c56af244e0c0c42b6a061f01040060401040001 0x120f0063700c6d1f8ca0318805b30fb651d6bc06d680dab0eb520169c02d3465268ca450b47a1a8e42d1a86a31052bd88548149e829390526a0a4c414968c92a0524c0a49404370086a010cc02189982f0185a030acbc14824270f84d090980e1281c230d0451308812108241f0f83d09078260e8341c868381306df80d44c1a048320d062120c014170282d0503c3207436b60296cf02c00e1a01c3245044070480a57814ae829550b2a40a4fb089905856f60aa0212804233203e5a0640e0a81c130281e0b03a169b014b677160070d00e192202a03834050480e0901c0a0282407029e09b3b9300296c070d00e192182a03834070281b5b0262e00c50014b802940153602a60052d8165801c3200c5d018b203154062881b5d0f6b206d543da880a5d094b20295405288295d052b20e55414a88285d050b20a15414288283ebe0643c1b0042e04854e409806110241e008341fadc035b40e368ec69038ca3b18405b700b6d016bc3ed6405a900b51f84dc169b7d13606a690b4cbe4988353086a601947a328d414b70296d052d80a5a414b2f6162052c22258014a75e1420525a324a8149302925ea0ddd01b798360386a0d0d20e1a01c330e065070c9c4188343086860010bc02174042e0085a010ad54156102a008526209c061280c232b0420907c780f4b01e0383a0706c300d41c1a048320505c0a0b4140f0c81d130d81a1a05c3206860010b9041503c26018441dad40759806370ec6ade8cc031880e2f0ec5d036b406d640dab0eb510368c06d142d2686a490b48a1a9040caf019520529a0a52414a2829410525a364a8149302925010dc361aa003300862030bc361743c2e0185a030ac061540c2a018520709c361341c260b84a0d0921a1205c230d845170880e1083420838400907c0e0e81c1b048320505c0a0b4140f0d81d0b4d81a98014b608960ba281b41b034343e0640d0c002171e82a5c0401d69a06d280da301b45014bdac969f12b00a520349c069280d2301a420347c0e8e80d1b01a320925a0a4a41492829210309c061240c2102841b60800a0b4141482825050420a0746c0d028160502a3b1740e2d01c56038aa02db875b56c366016c406d7875ae81b4e0369a168f4351c85a350d462065780cac81952052a368540149e829390526a0a4c414968d92a0524c0a49404370d86a780cc021880c2f0185a030ac0614824270384a0708c12108241f0d83d09078360e8341c868381d06c360d7501a048320d062120c014170282d0503c360741c2e04858250a80e140a01e038340badc035b40e3685c69038ca3718741b685b690b6ca3ed84053700a6d014bc16964052900a510d474168d814b682969052ca0258414a70d9420525a164a81493029250b0dc1a1b494360085e010b40215804290d84e030940611834211303e0d074260d834190282e0505a0a0782c0e8cb5a196ac02978652d0ca56014a41e9380d2501a460f4840a8f81d1d02a3605464164e42c988292d052520a49414908284e1b0840a0b41414828250504216068140b0cc6a198cc02db82db50cb66016c436d780dad01b560b6a41ad382da680a6e014c41a9282d2485a460b482168d82d1a8295e1b2a40a4f4149c82935052620a4b42c95029260524a021b834350c866010c4361780c2d018560d0a40a1381c250384609084160d8341ae60340505c0a0b4140f0581d018dc331a82e3300c620b8bc071680e2b0dc52196d432d982da706b4d0d4d4169982d2f06a520b49c169342d1f05a390d464168c435180295e1b2a40a53414a482945052820a4b42c95029260524a0a49004370686a190cc021886c2f0185a030ac1a1482c270684d1f098120f81c1d02836090640a0b814168281e0b03a031580e2a8fb490f6821a92435208095d0f2aa0a53404a28792d0b254164983c928c924010b4021583c268784a0f08c221148c220b83e110640a0b814168581d03034060580c0a81814036b01ed4064920185409098120f02418018140b2b816571d02201b5c 17 131071 7 127 11 2047 19 524287
def cc_19_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xa554e763e9432e4d868b70211b88400e0f817c6f1ef8474ee1ce0b6c0f18acb5a905680459e0563884f13d3a044d8210cd33a124dc182d33c93431ab444a410932c2480082200041 0xc5f0662d80715c018a600b5f025ad832d5c016a60bb4f00da5806d1c0968600a5f0052f01696c194b405a5702d2b00294c014a405a4f02d2700692c0349401a4700d2301690c0f48402a3f0151f0168ec0747402a370151b00a8cc054640095f02cad8325680b2ae05956004a981653c032960194a00ca38065180b2860493f0249f0164ec0526e04933024990124bc0925c0492d0042f80a16c050ae008530142780612c0308e028430141f80a0ec0506e028330141780a0b405056028290141380a09405046028210140f80a06c05032028170140980a044018be09c5b00e2b80314c016be03b5b01dab802d4c0769e01b4b00da380ed0c014be09a5b04d2b80294c1749e01a4b00d2382e90c0747e03a3b01d1b80e8cc012be0395b01cab80254c0729e0b94e00ca580651c07286039420149b80a4d80526a0392f01c9580e49c072460085f0242d812168090ae098560042981213c03096018470242180a0fc0507c0283d024178120ac0904e048230140b80a0580102a008140062fc5516c038ae00c53005af812d6e266ae00b5305da7806d2c0368e04b430052fc4496e084ae00a538112780692c0348efd2430251fbec8edf446e04a33004af80a56c052ae00953014a780a5380329601947014a1bb85080527e0293d0149da744e80526e029360149a80a4bc05256029270149180217c010bc0485b7682d3a815d940ac008530042902e13d8c09c0184b00c2500611c0308c048435a82100a0fc0507c0283d57017aa00b8090568302a4f813a7809809046030220140f80a0793a03a0294c044a002a130070900384402c200035b801ada01d65006b1003198038ca00c5e0062e83ad74036aa0eb4d07da4a6cd141d68205a5d00d2a8169340d49205a45035208025a8012cc01959014a880a5340529202945014a080a4b80525a02925064910021b8010d40086600431006178030b40185900c2c006158030a40585103c2801e1381509a0784c064250161240b0900e8460542282a1100f0840584102c2002e0f8130740983605c1900a0980504a0281e0640e8031b8018da0fc6500631002d981f6ca0eb5e00dad006d581d6a400b4e005a68169340b48a05a3d0351c8168d40d4620096a004b300a4f405272029350149880a4b80525a02925064910021b8010d4008660043122c178030b401856064290121380709403846024210120f81507a0483c04c1d0160e40b070098360541a8260d009064058310241800a0980504a0281e0640e8169b0070d00386402eb603f5b801ada01c6d076348071941d8c200b6e005b6802d781f6b200b52005a88329b80b4da05a6c03534816995304c406a61055300168f40b46a0296d014b480a594052c20095a004ab00a4b80525a029250649125c1b8150da0a86c01c350161a4070d0038660543280e190190c40586102c30002178010b400856004292281380309401846064210120f807074038360241900a0980504a0281e0640e8261b00b0d00a86402c3003b5a803acc00c6e07635255198018c401c5e0762e806d68036b201b56075a8806d180368a05a4d035248169140d4821096a014b300a5340529202945014a080a4b80525a0292506c910021b8210d48f06600431006178030b40185600c2900e1381509a0384c05c250161240b0900b8460542282a110070840584101c200120f807074038360241900a0980504a0281e06c0e8169b00d4c008968014b200a550150d80586805432016180010b88e0540762e807168038ac01c55005b703ada9266cc00b6200daf03ad740369c01b4d02d1e81a8e40b46a06a31084b500a598032b2029510149e83a4e805272089380149b00a4d405268029310149700a4b40524a0d922004370421a91a0cc0086200c2f006168030ac018520242700e1280708c048420241f02a0f4090780e83a02c1c8160e01d06c0a8350541a0120c80b062048300141300a0940503c0d81d0062f80316c018ae00c53005af802d6c016ae00b53085a7806d2c0368e10b430052f80296c014ae00a5302d2780692c0348e0aa4302d1f82a8ec0b46e0aa33004af802578012ba0095b004ab822554012a600952044a7842538032960194702ca18225081127e0593b0449d0224dc1326c059330149380a4980524a008570042b00a1541109e0184b00c2382210c1107e0883b0441b8220cc1105e0682e044168020ac0b04e088250441181a0880103e0081d0440d81a0680102e008160040a8020500102600c5f0062d80315c018a600b5f005ad802d5c016a610b4f00da5806d1c2168600a5f0052d80295c014a605a4f00d2580691c0b48605a3f02d1d8168dc0b4660095f004ad80255c012a60294f00ca580651c052860293f0149d80a4dc052660292f0049580a49c05246008570042b0161540b09e0784e00c258061280308e0184602c218161080b07e0483e02c1d80e0e80b06e0383602c198120c80b04e0582602c1280a07c0503c0581d05db600eda0156c803b60026280329b0094d00aa64025300029711c4a8088280141200317c0b8bc00c5d00daf806d74156b607b5900dab806d54156a607b51005a7802d2c0168e00b430552f80e974154b604a590552b80e954154a604a510052780292c0148e00a434791f8068ec0346e8d233004af802574012b600959014ab80a554012a600951004a7802534012960094702ca280250c0b27e0193b00c9b82a4cc0b25e0a92b02c9382a48c010be0085d0142d80a164010ae00855004298021440109e0084b0142480211c01086008410141f8060ec0306e028330141780a0ac0504e028230140f80206c0502e0281303d260129201348804a4000e3601f180216d803b6801db201ed800b2d80a9600062f80716c038ae00c53005af802d780f6b607b5a03dab842d58016a600b5200da7806d380b69a00a5f4592da2895c014a601a4f00d2580691c0348607a3f01d1e81e8ec0947207a3701d1a81e8cc094620095f054ad81655c012a60194f02ca680652c0328e0194500ca180a4fc0527a0193b00c9c8064dc0326a0193300c988164bc15256059270549180217c050b61085a0142b80a158010a60184f00c258061240308e01843014208060fc0307a0183b00c1c8060dc0306a028330141880a0bc05056028270141180a07c0503c0181b0140b80a04c1502400c5f00e2d81f168038ae01c5600629802d7c196b60cb57005a9806d3c0369601b4700da180297c0b4b605a570052980693c0349601a4900d2380690c0b48205a3f02d1d8168dc0b4660095f014ad822568052ae02956004a980653c032960194700ca180a4fc05276029370149980a4bc0525c0192b0149380a48c0b2440085f0042f01616c0b0b4058570642b00214c010a40184f00c270161340b07e0483e02c1d80e0e80b06e0383602c198120c80b04e0582602c1280a07c0503c0581d0262f003174036ba07b5900daa81ed44014ba04a590052a8029440949200a4102cae80e5640b2aa0395102496816494050ba028590142a80a1440109a028450062f82f16c038ae00c53005af812d6c096ae00b53025a7806d2c0368e04b430052f802978094b604a5a0252ba1c958014a600a520252781e9380349601a4a00d238069180948604a420251f8128f80947a0095f054ad81655c012a60594f00ca580651c152860493f0249e8124ec0926e059350149980a4bc0525a0492b01c9480a49c0524a029230149080217c050b6028570042980a13c03096018470142180a0fc05076028390141b80a0cc050620282f0141680a0ac05052028270141280a08c050420281f0140d80a05c0502600c5f04e2d80715c018a600b5f01dad80ed5c016a603b4f00da5806d1c0768600a5f02d2d81695c014a605a4f00d2580691c0b48603a3f01d1d80a8dc074660095f014ad822568052ae02956004a980a53c0329601947014a180a4fc05276029370149980a4bc05256029270149180217c010bc0385b01c2d00e15c130ac008530042900e13c0f09c0184b00c2500611c0308c0384301c2100e0dc0706c0383501c138160980704a0281f0140f00e074018be09c5b00e2b80314c016be00b5e01dad826d68076ae03b56005a9802d480769e03b4e00da5806d280368e01b4601da181ed08014be03a5b01d2b80294c0749e01a4b00d2380e90c0747e03a3e01d1e80257c132b605957004a981653c0329601947054a180a4fc0527a0293b0149c80a4dc0526a039330249880e4bc0b25a0292b01c9380e494072460085f0142d826168050ae028560042980a13c03096018470142180a0fc0507a0283b0141c80a0dc0506a028330141880a0bc05056028290141380a08c050420281f0140d80a05c0502600c5f05e2d80715c018a600b5f025ad812d5c016a604b4f00da5806d1c0968600a5f02d2d81695c014a605a4f00d2580691c0b48602a3f0251d8128dc094660095f014ad80a55c012a60294f00ca580651c052860293f0149d80a4dc052660292f0149580a49c052460085f0042f01216c090b4048570642b00214c010a40484f03c2700612c030940184700c2301210c090840483f0241f0120f40904e058260241280a07c0503c0481d0062fa6916c038ae00c53005afa64d6d2c6ae00b534a1a7806d2c0368e923430052f82a96c0b4ae00a5302d2780692c0348e0aa4302d1f82a8ec0b46e0aa33004af80a56d222b402957014ab00254c0529e0194b00ca380a50c0527e0293b0149b80a4cc0525e0292e0149680a49c0524a029230109100217c010bc0585b4802d02a15d180ac008530042902a13d1209c0184b00c2500611c0308c058434402102a0fd0c07c0583b4281d02a0dd0806c058334181900a09c0504c028250140f80a0780403a0785c00c2a20413007090038440342002e0f00706800d6e006b680759401ac400c6600e32803178018ba0eb5d00daa83ad341f69280345075a0832974034aa05a4d035248169140d4820195e00cac806548052a263150014a680a5240528a02941014968324a80524c02925004370021a8010cc0086200c2f0361740f0b80185a00c2b006154030a80185203c270361340f0980d84a0342481a1201d08c0d84508c2201e1080d0820684005c1f0260e81306c0b8320141700a0b40503c0c81d 18 262143 7 127 11 2047 21 2097151
def cc_19_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x801140002000100007e833e819cc50d2285f14267252c0e910a4880240091e048a8937db1be00d7106b80314915e585aaa2a06150009a1c4a062108104087e0836120036 0x4c5e00c5d00b5d01b5900b5500b5100b4d01b4901b4500b4100a5d04a5900a5500a5100a4d04a4904a4500a410595d0695905955069510094dc0149bf145009410085d0285900855008510084d02849028450084101b5c07b50bb25c04a500285c088500794c009440493c00934088180081400b4f01b4b01b4701b4300a4f04a4b04a4704a4301a3f01a3b01a3701a33bd14fbc14bba147b91430193f0193b01937019330492f0492b04927049230084f0284b02847028430183f0183b01837018330282f0282b02827018230281f0281b028170281300b4f01b4b01b4700b4300a4f04a4b04a4700a4301a3f01a3b01a3701a330094f0694b06947009430193f0193b01937019330492f0492b04927049230084f0284b02847008430183f0183b01837018330282f0282b02827018230281f0281b028170281300b4f01b4b01b4700b4300a4f04a4b04a4700a4301a3f01a3b01a3701a330094f0594b05947009430193f0193b01937019330492f0492b04927049230084f0284b02847008430183f0183b01837018330282f0282b02827018230281f0281b028170281300c5f01c5b01c5700c5300b5f04b5b04b5700b5301b4f01b4b01b4701b4300a5fc525bc125700a5301a4f01a4b01a4701a4304a3f04a3b04a3704a330095f0295b02957009530194f0194b01947019430293f0293b02937019330292f0292b02927029230085f0085e0485d0085c0485b0485a04857be05604855b805400853008520184f0184e0484d0483f0483e0483d0482f0682e0482db702c0482b0482a048270582604825b602404823048220281f0281e0481d04b600896004868048600085cb10540582403b6c04b600296c089600086c0086805864008600085cb005404c5004a5000c5004a50b226c06a60b12540096c0096805964009600095cb01540ab6ab436601b5a01b5604b4e04b4200a6e0aa6ab326600a620ba5e01a5a01a560aa5202a4e02a4a03a4602a4204a3e04a3d0295e089520294d0494a029460294502939029310292d0292902925029210086e0486aaf066008620b85e0185a01856048520284e0284d0483a04839048380a8360483204831048300a82604825058240281e0481dad26c06a601296c0396803964069600293c0393406c5e00c5d01b5d01b5504a5904a51ab15e0695d0094e0694900942009410292a0392602859028510283e0d83206c5e00c5d01b5d07b5901b5507b5103a5d04a5903a5504a510095d04959009550095106949009410285d0285902855028510283e0d83200c5f0dc5b01c5700c5300b5f04b5bac35700b530bb4f01b4b01b4704b4300a5f06a5b06a5a06a57aa25600a5306a4f01a4b01a4a01a4701a4606a4304a3f04a3e02a3b06a3704a3304a320095f0095e0695b0695a06957a915600953009520694f0794e0194b0194a019470194606943069420293f0293e0293b0293a069370393602933029320492f0492e0492d0085f0285b02857008530284f0284e0184b01847028430d8420283f0283b02837028330282f0282b028290282702823028210281f0281d0281b02819028170281502813028110086ca20640682c00828008240082001c6c0ec6003b6c02b600296c03960a606c0683c048280482004b6000a600896004868048600085ca10540682c0095c04c500095000a6c06a6800a6400a60a225800a500596c0a960a115400b6ea736aa536600b620bb5e01b5a01b560bb5202b4e03b4a02b4602b42a426aa326601a5a01a5604a4e04a4204a3e04a3d0295e089520294d0494a02946029450293d02939029350293102929029210086e0486aa0066008620b85e0185a01856048520284e0284d0a83e0483d0683c0a82e0482a04829048280482204821048200281e0481d 17 131071 7 127 11 2047 20 1048575
def cc_19_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xa60ca581a501a500a481a480969c9601908b90808e058c04868b8582858083848282818280036ea34357400640003b0a11d30d880d800c030b02040e03810007 0x6a68e0264da2540596c0095c04954df14c019440493c00934088180081404b5c0285c0092406c5e04c5906c5204c5104c5001b5d01b55dd25e04a59dc25204a5104a500095e0095ddb14e06949da142069410992a099260285e02859d9052028510283ecf0320982a0282604c5007c6801c6401c540db6c05b680db6405b6000b5cd73540596c0696005b5002a500195003850ce03004c5004a5006940cd03001c6c07c6005a6c06a60d516c06968d4164069600095cd3154cc04001b540bb4404c5004a50d005c0982402a400194004a400693006a50ce154cd14404c5e00c5d01b5dd135a01b5601b5501b5400b4d00b4a00b4601b4501b4402a5900a5104a4900a4101a3904a3106959069510094dcf14501939cc1310885d088550084d088450183e0283d0882d0382a03826088250982400c5f04c5e00c5d01b5f01b5de935b07b5901b5701b55e835307b5100b4f00b4d00b4b00b4701b4500b4300a5f00a5d02a5b02a5900a5700a5500a5300a5100a4f00a4b04a4900a4700a4300a4109a3f01a3b01a3704a33e715f0595de515b06959e315705955de153069510094f0094d0094b00947d814500943d613f0193b01937d21330492f0992b09927049230085f0085d0285b02859008570085500853008510084f0084b028490084700843008410283f0283e0183b0183702833cb0320282f0282b0982a0282702826008230281f0281b02817028130795c019540794c069480b9440694007c6801c640bb6c05b6805b6407b60c826c04a600286c0886000c5f01c5b07c5a01c5701c5600c5300b5f00b5e07b5b07b5a07b570bb5600b5300b5201b4f01b4e04b4d00a5f04a5b0ba5700a5301a4f01a4b01a4901a4701a4304a4101a3f01a3d01a3b01a3901a3701a3502a3302a310095fc915bc7157009530194f0794d0194b0194701945019430793f0593d0793b06939079370593507933069310492f0b92b0b927049230085f0285b02857008530184f0184b018490184701843028410183f0183d0183b01839018370183502833028310282f0282b02827018230281f0281b02817028130086cc00640683c058340682c048280c82404820bb054c40440582400c500095001c6c07c60c336c04b600296c08960c206c0486805864048600085cbf0540682c058240495c04c5001b5c07b50bb25c04a500285c08850 16 65535 7 127 11 2047 20 1048575
def cc_19_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x9290c22e5f538e23163daae07d6810b38159412c805571aaa035500290312f32812d2be98d514640c2d89091b83e14190c0986048081c100c04010a00800040000040000 0x2a9340349401a4600d22802579fe2b4d4156004a9006538032940194600ca100a4f80727402936014990064b8092540192600c91006138030920184201420bc41000507a0b83a0141b00a0d40503a028190140a80a044156ba01b5a00dab006d54014dc0aa6a80133002988034bc0aa5d0252700e9280748c04a4200d1f0068f4032bc0195900ca900a545e02a00294d05ca500a5180528a0292d0149480a494052420086e05c35348198010c40185e00c2d006158030a40284e0142681a0f80b074058360341901a0b81505a0682c054150120a4090500a82605c12bf80900d044048210241000a0781703a09a5a04d2b00e8f8074640095e04cad026558012a40794e00ca50065180f2840293e0149d00a4d8052640292e0249500a498052440284e05c2100e0e80506c0281d0140c80a0540502200c6e00631026da8136cc03b4e025a680ed140768400a6e01d35026998014c40ba5e00d2d006958074a403a4601d228128f80747a0295e05ca900a5340729402946014a280a4b40525202925014908021b8090d4098660043102e178030b4018560242900a1380509a0283e0241d0160d8090640382602412bf00900503c0381d006370271a8078cc00c6201e2f007168038ac0bc52025b500ed98076bc04b5201da700ed34134d409a6601d270129340747c03a3901d190128c4094600295e05ca900a5340529202945014a080a4f407274029360149a80a4d0010dc0486a04c33002188170bc0185a00c2b0121480709c0484d0542600a0f80507a0682e0241500a098090440281e01c0e803158038aa04b49025a082a9240f4820095d03caa80a5340128a0793d01c9d00e4d80f26a099340042d0021580f09a0784a03c23022114230880283e0141e8360b8110440381d00c0d0060580302a0181400d2c01e94013288018540341e01a0b0090400181401ca600e971a008801b5c00e3601f181ee6d804b607b0b601e58013268f506c0243033c150030880d82c00c0a012d419c0a8cd044790a53385180527c0293200c970064880f07a0783503c1681e0940f03a0781503d2d3cc9580949c04a4200d1f0068f40f29a0794503c9e81e4d40525a029250442d3301580509c0284d0341f01a0c80f05a0782a03c13022095e20480181a00c0b002d3c0369609b4a00da3806d180168600a4f01d2580e91c0148601a3f00d1d8068e40346e01a330151880253c1329609947004a18064fc032760193700c9980e4bc072560392701c9180213c090960884a04423826118010860183f00c1d8060dc030660382f01c170220b41103e0481b0440b81204c018be01c5b7ca2d00715c038ac00c53005af812d6c176ae00b5300da7806d2c0369201b4700da1812d04014bef825b7a12b80294c0349e01a4b00d2480691c03486f02410251f82e8ec1746e04a33004af81e56c112ae0095300ca78065380529a0493f0449e81e4ec072740893701c9b0224d5de268019330449781e4ac1124e079230042f81216c110b4088576582b00214c0309e0884d00c258061280308e0184600c22806110030860283f0141f00a0f41105e0d82e0241582209c090460882203c0f80e074030360181a00c0b8060580302a0181400c0980317c018b600c5700629802d7c016b600b57005a9812d3c0369601b47025a180297c014b600a570052982e93c0349601a4705d218128fc0947604a370251980257c012b600957004a980a53c0529c0194b00ca380a50c112840293f0149d8124e80526e029360049980a4bc05256029270149180215c010ac048550242781e138030960184a00c2380611809086048420241f8120f80907a0482f034170120ac090540482702c1301208c090440281f0140f012074010b8048580042a0021416405805824026b0012d80112c0048680243000217162058a102404c0e0135b801ada01c6d05e34807194178c200c5d00e2a802db4056d200b65005b0812d64016a2ec26d05534a94994154c200a5d7592a8025b4052d200965004b080a564012a20294e044a100a4f409274029360149a8021b8010da0086c0042f002168090b20485800429002144010a00b84e00c25006118090840283e0141eabc0b809054a00260241100a0780903a0981c00e3601f180036c80bb546882001f1a0038c801c5400db6002d70036a806c6c0262c003141cc2d0059646d8aa384511cc4d806a6002cb22c05500b2b8e2150036b62891b0036d8e436004d3600a9800b2b8e015001436022181c46a0e115c 17 131071 7 127 11 2047 21 2097151
def cc_19_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xd1045e34ea89348189067be145a596d28067442b905560c93af49809d4f0e30e718034c819620c90463822fc417414b50a4f9627c01301c50902408031e0180001160001 0xe3601f180216d805b6802db201ed80074d80ba600062f80716c038ae00c53005af802d780f6b607b5a03dab842d58016a600b5200da7806d380769a00a5f04d2d80e95c014a601a4f01d2680692c0348e01a4500d2180a8fc0547a01a3b00d1c8068dc0346a01a3300d1880257e3e2b71e157004a980653c032960194700ca181e4fc0b27a0793b0349c81e4dc0b26a079330349882e4bc072560392705c9180217c050b61085a0142b80a158010a60184f00c258061240308e01843014208060fc0307a0183b00c1c8060dc0306a028330141880a0bc0505c0182b0141380a08c170440281f0140d80a05c0502600c5f00e2d81f168038ae01c5600629802d7c076b603b57005a9806d3c0369601b4900da3806d0c0768200a5f04d2d82695c014a601a4f00d2580691c0348603a3f01d1d80e8dc074660095f014ad822568052ae02956004a980653c032960194700ca180a4fc0527c0193b0149b80a4cc072640292f0149580a49c052460085f0042f00e16c070b40385704c2b00214c010a40184f00c2700e1340706e0383601c1a80e0bc0d05c0382b01c1500e09c0b04c0382301c1100a07c0503c0381d0362f003174036ba07b5900daa81ed44074ba04a5901d2a812944012ba03959004aa8025440d2920094101c9500e498050ba028590142a80a1440109a028450062f83716c038ae00c53005af826d6c076ae00b5301da7806d2c0368e0db430052f81a96c0d4ae00a530352780692c0348e06a430351f80e8ec0747403a3701d1b00a8cc012be0095e034ad81a5680d2af1b156004a98025480d29e0794e00ca58065280328e01946034a181a5080d27e0493e0149d80a4e80526e029360149980a4c80725e0392e01c9680217c050b6028570042980a13c03096018470142180a0fc05076028370141980a0bc05056028290141380a08c050420281f0140e80a06c05032028170140a80a04c0502200c5f0662d80715c018a600b5f04dad80ed5c016a603b4f00da5806d1c1f68600a5f0052f01696c194b405a5702d2b00294c014a405a4f02d2700692c0349401a4700d2301690c0f48402a3f0151f00a8ec0547402a370151b0168cc094640095f02cad81655c012a60594f00ca580651c0b2860293f01c9d80e4e80726e0393602c9980e4bc0725c0392d0042f80a16c190b4028570142b00214c0509e0184b00c2380a10c0507e0283b0141b80a0cc0505e0282d0141580a0a40504e028250141180a0840503e0281b0140c80a05c05026028110062fcb916c038ae00c53005af826d6c076ae00b5301da7806d2c0368e0fb430052fcb496e544ae00a539412780692c0348f2624307d1f80e8ec0746e0fa33004af80a56e4a2b402957014ab00254c0529e0194b00ca380a50c0527e0293e0149e80a4dc0526a029334e89900a4bc05256029270149180217c010bc0385b9202d02615e400ac008530042903e13e3a09c0184b00c2500611c0308c038438e02100a0dc0506c0283507c17c680b8070568502a07c13c6409807046110220140f80a0793a03a0785c00c2a45c1300909005844024200360b00b04800d6e006b680759401ac400c6600e32803178018ba09b5d00daa80ed340969203b45025a083a974034aa0ea4d05524c58914154820195e00cac806548052a2f9150014a680a5240528a029410149e8264e80526c02935004370021a8010cc0086200c2f02e1740f0b80185a00c2b006154030a80185203c2702e1340f0980b84a024248121201d08c0b84508c2201e10809082048400141f00a0f41b05c0b82a0641302e0880503c0981d02c360121a0250c8048605681601609007adc00d6d00e3680f1a4038ca0bc61005b7002db4016bc03b59005a9002d46284da03a6901d3282a9840947a03a35014b680a5a4052ca00961014a702e5080527a0393a0149b00a4d4070dc0486d09436002178010b4008560042902e13803094018460242100a0f80507aac02e02415032098090440281e01c0e81a0b0016dc00b6d055b2802d881369409b460053302a9941d4bc01a5a00d2b02a9480949c03a4a01d230129080147c00a3d014af3e05480529a0994a014a300a5140525a029290149280a484010dc0086a00433002189920bc0185a00c2b3141480509c0284d0341f02a0f40d0780583a02c1b2900d419068068320341702a0b40d0580a82a024148120a01504d120250641201a08809042048200140f026074098d80296c860b00161a00b0c8dd05402c1200a5380529a0294501ca100a4f9ee2640085a0042b00e11a1e08ac803e618190160a80b04c0281e01c0e80edb0052d90b16002434016191b80a80283402c12016090070280283402c0a430db2166c00296c02c34016191b20a80582402c0a0135b00d8b800c50004ae002540056d802b60014b600e5800b0c800c5d0062c803154018a201b5d03dac806d540f6a202a5d0152c80e954054a20095d024ac802554012a20285d0142c80a154050a20283e7a8192981b0010b806854830260061100d05800824056b70035b4038da0ec6900e3283b186206dc03b6d871b6012da4076cb0d362025b0812d80014dc00a6d0052f02a964014a400a5104d1d0268d8052dc0296d014b600a5a4052cb0a162014b08225800529cf41420149e8264e80526c02935848374201b60e0d80586a024348121a00b0cca506502c32414188090c2048600042f002174010b80085a0042b3ac155b00a800852638270061280308cc10420141f00a0f40d05cb402d550160160a80b04ca302502c1201a0880503c0981d064360121a01b0c8048600042e35c1500f09801844076b5007598018dc0ec6a81a33003188038bc0ac5d01da6812d240768a04b4100d2d006964034ac0aa5100d23006914032bc01952014a680a5240528a029410149e82e4e80526c029350043702e1a9ac0cc0086200c2f02e1740f0b80185a00c2b006154030a80185202c2702e1340b0980b84a024248121201b08c0b84506c2201610809082048400141f00a0f40d05c0582a02c1301a0880503c0b81d01db6012d80052d808960798a04041b0090d0d406402430002171a60a8f2040 17 131071 7 127 11 2047 21 2097151
def cc_19_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xeec37622bb003d683e6c9736039709c50de1826e84b29977e2db98b5078e2dad138679e035ee1ac06d5815bde2d6113370940b3b1e1432c60822e0416c08a620049e0004 0x7a5c0065500892801a0f00782801e08007c5001e9000ba3000655008940016120078404e00f13603401a0b00095c01f140009500060d000c6401f16000a6c01a9a000a640029813c25800294002a400165b00a9604ec55007940002190088580061100182002204007b400124c0049200220c002a504e492004a400128f00aa3800e8d004a3001e5413814402a4e0059340060800881001e8c00793002a4800184400b14007b5000a94004a4c00e92003a4402a90003a3802e8c0079500165300a9404d84d001854006100088300060800881001f5a801d6600716407c51002db94836a514d9800b62006d7801b5a006d6401b58006d5801b5200ad4402b5002ed394434a504d180bb425009a93f26600697801a5900694807a5101e9413e24a4f491807a3e01e8f40896a00a5980295d006568019560065540195400a5380894200a4f80293d00a4f0019390064d4019320064c40193000a4b802929022488029210224800086e01e1a93a0660021880185e00a1753704e01e1293504601e1080a83e01e0f40683c02a0b80582a01e0a40582801e0880782101e0800181e00607400b4f032d2c0cb47002d0c00a4f01692c05a4700290c05a3f0168ec05a370168cc0094f01a52c0794a01e51c0c94600250c0793f01a4ec0793701a4cc0592f0164b80792d00213c0284b0321280284700a1180084300a0fc0283b00a0dc0283300a0bc0282e0060ac0182700608c0182200a07c0281b00605c0281303316801c5603296805a5600692402a410128f804a3202a5680c956006538019420164d8059350164b80a92d0321680285600a0b80182200a0640281100317c01c5b03316801c5700715800c53002d7c0cb5b032d5c00b53006d3c01b4b006d1c01b4300297c00a5e01696c0ca5a01695c05a5600294c00a5200693c01a4e00692c01a4a00692401a4700691801a4300690802a4100a90005a3f0128f805a3b00e8e805a3700e8d805a330128c80095f01656c0c95a01655c0595600254c0194f0065380194b0065240194700650c01942016505331400164fc0593b4c84e8059370164d8059330164bc0592e0164b40085f00a16c0c85a00a15c0285600214c0184f00612c0184700610c0283f00a0ec0283700a0cc0282f00a0b80282d0060ac0182900609c0182500608c018220060840182000a07c0281e00a06c0281900605c028130160480281116404000c5f00716e7145a00715c01c5600314c00b5f9b4d6e62357002d4c01b4f006d2c01b49006d1c01b4397cd0400a5f96896e4925700294c01a4f00692c01a4900691c01a438fc9063523f8a88ee112377d88cc0095f00a56de915a00a55c0295600254c0194f00a5340194b00652801947006518019450065100293f00a4f80293b00a4dc029333b84c80292f00a4b80292b00a49c029231604880085f0021780785b774169d8057648158008530021480184f0061380284d6240fd7903e01e0ed1c03a5b00dd6903601e0ccb50325640bd4902e01e0ac8802a4d009d3102601e08c1f02200607c0181e0060740294c0225000f84c00e1200584400e10000d6e0035b401d6500358800c6600719400c5e00317403b5d006d5403b4d012d2403b45012d040ea5d0069540ea4d02a9252f24502a9040096a0025980195900a5440294d00a5240294500a5040293e00a4f4029350264c80086e0021a8008660021880185e00616801859006160018560061480385101e1400784e0261340784c0261280384900e1200e8460261140f84401e1080384100e1000283600a0d40d82e0260a80c8260260880281e02607400b6e002db40ab65002d8803b4a00ed1800a6602a9940ea5e00696801a5602a94804a4e00e92803a4601290800a3e0028f40096a0025980294e00a534029450265080292d00a4a40292500a4840086e0021a8008660021891f05e006168018560261480284600a1140683e0160e80583601a0c80682e0260b40682c0260a80382900e0a00a8260260940c82401a0880382100e0800281e02607403b6c0161a00586400f5b00ad6e0035b401c6d03b1a401c6503b18409b6e00edb403b6c012da403b654b0d8804b6103ed8000a6e0029b400a5e02a96400a5200294403a3a00e8d80296d00a5a40296500a5840095a0025580293e00a4f4029350264c92b06e0261b40f86c0161a80386900e1a005866026194058640261880386100e1800085e002168008560021491e04e006128018460261080283600a0d40682e0160a80582601a0880281e0260740c86c00e1a00d86400e1800ed6a00759800c6e03b1a92946600318801c5e02b17403b4d012d2403b45012d0401a5a00696401a5602a94401a460069141096a00a5980294d00a5240294500a5040293e00a4f40293502e4c80086e0421a9230660021880185e006168018560061480584e03a1340584c0361280384900e1200d84603e1140d8440161080384100e1000283600a0d40682e0160a80582601a0880281e02e07403b6c012d800896800a5900295403e1b00386803e190038600021712205402ad7401b5a006d5801b550029b80aa6a49c99800a620069780aa5d01293803a4a00e91804a420068f801a3d0425a8029660065640295100a5380294d00a5140b94200a4b40a92a00a4a40892800a4980292500a490029210021b81086a484198008620061780185a0061580185200a1180284501a0f80583a0160d80683201a0b80a82d01a0b00a82a00e0a40382802a0980f82503e0900682200e0840382000a0780b81d00317c00c5b00315c00c53002d7c00b5b002d5c00b5300ed3c01b4b006d1c09b4300297c00a5b00295c00a5304293c01a4b00691c10a430268fc03a3b00e8dc09a3300257c0095e0025740095b00255c0895500254c0095202253c1094e00652c0194700e50c0894200a4dc0293600a4d40892f00e4ac0892a02249c0c92600e48c008570021580285502213c0184b00611c088430220fc0483e0220f40083b00e0dc088350220cc048320220bc0882b02209c0882300207c0081d02206c0481a00205c008160020540081400204c00c5f00316c00c5700314c00b5f002d6c00b57002d4c03b4f006d2c01b4700ed0c00a5f00296c00a5700294c10a4f00692c01a4704290c03a3f00e8ec03a3700e8cc0095f00256c0095700254c0294f00652c0194700a50c0293f0024ec0293700a4cc0292f00a4ac0292700a48c008570021580385500e13c0784e00612c0184a00611c0184600e10c0384200e0dc0383600e0d40382f01a0b80382b00e0a8038270160980382300e0880281f00a0780381d026db005b68036d9005b6000f1400996c01a5a00f96401a5800095c4885500881800a05000c5f00f17800c5d006d7c01b5d026d6c07b59006d5c01b55026d4c07b51002d3c00b4b002d1c00b4300297c00a5d00296c00a5900a95c02a5500294c00a5100293c00a4d00292c00a4700e91400a4300e8fc01a3b0068dc09a3302657c0595d02656c0695902655c0595502654c0695100253c0094b00251c0094348c4fc0193b0064dd211330264bc0392b00e49c0992300217c0085d00a16c0285900215c0085500214c0085100213c0084b00a1240084700210c0084100a0fc0183b0060dc0283300a0bc0082b00a09c0282300a07c0281b00a05c0281301e5300694803251006940 17 131071 7 127 11 2047 22 4194303
def cc_19_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xa3009e899e809c84960d70cb70806c096b81650d650065005d105d005b835b015a815a015093500145161bd3160b1581158011880c0b0b810b80078804860009 0x2c048806a38af91a012532bc2880493c01c9c5084d00926007b40035180124801106002c5003da85709300d4815b23405ca600e520072880494005c9e00e4d0030800883003eb5007598038b207c51055b55a0d98036bc01b5900da901ad440f6a00ab4ab39a30029b8154d56626600531006978034b401a5900d2c006958034a402a510152802e93815495652460552101e8f80f47a0896a014b300a574032b40195600caa8065500529c0894200c9f00a4e40d26402931044980064b80325a0192c00c9480a494032440192100c900021b80f0d56106600431006178050bb5d04e03c255681180f0840783a03c1c81e0e01506c0683203c1881a0c01504c0782502c120060780303b4f2440351c5608d009298039440249e01a4e01326804930034ac0071b00f8c006a68a81325388d2ac2d80396801cb201a5800927803934014360221800d8bc00c5d00dac806d46a84bb50255a98af01a5740129c06949004a100250407254039260142c80a1440f6a02e15c044280124800d2a00492ca89ad540d580369c01b42a792d5389580d47c06a3d034ad52c55a9a27c0693d0249701a4a409244069210249000a0e405062049500362f003174036ba01b5900daa806d44074ba04a5901d2a812944012ba06959004aa8025440d292009410349552c498050ba028590142a80a144018be01c5b00e2b80314c016bf5735baa9ab802d4c0369e01b4b00da3806d0c014be06a5b0352d01a95ea44ac00a5300d278069380349601a4700d218069080d47e06a3b0351d01a8de9846c06a33004af8025780d2b60695a034abd28558012a60095200ca7806538032960194a00ca380651803286019420349f8124f80d2760393a0349b80e4d80d266049320349781a4b80d25a0085f0142d80a15c010a60184f00c2580611c030860283f0141d80a0dc050660182f0141580a0a40504e028230141080607c0303a0181b00c0c80a05c0502a0181300c088069600f4a00195401496022480010d93c064034160020a0010480082000c9a0071b0058c14736c05db000a5b0032c001944a303601e970034a8019540449400a492720980384401c160120a0150480382000caa50d1a0018c001c58016280065500529801940a102601e940032a8089200341e01e0a00f04007c6000530022580032880586803c30002172760a80682c 16 65535 7 127 11 2047 21 2097151
def cc_19_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xf281f201f181f101e793be53b88bb801b800b408b106ac89a70ba4069f0a9e819d0394126ecb582d4d161be3178813090d8b080b080006830503008900010000 0xd2a00492c02490012543006b57f35600da7006d08094b57e256be91f0128f6f82b57b1560249f0124f40925c069290249101248409240028390141880317c038b601c5700629802d7c096b604b5a025abe18d58016a601b4f00da7006d2c0368e01b4300da100297c014bc04a5b0252d01295f0a4ac00a530052900693c0349c01a4b00d2500691c0348c01a4300d210128fc0947c04a3d004afe0c56f022ae0095300ca780652c0328e019430249f8124f40927604937bd09a8124cc0925e0492d0249581a4a40924e0592502491812484010be0285b0142b80214c0309e0184b00c2380610c0307e0283b0141c80a0dc050660283100c178060b403056018290141380a09403046018210140f80a06c0502e0281300dac01ed40032a80293c044980021b2de0c80483c0041c0020d0010600193400e3600b182ee4d80aa60014b6006580032897606c03da8006550112600484c03c1c01e0c00f8c000b60044b0006510070d0078600042e5b81500907807b5c00daa00655011270029340241e01a0e01706805830ae0160160900f6b8019540449c0121300f0700783003e2801ed001546001954044a000e1200f0800483cad8164d8090014b807c50005280060d0018c807c58005b6012da0016c800b60b79ac002d400568003a6c05d305b89500f480008640442c006110030600882003eb5007598018dd7846abaa33003188038bc01c5a00e2c807160038ac01c520162880b142e86d57336600daf006d64036a407b5103da801ed380f69a01a5903d28dc8934154934124505520dc48f6e046a0896a014b300a574032b40195600caa8065500529c0294d014a60065240328a0194200ca08065000527c029390449900a4c4112600292e044910021b80f0d56d06600431006178050ba0b84e03c268121301707c0383a03c1c80e0e00f0640783103c185680b80f0553502603c110060780303a00b4f01da580ed1c0168600a4f0252581e9280f48e09a460052180e8fc0747c07a3d004a782652c1328e0094301c9f80e4ec0726e039330249781e4ac0f24e049230042780a12c13094028470142300210c0507e0283e00c1d8060dc03066018320141780a0ac0304e028230140f80a06c0502e0281304e2d007158136b403b5600da480ad04134b409a5600d270069080747c0ba3d01c9c81a4c40724c0392504c2d00a1580507c018320141480a084018be01c5b04e2d00715c038ac00c53005af802d78076b609b5a01dab80ed58016a600b5200da7806d380369601b4a00da4806d1c0368c01b4300da100ad040568000a5f01d2d826968074ae03a560052980693c0349c01a4b00d2480691c0348601a4201d20dac9000747e03a3e01d1e80257c132b609957004a980653c032960194700ca180e4fc0b27a0393b01c9c80e4dc0726a039330349880e4bed425a0392b01c9380e494072460085f0142d826168050ae028560042980613c030960184700c2180a0fc0507c0283d00c1d8060e40306e0183500c198060c803062018300141780a0b8050560282900c1380a08c07044028217781000a07c05036028170140981f180112c00194403c3401e180010b96305402c1201f1401546001954044a001e1200f0816003cad81a016090038d807c60014b6022580032880086c00434016190010c00085cb102a0071600f8a001954014a6022502840980384801c22012102bc078038340362801ed40110a000c5003da8022142c84d806a60b192a0025b0012d005964004b0002572c42a804920 16 65535 7 127 11 2047 21 2097151
def cc_19_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e809e01978d97019485948094809401918591808f848a0b60d35c88570b52894d0b4d004b834a034589204b2000200018100d160d0008890801018d01800003 0x19e24001db668cda0076c9a2360005ae684d50094d003a64cf92a01a5a00b2c99d154cd090660490074b99b250024ac65c5532a28998140015a8012940072a19712400c280131400f6a1951240442800edb0096c005a6c035306688d3322d804968cb0b2012580012b9941540062f81f178018ba00b5f005ae806d6c036b200b57005aa802d4c016a200b4f005a5806d240168e00b43005a0f5c97c074bbd525b0252cf4895c074abcb2530252880293c0149a00a4b00523f0c9140148601a3f00d1d8068dc03467c215f02caef0056c0d2b3bd15702caaed854c0d2a20094f004a680252c0128fae145004a18064fc032760193700c99ea44bf482579c127c989180217c010ba0185b00c2c80215c010aa008530042880213c01096028490042380210c010820183f00c1d8060dc010660282f0141580a09c050460281f0140d80a05c0502607c60044b00065100f0d0078600042e6301500706801c6c03e3000a5b0112c001944004360021a0070c8008600042e62c1500f8a00aa3000caa0225000f0900784001c1a5800b27004801c5803e280065500529808940a10260161200708806840af816016090098a007b50044280031400f6a008850c69b6012d83186a800a6c0053400e990014c000a5cc592a01f5a803acc0bc6ac8a33007178038b201c520262881f140016dc0bb6ac81b3002d88036bc01b5a00dac806d60036ac01b52015a880ad400f69c07b4d00d2c81e9441749b8f24505d1e82a8e71c46a0aa31044b500a598052ba0195a00cab006554032a80194e014a4812508052820894000c9f0064f403278019390149a8064c8032620193001497022488010dc0786ac5033002188030bc0285d03c2501e1240f0900b8460242101e104090800b83603c1a80e0d2ba05c0782a9b81301e0880303c0181d0262f003174036b201b51c412f0129740149c04a49005210029070e2bb7f15502496816494050b2028510262f003174036ba01b5900daa806d44014ba04a590052a8029440949200a4102cae81a5640b2aa0695102496df8494050ba028590142a80a146f848806a3802d1a012533082880493c0349c0324d00926004a4800e3601f180096d17f364c11360129a00b4c804a60bd89a01a4a00b2480286c0443001ed41884b808850 16 65535 7 127 11 2047 21 2097151
def cc_19_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xd82c4ac21c20bc3bc0ba1b439cc9829809809809619609226196005e15c15a13cf3c03a138136118f180088023020001 0xb2b9bc150036b64f11b0036d802b60df9366f89800b2b9ba1500143600618330249bc250dd8ae6e04933028006958dc0aa6c85100d4d1ba264d892a0165b0012b80795403ca600251372279b71340440c002050050b9b0050d9092006d73606a006c5e03e2c81b1480f8a206c5000daf006d676a6a401b5103da86d0977424aa0095e004aeecc5380d293b1142034a0ea04ab3a24c0285e0142cebc148050a2088500252400e570098a004b6801db26b4d53584d804a68d5932012980014b9aa25403d260069100b2d8069600441400a0900929003a5c01e2800edb0096c006a6802d326a09534e2d803968d30b200e580012b9a515403ca60065101103002814d01aa01e9500148803a34cf0aa66c4c0092480082403e2801ed40110a1a0240 12 4095 5 31 11 2047 21 2097151
def cc_19_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x840563c15e0b5989540b4f892a4b270626812484248023821e8a1e801e011c831c801c011a83148c138213801380130113001300120205990286020100040000 0x1e13440241601e0a3be048048200062f80316c018ae00c53005af802d6c016ae00b5300da7806d2c0368e01b430052f80296c014ae00a5300d2780692c0348e01a43f391ff948efc446fde233004af80256c012ae0095300ca780652c0328e009430149f80a4ec0526e029330149780a4ac0524e029230042b8021580f0aa0184f00c2701e1340f07e0483e03c1d80e0e80f06e0383603c198120c80f05e0682e03c158160a80f04e0582603c1181a0880503e0281e03c0e81f160018a808958004aa006510010b8048580042a0021431a0780383403eb001f180112c00194403c3401e180010b98c03cb701a01f160018a808958004aa006510010b8068580042a002142c80580582403eb001f180112c00194403c3401e180010b96302c9d81201f5b801ada00c6d016350071a4058d000c6600632803190018c200c5a00e2c81f160018ac00c51ee1b682eda6ea6ca0bb61005aef6cd540369207b41ed13682a9a68a4ca0aa610052ef649540349207a41004b68065a8032d201968004b3002594012c800961004ad00a564112b000956004a880a534032940194600ca28065100527c0893201497022488010dc0086d00436002178010b40785903c2c002148010a20085000c2700a1371407c0783ab681b01e0cac205c0782a9d01301e0880303c0181d0263601f160018a1d626801d32724953a2489d636c025b000e993164a803a5ce81280135b2de8d801b6c015b000e9739e4a1d416ce98b000a1b0030c198124e892e7405439a249981400252c7349539048804b68e79b271cd50074d800a5c03d2a01e93001489ce128e60920220a0010480285ce2828720490036b9c53500262f01f164098a407c5102628006d78036b3ca35200da881ed40014bc00a5de49270129278e48404a41e30aee845575a25b9f1250142f00a167880a4028510442801b1b00f8b000c50e08b4016593662a9bb144e093601a9800b2c962154 16 65535 7 127 11 2047 21 2097151
def cc_19_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc81bc80bc80bc01b195b180b1019930744a649f551f5500508950804c094b02448d4303428141033c8911d611800c8a0c80078a07010700018b008200800001 0xa090018347fcd2801b460068e5fe2317e4529971460064e4029317f44b9fc1227b01280284600a0f40183a0060d8018350060d00282e7ec0880281e006049f923480116801c56006d2404b4100692406a4102a8f40aa3a02e8d80aa357e88d00095e7e0569961560025480194e006528019490065180194200a504029400124f80393a00e4d80493200e4b80592a016498039227ac1680285600a1340184a006118018450061100283e0120c80282e01a0880281e00a0740181900605401812006044018108415a801d6600716404c51006d6406b5102ad340ab4a02ed180ab4581cd1000a6e02a9aa0326600298801a5e00696801a5900696001a5600694804a5101e9400ba4e02a9340aa3e02a8f5ea16a00a5980295d006568019560065540195400a5380494200a4f80693200a4b80292d00a4b00292900a4940492200a484089200021b9de06a64c198008620061780285d0121380384a00e1180484201a0f80583a0160d8068320120b80a82d0120b00a82a01e0a40782802a09a010257dc0900482201e084048200060780181d002d6800b56006d3801b4d02a8e407a31002558029550125380494201e4f40793a01e4d80893504a4d00d92e0224880085d01e1540784d00e1280384601e1140984400a0f40383a00a0d80283500a0d00181d00205400a5a0029580fa4e01e90801a3e0068f40095600a5540b94e0225080693e01a4c80792d01e4a807926022494129240021740785501e0f40583a0160d8078350320d00282d0160a80282600a094028240060740081501ed7001b540065500893804a4d00984401e0e1f303400205007a5c006950019540224a0129240320d0078287c40900081400e110058247bd1a000c6000716007c507b48c00195404a5300894000e1200384400e0d005824002050019447b0090008140060d1ec23400a500018447b4d1001a5801e940019540124b00492001e0a1eb02400205000c5f00316c00c5a00315c00c5600314c00b5f002d6c00b57002d4c01b4f006d2c01b49006d1c01b437d4d0400a5f00296c00a5700294c01a4f00692c01a4900691c01a437d0905f223f7c08edee2377a88cc009570025580295500653c0894d00652c0194a00651c019460065140194400250c0893f02e4f80893b0224dc089330224c80892f0364b80892b02249c089230224880085f0021780085d00216c00857022154008530021480184f0061380284d0220fc0783b0220e8088370260d8078330220bc0782b0220a8088270320980782300607c0181d00206c0081a00205c008160020540081400204c07b5c006d500893800a4d00484c00e1100483c01e0e1e80340120c007a5c0069500892800a4900683c0160d00382c01e0a1e602400e080038347911a000c607848c1e304c00e1200384401e1000483c00e0d00682c0160900482c780091e0234 16 65535 7 127 11 2047 22 4194303
def cc_19_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x818c7f057a0a770674067302730072817280720166186581618836d6320930832e842e802d032b042a022a00280413a9100710000f81088e0684020900830001 0xb60002d400ba600065121f06c0161900085c6741521503c00e0d17b02c00e0900394400a4d0059240060d0018140071621d45082c8c00394800e510039340164900185400a1300181401ed3003a3c0128c00493c01a4c20a12000716002c500065500194c00650003844006d700285c00290000a40002d79a335a864d5800b52006d3801b4a006d1801b4286096a1725600e8f404a3900e8d404a3185856a151560124f4069390124d4069310060f40183900a0d401831824482082300021b2130645081300483c00e0d00682c0120922956a00759800c6e89d1aa2546600318801c5e00716801c5900716001c5600714a2445101f1422336a884d9801b5903ed440ab4e02ad362026a87899801a5902a9440ba4e02e9340ba3e02a8e40ba3202a8c6072307b85a80296600a5740195a006558019550065500294e00a5340294c00a52402945870508029410225000293e02e4c80292e0364880086e7881a99c0660021880185e00a1761b04e8681361404c00e1280784900e12003846504114038448481080784101e1000483e63c0f57a03c00e0e8038365c00d4038340120c80682e59c0b54c02c0160a8058264f40940582401a0880181e0060760f34401296004a5000a5500292c0224800085401e0a20002400a510008447fc0900293400e110028347f8090019447f40b20d02400e4d1fb124006110018147f44b004920002172090540120b1fc02483d16801c56006d260e34102a96a0625600692404a418308f80aa3d7b45680295600a5340194a006518019450065100293e82c4c80292e0124880085e7841699a0560021480184e00a1360a03e00e0e8038368200c80482e02a0b40482c02a0a80a826808095fa0240120880181e00607401b4400a51001934814171970540021319504481449001c6c01f18001c548188d00296c022580029540065120406c01e1a19606401e1800085c6501500194400a1300482c0060720234400696002a500065500292c0064800285c0120b00181c7fc8d00284400604002834 16 65535 7 127 11 2047 22 4194303
def cc_19_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xc189c180be07b78db486b480b480b480a4a07d4f7889788075076e8d678e648664806480648054a02d4f268d25821d111b83140f0f0a0b080a81048c00880001 0x1ed7011b5400a5500893800a4d000854026110078388e40d0019448f41b003864002171ad0540120f23803401f1a001c640225a0029640065100c86c01e1a1ab06401e1800085c6a81500483c0260d002b5c006d50019540064e0019340120f23945a0071580bb5a8e0d5801b49012d0400a5e8dc969ab25600294801a4e00692801a4600690804a3e00e8e803a360128c80b93a02e4d80392d01a4a40392501a485f305a00a1580283e0120c80282d0060a4018250060863e56a0075980bc6a8f119801c5901314400b6e02edaa3b366002d8801b5e02ed7407b5c006d6801b56006d5401b54006d480ab4e02ad3401a5902a9440ba4a02a9240ba4602a9040ba368c08d5f216a00a5980295d006568019560065540195400a5380494200a4f40b93a00a4e40893800a4d80293500a4d00293100a4b80d9220021b9e706a6a4198008620061780285d0121380b84d0121300384a00e119710455a8110048420120f80b83d0120f00b83a01e0e40783802e0da3a0358d80d00483201e0c40483001a0b80582a016098068220060780181d01e97011a5400a5500892800a490008540320d0078288b8090019448cc1b005864002171a805400e0b22d02401f1a001c640225a0029640065100986c01e1a1a606401e1800085c6941500682c03209001c5801f1400aa300065500294c0225014204c00e1200384401e1000483c00e0d00682c01609002a5c006950019540064a00192400e0b22e45a0071580aa5a8b495801a4901a9040aa3d02a8d40095e8b0569a61560025480194e006528019460065080493e00e4e8039360124c80492e0164a805926012489f105a00a1580282e01a0880281d006064018150060463456a00759801c5903f1440ab6a8c8d9801b5901ad440bb4e02ad340ab4502ad0800a6e02a9aa3126600298801a5e02a97407a5c00696801a5600695401a5400694a3024602a9140aa3e02a8f5f016a00a5980295d006568019560065540195400a5380b94200a4f80693200a4b40a92a00a4a40892800a4980292500a490029210021b9e506a690198008620061780285d0121380384a00e1180484201a0f80a83d01a0f00583a0160d93e0354c80d00683200e0b80a82d00e0b00a82a01e0a40782802a09a2f0258ac0900382201e084038200060780181d8a11a000c6004716007c5083c8c00295400a530089400021500384800e110038340160900384401609228568006d6007b507bc5a00195400a4f0089307901a0008606001300384468c0f0078380260d0078305440b005824006d700185c0060d001c6c01f1800296c022580019448981b00386800e19007860002171a10545fc0f0038345400b005824006d720e24000a5721d15000a4d00385800e1500384400a0d00582402a8c001954860130038440120f00983453c0b00582401a54000b60002d400aa600065122206c00e1900085c67c1521703c00e0d14e02c0160900aa300065521604c00e1117c03c00e0d00682c03209004950 16 65535 7 127 11 2047 22 4194303
def cc_19_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xdb88db80d50dd206aacfa609a5819d119c819c019a04938d91848d098a85878687808682779e778074074ad346884601458144823e0d3e003c043b0229a30053 0x6b4801a92004a4000a5100292c0224800985400a11001c5801f1400195400a530089409741300384800e110078406100f00383401a0b00c82400696002a500065500292c0064800682c0035a800d660071665e451002db800b6d02ad9400b62006d6406b5102ad2a203460029980aa6500697801a5a00696401a5800695801a5201a94407a5002e9380aa4a9709180aa420028f800a3d0025a80096600a5740195a006558019550065500294e3e05080293e01a4c80292e00a4b40292c00a4a40292501a488029210224800086e0021a8008660021880185e00a1758304e026128098463141080683e02a0f40683c0160e8058365000d40c83401a0c80682e02a0b40682c02a0a80782901e0a00a82696c0940c82401a0880782101a0800181e00607401c6c00a5b25216000a51005868016191b505400a1100582400e93007c580071525634002256002954006510f71300021b1b406400e170078589601500385000e0e0c30305500b00582400e1300294c01314004b40938130098349591b004c60954db004b60950d500aa3800a5b00896000a4d24d06c01e1800984400a0d0019446c01500284400605001c6c9491800296c00651005868016191af0540160900181401f5b006c5c0031400095c00254001c6c00b1800196c0065800194401619003b5c93891000c5d00316400c5500314401b5d006d6401b55006d4400b4a002d1803a5d01296403a5501294401a399348c40095d01a564009550025463312a87c4980185d006164028550061440084a0021180282e3d80894606c0021700685492c0f00983401a0b00082402b5b800d6d0071b801c6d0071b001c690071965946200718407c6000316800c5695cdb40bb69894d940bb61006d26533410029b800a6d0029780aa5900294800a510069240aa418c88ea1e23600a5b80296d00a5b00296900a5965116200a584089600025680095600a5340194a006518019450065100293e3d04c80292e03648a5006e93c1b64c06c0161a8078690161a005866514194058649281880786101e1800085e0021740085c00216800856764155ae0540021480184e00a1358103e0260e8098363040c80682e5a00b55202c0160a8058264fc0940582401a0880181e00607404a5c01293004a4000a5300894000a4900c83400a0900585c00a57005a5c90c5124736c01ad824626c01a9824225403e9300296c022580029249141b0078600320d00282401314006a5090c1700c82400a5500a94401b17800c5d012d6404b51002d364234500696400a5101a92400a4100a5764115a00a5580295500a5500094d0025280094600a5140294400a4f8f313200a4b80692201e174078550021340784501e0b40582a016098078250320900181e00607400c5f92116e4445700314c00b5f01ad6c0ab57002d4c0ab4f01ad2c0ab4701ad0c00a5f01a96c07a5a01e95e4025600294c07a4f03e93806a4b01e91c06a4301e90801a3f0068f801a3d00257c0295b7d05680295700a5580095300a53c0294e00a52c0294700a50cf014200a4fc0293e00a4ec0293700a4cc0693200a4bc0292d00a4ac0792a00a49c0292600a4940292400a48c0085f01e16c0785700214c0784f01e12c0784701e10c0683f01e0f40783b0160e8078370160d8078354cc0d00283300a0bc0282d01e0ac0582a00a09c0282600a0940282400a08c0181f0060780181d 16 65535 7 127 11 2047 22 4194303
def cc_19_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xf7c3f213f3aad9a06cd0065822dd9f43d6a043502027911154f76e7b0b598500bc0d5c832473d1a128c814208a0810fb127b053c031a478d20065871e298ec0853460053 0x9fc8d00795c0065500794c0125201094401250000c5f00316c00c5a00315c00c5600314c00b5f002d7800b5b002d6800b57002d5800b53002d4801b4f006d3807b4d00297c00a5b00295c00a5300693c01a4b00691c01a4301e8fc03a3d01e8ec04a3901e8dc03a3501e8cc04a3100257c0095b00255c0095300653c0194b00651c0194301e4fc0593d01e4ec0693901e4dc0593501e4cc06931a0c4be8212ba0049e7e12300217c0085b00215c0085300213c0184b0061240184700610c028410020fc0083d0020ec008390060dc018350020cc0083100a0bc0282b00a09c0282300a07c0281b00a05c0281300317c00c5b00315c00c53002d7c00b5b002d6800b57002d5800b53012d3c01b4b006d1c04b4300297c00a5e00296c00a5a00295c00a5600294c00a5201293c07a4e00692c01a4a00691c01a4601290c04a420128fc04a3e0128f40095f00256c0095700254c0b94f00652c0194702e50c0493f0124ec049370124cc0492f0124b40492b01a4a404927016494049230124840085f00216c0085700214c0284f00a1380184b00611c0284302e1080083f00a0ec0483a00a0e40283700a0d80283300a0c40082f0020b40082b0020a8008290020a00282700a0980282500208c0082100a07c0281b00a05c02813006d6007b5000ed300db4800ed1005b409e85300394800e5100694003e4f0039340220600281400317c00c5b00315c00c53002d7c00b5e002d6c00b5a002d5c00b56002d4c00b5200ed3c03b4e006d2c01b4a006d1c01b4600ed0c07b4200297c00a5b00296800a5700295800a5300e93c01a4b00691c03a4300e8fc03a3e00e8f40095f00256c0095700254e7b14f00652c019479e450c0393f0164f40393b00e4e40393700e4d40393301a4c40392f00e4ac0392700e48c0085f00216c0085700214c0284f00612c0184700a10c0283f00a0f40083b0020e4008370020d4008330020c40282f00a0ac0282900209c0282300a0840281f00a06c0281700a04c00c5f00316c00c5700314c00b5f002d6c00b57002d4c0db4f006d2c01b47036d0c00a5f00296c00a5a00295c00a5600294c06a4f00692c01a4701a90c06a3f01a8ec06a3701a8cc0095f0025780095b00256800957002558009530025480694f01e5380194b006528019470065180694301a5080693f0124f80693b00e4e80693700e4d8069330124c80692f01a4b80692d00217c0085b00215c0085300a13c0284e00612c0184700a10c0d84200a0fc0283b00a0dc028330020bc0282b01a0a80282900a09c0282600a08c0282100207c0081d00206c0081a0020640081800a05c0281600a0540081300204401a5801e94003a4c02e92005a4400e90004a3c9d48e005a340128c00a9380164d00883800a0d000c5f00316c00c5700314c00b5f002d6c00b57002d4e7634f006d2c01b479d0d0c00a5f00297800a5b00296800a5700295800a5300294805a4f01693801a4b00692801a4700691805a4301e90805a3f0128f805a3b00e8e805a3700e8d805a330128c80095f00256c0095a00255c0095600254c0594f00652c0194701650c0593f0164ec059370164cc0592f0164b80592d00217c0085b00215c0085300a13c0184b00611c0284300a0fc0283b00a0dc0283300a0bc0282d0020ac0082900209c0082500208c0082100a07c0281b00a0640081700a04c0281100317c00c5b00315c00c53002d7c00b5b002d5c00b53a34d3c01b4b006d1e8c34300297c00a5b00295c00a53a2c93c01a4b00691e8a243a248fe8823ba188de8423300257c0095e0025740095700a554009530025480294f00a5380194b00651c029437a45080293f00a4ed2513a00a4dc0293600a4cc0292f00a4ac9112a00a49c0292600a48c008570021580285504213e7d04e00612c0184a00611c0184602210ddd04204a0fe7c03e0220ed2403a04a0de780360220cced03204a0be7702e0220ac9002a04a09e7302602208c5702200207c0081e00207400c5700315801c55002d7c00b5b002d5c00b5301ed3c07b4b03ed2407b4701ed0c07b4100297c00a5b00295c00a5301e93c07a4b02a92407a4701e90c07a418f88fe3423b8a48de1023300257c0095b002568009570025580095300a53c0294d00a52c0794a00a51c0294600a5140294400250c0293f00a4f80293b00a4dc029333e44c80292f00a4b80292b00a49c0292318c4880085f0021780085d00216c0085701e154008530021480284f00a1340084b00212800847002118008450021100084301e0fc0783b01e0e8078370260d80783301e0bc0782b01e0a8078270320980782300607c0181e00607401b5801ed400195400a4f008930012130098449c00f0058380160d0078305600b005824006d6002b500065500293c0064c00483c0035a800d660031b800c6d02f19400c6200716404c51002d980bb65006d7801b5a006d6401b58006d5801b52012d4407b50002d3800b4d0069664825102e9362324502e8f40aa399bc8d40aa310025a80096600a5740195a006558019550065500294e0125080293e00a4f40293c00a4e4029350124c8029310224c00292e1884880086e0021a8008660021880185e00a1740484e02e1340484c00e128038465d0114098440121080483e02e0f40483c0260e80783901e0e0098369b80d4098340120c8078310120c15702e0320a80c8260bc0880181e00607401c6c00a5b26916000a5100386800e191ca05400a1100383400e57007c68007192472400225a002964006510611200161b0078689ac19005860002171c605461c0f0038340160a02d020006511c505400a110018140071b26946000a5b00194400e1a0038647101500383400605007d6c01317000c5000297000a500071b002c600065b0019600065100386400317400c5900315400c51006d7401b59006d5401b51002d2800b4600297404a5900295400a5101657406959016554069510064e6451318f44b6221250061740185900a154018510021280084600a078600125d81b00085c0121500483c0020d26402c0320900bd6e0035b401c6e0071b401c6c0071a401c659b118801c6101f18000c5a00315800b6e002db400b5e02ed6400b52002d4401b4903ed066a26d02a9a62526502a98401a499109063c23d8848d40296e00a5b40296c00a5a4029659a0588029610225800095a0025580294d006528019460065140194400a4f80b93200a4b85e12299c1ba6606d9941b00386a01e1a40386800e1997506500e1926306201e184078600021780085d0021700085a002159db05570c150008520061380284d0120f99103d6180f00383a00e0d97303500e0d0048325540b80c82a0320982b0220060780181d00a5500e94401317800c5d006d6400b51012d2400b4101a96406a510029365424500a5766115a00a5580295500a5500094d0025280094600a5140294400a4f80493200a4b85d12201e174078550021340784501e0f40383a00e0d8078350260d00181e00607400c5f01316c0fc5700314c00b5f012d6c07b5a01ed5e60356002d4c01b4f006d3801b4d00297e5e25b94c95c00a5301293c0fa4b03e91c04a430128fc07a3b02a8e407a370128cc07a3100257c0295b7d45680295700a5580095300a53c0294e00a52c0294700a50c0494200a4fc0293d00a4ec0793a00a4dc0293600a4d40293400a4cc0292f00a4b80292b00a49c029231684880085f01e16c0785700214c0484f01e1340784b00e1280784700e118078455ac1100284300a0fc0283d01e0ec0383a00a0dc0283600a0d40283400a0cc0782f01e0ac0782701e08c0181f0060780181d 17 131071 7 127 11 2047 22 4194303
def cc_19_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xb4c06d085b3a12cb07a7d6275d398e924eaa8eaa2154b7bf2dd13d6af2d97295e2f54f534a9290a403a704c9c02a50489401a5005d970e91c2a2002afc0786012180480000240000 0xa844a788d00296c0225800286402a1500295400a5100084c00a1129c2340225a00296400a5500286c0021700285400317c04c5e00317401b5f006d76a335b01ed6401b57006d56a235301ed4400b4f002d3400b4b002d1c01b45002d0c00a5f00297404a5b01296400a5700295400a5300294400a4f00292c04a4900291c00a4300290409a3f0068ec01a370128cc0095f0025740695b00e56400957002554009530025440094f00252c0694900251c009430025040c93f0064ec0193701a4cc0492f0324b40692b0264a8099270264980c925a7c4900092300a17c0285da7416c0885900a15c02855a6c14c0885100213c0084d00212c0084700a1140084300a0fc0183b0060de0303300a0bc0982b00a09c0482300a07c0a81b00a05c0681300317c01c5b01f16801c5700715800c53002d7c00b5e01ed6c07b5a01ed5c0bb56002d4c00b52006d3c01b4e012d3400a5f01296c0ba5700294c01a4f00692c01a4900691c01a4301290401a3f0068f401a3b0068e401a370068d404a330128c40095f01a56c0d95700254c0194f00652c0194900651c0194301a5040193f0064f40193b0064e4019370064d40693300e4c40492f01a4ac0b92700648c0085f03a16c0285700214c0184f00a1340184b00611c0184500610c0283f00a0f40783b0220e40283700a0d40783301e0c40282f02e0ac0282701208c0281f02a06c0281701a04c04c5e00317400b5d006d6400b55002d4400b4d006d2401b45002d0400a5d01296400a5500294400a4d01292404a450029040095d01a564009550025440094d01a524069450025040285d022164028550221440084d02a124028450021040183901e0c400b4f006d2c01b47006d0c00a4f01292c04a4701290c01a3f0068ec01a370068cc0094f01a52c0694701a50c0193f0064ec019370064cc0492f0124ac0492700648c0284f02a12c0284702a10c0183f0060ec018390060dc0183301e0c40282f0120ac0282701208c0281f01a06c0281701a04c00b4f006d2c01b47002d0c00a4f01292c04a4700290c01a3f0068ec01a370068cc0094f01a52c0694700250c0193f0064ec019370064cc0492f0124ac0492700648c0084f02212c0884700210c0183f0060ec018370060cc0482f0120ac0282701208c0681f01a06c0281701a04c00c5f00716c01c5700314c00b5f012d6c04b57002d4c01b4f006d2c01b47006d0c00a5f01a96c06a5700294c01a4f00692c01a4700690c04a3f0128ec04a370068cc0095f0025780495d0025700495b01256804957a6055804955a5c550009530025480194f0065380494d0124fc0493e0124f40492f01a4b80492d00217c0a85b00a15c0085300613c0184b0061240184700610c0784100a0fc0483b00a0dc0483300a0bc0682b00a09c0682300a07c0281d01206c0481a0220669601800a05c0481600a0540281401204c0481100317c0bc5b00715c00c53002d7c04b5b012d6803b57032d5800b5300ed3c01b4b006d1c04b4300297c00a5e01296c04a5a01295c0ca5600294c00a5201293c07a4e00692c01a4a00691c01a4601290c04a420128fc04a3e0128f40095f01656c0595700254c0594f00652c0194701650c0393b00e4e80593900e4dc039360124cc0493100e49c0392600e4940085f03216c0285700214c0284f00612c0184702e10c0283f00e0ec028370120cc0282f00a0b40482b0220a40282700a094048230120840281f01606c0281701604c00c5f02f16c01c5700314c00b5f012d6c04b57002d4c04b4f006d2c01b47012d0c00a5f01696c05a5700294c05a4f00692c01a4701690c04a370128d805a35a448d00095f01256c0495a01255c0c95600254c0494f00652c0194701250c049370124d8009350024d00492f0164b80492d00217c0a85b00a15c0085300a13c0184b00611c0a84300a0fc0483b00a0dc0483300a0bc0582b00a09c0582300a07c0481b00a05c0481300317c09c5b00715c00c53002d7c03b5b00ed5c00b5300ed3c01b4b006d1c03b4300297c06a5b01a96805a5702695800a5301693c01a4b00691c06a4300e8fc03a3e0168f403a3700e8d403a3300e8c80095f0025780395b00e56803957026558009530025480394f01e5380194b006528019470065180394300e5080393700e4d80393500e4bc0492e00e4b40085f02616c0285700214c0284f00612c0184702a10c0283f00e0ec0283700e0cc0282f0160ac0282701a08c0281f00a0740381b0220640281700a0540381300e04400b4f026d2c01b47002d0c00a4f00e92c03a4700290c03a3f0068ec01a3700e8cc0094f01252c0494a01251c0994600250c0493f0064ec019370124cc0392f00e4b80492d00213c0984b00a11c0084300a0fc0183b0060dc0a83300a0bc0382b00a09c0382300a07c0481b00a05c0481300317c09c5b00715c00c53002d7c03b5b00ed5c00b5300ed3c01b4b006d1c03b4300297c03a5b00e95c00a5300e93c01a4b00691c03a4300e8dc03a3600e8d69123400257c0495b012568049570265580095301253c0194b00651c0494300e4fc0393e0124f40392700e498009250024900085f02616c0285700214c0284f00612c0184702a10c0283f00e0ec0283700e0cc0282f00e0ac0282700e08c0281f01206c0281701204c00c5f04316c01c5700314c00b5f012d6c0fb57002d4c0bb4f006d2c01b47012d0c00a5f01a96c0aa5700294c0aa4f00692c01a4701a90c04a3f01a8ec0aa3700a8cc0095f00a56c0895a00a55c0295600254c0294f00652c0194a00651c0194600a50c0293f00a4f80293b00a4dc029330124c80292f00a4b80292b00a49c0292301a4880085f0021780885b0221680885702a158008530021480884f01e1380184b006128018470061180884301e1080283f00a0f80283b00a0e80283700a0d8048330120c80282f00a0b80282b00a0a80282700a0980682300e0880281f00a0780481d00317ec045b00715c00c53002d7c04b5bafcd5c00b5302ed3c01b4b006d1c04b4300297c06a5baf895c00a5303693c01a4b00691c06a430128fe9323d01a8ee9023aaf08deba236ae08d6a823400257c0095e01256ea615aa9055e9a15600254c0095202e53e9914e00652c0194a00651c0194601250e951420124fe9413ea4c4f40692fa484ba9012d00217e8405b00a15c0085300a13c0184b00611df604300a0fc0f83b00a0dc0483300a0bc0a82b00a09c0682300a07c0281d02a06e8f01900a05c0281501204c030110035a800d660031b800c6a00319800c6200717809c5d006d6801b59006d5809b51006d1801b450269340aa4903291409a410025b80096d00a594009620065780195200a5380294d00a5300294900a5140394200a5040894000e4e8029360424a802926002198028650061780185a0061580185200e1380984d00e1300984a022124088480261181084502e11003842022104038400120f80383a00e0d8048320360b81082a9d80980d8220020780081d02717401c5a00715801c55002db800b6a002d9800b62006d7809b5d006d3801b4d0328f40aa390328d40aa310025b80096d00a5940096200657801959006548029517d45400994a00a5180293d03a4e8029390224e00293600a4d40293400a4c41092a00a4980086600a1940185e006168018560061480484e00e128038460121080483e03a0f40483c03a0e8088390220e00e8360420d4128340120c8088310120c00d82e0420aa740260360880081e00207400d6a00359800c6e0031a800c6600318801c5e02b17409b4d03ed2409b45032d0401a5a00696401a5602a94401a460069140096e0025b4029650025880195e0065480294e00a5340294c00a52402945016508029410225001093a00a4d80592a00a4980086600a1940185e006168018560061480584e0321340584c032128088490221200c8460421140d844016108088410161000b83e0420ea7b03602e0c80682e0160a80582601a0880081e0020740ab5d006d6801b56006d5400a6e0029a800a6600298801a5e02a9740fa4e02692809a4602a90801a3e0068f40096e0025b4029650025880195e0065640195200a545f41500425280294602a4e80293600a4b40a92a00a4a40892800a4980292500a49002921002198028650061780185a0061580185202e1381084a9e41180b84201a0f80583a0160d80683201a0b80a82d01a0b00a82a0220a40882802a0981082504a09006822022084068200020780081d0031a800c66002db800b6a002d9800b6203ad7801b5a006d580cb5202ad380ab4d0269280aa490269180aa410268d809a350025b80096d00a5940096200a579f21520265280294600a4f40c93a00a4e40893800a4d80293500a4d0029310164a80292600219802865a0c1780185a006159e70520121380384a00e118048420120f80c83d0120f00c83a0220e4088380320d81283504a0d0048320220c40483001a0b80582a016098068220020780081d002da800b66026d380ab4d026d1409b420029b800a6a00299800a6203a97801a5a00695809a5202691809a4502a8f809a3d0025b80096d00a5940096200a579f015200e5280294602a4e80293600a4b40992a00a4a40892800a4980292500a4900292100219802865a081780185a006159e50520121380384a00e1180484201a0f80583a0160d80683200e0b80982d00e0b00982a0220a4088280260981282504a09003822022084038200020780081d00a579ef15200e5280294600a4f40993a00a4d8029350164a802926a04179e405200e1280384600a0f40383a00a0d80283500a0d00582a0160980081e00207400c6e0031a809c69a1d1a000c6600318800c6100318009c5e00716801c5603b14800b6a002d9809b4e026d3400a6a00299809a4e03293409a3e0268e409a3202a8c6852300025b80096d00a5940096200a579ee15200a5340394a00a5240894800a5180294500a5100294100e4e8029360164a80292600219802865a001780185a006159e20520261381284d04a1300384a0221240384800e1180984500e11009842022104088400120f80383a00e0d80483201a0b80582a016098068220020780081d026d6400b5100296800a560268f80aa3d0025780095d00a5540095200a539ed14200e4e80293602a4a802926002158028559fc1380184a006119e10420260f80383a00e0d8098320120b80a82a02a098048220020780081d02ad3409b4a026d180ab45a14d1000a6e0029a800a660029880ea5e00696801a5602a9480ca4e02a93409a3e0268f40096e0025b4029650025880295e7a85480994a00a5180a93a00a4d80292d02a4a8029290224a00292600a4940292400a4840086600a1967e05e006168018567781480484e00e128038460121080683e0160e80583601a0c80482e02a0b40482c02a0a8088290220a00a82604a09412824012088088210120800081e00207407a4c01292010a440129000882800a0900794c00e5201094400e5000881800a05281368002d8001b5801ed4003b4c042d2003b4401ed027f120 18 262143 7 127 11 2047 22 4194303
def cc_19_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc57666faf283642aa0244acaa0e9107007b903dc01ce40d5246a40b5005a702d3015f54af6097904a927548026481095271a627630ee98406e1d850d03866042f08002f 0x5d6e0035b401c6d0171a401c6503718403b6d012da403b65002d8400a6e0029b400a5e01696400a5200294400a500168f406a3a0168d805a350168d00596e01a5b40996c0025780095a002558009520365380194a006518069420164f80593d0164b80692d0264b00286d0161a40286502a1840281d02a0640281501a04400b5e026d6809b56002d4807b4e006d2801b4601ed0800a5e01296803a5600294803a4e00692801a4601290803a3e00e8f404a3a00e8e403a3600e8d404a3200e8c40095e01a568059560025480594e0065280194601a5080393e00e4f40393a00e4e40393600e4d40393200e4c40392e0124b40392a00e4a40392600e4940392400e488049210124800283d0220e4028350220c40282d00e0a4028250120840281d0160640281501a04400c6e0271a803c6600318803c5e00716801c5602f14800b6e012da803b66002d8803b5e006d6801b56012d4803b4e00ed3400a6e01a9a805a6600298805a5e00696801a5601a94803a4e01293403a3e0128f404a3c00e8e803a3900e8e00096e0125a8099660025880b95e006568019560125480394e012536bd14c00e4f80493d00e4b80392d00a1340384900a1140a84100a0f40383900a0d40483100a0b40582900a0940682100a0740a81900a05404811002d3c09b4b006d1c00b4300293c09a4b02691c00a4302e8fc01a3b0068dc0ba3300253c0394b00e51c0094300e4fc0193b0064dc0393300e4bc0392b0124a80392700e4980392300213c0984b00a11c0084300a0fc0183b0060dc0b83300a0bc0f82b00a09c0f82300a07c0381b00a05c0381300317c09c5b00715c00c53002d7c03b5b00ed5c00b5300ed3c01b4b006d1c03b4300297c00a5e00e96c04a5a00e95c03a5600294c00a5200e93c03a4e00692c01a4a00691c01a4600e90c04a4200e8fc03a3e00e8f40095f01256c0495a01255c0995600254c0494f00652c0194701250c0393f00e4f80493daec4f00392f00e4b80492d00217c0985b00a15c0085300a13c0184b00611c0b84300a0fc0383b00a0dc0383300a0bc0282d00e0ac0382900a09c0282500e08c0482100a07c0481b00a05c04813002d3c0cb4b006d1c00b4300293c0ca4b03291c00a430368fc01a3b0068dc0da3300253c0594b01651c009430164fc0193b0064dc059330124bc0492b0124a80392700e4980392300213c0a84b00a11c0084300a0fc0183b0060dc0a83300a0bc0a82b00a09c0a82300a07c0581b00a05c0581300317c0cc5b00715c00c53002d7c05b5b00ed5c00b5300ed3c01b4b006d1c05b4300297c00a5e01696c06a5a01695c05a5600294c00a5201693c05a4e00692c01a4a00691c01a4601690c06a420128fc04a3e0128f40095f01256c0695a01a55c0c95600254c0694f00652c0194701250c0593f0164f80693dae44f00392f00e4b80392d00217c0a85b00a15c0085300a13c0184b00611c0a84300a0fc0383b00a0dc0583300a0bc0282d0160ac0582900a09c0282501608c0682100a07c0681b00a05c0481300317800c5d00715400c52002d5801b55002d3800b4d02696400a5100e93401a4500e8f409a3900e8d409a310025680095602e5340194502e4f40493902e4d4049310264b80b92d0061260f04100a0f6b703900a0d5e103100317800c52002d7800b5200ed3401b4a006d1801b4500297809a5a02695800a5200693803a4d0068f801a3d0265680995602e5340194500e4f80b93d02e4b401929006494019210061260e04100a0b6b502900a09608021002d7809b5a00ed5800b5200ed3801b4a006d180bb4200297809a5a02695800a5202e93801a4a0069180ba420025780495a0265580095202e5380194a0065180494200a0f40383900a0d40a83100a0b40a82900a0940a82100a0740a81900a054048110065200193c00a4b00283c002d3c09b4b006d1c00b4300293c03a4b00e91c00a4300e8fc01a3b0068dc03a3300253c0994b0265280994702651800943ac84fc0193b0064deb113300e4bc0392e0124b40084f02612c0284700210c0283f0060ec018378300cc0282f00e0ac0282700e08c0281fac006c02817abc04c0093400249000a4000249000b4f02ed2c01b47002d0c00a4fab492eac24700290c0ba3f0068ec01a3702e8cc0094f01252c0494700250c0493f0064ec019370124cc0392700e4980392500213c0a84b00a11c0084300a0fc0183b0060dc0a83300a0bc0a82b00a09c0a82300a07c0481b00a05c04813002d7800b5202696809a5600e8f80aa3d0025780095200a53a0b14200a4f40393a00a4d80293502a4a8029260021780985a02615800852aa81380184a00611a0804200a0f80283d00a0b80a82a00a0980282200a0780381d002d3eb634b006d1c00b4300293c09a4b00e91c00a4300e8fc01a3b0068deb423300253c0494ba9c52aa5147a7c5180094302e4fc0193b0064dc04933acc4beae12eaac4b40084fa1412c0284700210c0283f0060ec0183781c0cc0282f00e0ac02827aa408c0281f02a06c0281701204c00b4f002d2c00b47002d0c00a4f00292c00a4700290c03a3f0068ec01a370268cc00947002518049450124fc0193b0064dc049330124bc0992e0124b40084f00212c0084700210c0283f0060ec0183702a0cc0282f00e0ac0282702608c0281f01206c0281701204c00c5f00316c00c5700314c00b5f002d6c00b57002d4c04b4f006d2c01b47012d0c00a5f00296c00a5700294c06a4f00692c01a4701a90c04a3f0128f404a3b0128e804a370128d806a35a9c8d000a3300255c009560125540494f01e5380194b00652801947006518049430125080493f0124f80493d0124bc0692e0124b40085f00216c0085700214c0284f00612c0184702a10c0283f0120ec028370120cc0282f01a0ac0282701a08c0281f00a0740481b0220640281700a0540481301204404c5e00317401b5d02ed6401b5502ed4400b4d006d1400a5d02696400a5500294409a490029040095e0025740094e00252804949012520009420025040b93e0064e8019360124c80992e0124b40285d02a1640285502a1440084d00a1140281d02a0640281501204404d6e0035b401c6d02f1a401c6502f18400c5d00715400b6d012da400b65002d8404b59002d4400a6d00e9a400a6500298406a5900294404a3d0128e804a3601a8d6a52340025b80096d0025b00095e00256804959012560009520025440095002e5380194a006518049420124f80493d0324f00692e0124b40992c00a1b40a86900a1940a8610021740285500a0740a81900a054048110071b007c60006d900bb54a8449007c6800719001c54006db000b5c006d52a012402e91001b54006d1000a4c00691000b4f012d3800b4d00693ea124b00691ea02430028fc00a3d0028ec00a370068d400a3300253c0994b0265240094700250c009410024fc0093b0264e4009370024cc0093100e4bc0192b00649c0992300a13e9e04b00a11e9c0430020fc0083d0020ec0083700a0d40083300a0bc0182b00609e0602300a07c0381b00a05c09813 17 131071 7 127 11 2047 22 4194303
def cc_19_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xc2826e6c7b9a02db17ac74e9da8a26a2654990f0e400788ee613217a74dc8c26d0a58ecb5d0d553424faa5194b3fad4df3f2fefcbb092de1c9b3922a8461530e938368705cfc002e 0x2dc468003182b723000a5300894003a1300384800e110088400035b800d6d00759400d6200319801c6500317800c5d002db800b6a026da6db368002d9800b62002d8400b60006d7803b5d01ed7001b5a006d5801b55006d5001b5201ed3803b4d00ed3011b4a026d2411b48026d1803b4500ed1007b42026d0407b400029a800a6600e97401a5500e93404a4900e91404a410268f809a3d0025a8009660165740195501653406949016514069410264f80b93d0264b8099290264880c921ad8480018598a41440284db78124028457881040283d0260e4028350420c400c5e00317403b5d006d5403b4d00ed1409a5d00696801a5600695403a4d00692801a4600691401a44016574019550165340594500616628051b70125e404100317c00c5bb6d16400c5700314c00c51002d7c00b5d002d6c00b5700ed5400b5300ed3c01b4b006d1c09b4300295c00a5600e95409a4f01e93801a4b00692801a4700691809a4301e90800a3f0028f803a3b00e8e800a370028d800a330028c80095f0025740095b00255c0595500254c0594f00652c0194703250c0593f00e4ec009370264cc0592f0124b40092b0024a400927002494009230024840085f00216e8705900215c008530021440284f00612c0184789c10c0283f00e0ec028370260cc0282f00a0b40982b0220a40282700a094098230220840281f01606c0281703204c00b4f002d2c00b47002d0c00a4f00292c00a4700290c03a3f0068ec03a3700e8cc0094f00252c0094700250c0593f0064ec059370164cc0392f00e4ac0092700e48c0084f00212c0084700210c0283f01e0ec0283701e0cc0282f00e0ac0282700e08c0281f01606c0281701604c00b4f002d2c00b47002d0c00a4f00292c00a4700290c03a3f0068ec01a3700e8cc0094f00252c0094700250c0593f0064ec019370164cc0392f00e4ac0092700e48c0084f00212c0084700210c0883f0060ec018370220cc0282f00e0ac0382700e08c0281f01606c0581701604c00c5f00f17800c5d006d7c03b5e006d7401b5c00ed6c03b59006d5c01b5500ed4c03b5201ed46d9350002d3c00b4b002d1c00b4300e97c03a5e00e97400a4f00292c00a4700290c03a3f0068ec01a3700e8cc0395f00e5780595d00253c0094b00251c009430164fc0193b0064dc0593300e4bc0392b00249c0392300a17c0385e00a1740285c00e16c0385900a15c0285500e14c03852022146d805000213c0084b00211c0084300a0fc0183b0060de2503300a0bc0382b00a09c0382300a07c0581b00a05c0581300317c01c5b01f16801c5700715800c53002d7c00b5e00ed6c03b5a00ed5c09b56002d4c00b52006d3c01b4e00ed3400a5f00e96c03a5700294c01a4f00692c01a4700690c03a3700e8d803a3500257c0595b01655c0095300653c0194b00651c0194300e4dc039360164d40392f00e4ac0192700e48c0085f02616c0285700214c0184f00612c0184700610c0283f00a0f40383b0220e40283700a0d40383300e0c40282f00e0ac0282700e08c0281f01606c0281701604eb523000a530089400061300184800a110018400035b800d620031b809c6a00f19800c6200717803c5d00f17001c5a00715801c5500715009b6a00ed9803b5d006d5403b4e00ed3400a6e0269a809a6600298801a5e00e97401a4e00693401a4c0068f803a3a0068d801a320265a8059660165740195500e5380594d00e4f80393900e4c805931ad04c00492d0064a401925006484018598901440284d00e12402845b1c1040282db540a40282584808407c5e00317400b5e002d7401b59002d5400b52002d4400b50002d3801b49002d0800b4100e97401a5900695401a5100e8f401a3501657401959006554019510164f40193500a1740885900a15408851002134028450060e40783100317c00c5e00716c01c5700314c00c52002d7c09b5b00ed5c00b53006d3c03b4d006d2c01b47006d1401b4300297c00a5e01e96c07a5a01e95ed325600294c00a5200693c01a4e00e93401a3f0068f803a3b00e8e801a370068d801a330068c80095f03256c0595700254c0194f0165340194b00651c0194500650c0593f00e4ec0193702e4cc0592f0124b40192b0064a401927006494019230064840085f03a16c0285700214c0184f00612c0184900611c0184301e1040283f00e0ec0283702e0cc0282f00a0b40782b0220a40282700a0940782301e0840281f01606c0281703604c00c5f00316c00c5700314c00b5f002d7800b5b002d5c00b53002d4803b4f006d2c01b47026d0c00a5700295803a5502693c01a4b00691c04a430268fc09a3e0268f40095f00256c0095a00255c0095600254c0594f00652c0194703250c0493f0124f80493d0124bc0492e0264ac0692900249c0492301248806921a9c4800085f00216c0085700214c0284f00612c0184788c10c0283f00e0ec028370260cc0282f0260ac0282701208c0281f01606c0281703204c00b4f002d2c00b47002d0c00a4f00292c00a4700290c03a3f0068ec01a3700e8cc0094f00252c0094a00251c0094600250c0693f0064ec0193701a4cc0392f00e4b80692d00213c0084b00211c0084300a0fc0183b0060dc0a83300a0bc0382b00a09c0382300a07c0681b00a05c0681300317c03c5e00317401b5f00ed6c01b5700ed4c00b4f002d2c00b47002d0c00a5f00297803a5b00e96400a5700294c00a5200294400a5000293c00a4e00292c03a4900291c00a4300290800a4100290003a3f0068ec01a3700e8cc0395f00e5780395b00e5640095700e54c0395201a546d015000253c0094b00252800947002518009430164fc0193b0064dc0c93300e4bc0392e0324b40285f00e16c0285700e14c0084f00212c0084700210c0283f0060ec018378840cc0282f00e0ac0282700e08c0281f01606c0281703204c00c6e0271a803c6600318801c5e00716801c5600714804b6a00ed9803b5d006d6801b56006d5401b5400ed3803b4d0029b804a6a02699800a6200697803a5d00e93804a4d03693001a3e0068f40996a0265980394e0125340393e00e4e4039320124c4049300124b406929006494049210061640f85100a1340384900a1140f84100e0e40483100a0b40f82900a0940482100317c00c5b00315c00c53002d7c00b5e002d6c00b57002d4c00b5200ed3c01b4b006d1c09b4300297c00a5b00296800a5700295800a5300e93c01a4b00691c09a4300e8fc06a3e01a8f4009570025580595503253c0194b00651c069430264fc0993e0324f40992f0124b80392b01a4a40092701a48c0492201a486a712000217c0085b00215c0085300a13c0184b00611e2004300a0fc0383b00a0dc0983300a0bc0382b00a09c0982300a07c0a81b00a05c06813002d3c00b4b002d1c00b4300293c00a4b00291c00a4300e8fc01a3b0068dc05a3300253c0094b00252800947002518009430124fc0193b0064dc049330124bc0592e0124b40084f00212c0084700210c0283f0060ec0183702e0cc0282f00e0ac0282701608c0281f01206c0281701204c00c5f01717800c5d006d7c05b5b006d5c05b53002d3c00b4b002d1c00b4300297c00a5e01696c04a5900295c00a5300294800a5100294000a4f00293800a4b01692400a4700290c00a4200290400a4000e8fc01a3b0068dc05a3300e57c0595e01656c0495900255c0595301654804951b305400094f00252c0094a00251c0094600250c0393f0064ec019370264cc0392f0164b80992d00a17c0585b00a15c0585300213c0084b00211c0084300a0fc0183b0060de1e03300a0bc0382b00a09c0582300a07c0381b00a05c098130031b80cc6a01719800c6200717801c5a00715801c52032da80cb66016d3806b4d01a9a805a6601697401a5a00695801a5500695005a4e01693405a3e0168e406a320168c406a300025b80696a032598009620065780595d0165380694d02e5300493e00e4e8019360124c80192e0064b40185902a1440284d0161240284502a1040582901a0840281d02a0640281501a04400c5f02716c01c5700314c00b5f00ed6c03b57002d4c03b4f006d2c01b4700ed0c00a5f00e96c04a5a00e95c03a5600294c03a4f00692c01a4700e90c03a3f00e8f803a3d00257c0495b012568049570265580095301253c0194b00651c0494300e4fc0093e0024f40093c00e4bc0392e0124b69112c00217c0985b00a15c0085300a13c0184b00611c0b84300a0fc0383b00a0dc0383300a0bc0382b00a09c0382300a07c0481b00a05c0481300317c09c5b00715c00c53002d7c03b5b00ed5c00b5300ed3c01b4b006d1c03b4300297c05a5b01a96805a5701695800a5301693c01a4b00691c05a4300e8fc03a3e0168f40095f00e56c0395a00e55c0995600254c0394f00652c0194700e50c0393f0024f80093d0024f00392f0164b80392da444b00085f02616c0285700214c0284f00612c0184702a10c0283f00e0ec0283700e0cc0282f0160ac0282701608c0281f00e06c0281700e04e1d1500224e00293401e1700185400a0f0018380060d001830006d6007b50006d3001b48006d1002b40aa848000c6e0271a803c6600318803c5e00716801c56b1d14809b6a00ed9803b4e00ed3409a6a01699803a4e01693403a3e00e8e403a320168c6a92300025b80096200a57a1c15200a5340394a00a5240394800a5180294500a5100393a00a4d80592a00a4980086e0261a80986600218ac605e006168018568481480284e00a1340284c00a0f80383a00a0d80283200a0b80482a00a0980282200a0780381d02317800c5d006d7407b59006d5407b51002d3401b4500e97402a5900a95402a510165740295900a554029510021780085d00a16400855002148008510021400084e00a124008420021040283e0220c80382a00a0980581a00a05800c5f04316c01c5700314c00b5f026d6c03b57002d4c03b4f006d2c01b4703ed0c00a5f02a96c05a5700294c05a4f00692c01a4702a90c05a3f00e8ec02a3702a8cc0095f0025780295b00a55c009530025480294f00a5380194b00651c029430225080293f00a4ec0393a00a4dc0293600a4cc0292f00a4ac0592a00a49c0292600a48c0085f0021780885b02216808857b10158008530021480884f01e1380184b006128018470061180884301e1080283f00a0f80383b00e0e80283700a0d80283300a0c80282f00a0b80582b0120a80282700a0980282300a0880281f00a0780381d00317edd45b00715c00c53002d7c00b5e026d6eda35a00ed5ed7356002d4c00b5200ed3ed634e006d2c01b4a006d1c01b46b50d0ed234200297c09a5bb4496803a57b3c95800a5300e93c01a4b00691ece24300e8fec823ea488f40095f03256ecd15a01655ecb15600254c0594f00652c01947b2850c0593fb244fa9413d0164bec912e00e4aec8129af048eba122ae0486a812000217e8605b00a15c0085300a13c0184b00611e1104300a0fc0283d00e0ec8503900a0dc02835b140cec303100a0bc0382b00a09cfa02300a07c0581b00a05c64013adcd100892800a4900482c0220a00e82401208000d6e0035b401d6500358800c6600719400c5e00317409b5d006d5403b4d012d2403b45012d040ca5d00695405a4d01a92405a4501a9040ba3d0268e809a360328d6b62340025b80096a002598009620065780b95d01e5700195a006558019550065500195201e5380b94d01e5300b94a012524049480465180b945046510079420125040494002e4f80b93d0264b80992d0061661005100a136c104900a115de04100a0741081900a0540b81100f5b800d6d0071b403c690071940bc61002db800b6d002d7803b59002d4800b51002d4005a6d00e9a403a6500298404a3d00e8e803a3600e8d403a3400e5b80496d0325b00095e002568009560025480b94e006528019460125080393e0124f40c93c00e4b80392d00a1b40386900a1940f86100a0740f81900a05404811 18 262143 7 127 11 2047 22 4194303
def cc_19_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xc7146f2d3b4906c41caaec682539732e59868e7022b9c84cc5efc77788dc2b770609c1806ea39ba806e6099b3d5eb055cbc4faf11d433d344cb532ab0483ce1d07c4f4a0974c004b 0xc5f01317800c5d006d7c01b5d032d6c07b59006d5c01b55032d4c07b51002d3c00b4b002d1c00b4300297c00a5d01296c04a5900295c00a5500294c00a5100293c00a4b01292400a4700290c00a410268fc01a3b0068dc04a3300257c0095d00256c0095901655c0395500254c0095100253c0094d00252c00947016514009430164fc0193b0064dc0c9330024bc0992b0264a8059270264980492300a17c0285d03216c0885900a15c0285503214c0885100213c0084b00211c0084300a0fc0183b0060de3b03300a0bc0982b00a09c0482300a07c0581b00a05c0c81300317c01c5b01f16801c5700715800c53002d7c00b5e01ed6c07b5a01ed5c0bb56002d4c00b52006d3c01b4e012d3400a5f01296c0ba5700294c01a4f00692c01a4900691c01a4301290401a3f0068f401a3b0068e401a370068d404a330128c40095f03256c0595700254c0194f0165340194b00651c0194500650c0593f00e4f40193b0064e4019370064d4019330064c40192f02e4ac0592701248c0085f03a16c0285700214c0184f00612c0184900611c0184301e1040283f00a0f40783b0220e40283700a0d40783301e0c40282f02e0ac0282701208c0281f01606c0281703604c00c5f00716c01c5700314c00b5f012d6c04b57002d4c01b4f006d2c01b47006d0c00a5f00297804a5b01296804a5703295800a5300294801a4f00693804a4d0128fc04a3e0128f40095f01656c0595700254c0194f00652c0194700650c0193f0124ec049370124cc049270124980592500217c0c85b00a15c0085300613c0184b00611c0184300a0fc0483b00a0dc0483300a0bc0282d0120ac0882900a09c0282501208c0482100a07c0581b00a05c05813002d780cb5a032d5800b52006d3801b4a006d1801b4202e9680ca5600e8f401a390068d401a31016534019450064f4019390064d4019310164a4059210061240a84100a0f40883900a0d40883102f1a80cc66002db805b6a032d9800b62006d7801b5a006d5801b5201ad3805b4d0029b800a6201697401a5a00695801a5501a92805a4901691805a410168d805a350025b80696a032598009620065780595d0065380394a00e518049420164d806935bec4d00192e0064b40185902a1440283d02a0e4028350160c40281d02a0640281501a04400c5f04316c01c5700314c00b5f012d6c0fb57002d4c0bb4f006d2c01b47012d0c00a5f02a96c05a5700294c05a4f00692c01a4702a90c02a3f02a8ec05a370128cc0095f00a56c0895a00a55c0295600254c0294f00a5380194b00651c029430225080293f00a4f80293b00a4dc029330124c80292f00a4ac0592a00a49c0292600a48c0085f0021780885b0221680885703e158008530021480884f01e1380184b006128018470061180884301e1080283f00a0f80283b00a0e80283700a0d8048330120c80282f00a0b80582b00e0a80282700a0980282300a0880281f00a0780481d00317f0945b00715c00c53002d7c04b5bc20d6b06357c00d5800b5302ed3c01b4b006d1c04b4300297c00a5e01296eff25a03295efe25600294c00a5202e93efd24e00692c01a4a00691c01a4601290efc2420128fee123ea4c8f40095f03256c0595700254c0594f00652c01947be850eea13bba44eae81390164dec91360124ce9313101649ec9126b8c4940085fa2416c0285700214c0284f00612c018478d410c0283f03e0ec028370120cc0282f00a0b40f82bbe40a40282700a0940482320c0840281f01606c0281719404c07a5c0069500382c0220a00e82400e08000d6e0035b401d6500358800c6600719400c5e00317403b5d006d5403b4d012d2403b45012d0400a6a0029980ca5d00695405a4d01a92405a4501a90409a3e0328f409a350268c80096e0025a8009660025880195e0265740795c00656801956006554019540065480794e0265340794c0265280394900e520119460265141194401e5080394100e500099360264d40b92e0264b4018598d01440284dbdc124028457941040281d0420640281502604403b4d006d1400a5e02696809a5600294801a4e00692801a4600690801a3e0068e801a360068c80995a0265580393e00e4c80492d0064a4019250064840184903e1040282d0220a40282502208400c6e00318803c5d00716801c5600715400b6e012da809b66002d8801b5e00ed7401b4e006d3409a6a02699803a4e01293403a4500e90804a3d0068e405a350128c40096e00e5a8099660025880195e006568019560065480394600e5140493600e4d6f51340124b80392d0061640f85100a0f40f83900a0d40483100a0740f81900a0540381100317c00c5b00315c00c53002d7c00b5b002d5c00b5300ed3c01b4b006d1c09b4300297c00a5e00297400a5b00295c06a5500294c00a5201a93c01a4b00691c03a4300e8dc09a3601a8d4009570025580695501a53c0194b00651c0694301a4fc0493e01a4f40093b00e4dc0693501a4cc049320024bc0092d01a4ac0492a00249c009260024940092400248c0085f00216c0085700214c0284f00612c0184702a10c0283f00e0ec028370260cc0282f01a0ac0282700e08c0281f01a06c0281701a04c00c5e00316800c5600314801b4d01ed2401b4501ed0400a4d01292400a450029040095a016564009560025440094d00252800949002518009450025040593e01a4c80592d0024a8039260164940592400a1340884900a11408841016064068110175b800d6d0071b405c690071940dc61002db404b6900ed9404b610029b800a6d00297800a5a01696406a5800294800a5101693801a4a00691806a420168f805a3d00e8d805a350168d006a320165b80696dbc85b00095e002568009560025480d94e0065280194601a508059360164d40592e01a4b40286d0161a40286502a1840282d0160a40282501a0840281d02a0640281501a04401c64bbc5b005c5e00317400b5e002d7400b4e002d0805a59bbc9440095d00e5540093d0024d405859bb4146ed26c00a59000c5f01b17800c5d006d7c05b5b006d5ef0353002d3c00b4b002d1c00b4300297c05a5b01296403a5702694c04a5100293c00a4b00291c00a4300e8fc01a3b0068dc09a3302657eee15e0265740094f0025380094b00251c009430025080993f0064ec0193700e4cc039270164980592500a17c0585b00a15eec05300213c0084b00211c0084300a0fc0183b0060de3203300a0bc0382b00a09c0982300a07c0981b00a05c038130031b804c6a00f19800c6200f17801c5a00715804c52002db804b6a026d9800b6202ed7801b5a006d5804b5200ed3804b4d0029b806a6a01699800a6201697801a5a00695806a5200e91803a4500e91003a4201290404a4000e8d803a350025b80396a0265980096202e5780195a0065580395200e518039450124d803935af44d00492e00e4b40284d00e124028450121040283d02a0e4028350120c40282d0160a40282501a0840281d02a0640281500e04400c5f02716c01c5700314c00b5f00ed6c03b57002d4c03b4f006d2c01b4700ed0c00a5f01296c04a5a01295c09a5600294c04a4f00692c01a4701290c03a3f00e8f804a3d00257c0395b00e55c0095300e53c0194b00651c0394300e4dc0393600e4d40392701249803925aec4900085f02616c0285700214c0284f00612c0184702e10c0283f00e0ec0283700e0cc0282f0120ac0282701208c0281f00e06c0281700e04c00c5f03316c01c5700314c00b5f012d6c05b57002d4c05b4f006d2c01b47012d0c00a5f01696c05a5700294c05a4f00692c01a4701690c03a3700e8d803a3500257c0395b01a568069570325580095301a53c0194b00651c039430164dc0593601a4d6b91340124bc0492e0124b40085f02a16c0285700214c0284f00612c0184702a10c0283f0160ec028370120cc0282f0160ac0282701608c0281f01a06c0281700e04c00c5f00316c00c5700314c00b5f002d6c00b57002d4c03b4f006d2c01b4700ed0c00a5f00296c00a5700294c06a4f00692c01a4701a90c03a3f01a8f400a3b00e8dc03a3500e8cc009570025580395500e53c0794e00652c0194a00651c0194600e50c0394200e4dc0393600e4d40392f01a4b80392d00217c0085b00215c0085300a13c0184b00611c0a84300a0fc0383b00a0dc0383300a0bc0682b00a09c0682300a07c0281d00e06c0881900a05c0281500e04c0381100317c03c5e00317401b5f006d7409b5b01ed6401b57006d5409b5301ed4400b4f002d2c00b47002d0c00a5f00297400a5b00296403a5700e95400a5300294400a4f00293400a4b00291c03a4500290c03a3f0068ec01a370268cc0095f0025740695b01256400957002554009530025440094f00252c0694900251c009430025040c93f0064ec0193701a4cc0992f0324b40092b00e49c0992501a48c0285f00a1740985b0221640285700a154098530221440084f00212c0084700210c0283f0060ec018378c40cc0282f00e0ac0282702608c0281f02a06c0281701a04c00c5f00716c07c5a00715c01c5600314c00b5f002d7807b5b01ed6807b57036d5800b53002d4801b4f006d3803b4d00297c09a5b00e95c00a5300693c03a4d00692c01a4700691401a4300e8fc03a3d0068ec01a390068dc01a350068cc01a3100257c0695b03655c0095300653c0194b0065240194700650c069410064fc0193d0064ec019390064dc0193501a4cc0493102e4bc0192b00e49c0692300217c0e85b00a15c0085300613c0184b0061240184700610c0784100a0fc0283d01e0ec0883900a0dc0283501e0cc0783100a0bc0382b00a09c0b82300a07c0a81b00a05c0681300317c01c5b00715c00c53002d7c03b5b00ed5c00b53006d3c01b4b006d1c01b4300297c06a5b01a95c00a5300693c01a4b00691c01a4300e8fc01a3b00e8dc03a3300257c0095e00e56c0395a00e55c0995600254c0095200653c0194e00e5340393700e4d80393500e4bc0692e00e4b40085f02616c0285700214c0184f00612c0184700610c0283f00e0ec0283700e0cc0282f01a0ac0282701a08c0281f00a0740381b0220640281700a0540381300e04400c5f02716c01c5700314c00b5f002d7803b5b026d6803b5700ed5800b53002d4803b4f00ed3801b4b006d2801b47006d1803b4301ed0800a5f00e96c09a5a00e95c03a5600294c03a4f00692c01a4700e90c03a3f00e8f803a3d00257c0595b026568059570165580095301653c0194b00651c0594300e4fc0393e0124f40392f00e4b80392b00e4a40392300e48805921a444800085f02616c0285700214c0284f00612c018478c010c0283f00a0f40383b00e0e40283700a0d4038330220c40282f00e0ac0282700e08c0281f01606c0281701604c04c5e00317401b5d01ed6401b5501ed4400b4d006d1400a5d01296400a5500294404a490029040095d00256400955002544069490025040492d0024a8039260164940992400a1740885900a154088510021340284500317c0bc5b00715c00c53002d7c04b5b00ed5c00b5300ed3c01b4b006d1c04b4300297c06a5b01695c00a5301693c01a4b00691c06a430128fc04a3d00e8ec03a3a00e8dc03a360168d69123400257c0095e01256c0495a01255ee215600254c0095201253c0794e00652c0194a00651c0194601250c049420124fc0493e0124f40392f00e4b80392d00217c0a85b00a15c0085300a13c0184b00611c0a84300a0fc0383b00a0dc0483300a0bc0582b00a09c0682300a07c0281d01206c0881900a05c0281501204c0481100317c10c5b00715c00c53002d7c09b5b00ed5c00b5300ed3c01b4b006d1c0fb4300297c06a5b02a95c00a5302a93c01a4b00691c06a4302a8fc02a3b00e8dc06a3300257c0295b0225680295700a5580095300a53c0294e00652c0194700a50c0894200a4fc0293b00e4e80293700a4d80293300a4bc0292e00a4ac0292700a48c0692200217c0085e02216c0885a02215c0a85600214c0085202213c0784e00612c0184a00611c0184602210c0784200a0fc0283e00e0ec0383a00a0dc0283600a0cc0283200a0bc0282e00a0ac0282a00a09c0282601a08c0482200a07c0281e00e07400c5fbd916c01c5700314c00b5f026d6c03b57002d4c03b4f006d2c01b47bd0d0c00a5f01a96ef325abc495eeb25600294c0da4f00692c01a4701a90eea23fba48fae823d00e8dec823501a8ce9023200257c0095e00e56ee715a02655ee615600254c0095203653ee514e00652c0194a00651c0194600e50ee414200e4dee3136b204d40692fb844ba9012d00217e8805b00a15c0085300a13c0184b00611e2a04300a0fc0383b00a0dcfb03300a0bc0a82b00a09c0682300a07c0281d02a06ee001900a05c0281500e04c11011 18 262143 7 127 11 2047 22 4194303
def cc_19_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xd1c96625b31019488b52ad9c1ace016387b101d7822bb035c82ac04cf4da27a71086884042e29c4a6bccb5cc326700ec8e64a3249b920089000410e208010008437a0043 0x4c5e00317401b59006d471f25e01297400a4e01292400a420029040695901a5440192d00e4940285d00a1540183903e0c404c5e00317401b5d006d6401b55006d4400a5d01296400a5500294404a490029040395d01a5640395501a5440285d022164028550221440183903e0c71c36c012d8011a6c0129a003a640129800192800e49000c5f00716c01c5700314c00b5f012d6c04b5a012d5f1e356002d4c01b4f006d3801b4b006d1c01b43006d0800a5f00297804a5b01296804a57c7495800a5300294801a4f00693801a4b00692801a4700691801a4300690804a3f0128f804a3d00257c0695bc6c55c0095300653c0194b00651c019430064fc0493b01a4e4049370124cc049310064bc0192d0064ac0192901249c0392500648c0192100217c0f85b00a15c0085300613c0184b0061240184700610c0f84100a0fc0283d0120ec0283700a0d40483300a0bc0282d0120ac0882900a09c0282501208c0482100a07c0a81b00a05c068130025b3141640124f0009380024d0009300071b005c600169b001a60c605b00286c0421800494c01a4e00693001f18000b6001a9800396801a5800095cc4c5500493c00297006c5000294000b6c012da000b64002d8314358002d4003a6c02e983132540031bb1946ac5d19800c6200717801c5a00715801c52c58dab15366006d7801b5201ad3806b4d01a97401a5a00695801a5501693401a4900691401a4101a8e406a310025b80696ac48598009620065780695d02e5380694d0125300b93e00e4e80693900e4e00693201a4c4069300064b80192d0061640785100a1340a84900a1140a84100a0f40283500a0740a81900a0540681100317c01c5b00715c00c53002d7c00b5e00ed6c09b5a00ed5c03b56002d4c00b52006d3c01b4e006d2c01b4a006d1c01b46006d0c01b4200297c03a5b02696803a5700e95800a5300693c01a4e00692c01a4700690c01a4200e8fc03a3e00e8f40095f01a56c0995700254c0194f00652c0194700650c0393f0124f40193b0064e4019370064d4019330064c40392f00e4ac0392900649c0392301a4840085f02616c0285700214c0184f00612c0184700610c0283f00a0f40383b00e0e40283700a0d4038330220c40282f00a0b40382b00a09c0282500e08c0281f02a06c0281701a04c0893800a4d00483c0220e0098340120c001c6c01f1830e26c01a9800896800a5900a86c00e1a00386402218000c5f00716c01c5700314c00b5fc3cd6f0d357002d4c01b4f006d2c01b47006d0c00a5f01a96c0aa5700294c01a4f00692c01a4700690c0aa3f01a8ec0aa3701a8cc0095f00a56c0895a00a55c0295600254c0194f0065380194b00651c019430065080293f00a4ec0893a00a4dc0293600a4cc0292f00a4b80192b00a49c0292301a4880085f0021780885b0221680885702a158008530021480184f0061380184b00612801847006118018430061080883f0120f80883b00e0e80883700e0d8088330120c80182f0060b80182b0060a80282700a098018230060880281f00a0780681d00317c01c5b00715c00c53002d7f4e35bd04d5c00b53006d3c01b4b006d1c01b4300297c06a5bcfc95c00a5300693f2724d00692c01a4a00691c01a46006916fa23f01a8eeca23701a8cc0095f0025780695bcf856b3b157ca0558009530025480194f00653b2714dc804ff1a13e01a4eee413ac444df1013601a4ce951320064bc0192e0064b40085fa2816c0285700214c0184f00612c0184900611c018438fc1040283f4980ec028373f40cc0282f02a0ac0282701a08c0281f00a0740a81bc300640281700a0540681307c04407b5c006d500483c0220e00e8340120c000d6e0035b401d6500358800c6600719400c5e00317400b6a002d9809b5d006d5403b4d012d2403b45012d0400a6e0029a800a6600298801a5e02e97407a5c00696801a5600695401a5400694807a4e02e93407a4c02e92804a4901292011a4602e91411a4401e90804a410129000ba3e02e8f40595d0065540594d01a5240594501a5040993a0324e40993602e4c409926026494018598f81440284dc281240284579c1040282d0420a40282502e08400c5f00316c00c5700314c00b5f002d7800b5d002d6c00b57012d5400b53002d4804b4f006d2c01b47012d0c00a5700295804a5501293c01a4b00691c04a430028fc00a3d0128ec04a3a0028dc00a360028d400a340028cc0095f00256c0095700254c0594f00652c0194702e50c049370124d8099350024bc0492b0124a80692901249c0492601248c0492100217c0085b00215c0085300a13c0184b00611c0b84300a0fc0483b00a0dc0483300a0bc0482b00a09c0482300a07c0581b00a05c0c81300317800c5a00315800c52006d3407b49006d1407b4100296803a5900295800a5100293400a4a00292400a4600291400a4100e8f804a3200253403949002514009410024b40392a00e4980392500e4900284d022124028450221040382901208403d6e0035b401c6d00f1a401c6502f18400b6e002db400b5e002d6803b59012d6000b52002d4403b4e006d2801b46012d0803a6e0129b70726c00297800a5a00295800a5202e93801a4a00691804a4200e8f804a3d0025b40396900e5940696100e4e80393900e4d80393500e4d00493100e4980392500a1b40386900a1940f86100a0f40383900a0d40483100a0b40f82900a094048210071930426c00f17800c5d002d7800b5d002d3800b4200e96704251002574039550024f40093500e16702051c08db00296400317c04c5e00317401b5f00ed6c01b57c14d4c00b4f002d2c00b47002d0c0ca5fc0c9780ca5d00293c00a4e00292c00a4700290c00a4202e8fc01a3b0068dc04a3300257c0395b01a5640395703254c0695100253c0094b00251c009430164fc0193b0064dc0c93300e49c0392600e4940285f00e16c02857c0414c0084f00212c0084700210c0283f0060ec018378f00cc0282f0320ac0282701208c0281f01606c0281703204c00c5f00316c00c5700314c00b5f002d6c00b57002d4c04b4f006d2c01b47012d0c00a5700295804a5501293c07a4e00692c01a4a00691c01a4601290c04a420128fc04a3e0128f40095f00256c0095700254c0594f00652c0194701650c0093f0124ec0493a0124dc049360124cc049270124980592500217c0085b00215c0085300a13c0184b00611c0b84300a0fc0483b00a0dc0483300a0bc0282d0120ac0882900a09c0282501208c0482100a07c0581b00a05c05813 17 131071 7 127 11 2047 22 4194303
def cc_19_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xbf45bc06b7899c379906988196849582908a908090808f828f80898c898089808901888188017a1c7785748649572a3e2687218a218020821f821b0900360000 0xc5f00316c00c5700314c00b5f002d6c00b57002d4c01b4f006d2c01b47006d0c00a5f00296c00a5700294c01a4f01a93401a4b00691c01a4500290c06a3f01a8ec06a3701a8cc009570025580695500653c0194e01a5340693f0124f80693b00e4e80693700e4d8069330124c80692f01a4b80692d00217c0085b00215c0085300613c0184b0061240184700610c0784100a0fc0a83b00a0dc0a83300a0bc0682b00a09c0682300a07c0281d01a06c0881900a05c0281501a04c068110025700495800255000950c904f00393401b58007c6001a9800696801a5800095c0325332313cc4c4d006d6e0035b400c6d0071a400c6500318401c590031473d36d02eda71736502ed8400b5dcf0d5400a6d0069a400a6500298406a5900294406a4d00692801a460069140096e0025b40096c0025780095a01a56406958002548009510025400194e01a5340c94cc844f80693ac484d8069320064b80192d00a1b40a86900a1940a861002174028550061240784100a0740a81900a054068110131b006c580031433926800e9932f254cd49133936c012d8003a64c8895003a5ccd094004d6cc511b001b6c01ed8003a5cccc9400c96c0065800286ccdc1833525ccd014004b68cccd932e35400e9b000a5c01a95007a4c002910069280024933202800a0900092401b17001b5c01317806c5901314806c5101314001b5e006d6730352006d4400a5e0029772f24e0129272e2420129072d15e01a5672c15201a544069500324f4019350324b40c92500a174028550060e64203100a5b0089609045000286402a1500896800a5900295400a1b00085c00a15000c5f01b17800c5d002d7c00b5d006d6c01b59002d5c00b55002d4c00b51002d3c00b4b006d2400b47002d0c00b41ce897c03a5dce096c04a59cd895c03a55cc494c04a5100293c00a4d00292c00a47cac91400a430068fc01a3b0068dc01a3300257c0095d00656c0195900255c0095500254c0095100253c0094b01a5240094700250c009410064fc0c93d0064ec019370064d4009330324bc0692b03249c0692300a17c0285dca816c0885900a15c02855ca414c0885100213c0084d00212c0084700a114008430060fc0183b0060e4018370060ce4003100a0bd2702b00a09d0002300a07c0a81b00a05c0681300317c05c5b01715c00c53002d7c0cb5b032d5c00b53016d3c05b4b016d1c05b4300297c05a5b01695c00a5300691c01a4600691405a3f0168ec05a370168cc0095f01a56c0695a01a55c0c95600254c01947006518009450025100693f01a4ec0693701a4cc0192f0064b80192d00217c0a85b00a15c0085300a13c0584b02a1240284701610c0584100a0fc0a83b00a0dc0a83300a0bc0582b00a09c0582300a07c0681b00a05c0681301f18006a6001a5a0069600025732315400e4d001c6c01f18005a6c01a9800096c0025a0039640025800095cc8855004c5001a54000c5001a5432436c012d83233540029b000a6800e99000a600029732225402f1ab2646600717801c52002db80bb6ac94d9800b62006d7801b5a006d5801b5201ad3806b4d01a97401a5a00695801a5501a92406a410068f401a390168d401a310025b80696ac84598009620065780695d01a5280694901a5200b946012508069410125000b93601a4d4039340064b80192d0061640785100a1340284500a0f40a83900a0d40a83100a0740a81900a05406811 16 65535 7 127 11 2047 22 4194303
def cc_19_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xf065eed2f3583734fab9c55a06aa07373c958c40f3db6a2d9046a842af4d0c96858133de18e20c5045f072f8015c40ac04520827c293414842c42001f4386b202f0c002f 0x317f6745e00317401b5f006d7405b5bd70d6401b57006d5796353e54d4400b4f002d2c00b47002d0f9025fe3c97405a5bbfc96405a57b5c9578b253e2894400a4f00292c00a4700290f8623f0068ec01a37da08cc0095f0025780095d00253c0094e00252f6714900250c009420025040593f0064ec01937cfc4cc0592fbc44aeeb12a01649ecb126af848c0285f00a1740585b2401640285700a15760053d7c1440084f00212c0084700210c0283f0060ec018379240cc0282f4a80ac0282741008c0281f01606c0281719c04c00c5f00317800c5d00316c00c5701f15400c5300314800b57002d5801b55002d3c00b4d01ed2c06b4a002d1c00b46002d1400b44002d0c00a5f00296c00a5700294c05a4f01e93407a4b01e91c09a4501690c07a3f01e8ec07a3701e8cc0095f00256c0095700254c01947006518019450024fc0793b01e4e8069390164dc0793601e4cc069310164bc0c92b01649c0c92300217c0085b00215c0085300a13c0784b03a1240284701610c0784100a0fc0783b00a0dc0783300a0bc0e82b00a09c0e82300a07c0581b00a05c0c81300317c00c5b00315c00c53002d5c00b56016d5401b4f006d3805b4d00297c00a5b00295c00a5300693c01a4b00691c01a430168fc03a3d0168ec04a390168dc03a350168cc04a3100257c0095b00255c0095300253c0194b00651c019430164dc059360164d40592f0164ac0592701648c0085f00216c0085700214c0184f00612c0184700610c0283f00a0f40583b0220e40283700a0d4058330160c40282f03a0ac0282703a08c0281f01606c0281701604c00c5f01717800c5d002d7c00b5d006d6c01b59002d5c00b55002d4c00b51002d3c00b4b006d2400b47002d0c00b4103297c03a5d03296c04a5903295c03a5503294c04a5100293c00a4b00291c00a430068fc01a3b0068dc01a3300257c0095d00256c0095900655c0195500254c0095100253c0094d00252c00947016514009430024fc0193b0064dc019330164bc0c92b01649c0c92300a17c0285d03216c0885900a15c0285503214c0885100213c0084b00211c008430060fc0183b0060dc0183300a0bd2902b00a09d0302300a07c0581b00a05c0c8130035a800d660031b800c6a00319800c620071780cc5d002db800b6d02ed9400b6200ed3404b4900ed1404b410029980ba6500697801a5a00695801a5201693809a4d0169300ba4a01292404a4803291809a4502691005a4201290404a400028f800a3d006568019590065580c951006518019450164f4059350164b4069290164940692100a1375304900a1140c84100a0b41082900a0940b8210171b003b6800ed900596c02f5b800d6d0071b401c6900719401c6100316800c56d64db80cb6d036db003b6a016da403b6800ed980cb6500ed900cb62016d8405b60002d7800b5a002d5800b52006d380cb4d0029b800a6d0029780ba5900294800a5100e8f404a3900e8d404a310325b80596d0165b0069690165975816201a5840d960006528019490065180c9410064d8019350164b40592500a1b41086900a1941086100a0f75203900a0d40c83101317800c5d006d7401b59006d5401b51002d3401b4500297404a5900295400a5101292400a4101657403959016554039510124b40592500a1740885900a1540885100317c01c5b00715c00c53002d7c04b5b012d5c00b53006d3c01b4e006d2c01b47006d0c01b4200297c00a5e01296c04a5a01295f5625600294c00a5200693c01a4e00692c01a4a00691c01a4600690c01a420128fc04a3e0128f40095f03256c0595700254c0194f00652c0194700650c0493f0124f40493b0124dc059350064cc0192f0064b40492b00e4a401927006494019230064840085f03e16c0285700214c0184f00612c0184700610c0283f0120ec028370120cc0282f00a0b40482b0220a40282700a094048230120840281f01606c0281703604c00c5f00317803c5b02716803c5700f15800c5300314800b5f006d6c09b5a006d5c01b56002d4c01b4f006d3401b4b006d2401b47006d1401b43006d0400a5f00e96c03a5700294c03a4f00e93803a4d0068fc01a3e0068ec01a370068cc01a3200257c0995b01655c0095300653c0194d00652c0194900651c0194500e50c049410064fc0193b0064dc0193300e4bc0592d0064ac0392700e4940392300217c0985b00a15c0085300a13c0284d00e12c0384900a11c0284500e10c088410060fc0183b0060dc0183300a0bc0382b00a09c0382300a07c0581b00a05c0d8130120f0088380260d0048300169b00aa6000a5b00896003a1b00386800e1900886000317c01c5b03b16801c5700715800c53002d7f5335bd48d5c00b53006d3c01b4b006d1c01b4300297c0aa5b01695c00a5300693c01a4b00692401a4700690c0aa410168fc0aa3b0168dc0aa3300257c0295b00a55c0095300653c0194e00652c0194700650c0194200a4fc0293b00a4dc0293300a4bc0292b0164a80292700a4980192300217c0085e02216c0885a02215c0e85600214c0085200613c0184e00612c0184a00611c0184600610c018420220fc0483e0220ec0383a0220dc038360220cc0483200a0bc0282e0060ac0182a00609c0182600608c0182200a07c0281e01607400c5f00716f5d45a00715c01c5600314c00b5f002d7805b5bd70d680cb57d6cd5800b53002d4801b4f006d3b2734d00297f5a25bd5c95c00a5300693c01a4b00691c01a430168fed623d0368ef552390368df542350168cefc23100257c0c95b01655c0095300652c0194a0065240194700651801943c9c504019370064d8019350164bc0d92b01649c0d92300217e8b05b00a15c0085300613c0184b00611c0184300a0fc0283d0360ef5103900a0dc028350160cc8803100a0bd2802b00a09d0202300a07c0581b00a05c0d8130124f000c6e0031b40bc6500318800b6602ed9401b5e006d6801b56006d4800b4e002d340ca5d00696801a560069540ba4d03291405a3d01a8e405a3501a8c40096e0025a8009660025880195e0325740494e02e5340494c00e52803946c58514099440125080493e02e4f40493c0264e80693901a4e009936d3c4d4099340124c8069310124c00192e0064b4018599201440283d0420e40283502e0c40281dc3c064028150bc04401c6cd309b34826000e5a003964cc05500394400e4d00393400e49006d6c006db34c36000e5a003964cb451003924006d7801b5d006d5405b5201655b4a155002528009460064f80593d00e4a8039260060e647031c380642d01100e510019240071b3484600169b00396800e5932c15400e4d00192401b5b004c5c00314000a5c00294001c6c01718001a6c0069800396400317400c5900315400c51006d7401b59006d5401b5100297404a5900295400a510065740195900e5540195100a1740885900a154088510060e646031c605b00095c0125500493c0024d34301800a0500bd6e0035b401c6e0071b401c6c0071a401c65d3518801c6101f18000b6e002db400b5e02ed6400b52002d474b26e0169b74926c01a9a405a65d1c98806a6101a9800ca4d00692801a460069140ca3d0328d74616ed145b74416c00e5a80696900e5a003966c5c59403964d085880696101a5800095e0025740095c00256800956cf05572b1540025480194e0325340493ec984f71e13c00e4e803936c544d4039340124c80192e0064b40286d0421a402865042184018499101040281dc34064028150ac0440395c0125601195400e5431c13c00e4d005d6e0035b401c6d0071a401c650031874036d016da405b6502ed8400a6e0029b400a5e01696400a5200294405a4d00692801a4600691406a3a0168d80596e01a5b41196c0025780095a002558009520065380594dc6c4f80693a0264d8069320064b80192d00a1b40586900a1940a8610061240a84100a0740a81900a05406811 17 131071 7 127 11 2047 22 4194303
def cc_19_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc05d985ce96cb07cb00cb00c787c309c300c281c201c200c181b39cb282af07af00a612a502a108a1009c0a78485a3c558951094b8b48864880448829b60053 0x4c6c01b16000c500025300094000717003c50006d7001b5001695000c5e00316800c5600314801b4d006d2401b45006d0401a4d00692403a450069040094d012524009450025040284d02212402845022104018399540c401c6c00f18003b6c006d837a26c00a1b010860de89b000a5c01a950069280024937902800a09004d6001f14004b500029b004a5801294009a4cdc04a36c124012d3001b4c00249004c5e01b16404c5201b14404c50006d3801b49dd8d0801b41dd493804a49dd090804a4101290009a3d0068d77315e01a5677215201a5440094e0025340992a0264980284d00a114018399500c404c5001290007c60012d8004a6801298000a5cdc09500592401b17800c5d006d6401b5101296404a51db85780695d00253806949002508009410064a80392600a174028550060e40a8310131400094001f18004b60002980049680125800095cdb05500692c0071b007c60da8db004b600225a00296403a1b005868016190088600375b800d6d0071b801c6d0071b001c690071978546200718407c60e0cdb803b6de04db004b6900ed977f362012d8404b60026d3401b4a006d1801b45df89bb7d26ddf09b005a6a0129a404a6801699b7b2650169937826201298404a6000297800a5d00297000a5a00295b77255dc495000a5200693809a4d0068f801a3d0025b80096d0025780d959002548009510264e8099360164b76f12a01a4a76d128dac498059250164900692100a1b41086900a194108610061265304100a0b76902900a094c102100717c05c5b00715c05c53016d7c05b5b016d5c05b53036d3c01b4b006d1c0db4300297c00a5e00297405a4f00692c01a4701690c05a3f0168ec06a3a0168dc05a360168cc0095f0025780095d0025700694f00652c0194701a50c0693f01a4ec0693701a4cc0092f0024b80092d00a17c0585b00a15c0585300a13c0184b00611c0a84300a0fc0a83b00a0dc0a83300a0bc0582b00a09c0582300a07c0681b00a05c068139485400894800a5100785c0061500284c006120018440061000895800a5510c13000a1700485800a15002850d880f00383401691000a3442c5000893800a4d00484c0261100283c00e0e00283400a0c001c6c01f18001b6c006da001b6400ad836236c012d8002a6c00a9a003a6400a9800292801649005d6e0035b401c6d0171a401c65d991876536d016da405b65d90d8400a6e0029b400a5e01696400a52002946ec23a0168d80296d0165a8029690165a00296600a594029640025680095600a53a5114200a4f90a1320164a80292600a1b80286d00a1b00085e0021680085600214b6304e0061280184692810b6103e0260e8098364140c80282e0020a8008260020880281e01607400c5f00316c00c5700314c00b5f002d6c00b57002d4c10b4f006d2c01b47042d0c00a5f00296c00a5700294c05a4f00692c01a4702a90c05a3f02a8ec05a3702a8cc0095f00256c0095a00255c0095600254c0294f00a5380194b00651c029430225080293f00a4f80293b00a4dc029330224c80292f00a4ac0592a00a49c0292600248c0085f0021780085b00216800857002158008530021480884f01e1380184b006128018470061180884301e1080883f0120f80883b00e0e80883700e0d8088330120c80282f00a0b80082b0020a800827002098008230020880281f00a0780581d 16 65535 7 127 11 2047 22 4194303
def cc_19_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xfb1e73b3f49a97d4faae7cc12e58112906871b3934dc900e0096d853582971768f5344c5a1a19070c663b1cec8e4046f0633880ade0462021040d0706800144008040008 0x2717401c5a00715801c55002db800b6a002d9800b62006d7809b5d006d3801b4d0029b800a6d03699400a6202692809a460168f40da3a01a8e406a38e848d805a350328d006a310025980d9650065780195a006558019520125380394a00e518049420124f80c93d0124f00d93a01a4e406938e804d80c9350324d00493201a4c4049300024b80092d0061665e05100a0f79f03900a0d4c503100a0741081900a0540d81100317c00c5b00316800c5700315800c53002d7c00b5e002d6c00b5a002d5c00b56002d4c00b52006d3c01b4e01ad3400a5f00296c00a5700294c01a4f00692c01a4700690c07a3f00e8f407a3b0128e407a3700e8d407a330128c40095f00256c0095700254c0094f00652c0194900651c0194301a5040093f0024f40093b0024e4019370064d4009330024c40c92f01a4ac0c92701a48c0085f00216c0085700214c0184f00612c0184700610c0283f00a0f40783b0220e40283700a0d40783301e0c40282f03a0ac0282703a08c0281f02a06c0281701a04c00c5f00316c00c5700314c00b5f002d6c00b5a002d5c00b56002d4c04b4f006d2c01b47012d0c00a5f00297800a5b00296800a5700295800a5300294804a4f01e93801a4b00692801a4700691804a4301290804a3f0128f804a3d00257c0095b00255c0095302e53c0194b00651c069430024fc0493b0124e8069390124dc049360124cc049310024bc0092d0024ac0092a0024a40092801249c0492600e494009230024840085f00216c0085700214c0284f00612c0184702e10c0283f0120ec028370120cc0282f00a0b40482b0220a40282700a094048230120840281f02a06c0281701a04c00c5f00316c00c5700314c00b5f002d7800b5b002d6800b57002d5800b53002d4803b4f00ed3801b4b006d2801b47006d1803b4301ed0800a5f00296c00a5a00295c00a5600294c03a4f00692c01a4700e90c03a3f00e8f803a3d00257c0095b00255c0095303253c0194b00651c0694300e4fc0493d0024ec009390024dc009350024cc0093100e4bc0392b00e4a40092700e48c0692100217c0085b00215c0085300a13c0184b00611e5c04300a0fc0283d00e0ec0383900a0dc0283500e0cc0883100a0bc0382b00a09c0382300a07c0a81b00a05c0681300317c00c5b00315c00c53002d7c00b5b002d5c00b53042d3c01b4b006d1c10b4300297c00a5b00295c00a5302a93c01a4b00691c06a4302a8fc06a3b02a8dc06a3300257c0095b002568009570025580095300a53c0194b00651c0294300a4fc0293b00a4dc0293300a4bc0292e0024ac0292700a48c0692200217c0085e00216c0085a00215c0085600214c0085202213c0784e00612c0184a00611c0184602210c078420220fc0483e0220ec0383a0220dc038360220cc048320020bc0082e0020ac0082a00a09c0282600208c0082200a07c0281e01a07400c5f00316c00c5700314c00b5f002d6c00b57002d4fa234f006d2c01b47e78d0c00a5f00297800a5d00295f6725500294c00a5203293c01a4b00691c06a430328fc06a3bbcc8e80ca37b348d806a3300255c00956d9c5540c94fe745380194b0065280194700651806943cf85080c93fe704f80693bb9c4e80c937e6c4d806933a984c80092f0024b80092d00217c0085b00215c0085300a13c0184b00611e5a04300a0fd2d03b00a0dd1103300a0bc0a82b00a09c0682300a07c0281d02a06f9a01900a05c0281501a04c57011e50db004b600069b001a6800e99001a600064a00592400a5b0089600061b00186800a190018600175b800d6d0071b405c6a0071a405c6800719801c6500719000c5a00315801b6e006db401b6c002d7800b5a002d5800b52006d3805b4de4c9b405a690169978e261006927852410268f7982390268d7782310025b80096d0025780595900254800951016534019450024f4019390024d400931bc04a80592600a1b40586900a197660610061265904100a0f79703900a0d64a03100317c00c5b00316800c5700315800c53002d7c00b5e002d6c00b5a002d5c00b56002d4c00b52006d3c01b4e016d3400a5f00296c00a5700294c01a4f00692c01a4900691c01a4301e90407a3f00e8f407a3b0128e407a3700e8d407a330128c40095f00256c0095700254c0194f0165340194b00651c0194500250c0093f0024f40193b0064e4009370024d4009330024c40592f0364ac0592703648c0085f00216c0085700214c0184f00612c0184900611c0184301e1040283f00a0f40783b0220e40283700a0d40783301e0c40282f03a0ac0282703a08c0281f01606c0281703604c07c5800715001b5c012d6001b54006d4384240e508e003a340071b007c60006db001b68006d9004b60002d700db5401a4e00593400a5b00896000a1b00286800a190048600021700a85401a0b0058240175b800d6d0171b809c6d0131b000c5e00316800c5600314801b6d016da401b65e4cd8401b4de48d2401b45026d0405a6a0169a405a6801699803a6500e99009a6100296800a5601691805a450268fb832320025b80096d00257805959002548009510025380094d0025300594900251400942002504009400164b40092a00e498059250164900286d0161a402865d941840284de44124028450261040982944008400c5f00317800c5b00316800c5700315800c5300314800b5f002d6c00b57002d4c01b4f006d3403b4b01ed2401b47006d1403b4300ed0400a5f00296c00a5a00295c00a5600294c03a4700e91803a4500e8fc03a3e0068ec01a3700e8cf8123200257c0095b00255c0095300253c0094d00e52c0494900251c0094500250c009410164fc0193b0064df4013300e4bc0592d0024ac0392700e4940392300217c0085b00215c0085300a13c0284d00e12c0884900a11c0284500e10c0384100a0fc0183b0060de5703300a0bc0382b00e0a40282700e08d0e02100a07c0581b00a05c68013e00d4004b48026d1007a5c00695003a4c00692001a440069000593400249001c6c01f18001b6c006da001b6400ed800296c0225800286c00a1a00286400e18005d6e0035b401c6d0171a401c65e3918409b6d016da804b69012da005b66016d9405b64002d6800b56e20d3b7f3420169b809a6d00e9b000a5e00296800a5600294b8d24e00692801a46de090805a3e0168f40096e0025b40095e016564009520025440593d0264e8059360164d4059340024b40992a0164a409928002498009250024900092100a1b40586900a197640614b00e50d03100a0b78c02900a0950502100317c00c5b00315c00c53002d7c00b5b002d6800b57002d5800b53012d3c0bb4e006d2c01b47012d0c04b4200297c00a5e00296c00a5a00295c00a5600294c00a5201293c07a4e00692c01a4a00691c01a4601290c04a420128fc04a3e0128f40095f00256c0095700254c0594f00652c0194702e50c0493f0124f40493b0124e8049370124d805935b304d0009330024bc0092d0124ac0492a00e4a40092700249800925002490009230024840085f00216c0085700214c0284f00612c0184702e10c0283f0120ec0f83900a0dc048330120c40282f00a0b40482b0220a40282700a094048230120840281f01606c0281703e04c03c6c016da005b6400e9b003b6c02ed800296c0225800e86c0161a0058640221800dd6e0035b401c6d0071a401c6500718400c5a00315b8936e026db40bb6c016da803b6900eda005b66026d9405b64026d8803b6100ed8000b5e002d6800b56002d4801b4e026d3409a6e00e9b403a6c0129a403a65e2098804a6102e98001a4a00692401a4602690401a360068d40096e0025b40095e036564009520025440593d01a4e40593501a4c40392a00e4980286d0421a4028650421840283de1c0e4028350260c401c6ce10db3803600169a005a64dd895005a4401649003a3401649004c6c006db3843600169a005a64dd495005924006d3801b4d006d1403b4200296800a5600e91b822450068f803a3d0164b4059250060e656031da80a4c302101691001a340071b38046000edb004a68016993742540068d005924 17 131071 7 127 11 2047 22 4194303
def cc_19_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xbcc15d22ae9017480b9c15ce02db196b05b4034f35e3b7d1d808c84c600a2614f8367c003d021d22cbed55dc32ec056d129bb639299234c46962104029c00e0c06020006 0x595ceec54006d6cea51b001b6c01ed8009a6c0069800595cee85400286cef8183bc15ceec14006a68ee8993722540165b00095c0125500794c0025100493c0024d3b901800a0500296c0225826114000a1900e8540225a00296400a5500286c0021700285400317c04c5e00317400b5f002d7401b5b006d6400b57002d5400b53002d4400b4f002d2c01b49002d1c00b43002d0400a5f00297401a5b00696400a5700295400a5300294400a4f00292c04a4900291c00a4300290401a3f0268f401a3b0068dc01a350028cfc115f016577bf15b01a567bd157016557b815301a5440094f0025340094b00251f7114500250c0193f0064ec019370064cc0492f0264ac0992701248c0285f00a177b705b0221640285700a157b60530221440084f0021340084b00211c0284500210c0183f0060ec018390060dc018339800c40282f0260ac0282701208c0281f24c06c028171b004c00c5f00f16c03c5700314c00b5f00ed6c03b57002d4c01b47006d1801b4500297c04a5b01296804a5702695800a5300691c01a4600291400a440068fc01a3e0068f40095f02656c0995700254c0394f00e52c0394700e50c0393f00e4ec0393700e4cc0492f0124ac0492701248c0085f02616c0285700214c0284f00e12c0b84900a11c0384300e1040283f00e0ec0283700e0cc0282f0120ac0282701208c0281f03a06c0281703a04fb326c01a983702540025b00096801659000960002573b115400314004a400071b007c6000edb004b600029b000a6801699000a60002973b125401317401c5a00715801c55002db804b6aec8d9800b62006d7804b5d006d3801b4d0369ab6f26600697801a5201293804a420128f804a3d0128f00da350128c804a310128c00096e0365abb01660025880195e006568019560065480194e00652803946006508049360364d4059340124b80492d0061640785100a0f40e83900a0d40483100a0b40282500a0740e81900a0540d811eb89b006a600465b00396800e590069600064f00393401b17800c5d006d7401b59006d5401b5100e97404a5900e95404a51002574049590025540095101a5240094100a1740885900a154088510060e40a83100317c01c5b00715c00c53002d7c04b5beb4d5c00b53006d3c01b4b006d1c01b4300297c06a5b01a96806a57db495800a5300693c01a4e00692c01a4700690c01a420128fc04a3e0068ec06a370128cc04a3200257c0095e01a56c0695a01a55fac15600254c0095200653c0194e00652c0194a00651c0194600650c019420064fc0193e0064ec0193a01a4dc039360064cc019320124bc0492e0124b40085f02a16c0285700214c0184f00612c0184900611c0184302a1040283f02a0ec028370120cc0282f00a0b40682b00a09c0282501a08c0281f00a0740681b0220640281700a0540681301a04400b6cea4d9000a3c01a8e000a340028c000a5c0029b006a6800299000a60ea496000a500165b00d960db055004c5d00716801c5600715400b6eea8dab7b366002d8801b5e006d6801b56006d4801b4e00ed2801b46006d0800a6e0129aba826600298801a5e01297401a4e0069340da3e0128f406a3ce845ab6b16600657801952012538049420124f80493d0124b80492d0124b00d929012488049210124800185901e1440283d03a0e40283503a0c40282d03a0a4028250120840281d00a05400c5f00716c01c5700314c00b5f012d6c0cb57002d4c01b4f006d2c01b47006d0c00a5f00297805a5b03296805a5701695800a5300294801a4f00693801a4b00692801a4700691801a4300690801a3f0068f805a3b00e8e801a370068d801a330068c80095f01656c0c95a01655c0595600254c0194f0065380194b00651c019430065080493f0124f80593b0064dc049330124c80492f0124b80492d00217c0c85b00a15c0085300613c0184b00611c0184300a0fc0f83b00a0dc0483300a0bc0282d0160ac0582900a09c0282501608c0882100a07c0281d01606c0281700a0540581300317c01c5b00715c00c53002d7c04b5b03ed5c00b53006d3c01b4b006d1c01b4300297f9f25bda495c00a5300693c01a4b00691c01a430128fc0fa3b03e8dc04a3300257c0295b0225680295700a5580095300653c0194e00652c0194700650c0194200a4fc0293e0064ec0293700a4cc0493200a4bc0292b0224a80292700a4980292300217c0085e02216c0885a02215c0e85600214c0085200613c0184e00612c0184a00611c0184600610c018420060fc0183e0060ec0183a00a0dc028360060cc018320220bc0682e0220ac0582a02209c0582602208c0682200a07c0281e01207400c5f00716c01c5700314c00b5f012d6fc5357002d4c01b4fed0d3401b4b006d2801b47006d1801b4500297c00a5e01296fc425af0895fb525600294c00a5200693c01a4eed093401a3f0068f801a3d00257f9e15bda055c0095300653c0194b00651c019430124fef413bb384dc049330124befc12debc4afab129e9c49fa612501248e9512100217e8c05b00a15c0085300613c0184b0061240184700610e5f04100a0fc0f83b00a0dc0483300a0bc0282d03a0afa502900a09c0282501208cb502100a07c9201b00a05c6901301a0b008828032090068200035a800d660031b800c6a00319800c6200717809c5d006d6801b59006d5809b51006d1801b450029b800a6d03699400a6201693406a4901691406a4100e8e803a360025980d9650065780195a0065580195200e5380994d00e5300994a01a524069480265180c94502e5100394201a504039400124f80393a00e4d8049320024b80092d00a137a304900a1140984100a0741081900a0540d81101a8f00492c01248006a3c0224a00292401a0b00882803209006820 17 131071 7 127 11 2047 22 4194303
def cc_19_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e0ee4ed39242e460690c1a25bb7e565f4897c025ea8b79e19e78078e21c8b667d4d79cb5512d33c14313d00183633cb05121b4c614b1781846af091142106016dc0286008040004 0x3d6e0335b406d6c00f1b800c6d00317400c5900315400c51006db403b69006d97e1361006d77e0359006d540cb510029b800a6d00297800a5d00297003a5900295400a5200294400a5000293803a4900290800a4100e5a80396900e5a00396600e594039640325840395600e5540094a0025180c93ed2c4c80092d00e4a80392600e4940392400a1b40386900a197d606100a177df05900a1540c8510320647c01100317c00c5d00316c00c5900315c00c5500314c00c51006d7c01b5d016d6c07b59006d5c01b55016d4c05b51002d3c00b4b002d1c00b4300297c00a5d01696c04a5900295c00a5500294c00a5100293c00a4b00291c00a4300e8fc01a3b0068dfc623300e55c0395600e5540094f00252c0094a00251c0094600250c0593f0164f80193b0064dc05933d244c80092f00e4ac0392a00e49c0392601648c0285f00a1740585b0221640285700a154058530161440084f00212c0084700210c0283f0060ec018379a80cc0282f00e0ac0282745008c0281f01606c0581900a05c058131e80474825001a9200ca4400e8d00795c0065500594c00652001944006500009340071b007c60006db001b68006d9005b6000a5b00896000a1b00286800a1900586000f5b800d6d0071b403c69007197dc461002db800b6d002d7803b59002d4800b510329b403a6a00e9a403a6800e99803a6500e99000a5a00295b5824ed1c9080ca3d00e8e803a3600e8d403a3400e5b80c96d0165b00095e0025680095600254bdb14e00652801946d085080393e0324f40c93c0024e8009360024d4009340024c80392e00e4b40286d00e1a402865f54184980291e40840281df68064028151c404400c5f00316c00c5700314c00b5f002d6c00b57002d4c03b4f006d2c01b47036d0c00a5f00296c00a5a00295c00a5600294c06a4f03693801a4b00691c06a4301a90806a3f01a8f403a3b00e8e803a3700e8d806a35b408d000a3300257c0095e00256c0095a00255c0095600254c0095201a53c0794e00652c0194a00651c0194601a50c0694201a4fc0493e01a4f40093b0024e8009370024d8009350024d0009330024c80392f00e4b80392d00217c0085b00215c0085300a13c0184b00611c0a84300a0fc0383b00a0dc0a83300a0bc0682b02a0a40282701a08c0682100a07c0281d01a06c0881900a05c0281501a04c068119a45400894800a5100785c0061500284c006120018440061000896800a5907812000a1b00686800a19002860f4c0b00582400ed1000a441dc4c00892800a4900683c0320d00282c0160a00282400a08001c6c01f18001b6c006da001b6400ad83d326c01a9800296c00a5a00396400a5800293c00e4d003d6e0035b401c6d00f1a401c65f5d18400b6e002db400b5e00ed6400b52002d47d626d00e9a403a65f549870123d00e8d40296d00e5a80296900e5a00296600a594029640025680095600a53a6814200e4e80293600a4b87612200a1b80286d00a1b00085e0021680085600214bd404e0061280184698c1080283e0020e8008360020cbd202e0320a80c8261c40880281e00e07400c5f00316c00c5700314c00b5f002d6c00b57002d4c03b4f006d2c01b4703ed0c00a5f00296c00a5700294c10a4f00692c01a4704290c0fa3f00e8ec03a3703e8cc0095f00256c0095a00255c0095600254c0294f00a5380194b00651c029430225080293f00a4ec0393a00a4dc029360024cc0292f00a4b80292b00a49c029230224880085f0021780085b00216800857002158008530021480884f01e1380184b006128018470061180884301e1080283f00a0f80083b0020e8008370020d8008330020c80882f01a0b80882b0160a8088270160980882301a0880281f00a0780381d00317fe345e00317401b5f006d7403b5bf34d6401b57006d57e5353f90d4400b4f002d2c00b47002d0c00a5f00297800a5d00293c00a4e00292fe324900290c00a4200290403a3f0068ec01a37f148cfde15ff745740395bb9c56403957b5c557d9153f605440094f00252c0094700250f5713f0064ec01937d044cf0612fc004b40392b00e49ecf125afc48c0285f00a1740385b4901640285700a157d1053f401440084f00212c0084700210c0283f0060ec018379880cc0282f00e0ac0282744c08c0281f25806c028171c004c00c5f00317800c5d00316c00c5701f15400c5300314800b57002d5801b55002d3c00b4d01ed2c04b4a002d1c00b46002d1400b44002d0c00a5f00296c00a5700294c01a4700691801a450028fc07a3b01e8e804a3900e8dc07a3601e8cc04a3100257c0095b00255c0095300e53c0794d01e52c079470325140394301e4fc0793b01e4dc079330264bc0392b00e49c0992300217c0085b00215c0085300a13c0784b03a1240284700e10c0784100a0fc0783b00a0dc0783300a0bc0382b00a09c0982300a07c0e81b00a05c0e81300317c00c5b00315c00c53002d5c00b5600ed5401b4f006d3803b4d00297c00a5b00295c00a5300293c01a4b00691c01a4300e8dc03a3600e8d40095f00256c0095700254c0194f00652c0194700650c0393f00e4f40393b01a4e4039370164d40393300e4c40392f00e4ac0392700e48c0085f00216c0085700214c0184f00612c0184700610c0283f00a0f40383b0220e40283700a0d40383300e0c40282f00e0ac0282700e08c0281f03a06c0281703a04c00c5f00f17800c5d002d7c00b5d006d6c01b59002d5c00b55002d4c00b51002d3c00b4b006d2400b47002d0c00b4100297c00a5d00296c00a5900695c01a5500294c00a5100293c00a4d00292c00a4700e91400a430028fc01a3b0068dc01a3302657c0595d02656c0695902655c0595502654c0695100253c0094b00251c009430064fc0193b0064dc019330264bc0392b00e49c0992300a17c0285d02616c0885900a15c0285502614c0885100213c0084b00211c008430060fc0183b0060dc0183300a0bc0382b00a09c0982300a07c9501b00a05c6f01301b17800c5d006d7401b59006d5401b51002d3401b4500e97404a5900e95404a51002574039590025540095101a5240094100e4a80392600a1740885900a1540885100317c01c5b00715c00c53002d7c09b5b00ed5c00b53006d3c01b4b006d1c01b4300297c06a5b01a95c00a5300693c01a4e00692c01a4700690c01a4201a8fc03a3b00e8e803a3700e8d801a3300257c0095e01a56c0695a01a55fcb15600254c0095200653c0194e00652c0194a00651c0194600650c0194201a4fc0493e0064ec0193a0064dc019360064cc0193200e4bc0392e00e4b40085f02a16c0285700214c0184f00612c0184700610c0283f00e0ec0283702a0cc0282f01a0ac0282701a08c0281f00a0740681b0220640281700a0540681301a04400c5f00716c0cc5a00715c01c5600314c00b5f002d7805b5b032d6805b57016d5800b53002d4801b4f006d3801b4b006d2801b47006d1801b43006d0800a5f02696c03a5700294c01a4f00692c01a4700690c01a3f0068f401a3b0068e401a370068d405a330128c40095f01656c0595700254c0194f0065380194b00651c019430065080393f00e4f80393d0064bc0392b00e4a80392700e4980592300217c0c85b00a15c0085300613c0184b00611c0184300a0fc0283d0160ec0583900a0dc028350160cc0883100a0bc0382b00a09c0b82300a07c0581b00a05c0581300317c01c5b03b16801c5700715800c53002d7c09b5b00ed5c00b53006d3c01b4b006d2401b47006d0c0bb4100297fa325be1c95c00a5300693c01a4b00691c01a4302e8fc03a3b00e8dc0ba3300257c0295b00a55c0095300653c0194e00652c0194700650c0194200a4fc0293b00e4e80293700a4d80193300a4bc0292b00a49c0292300217c0085e02216c0885a02215c0e85600214c0085200613c0184e00612c0184a00611c0184600610c0184200a0fc0283e0060ec0183a0060dc018360060cc018320220bc0682e0220ac0582a02209c0582602208c0682200a07c0281e00e07400c5f00716fce45a00715c01c5600314c00b5f002d7803b5bf34d6809b57f30d5800b53002d4801b4f006d3bb434d00297c09a5b00e95c00a5300692c01a4a00692401a4700691801a43ed090401a370068d801a3500257fa215be1855c0095300653c0194b00651c0194300e4fed613d02e4efca13902e4dfc913500e4cee413102e4bc0392b00e49c0b92300217e8d05b00a15c0085300613c0184b00611c0184300a0fc0283d02e0efc803900a0dc0283500e0cd1c03100a0bc0382b00a09c0b82300a07c9401b00a05c6e0130169b004a6804699004a60eb84a00592400f5b800d6d0071b401c6900719400c61002db800b6d002d7803b59002d4800b5100ed3401b4a006d1801b4500e9b804a6d0469b000a5e00296800a5600294801a4e00e93401a3e0068f7c616d00e5a4039650365840493d00e4d40492deb44a40c9250124840286d00e1a40286503e1840184903e1040282d03e0a40282501208400c5f00316c00c5700314c00b5f002d6c00b57002d4c01b4f012d3401b4b006d1c01b45002d0c00a5700295804a5500693c01a4e01293404a3f0128f804a3d00257c0095b00255c0095300653c0194b00651c019430124fc0493b0124dc049330124bc0492d0124ac0692901249c0592501248c0492100217c0085b00215c0085300613c0184b0061240184700610c0784100a0fc0483b00a0dc0483300a0bc0282d0120ac0882900a09c0282501208c0482100a07c0e81b00a05c0e8130029b004a6800299000a60ecc4a0059240135b800d6d0031b401c6900319400c6100716400c51002db401b69002d9400b61012d6400b51012d3401b4a006d1801b450029b800a6d0029b000a5e00296804a5901296000a5200294400a5000693804a4d02693001a3e0068f7c316d0365a77b1650365840095dddc5540492dec84a7a81250124840286d03a1a40286503a1840085d00a1540184901e1040282d03a0a40282501208406d6c01317000c50f005a005964dcc513bc154f009b006a60016593b1154 18 262143 7 127 11 2047 22 4194303
def cc_19_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x81d59dfcf6d3598d4f5973d3e4f45b3cecd43153c9dcf1e12c74081c41856360b34c0ebc03a000a0901428000a 0x317c00c5b00315c00c53002d7c00b5b002d6800b57002d5800b53006d3c01b4e012d3400b4b006d1c01b45006d0c01b4200297c00a5e00296c00a5a00295c00a5600294c00a5200293c00a4e00293400a4c00292c00a4a00691c01a4600691400a4300290804a3f0128f804a3d00257c0095b00255c0095300653c0194b00651c019430124fc0493b0124dc049330124bc0492d0124ac0692901249c0592501248c0492100217c0085b00215c0085300613c0184b0061240184700610c0f84100a0fc0483b00a0dc0483300a0bc0282d0120ac0882900a09c0282501208c0482100a07c0f81b00a05c0f81300317c00c5b00315c00c53002d7c00b5e002d6c00b5a002d5c00b56002d4c00b52002d3c00b4e006d2c01b4a002d1c00b46002d0c00b4200297c00a5b00296800a5700295800a5300693c01a4e00692c00a4700690c01a4200e8fc03a3e00e8f40095f00256c0095700254c0194f00652c0194700650c0393f0164f40393b00e4e40393700e4d40393301a4c40392f00e4ac0392700e48c0085f00216c0085700214c0184f00612c0184700610c0283f00a0f40383b00e0e40283700a0d4038330220c40282f00e0ac0282700e08c0281f26c06c0281720004c00c5f00316c00c5700314c00b5f002d6c00b57002d4c01b4f006d2c01b47006d0c00a5f00296c00a5a00295c00a5600294c01a4f00693806a4d00292c01a4700691401a4300690806a3f01a8ec06a3701a8cc0095f0025780095b00256800957002558009530025480094f0025380094d0025300094b002528019470065180194500250c0094201a4fc0493e01a4ec0393a01a4dc0393601a4cc0493201a4bc0692e01a4b40085f00216c0085700214c0184f00612c0184900611c0184302a1040283f02a0ec0283702a0cc0282f01a0ac0282701a08c0281f00a0740681b0220640281700a0540681301a04400c5f00316c00c5700314c00b5f002d7800b5b002d6800b57002d5800b53002d4800b4f002d3801b4b006d2800b47002d1800b43002d0800a5f00296c00a5700294c01a4f00692c01a4700690c05a3f00e8f405a3b0128e405a3700e8d405a330128c40095f00256c0095a00255c0095600254c0194f0065380194b00251c019430065080593f0164f80593d0164bc0592b01649c0592300217c0085b00215c0085300613c0184b00611c0184300a0fc0283d0160ec0583900a0dc028350160cc0883100a0bd2f02b00a09d1602300a07c0581b00a05c0581300317c00c5b00315c00c53002d7c00b5b002d5c00b53006d3c01b4b006d1c01b4300297c00a5b00295c00a5300693c01a4b00691c01a43c288fef723bb788dec123300257c0095b002568009570025580095300653c0194e00252c0194700650c0194200a4fc0293b00a4dc0293300a4bc0292b00a49c0292300217c0085e00216c0085a00215c0085600214c0085200213c0084e00212c0084a00611c0184600210c008420220fc0483e0220ec0383a0220dc038360220cc048320220bc0682e0220ac0582a02209c0582602208c0682200a07c0281e01e07400c5f00317800c5d00315c01c5500314c00c52002d5c00b56006d5400b4f002d3800b4d00297c00a5b00295c00a5300693fce24d00692c01a4700691401a4301e8ffcd23d0468eff22390468dff123501e8cfc423100257c0095b00255c0095300653f5d14d00652c019470065140194301e4ff5c13d0464eff01390464dfef13501e4cf3e131c244bef612bb7449ec012300217c0085b00215c0085300613c0184b0061240184700610e7104100a0fc0283d03a0efee03900a0dc0283501e0cddd03100a0bd2e02b00a09d1502300a07c9a01b00a05c7f01300317c00c5b00316800c5700315800c53002d7c00b5e002d6c00b5a002d5c00b56002d4c00b52006d3c01b4e012d3400a5f00296c00a5700294c00a4f00692c01a4900691c01a4301290400a3f0028f400a3b0028e401a370068d400a330028c40095f00256c0095700254c0194f00652c0194700650c0793f0164f40793b01a4e4079370164d40793301a4c40492f0264ac0992701248c0085f00216c0085700214c0184f00612c0184700610c0283f00a0f40783b0220e40283700a0d40783301e0c40282f0260ac0282701208c0281f03a06c0281703a04c00c5f00316c00c5700314c00b5f002d6c00b57002d4c09b4f006d2c01b47012d0c00a5f00296c00a5a00295c00a5600294c06a4f00692c01a4701a90c04a3f0128f806a3d0028ec06a3701a8d404a330128c80095f0025780095b00256800957002558009530025480694f01e5380194b006528019470065180694301a5080093f0024f80093d0024f00093b0024e80693700e4d8069350024cc009320124bc0492e0124b40085f00216c0085700214c0284f00612c0184702a10c0283f0260ec028370120cc0282f01a0ac0282701a08c0281f00a0740681b0220640281700a0540681301a04400c5f00316c00c5700314c00b5f002d6c00b57002d4c09b4f006d2c01b47012d0c00a5f00297800a5b00296800a5700295800a5300294805a4f01693801a4b00692801a4700691805a4301e90800a3f0028f805a3b00e8e800a370028d800a330028c80095f00256c0095a00255c0095600254c0594f00652c0194701650c0493f0124f80593b0024dc049330124c80492f0124b80492d00217c0085b00215c0085300a13c0184b00611e6f04300a0fc0983b00a0dc0483300a0bc0282d0160ac0582900a09c0282501608c0882100a07c0581b00a05c0581300317c00c5b00315c00c53002d7c00b5b002d5c00b53026d3c01b4b006d1c04b4300297c00a5b00295c00a5304293c01a4b00691c10a430128fc09a3b0268dc04a3300257c0095b002568009570025580095300a53c0194b00651c0294300a4fc0293e0024ec0293700a4cc0493200a4bc0292b00a49c0292300217c0085e00216c0085a00215c0085600214c0085202213c0784e00612c0184a00611c0184602210c078420020fc0083e0020ec0083a00a0dc028360020cc008320220bc0682e0220ac0582a02209c0582602208c0682200a07c0281e01207400c5f00316c00c5700314c00b5f002d7800b5d002d5fe3355002d4c00b52026d3c01b4b006d1c04b4300295c00a56f8c95409a4ffb093801a4b00692801a4700691804a43f1090800a3f0028f800a3d00257c0095b00255c00953d6853c0194b00651f4e1430124ff0813d0264ec09937b444d4049330124beff12d0264afeb12902649fea12501248ea612100217c0085b00215c0085300a13c0184b00611e6d04300a0fc0983b00a0dc0483300a0bc0282d0260afe902900a09c0282501208ced02100a07c9901b00a05c7d013f889b006a600065b00196800e590019600064f00393400a5b0089600061b00186800a1900186000f5b800d6d0071b403c6a0071a403c6800719801c6500719000c5a00315801b6e006db401b6c002d7800b5a002d5800b52006d3803b4d0029b800a6d00297803a5900294800a5100e93401a450028f401a390028d400a31f845b40396900e597dc1610065274d1410324f7e71390324d742131c144b40392500a1b40386900a197d70610061266c04100a0f7e603900a0d66303100317c00c5b00316800c5700315800c53002d7c00b5e002d6c00b5a002d5c00b56002d4c00b52006d3c01b4e00ed3400a5f00296c00a5700294c01a4f00e93401a4b00691c01a4500290c00a3f0028f401a3b0068e400a370028d400a330028c40095f00256c0095700254c0194f00652c0194900651c0194301e5040793f0164f40793b01a4e4079370164d40793301a4c40b92f00e4ac0392702e48c0085f00216c0085700214c0184f00612c0184900611c0184301e1040283f00a0f40783b0220e40283700a0d40783301e0c40282f00e0ac0282702e08c0281f03a06c0281703a04c01c5f00f16c01c5700f14c00b5f002d7800b5d00ed3c01b4b006d1c03b4300297c00a5e00297400a5c01293c01a4b00691c04a430028fc00a3e0028f40395f00e56c0395700e54c0b94f00652c0194702e50c0393f0124f40393b00e4dc0393500e4cc0492f0124ac0492701248c0285f00e16c0285700e14c0284f00612c0184702e10c0283f00e0ec0283700e0cc0282f0120ac0282701208c0281f03e06c0281703e04c07c6800719001b6c01ada001b64006d834c140f884e0059340071b007c60006db001b68006d9006b60002d700bb540128e003a3400a5b00896000a1b00286800a190068600021700f8540120f003834 18 262143 7 127 11 2047 22 4194303
def cur_19 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_19_31 (Nat.sub p 992)) (cc_19_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_19_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_19_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_19_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_19_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_19_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_19_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_19_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_19_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_19_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_19_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_19_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_19_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_19_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_19_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_19_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_19_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_19_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_19_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_19_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_19_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_19_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_19_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_19_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_19_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_19_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_19_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_19_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_19_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_19_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_19_0 p) (Nat.blt p 32)
def f_19 : Nat → Nat × Nat := unpackForestF 0x7dc8e7ee46bf7139fb89afdc0e401697f4a4efa494fd2497e905200a4bf989cfcc0e7d06a7e8351f4124fc44e3df6c3efb59f7c2cfa057fd02bbed461f68a77b4067d02a7e8151f4a30fa49b7d24c3e904ef4d367a40bbd00a7e805100523f9116bc86b5e4356f2cab7904e7c826be40390051ff8c5b7a56afd2a5af0cb6f4a95fb62bfe026ced8adf7c183b62afdd95ceec28772993b9031db153ed82df6c14fa54add2a4decd36760d9bb14a9d8166e9495f5c9b3ac6afd6156e9494f50daba94b1d4266e9493f4a497a505200a33e8c24f34d3f9f46dcf936e7c1cf34d0f9a29dcd13ee689b73406401297cba39e5c1cebed4f5f6a3ca238e45b0f22d2791093afa5fd7d2ef191878c49dc6029d7d29ebe947876ddc3a62e1c1cebe8ff698c5c2360da5b7704917696d9c0460da5b16d29bb694dbb4a6cda532ef29b379051b4a62da52aee4d0b7249db9242dc8af6e454b694a9b8254da4956dc57b69251b6154da4936d4db369053afa33d7ca4ec3187616dbb0b61d84276c4db36107daf853d7c2880251f518b5a8b5ad45ab6a296f586ddac162d452beac95b51473a8a35d49adea4d5f510720093fd3c9ae18d6f428c5a6360d0937694557424d9a4460d09316845bb422dba116cd0c0c68458b0c6afa036dc312be1856b3c6db9e355c30abe5297f396d994a5bcdc3065295f344b99a050cc9b26640a3294a796352cb12765890b2c2bd96152ca522e5216f290a786156c30a6e4319b216cd9136cc89aa644953212cd8613fc7d2f636d5b1b4ad8e36cc6cabe184fb128d58c16cc4a33624dab126cd89b58c4d2a62459b0c26f86136c35ade1c9b30d6af8601900499e14126f98b77cb5ac1d365f2d5f016a782251c052f604db3010a77cb56be52d5f295af949d7ca42bec9a5f250ef90520092fbdc24dc116ef526970343b812d5e45b2e04af76353bbd28dd857aed4d976053b812b5c08fee047d7023db80ad5c055ae029d70142b809b5c455ae025d7001900495dbc126c38b76e049b6e2cd86d6ad86a16c050b0dab586d3ad505361b43b4d2b586d0ac34b568150b0d2b58690ec32b566150b0cab58650ec325d61929b1a2958c17ac306762056b0c1880249ec109347c5ba3dabd1e95ebd29947a37aec9e51e8dab927947a35adc1cd52d2eb505354a33aa497d5e4feaf2675781babc09d524baac49756247aa496d5413aa904747a34a9d1a51e56aa546947957a6dadd36d4ea049750243a6c9253c8d29b0b74e234a6c29d1e55a8f29d4b156a58aa52c0628f2854793ea3c9ed1e4ba914694792da3c0c80248e7369f39b439cd27ce690e7347f39a3ba1e344e68de8568939a339f897cfc4ae816d13f1279fd1a4fc48e7309d3983e9e4a7cf453279287398369cc174e8d3e754713a3439cc1300212d318b53803c9b91acdc0d5316b731c629ac324c69b6698c13196298c374c61b6630d93202c98c31262d5e612b5303564c5a0cb71465d0992da4696c12a6296e4a8c52c054929b6ca91b2546d92a354929a0ca51824a2c52506e92836c9c9124d4632506c92c1e494189314af2045b915b648a9b2450d92045790c2e482d16412b5202564c520c6d5aa3d0d91b4668d9b346c0d6378b51bb568dd2d46c0d13147f15d6a8cc36456d9a2b4cd15a468ac12c5916a2c4ad1615a8ac122628ee12ad51456884a3544c1b2128cd09451849b54441b2126cd0926a87c3642499a1d8a10914284827424136156ad0aa5a8552b42a56a152ad0904c84c324241093146efbd6a8222d410d060d0490423e820994100fa090a9040327dda24088d2052490206c7dd33404d11f704afc45a7eda53f68c5fb25cfd9227ec113f08d1f9468fc15a7dc122628cdea682f52417cc1a3d48fdf1048f523b7be343d48ddeb688f62347ac123d48cd312b4f40347791fbcc091de476f1c6878c263bc8dddf688f023477c123bc8cd310b4ecb6d765aabb29b5d94aa9885764d2fbacdb1934b6e996c74cb032695dd04b8e8150731b23984a1cd4a8e612464d29b88d49c449ce412471121388575c56a0e205264d22b2657dc14d8c995b6f93637c981932aedda506ecae36e991b7278dc1546dc9a32654daf6a4d7a5d6bca7364491af284d83506bc29326515aa6a8d526c6a9323549519325ed2a54694b634a591a52a8c992b675b433ad819d6a8d02406752a33c9019d2a8c992766d283288d1942d8cc14065c9232859195248ca15464c91a621598a8ccc536662922b148d58b6d8c5b5462d2a3141993107ec3a5e61caeaf4d597a4acc21445e8adb049b17a2aebdb5a5edab2f69597b47cbd95a5ecab2f44d53107cb6c6a5d9362ec1b16d8ccb6b6a5b5b32da9356d47ab6a355b9ac2dc9516d0cc988375a9202d44b53106cad366569a32b49995a48cb126c5892a2c45515a0ccaf2445791a2bc5115a09cada4c56d1a2b41193105eac234529adaac5b14a6aea9a5d54caf2949594d6b4a6b565352d29a9594d27ca523652c932945593105c9ab6a519b628c1b1356cc9ab4a50a342841313568c9aa6a4d53326a9293548c9da584ecaa26a199384909c1444d42726c4d13508c988274c8a02644e93104c008334bd22a3316d194b695b624ac3723295d298cc8ca4f49d3323290d192b48c85a4849fa44551212668c856478ada3c55d1909c8c84246cab2320b91904c0082b45c2622c9149d8b68a26d275aba240949d4b682b6e43c22a0adb1056c485b6c42db020a589050dc8286d4143620c131050c44ea5740e3313a93d010d87f2663fcad1fc0909d4867e0242751d93a8dcef8b477a5b3d5b61ea5b0f50d877a573c52b1e4528f104877a413bc9a13a5089d0b475a6d3ad2a93a15ccb6b665b5332caf9cc9b0cb2b67236032cab9c2d40e12b86fa6437ca619654cd94bc6ca52364a71b2508d90a46594535daa1964fcd32d86996434caa1964cccc6b46805c330a299a550cd2886613132c1913a158c72b66426c31cab93a138b64b662044309b61841b0b64ae5f9492fca296c158b929e5c94b2ed2e17251cb92865b0542d81616c0909d08457b662bd331609b0b04a8581542bc3313a0bcad4d854b572acaf152958a92ac4e82e281b514c1b0a06cc5026a28133142960a12a8500662741393a0989d03a0082326da290716c836b64ba6225c37106d5c958cc41b4f24db3106d0c832b44185a2351f91c9508d466418562292d91495c8309c4184221d2b1060f8830744183620c1900206c810984034500a2d8fc0d4026b638a6e1ec2a8e29b0714c43ba6c1dd300e2588710dc3886d1c4360e4130710c4013571be33004d3c6d0d8353661ad2d0d40d0026863436d0092b8cc0d00247e012371662d0b2d6c5f4d82f96c17c360b2d5c5b6ac2e24a16c1a0b2d0459248011420082d0aadb4556aa010570d5ad86ad4c354be2836c0d52d89cd80354ae25b5012d2e092d90494981aa5310d27086908432bc2195210c2906a914416a81aa3f0f53607a9903d4a81aa330d9ad0741703648a1ba540dd2206c8c435064010560c52d8645b0314ae0104e081ad85c1502c4d81606c081ab8529242948a1005608d2784692c252b811a4708d21840150200781003400821033198196cc0d36c069aa034950190cc0103f05d2f026d58134ac0a36c04cab8040f80207404c6a03c36013198096d404b66029ac014950090cc010370081b008158040a80204c00819004074010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 1011 bds_19 (dagTraceF m_19 s_19 9 f_19) (cur_19 0) s_19 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_0 : treeBlockF 0 32 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_1 : treeBlockF 32 64 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_2 : treeBlockF 64 96 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_3 : treeBlockF 96 128 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_4 : treeBlockF 128 160 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_5 : treeBlockF 160 192 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_6 : treeBlockF 192 224 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_7 : treeBlockF 224 256 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_8 : treeBlockF 256 288 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_9 : treeBlockF 288 320 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_10 : treeBlockF 320 352 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_11 : treeBlockF 352 384 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_12 : treeBlockF 384 416 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_13 : treeBlockF 416 448 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_14 : treeBlockF 448 480 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_15 : treeBlockF 480 512 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_16 : treeBlockF 512 544 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_17 : treeBlockF 544 576 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_18 : treeBlockF 576 608 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_19 : treeBlockF 608 640 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_20 : treeBlockF 640 672 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_21 : treeBlockF 672 704 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_22 : treeBlockF 704 736 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_23 : treeBlockF 736 768 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_24 : treeBlockF 768 800 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_25 : treeBlockF 800 832 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_26 : treeBlockF 832 864 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_27 : treeBlockF 864 896 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_28 : treeBlockF 896 928 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_29 : treeBlockF 928 960 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_30 : treeBlockF 960 992 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_31 : treeBlockF 992 1011 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) = true := by decide +kernel
theorem nj_19_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_19_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_19_1 h1 h2)
theorem nj_19_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_1 (fun _ h1 h2 => treeBlockF_at nb_19_2 h1 h2)
theorem nj_19_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_2 (fun _ h1 h2 => treeBlockF_at nb_19_3 h1 h2)
theorem nj_19_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_3 (fun _ h1 h2 => treeBlockF_at nb_19_4 h1 h2)
theorem nj_19_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_4 (fun _ h1 h2 => treeBlockF_at nb_19_5 h1 h2)
theorem nj_19_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_5 (fun _ h1 h2 => treeBlockF_at nb_19_6 h1 h2)
theorem nj_19_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_6 (fun _ h1 h2 => treeBlockF_at nb_19_7 h1 h2)
theorem nj_19_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_7 (fun _ h1 h2 => treeBlockF_at nb_19_8 h1 h2)
theorem nj_19_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_8 (fun _ h1 h2 => treeBlockF_at nb_19_9 h1 h2)
theorem nj_19_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_9 (fun _ h1 h2 => treeBlockF_at nb_19_10 h1 h2)
theorem nj_19_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_10 (fun _ h1 h2 => treeBlockF_at nb_19_11 h1 h2)
theorem nj_19_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_11 (fun _ h1 h2 => treeBlockF_at nb_19_12 h1 h2)
theorem nj_19_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_12 (fun _ h1 h2 => treeBlockF_at nb_19_13 h1 h2)
theorem nj_19_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_13 (fun _ h1 h2 => treeBlockF_at nb_19_14 h1 h2)
theorem nj_19_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_14 (fun _ h1 h2 => treeBlockF_at nb_19_15 h1 h2)
theorem nj_19_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_15 (fun _ h1 h2 => treeBlockF_at nb_19_16 h1 h2)
theorem nj_19_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_16 (fun _ h1 h2 => treeBlockF_at nb_19_17 h1 h2)
theorem nj_19_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_17 (fun _ h1 h2 => treeBlockF_at nb_19_18 h1 h2)
theorem nj_19_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_18 (fun _ h1 h2 => treeBlockF_at nb_19_19 h1 h2)
theorem nj_19_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_19 (fun _ h1 h2 => treeBlockF_at nb_19_20 h1 h2)
theorem nj_19_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_20 (fun _ h1 h2 => treeBlockF_at nb_19_21 h1 h2)
theorem nj_19_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_21 (fun _ h1 h2 => treeBlockF_at nb_19_22 h1 h2)
theorem nj_19_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_22 (fun _ h1 h2 => treeBlockF_at nb_19_23 h1 h2)
theorem nj_19_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_23 (fun _ h1 h2 => treeBlockF_at nb_19_24 h1 h2)
theorem nj_19_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_24 (fun _ h1 h2 => treeBlockF_at nb_19_25 h1 h2)
theorem nj_19_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_25 (fun _ h1 h2 => treeBlockF_at nb_19_26 h1 h2)
theorem nj_19_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_26 (fun _ h1 h2 => treeBlockF_at nb_19_27 h1 h2)
theorem nj_19_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_27 (fun _ h1 h2 => treeBlockF_at nb_19_28 h1 h2)
theorem nj_19_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_28 (fun _ h1 h2 => treeBlockF_at nb_19_29 h1 h2)
theorem nj_19_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_29 (fun _ h1 h2 => treeBlockF_at nb_19_30 h1 h2)
theorem nj_19_31 : ∀ i, 0 ≤ i → i < 1011 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := block_join nj_19_30 (fun _ h1 h2 => treeBlockF_at nb_19_31 h1 h2)
theorem nc_19 : ∀ i, 0 ≤ i → i < 1011 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 1011 (dagTraceF m_19 s_19 9 f_19) cur_19) i = true := nj_19_31
theorem lb_19 : LowerBin m_19 s_19 g_19 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def g_20 : Nat := 0x11111150557177f
def ep_20 : Nat := 0x446066a00001004000012280010000400520068010000040502060801111110000212200111111505541440
theorem epk_20 : ep_20 = edgePack fullMask g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 10, g_19)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_19
theorem sub_20 : ∀ b ∈ bds_20, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x7f 1 1 1 1 6 63 7 127
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 fullMask g_20 ep_20 0 bds_20 (dagTraceF fullMask rootStock 10 f_20) (cur_20 0) rootStock 10 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 fullMask g_20 ep_20 bds_20 0 (dagTraceF fullMask rootStock 10 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin fullMask rootStock g_20 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def wg : List Gate := [⟨GateOp.and, [2, 3]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.or, [6, 0]⟩, ⟨GateOp.or, [4, 7]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.and, [9, 1]⟩, ⟨GateOp.and, [7, 4]⟩, ⟨GateOp.or, [11, 12]⟩, ⟨GateOp.or, [0, 11]⟩, ⟨GateOp.and, [13, 8]⟩, ⟨GateOp.and, [10, 14]⟩, ⟨GateOp.or, [15, 16]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4277071594 * 2 ^ 32 + 4205373568) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4277071594 * 2 ^ 32 + 4205373568)) (12 - 1) := by
  rw [show canon fullMask (4277071594 * 2 ^ 32 + 4205373568) = g_20 by decide]
  exact lb_20

end PEqualNP.Outside.L_meta_90955

theorem PEqualNP.Outside.L_meta_90955 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4277071594 * 2 ^ 32 + 4205373568) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4277071594 * 2 ^ 32 + 4205373568) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_90955.table2_from_lowerBin (4277071594 * 2 ^ 32 + 4205373568) 12 PEqualNP.Outside.L_meta_90955.root_lb PEqualNP.Outside.L_meta_90955.wg 17 rfl PEqualNP.Outside.L_meta_90955.wfits PEqualNP.Outside.L_meta_90955.weval
