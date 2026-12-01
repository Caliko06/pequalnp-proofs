import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123290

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

def m_0 : Nat := 0xcc000000cc00
def s_0 : List Nat := [0x440000004400, 0xc0000000c00, 0xcc00]
def g_0 : Nat := 0x40000004c00
def ep_0 : Nat := 0x480000000000000000000000000000000000000004000000080000000000000000000000040000004000
theorem epk_0 : ep_0 = edgePack 0xcc000000cc00 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0xcc000000cc00 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0x22222222
def s_1 : List Nat := [0x2020202, 0x220022, 0x2222]
def g_1 : Nat := 0x20222
def ep_1 : Nat := 0x2200000000000020020000000000002020000000000000000000000000000000000
theorem epk_1 : ep_1 = edgePack 0x22222222 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0x22222222 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_3 : Nat := 0x2222222222222222
def s_3 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_3 : Nat := 0x2002200020222
def ep_3 : Nat := 0x20000000020000002200002002200020020000200000002020000000000000000000000000000000000
theorem epk_3 : ep_3 = edgePack 0x2222222222222222 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_3 : KnownBin bds_3 := by
  intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_3 : ∀ b ∈ bds_3, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_3 : ∀ b ∈ bds_3, canon b.1 g_3 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_3 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_3 : dagCheckRootsV4 m_3 g_3 ep_3 0 bds_3 (dagTraceF m_3 s_3 4 f_3) (cur_3 0) s_3 4 = true := by decide +kernel
theorem nc_3 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_3 g_3 ep_3 bds_3 0 (dagTraceF m_3 s_3 4 f_3) cur_3 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_3 : LowerBin m_3 s_3 g_3 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_3 kn_3 sub_3 gl_3 rc_3 nc_3

def m_4 : Nat := 0xcc00cc00cc00cc00
def s_4 : List Nat := [0x4400440044004400, 0xc000c000c000c00, 0xcc000000cc00, 0xcc00cc00]
def g_4 : Nat := 0x40000004c00
def ep_4 : Nat := 0x48000000040000004c000000000000000000000004000000080000000000000000000000040000004000
theorem epk_4 : ep_4 = edgePack 0xcc00cc00cc00cc00 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_4 : KnownBin bds_4 := by
  intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_4 : ∀ b ∈ bds_4, 0xcc00cc00cc00cc00 &&& b.1 = b.1 := by intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_4 : ∀ b ∈ bds_4, canon b.1 g_4 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_4 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_4 : dagCheckRootsV4 m_4 g_4 ep_4 0 bds_4 (dagTraceF m_4 s_4 4 f_4) (cur_4 0) s_4 4 = true := by decide +kernel
theorem nc_4 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_4 g_4 ep_4 bds_4 0 (dagTraceF m_4 s_4 4 f_4) cur_4 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_4 : LowerBin m_4 s_4 g_4 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_4 kn_4 sub_4 gl_4 rc_4 nc_4

def m_5 : Nat := 0xf000f000f000f0
def s_5 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_5 : Nat := 0x10003000100070
def ep_5 : Nat := 0x4000000020000000600000000000000000000000000000000000100030001000200010000000100040
theorem epk_5 : ep_5 = edgePack 0xf000f000f000f0 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_5 : KnownBin bds_5 := by
  intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_5 : ∀ b ∈ bds_5, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_5 : ∀ b ∈ bds_5, canon b.1 g_5 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_5 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_5 : dagCheckRootsV4 m_5 g_5 ep_5 0 bds_5 (dagTraceF m_5 s_5 4 f_5) (cur_5 0) s_5 4 = true := by decide +kernel
theorem nc_5 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_5 g_5 ep_5 bds_5 0 (dagTraceF m_5 s_5 4 f_5) cur_5 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_5 : LowerBin m_5 s_5 g_5 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_5 kn_5 sub_5 gl_5 rc_5 nc_5

def m_6 : Nat := 0xcccc0000cccc
def s_6 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_6 : Nat := 0x40c00004c4c
def ep_6 : Nat := 0x4840000000000000000000000008000000000000040c0000080800000000000000000000040000004040
theorem epk_6 : ep_6 = edgePack 0xcccc0000cccc g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_6 : KnownBin bds_6 := by
  intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_6 : ∀ b ∈ bds_6, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_6 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 m_6 g_6 ep_6 0 bds_6 (dagTraceF m_6 s_6 4 f_6) (cur_6 0) s_6 4 = true := by decide +kernel
theorem nc_6 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_6 g_6 ep_6 bds_6 0 (dagTraceF m_6 s_6 4 f_6) cur_6 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_6 : LowerBin m_6 s_6 g_6 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def m_7 : Nat := 0xff000000ff00
def s_7 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_7 : Nat := 0x150000005f00
def ep_7 : Nat := 0x4a00000000000000000000000000000000000000040000000a0000001000000000000000150000005000
theorem epk_7 : ep_7 = edgePack 0xff000000ff00 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_7 : ∀ b ∈ bds_7, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_7 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 0 bds_7 (dagTraceF m_7 s_7 4 f_7) (cur_7 0) s_7 4 = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_7 g_7 ep_7 bds_7 0 (dagTraceF m_7 s_7 4 f_7) cur_7 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_7 : LowerBin m_7 s_7 g_7 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xaaaaaaaa
def s_8 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_8 : Nat := 0xa0a2a
def ep_8 : Nat := 0xa2000000000000a002000000000000a0a0800000000000000200000000000000000
theorem epk_8 : ep_8 = edgePack 0xaaaaaaaa g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_8 : ∀ b ∈ bds_8, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0x33333333
def s_9 : List Nat := [0x11111111, 0x3030303, 0x330033, 0x3333]
def g_9 : Nat := 0x11131333
def ep_9 : Nat := 0x2200000000000020020000000000002020000000000000000000000000011101000
theorem epk_9 : ep_9 = edgePack 0x33333333 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_9 : ∀ b ∈ bds_9, 0x33333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xf0f0f0f0
def s_10 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_10 : Nat := 0x10105070
def ep_10 : Nat := 0x40600000000000000020000000000000000000000000101000200000000010105040
theorem epk_10 : ep_10 = edgePack 0xf0f0f0f0 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_10 : ∀ b ∈ bds_10, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xff00ff
def s_11 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_11 : Nat := 0x1f007f
def ep_11 : Nat := 0x60000000000000000000000000000e000800000000001000200000000000100040
theorem epk_11 : ep_11 = edgePack 0xff00ff g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_11 : ∀ b ∈ bds_11, 0xff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xaaaaaaaaaaaaaaaa
def s_12 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_12 : Nat := 0xa002a000a0a2a
def ep_12 : Nat := 0xa000000002000000a20000a002a000a0020000a0008000a0a0800000020000000200000000000000000
theorem epk_12 : ep_12 = edgePack 0xaaaaaaaaaaaaaaaa g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 5, g_3)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_12 : ∀ b ∈ bds_12, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 5 f_12) (cur_12 0) s_12 5 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 5 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xcccccccccccccccc
def s_13 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_13 : Nat := 0xc040c000c4c4c
def ep_13 : Nat := 0x48400000040000004c40000c0008000c0000000c040c000c080800000000000000000000040000004040
theorem epk_13 : ep_13 = edgePack 0xcccccccccccccccc g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 5, g_4), (m_6, s_6, 5, g_6)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_4
  · exact lb_6
theorem sub_13 : ∀ b ∈ bds_13, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_13_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e04f027813c09e0491a481240900c60a00d0008003f05e06f00760ba05d00e807013801c00e007003219900c80620af080dc001 0x7497014a0195ce0a86c17340a17020c01c580d0147c0a3d0ca486504303c181278200657222a0e04078a0385501078b0344a2c21140e4980a400ca6185006280405c102a7cd3fc6979347a9a18293c14960a470521828fe847c0a3b051b828cc1464194f0ca586524328e19430ca0864fc327619370c99824bc125609270491cc13e409700476821b00fd407650370819820bc1056082704118607c303c181b0c0b8604c3024001f 13 8191 6 63 11 2047 17 131071
def cc_13_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x82 0xc910244 4 15 2 3 10 1023 17 131071
def cur_13 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_13_1 (Nat.sub p 32)) (cc_13_0 p) (Nat.blt p 32)
def f_13 : Nat → Nat × Nat := unpackForestF 0x1024405a782d2da4b8d150682e34140168eb0385c102c0d016860a3e04278212d12a008473ca01c5501086083f2c1a020ec68b0345019260c500106e105c0ca0041501066001f 6 11
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 33 bds_13 (dagTraceF m_13 s_13 6 f_13) (cur_13 0) s_13 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_0 : treeBlockF 0 32 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 33 (dagTraceF m_13 s_13 6 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_1 : treeBlockF 32 33 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 33 (dagTraceF m_13 s_13 6 f_13) cur_13) = true := by decide +kernel
theorem nj_13_1 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 33 (dagTraceF m_13 s_13 6 f_13) cur_13) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_13_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_13_1 h1 h2)
theorem nc_13 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 33 (dagTraceF m_13 s_13 6 f_13) cur_13) i = true := nj_13_1
theorem lb_13 : LowerBin m_13 s_13 g_13 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xf0f0f0f0f0f0f0f0
def s_14 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_14 : Nat := 0x1010103010105070
def ep_14 : Nat := 0x404000000020000040600000002000000020000000000000000010101030101000201010100010105040
theorem epk_14 : ep_14 = edgePack 0xf0f0f0f0f0f0f0f0 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 5, g_5)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_14 : ∀ b ∈ bds_14, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 5 f_14) (cur_14 0) s_14 5 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 5 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xff00ff00ff00ff00
def s_15 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_15 : Nat := 0x1100150011005f00
def ep_15 : Nat := 0x4a000000040000004e0000000000000000000000040000000a0011001000110000001100150011005000
theorem epk_15 : ep_15 = edgePack 0xff00ff00ff00ff00 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 5, g_4), (m_7, s_7, 5, g_7)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_4
  · exact lb_7
theorem sub_15 : ∀ b ∈ bds_15, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_15_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x960490a481240920490218d0c086042060050008003e09f00f807c03e01c0ce007003705a84d406a03405886c40600af040dc001 0x1931e488e35c03a803571b2a0d05c64282c0417050a82402262411106b807503d2e1c9401ab869502890160f090681820069e0a4c020401920089a01d3e069c074b03a381d0c0e84fa4f7525b091d4486063f031d818dc0c660d4f06a58351c1a86053f029d814dc0a660d2f0695834a41a4e0d230690a613d109660472021810fc0876043702198e0bc6056202704118307c183c0c1b060b8304c1824001f 13 8191 6 63 10 1023 17 131071
def cc_15_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x30 0x74e74dd29d21c1ec12 3 7 3 7 10 1023 12 4095
def cur_15 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_15_1 (Nat.sub p 32)) (cc_15_0 p) (Nat.blt p 32)
def f_15 : Nat → Nat × Nat := unpackForestF 0x74e0c9fe910325e75ccaa191732280647a8516042a120643089f2110225b75c6cb8d941aa804474878a48121a0443085e10aca9804271a4024d0211801f 5 10
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 33 bds_15 (dagTraceF m_15 s_15 6 f_15) (cur_15 0) s_15 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_0 : treeBlockF 0 32 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 33 (dagTraceF m_15 s_15 6 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_1 : treeBlockF 32 33 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 33 (dagTraceF m_15 s_15 6 f_15) cur_15) = true := by decide +kernel
theorem nj_15_1 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 33 (dagTraceF m_15 s_15 6 f_15) cur_15) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_15_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_15_1 h1 h2)
theorem nc_15 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 33 (dagTraceF m_15 s_15 6 f_15) cur_15) i = true := nj_15_1
theorem lb_15 : LowerBin m_15 s_15 g_15 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xffff0000ffff
def s_16 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_16 : Nat := 0x153f00005f7f
def ep_16 : Nat := 0x4a4000000000000000000000002a000000200000040c00000a0800001030000000200000150000005040
theorem epk_16 : ep_16 = edgePack 0xffff0000ffff g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 5, g_6)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_16 : ∀ b ∈ bds_16, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 5 f_16) (cur_16 0) s_16 5 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 5 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xffffffff
def s_17 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_17 : Nat := 0x111f5f7f
def ep_17 : Nat := 0x4e6000000000000e002000000000000e0a0800000000111000200000000011105040
theorem epk_17 : ep_17 = edgePack 0xffffffff g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_8, s_8, 5, g_8), (m_11, s_11, 5, g_11), (m_10, s_10, 5, g_10), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_9
  · exact lb_8
  · exact lb_11
  · exact lb_10
  · exact lb_1
  · exact lb_2
theorem sub_17 : ∀ b ∈ bds_17, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_17_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x92024808e123808c0a3008a0a2028802086820200264718c162058806009800600180046691804601102440110044010043f04a5601a0001 0x1d70f35005570e950364e0153403940b120288f0153c07928b246280a41c21050681c16288c0043c03d78fb5a38d580f5234d38074a01d18cb4207968c256268f81e3d0b4f8153d054f02d39054d4b9320b4c4a930070f81c3d070b89829070881c210506814160349005241e53005442296816560593882420b8e8163603578715a1a5580d5218538054a015185942074f82d3a0b4d81d32054b8112d050a8142905098102105058141501d704350031702854070f0203401090163e078c8112d054a81526054940c5e12168385603148304e011280446061081c3e0b0e82c36070c8142e040b4141e05074074f09d2c074703d0c0e4f0792e42470390e223f018ec0637078cc0d4f8052c15470350c153f014ec05377a4cc152f0b4ac15270748c0c4f7212d80470310d583f010ec04374c0cc1c2f400ac90270708c501f0506c14170204c001f 14 16383 6 63 10 1023 18 262143
def cc_17_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xad048f24411e28f03be1d44de66f03781b44da06d035893f89c14e0268534067a3209900c046001ab0d006803021800c00030000 0xc5e071482a4d029280a46029142a3e0e8c8195e12568495606548094e0a534393e164e859360e4c8092e024b6d04d02115002d0a094b01dfc067e0150c044293cf04c04c5907144195e06577115506548094a025181856c4154484e02128084612108383e940ebb0360e0cba02e0a0a8282624088181e06077245c02d701a4dd4917204906104083a060d83c50d4d03245002173145e071744b5e02d740b5c12d640b55e0d484b51dcd43625d0e965c2550e9441a4dd0914295d385642955cc544185e06174184ec4124184206104083a020d83b440a5104c5a031581b5e12d684b5606d480b4ea8d36f24d02915a23d0e8e6e2350e8c40949b4504293db04e429352c4c4084a021240846a81040836020d408440a4f29130031781c52a8534094a02518094506178485a1215818520213aa04d0e0fa103aa00d838329c0b8282a0a098302202078081d02d724350168e43a310e4f8393d4c4d439320a4a829260617a505a8c158185288138084a0211a10420e0d93035160b8282a0a09858220e078381d 13 8191 5 31 11 2047 18 262143
def cc_17_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x3101880c405c19e40f00721b900fb47c03819c00134002 0x1c2a4b04c01088060d2501602824078bc0717405ae84b59016aa12d4425a481b41034bc069740d2703a490348406904051d00a36052ba1656414aa859510329a0a5142c9483921980ba94164e02ac90510309ad01141c1698025070991c0b0141200c5e038a406d7825ad04b56036a402d381da680a4a01492029181d2080a360146a0a53404a28293d0b2720a4d42c98af04d0108a680f6301cc5035420630c13004220182c034bc06974152a81a520149402918151f03a32032ac0a55424a70094a0128c125081c9f0593a0b26c0e4c80c970192d2205a0a094700ec20198202a2404414260082c 13 8191 6 63 11 2047 19 524287
def cur_17 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_17_2 (Nat.sub p 64)) (cc_17_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_17_0 p) (Nat.blt p 32)
def f_17 : Nat → Nat × Nat := unpackForestF 0x2485d94132502c921440a478e0b228398a0d40a3f86132081982054094b7c065f015024cde130740d9d02e0212d8b5262d418a5d6ad018a45625459450621240847589356235585056139020fd384d524c138364e0b8083342169235042159084e42108082b26d68eb503a5409b56364e09b4e26d089a56264c8b246264c0a230260a40827169685a421e530595a16558594e16508081f04168435004158104e08150203404108102d0204c001f 7 11
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 77 bds_17 (dagTraceF m_17 s_17 7 f_17) (cur_17 0) s_17 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_0 : treeBlockF 0 32 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 77 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_1 : treeBlockF 32 64 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 77 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_2 : treeBlockF 64 77 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 77 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
theorem nj_17_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 77 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_17_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_17_1 h1 h2)
theorem nj_17_2 : ∀ i, 0 ≤ i → i < 77 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 77 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_1 (fun _ h1 h2 => treeBlockF_at nb_17_2 h1 h2)
theorem nc_17 : ∀ i, 0 ≤ i → i < 77 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 77 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := nj_17_2
theorem lb_17 : LowerBin m_17 s_17 g_17 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xffffffff00000000
def s_18 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_18 : Nat := 0x111f153f00000000
def ep_18 : Nat := 0x42000000000000e002a00000000000e040c0000000011101030000000001110150000000000
theorem epk_18 : ep_18 = edgePack 0xffffffff00000000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_18 : KnownBin bds_18 := by intro b hb; simp [bds_18] at hb
theorem sub_18 : ∀ b ∈ bds_18, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_18] at hb
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_18] at hb
def cc_18_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe40e40dc2dc0dc0d42d40d40d40d40cc2cc0cc0c42c40c40c40c40bc2bc0bc0b42b40b40b40b40ac2ac0ac0a42068001 0x1e35c3a6a06c0b0d012164582a8a04c0f0901a0e13c1a2602c1305022062380a4600c170102a6834fce69790d1ee9a1d824fa64974891e8921d023f9e477208de2919c414f86296f051dc8a1b413f5e276b84dd6899ac12f56256a049d0891a004f3e0967011cc8219803f2e076500dc88199002f1e0563009c48118801f0e0361005c08098001f 12 4095 6 63 11 2047 19 524287
def cc_18_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0c0969090828080808064606060604440404040404032303030303030060000 0x84d720b5080971fa507c171e85076061d014708e1ba346c0e1a834665719154620618014540f148304e57131544a5312144460611014 8 255 3 7 10 1023 18 262143
def cc_18_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xb086808080806460606060444040404040404040404016101002000000000000 0x3191c62234c2271804d2f81c5e034b82916c512d02459044ae49958912a814540249c8b13514260a64b1409409924102381446024 8 255 3 7 11 2047 19 524287
def cc_18_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8888200000 0x332e6550 4 15 2 3 7 127 15 32767
def cur_18 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (cc_18_3 (Nat.sub p 96)) (cc_18_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_18_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_18_0 p) (Nat.blt p 32)
def f_18 : Nat → Nat × Nat := unpackForestF 0xb4f02d2f285cca1400b47bc8e2f234bc4e2f134bc0e2f03402d0ec948b2512c848b21100a4fa8932a244a80a2a0240292c0a470290c0a3f028ee4c5893142494c92502484c921000a378c0a23024028cc094f0252deb5c7ad41ea5c7a941e85c7a140094774061d0140250daa386a8d1a8386a0d0093f605718154600618014024ec0937024cc092f024ad483c520c009274457111544453111444406110140248c084f0212ceb5c3ad400847340b0d0240210c083f020ecac582b1400837240f09034020cc082f020ac693c1a4c008271413050440208c081f0206c2a380a8c008170417010540204c001f 7 11
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 105 bds_18 (dagTraceF m_18 s_18 6 f_18) (cur_18 0) s_18 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_0 : treeBlockF 0 32 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 105 (dagTraceF m_18 s_18 6 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_1 : treeBlockF 32 64 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 105 (dagTraceF m_18 s_18 6 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_2 : treeBlockF 64 96 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 105 (dagTraceF m_18 s_18 6 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_3 : treeBlockF 96 105 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 105 (dagTraceF m_18 s_18 6 f_18) cur_18) = true := by decide +kernel
theorem nj_18_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 105 (dagTraceF m_18 s_18 6 f_18) cur_18) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_18_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_18_1 h1 h2)
theorem nj_18_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 105 (dagTraceF m_18 s_18 6 f_18) cur_18) i = true := block_join nj_18_1 (fun _ h1 h2 => treeBlockF_at nb_18_2 h1 h2)
theorem nj_18_3 : ∀ i, 0 ≤ i → i < 105 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 105 (dagTraceF m_18 s_18 6 f_18) cur_18) i = true := block_join nj_18_2 (fun _ h1 h2 => treeBlockF_at nb_18_3 h1 h2)
theorem nc_18 : ∀ i, 0 ≤ i → i < 105 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 105 (dagTraceF m_18 s_18 6 f_18) cur_18) i = true := nj_18_3
theorem lb_18 : LowerBin m_18 s_18 g_18 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0x6666666666666666
def s_19 : List Nat := [0x2222222222222222, 0x606060606060606, 0x66006600660066, 0x666600006666, 0x66666666]
def g_19 : Nat := 0x6042600064666
def ep_19 : Nat := 0x424000000420000046600006002200060020000604040006020000000000000000000000000000000000
theorem epk_19 : ep_19 = edgePack 0x6666666666666666 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 5, g_3), (m_1, s_1, 4, g_1)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
  · exact lb_1
theorem sub_19 : ∀ b ∈ bds_19, 0x6666666666666666 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_19_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe40700b801a86d406907481a01d006803383981c8164031838c0c606207101706b805c02d836c0b605b02d816c0ac2ada40d8001 0x1f6800f13c003ac044d402169010340074a80380f01a4b000c2c054160240c011098070240441a01c0d0122880805c0022a01e0f00d0680602c0241600c170008a80284c010220060b05269e0074b003a389ed0c4c49e0064b0032389290c4847e23a3b1111b87c8cc3d29e0054b0eca480151c3a2861c9410d49f8664ec2b26e14933094978464ac1b24e0c9230602780112c0088e0b8430581f8280ec1306e05833028178100ac0704e010230060f8030780183b45b4f003a5801d1e846873da4f0032580191e714873323f9651dc968de144670694f002a5c0252400a8ef8943748a0b7c4fdab276bf13759c99a964bd322567a12735c9180313c0089600447006218030fcd007600c37304198030bcb605600c272881180307c8803c3981b0060b8aa04c010240001f 13 8191 6 63 10 1023 21 2097151
def cc_19_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb1aa2a820a7c5785c16158124481114411040500400e238086200711c06118024080110401000400 0x2192e00a54842510449200143f024788b806111a1252d2464e47c688c8049e809357825c024b40c170182d014b0dc93951212423a3a46c024b804968182e0305ab84d1c1ae00b546e2a0d80d1a12c2f1485e480b8530062c3245062498c090168ac2c04c544a078491412e00a544e2b09809121281f140 10 1023 4 15 11 2047 19 524287
def cc_19_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xd80d80d41d40d40d40c44c40b832a4280280202200200182180180102100100082080080080080002000000000000000 0xba0c2d85c01152d04cb2112b95c01550041403967925103578055a015580d520353b894a0351b7942034fb713a034db6132034b80d2d034b2b12a034980d2503178045a011580c52d413b484aca11b0842be0faf03ab80dac032030b80c2d0307ab01da81229844a24e281349c5226944960a250248c5322940 12 4095 6 63 10 1023 18 262143
def cc_19_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8407e37e07e07e07e07457407406e366431b2e12a22811e51a21a01241201011001001000e10a20a00a00a0024020001 0x1f82e004546b038f6170022a3d04c79088ba071d82e004546003803524f0a080c1e0183a039661d2880d2e01a5a03495589100c5e860bb0a170022d00456018aa0115006294204e80094fe119f4213e03e78074ee0d9d41900c260184a03079580eba01c01a782a4b1ac0a33834702b80155030963304468028124b1800a3695c00aa8064b1740a3583867098d010198183205c008a8c60f1881a30028 12 4095 5 31 10 1023 19 524287
def cc_19_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00500280140094346123010c386043021810c07c2be01f00ec37603b01d80ec06c2b6006d22c212105102801400a0050000a000 0x9e25c00a549d1289c124018289b0243c12e0192d0082e0082d9835c00b542c03400c58954509424c932403604c9025c00a541c02400b588d3508c3488b3402603c01b4f00b4b00b4701b4301a4f00a4b00a4701a43a123fa023b9f2379a2330194f0094b019490094701943991419713f9613b92137911338f12f8e12b8a127891230184f0084b00847018430183f0183b01837018330182f0182b01827018230181f7401e0181d018243c01c008545701c00949009410181e570128305c008548203c810346801c 13 8191 6 63 11 2047 20 1048575
def cc_19_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xb01b00b00b00ac2a82a80a0469c6806426216205a45a05a05625605605605605604c54c04444403c438201c000000000 0x54838bb0b801150241000c1c00cb17094006163002001cb38094402ad00556bf29403518069f00d3d01a6b464c8069737122018bc01168022b00c52be09d7a12af0235d0420186c030d6e4173c02ab704cbc088060f5181da70596a090022a59149a728203079b4095785c008a958170022a5582caa0495207002ac539500304003070032c52a5001858ba080062a0041401cb368944069ed193a01a6c034d4069736122018bd66176c42e0045a008ac03154022a00c52b009d5c12ab423540420187c030f698173a82aa404cb0088060f5181d 12 4095 5 31 10 1023 19 524287
def cc_19_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xf05f00e84e61e60e41e40b1ab00ae1ae0aa2aa0a246bc6a06626226206205285205205204a44a04244203e203e020001 0x7095c00aa9c04b37c0c00c14dd4b801951801400c2400a6801493cda779342f14b3e09476d1eeca3aee46dd68d7a8af0055a00aadcc54b94a77214ae228dbc50b709f6d93dda25db24b624170c8220183bb0064060aac011a90502a080060e00658d24a0030b1ac1000e59d64a20357806a900d4e01a9a0351708a15f93a01a6c034b9c49100c5e008b401158062900c460188baa0faf41d6a036ae065a60ba001568826690440307b080ee382ccf048011530c0e66149c72839612802236183a0186c03079c00900558c72a018080060e00658c54a0030b1a0106185c008280396739288055a00aac0353708a500d4601a8a034b9bc9100c5ecd0bb94170022d00456018aa01150062900c4e0189b920fae81d64036a80658c0b9f41562026610440307b080ed4814 12 4095 5 31 10 1023 19 524287
def cc_19_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xec5ec0ec0ec0ec0d85d80d80d80c842a82802412012002001c11c01c0142140140140140044040040040001000000000 0xf5880b50803487fb402ea3c7eb587e3507db487d34000c3c7b9497b14100c1e00c129735e0075a96359007580075695b529535194b509334e92b4a90b49903488e3468db428bb418ab4089a5e88a528123e6d23d86959849518394a829468213e6e13d8212e8112977122759217f03e00c3d00c3c3c03900c357c8327c0317a8304501e0d812719340d0307793c76b407613c7494c741447381800c1471a40 12 4095 6 63 10 1023 20 1048575
def cc_19_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xb82e0a1a6298260982068016a581425012248120480d5340c12c4561404110031084200080000000 0x18b11f4508c1a6478930030991d040840a4418492348b119450819a6460931fe098fa0408a1a7448d0a1e2930b1418189cbb44c610255161264580f0800480149114230005ac448d02208b10f450870a6006131ee0801f0200f008431162168a10a14c00c263d81003a04108340831200024f2066800093c 10 1023 4 15 11 2047 21 2097151
def cc_19_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x9629609609608c58c08a18a07e67e07e07a243c4204204203853802e52e02451c41c01c0125120120120120085004000 0x13f04800c224f0d70016a8e01389d81c0060d23c49800b58969a8460d22446800183c2e8184d0170010a94a34ea41a151c9668c4a34424aa11235048fa8047b022356c9194f8578012b4009569e8a94e853a72295381469b8a14d84da0426b3512e6c896a380b8460440181d9980c806054bc0232d45c989a44c0d125e090018449222c4691425a4980184c7e82048d162328a000a4c808263f010001252009214680f08804a506b800b54911a649c0e0030692445891a2848893200098fb040880a4c305051803c21012 12 4095 5 31 11 2047 21 2097151
def cc_19_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c046023010458204102080f05702350da80d40641b201900c805c22e0158626210088003041800a085001840c00408104002000 0xaea5c0065471a3cae02800c24aca5c0065483124ac02800c2485134a803800c341382087134a783800c34aa25ca9a5400c24a8149a794100c1e00c12a695c00d543012cb335eb2b52b225eb1a5db125c0065a00656b0a5500654afa52af24eada4aad246aba429aa3e6da3dab159aa951a093aa0139821366d931821269b12500c2da902aa8829a7028a602600c2500c243a8214781e128128f134a2a48a4a3412030a2b4070124a1a407792476134 13 8191 6 63 10 1023 20 1048575
def cc_19_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xee6ec0e81e41e01e00dc1d81d80d41d40c83c80c02c00c00b04ac1ac0a81a80a41a403da3813413402831840c30c0003 0x1a745e0062d695164018b000c56d222968d147448a18c34eb51a6e7c93b3c49b9d24cad924c709173448599241cb92064c5671e2a38e14eb70a6e384fb1827378132b9898d084aa0a24d8804e00c268061310009201845c1821608106fe0809201e158094884d2ea6a82a030bc8a65d8922ec68177340ba92c5d0532e409001844b79ae002d50d607001834004a2488d00012497d349be1a0dec966f44a36d24db49255e091ae648b7115e004ad00255ae02a56e14eb68a6db04fa6e2756b1366f0995a84bad225a9102e14811006076d003201815308088029500146800a54aa01453409001292009414800f0a0049ba4b95302800c12374972c005001824 12 4095 6 63 11 2047 21 2097151
def cc_19_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0304c0300a9a82a0208801e274567581605811540500388e0380e02549024090240451004010004 0xcb0a4e485052803c31012ce22c66d1431a6991e24cc48266101028627106124ca8a4e445071a27377131a18956604992603c30012bb1200bc0805c0219635cca9a85d4903282b80185cc08280b4083246b991350c80ae006173000a000a4cc69a0002530038b18b450341a66285331228187458c3228614933084800184cc08a4e005040303c01812 10 1023 4 15 11 2047 21 2097151
def cc_19_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x95049064811c28c0c6022831018804402104f067803c01b8ad816c03601a0461c3001800c004c52600e147002450a20500280005 0x3a26bdd035de79ae002d68016adce355005aa730d4b5c69d6d34d9311ef2c8e79446b57231e48acf2054770295b7149c70a35b45071c26db313500c1ef140eb88073c1038df81b0060d4030687d0314b80f0d404a3026945248de11a0d00c2f226974144da80c006050018b1a64508f12638c9000309868040d912e002951c0251b102800c12460d235a0b800854de9a4eecd07744b3b9251dc1276dc9371848b69242a211d41c8db6c2bc0095a004ab6d054b6628d8c145d809f4e44eb5e26ce4132d70975a44b52c05c3302200c0eeb00640302a69011d322e6a892352489a804800c22698d73424b99c25000c2e61c140016b9a025ccd92862c1730c0a00093900498a5407864025a1458d022838c9331409985040 13 8191 6 63 11 2047 21 2097151
def cc_19_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c0ce027013419a04d026813409a048164011c13d49e00d865c428194008864402200e0c508280140070c3801c00e00310180003 0xef93cee13cec95cec154eb93ceb01800c1400c3cf834ff7b4bf7347f4343e424fdca4bc7a47bd243aaa3fa323b84a3778233f314ff194bf0147ef143ee93fed93bed137ea9330052f0052e0052d00c4f6b04b00c476704300c3f6003b00c375a03300c2f4c82e4382b00c27390231c82200c1fea01b00c17e981300754e3838e003400549005414c01e1c012b7b5ce303800c34b7b5ce683800c34c8144e184800c44ca144e104800c441b820e3b5ce335400c34e1949e114100c1e00c12e025c00e5435a3c 13 8191 6 63 10 1023 20 1048575
def cc_19_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x841400a000f04780390dc80d836c03601986c816208d906803401a00d006803401a00d0038c1c00a105002800830400200004000 0xef924698513b84b0dd154eb91c4b44d3f807001834004aa7e8160030a96f35cfc01c0060d34c8a1f624cfa9203749725a6a1ff45d0062c803157fc8a3fd35d005ac802d57f66a3f925d0052d002964014b000a560052a80257bf22bbf714eda0a57d051ae0285f313e9e89d7c84d9cc2640092e00496806174010b20085500c288060b8740440181d00c0c80605403023ed238f611a7ac4e3d4269e903800c1a79c12003089e513cf200c006053c46b9e1350 13 8191 6 63 11 2047 21 2097151
def cc_19_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x94025008f163c08f022c48b022c08b021855ca97005c017005c016825610edb3b00ec03b00ec03908e403900e403900cc62f1012b0400004 0x8809721f2548784a21d124006092041497a45061a01e10004a1815c006550a912c85c06216014928d7a493528e4d363734a91cd1a4534591097a4325d90497000a5a00295a402550029523b2528e893a3924d8e08fa3723d80c565e81516ec5257c1415204e4f213155c4b63412a8cc4a62e1288ac49a28125884490de1210060b61c02a86c0a61902885409801825006090a80212680783e0127e917001844002525fa14100607800812003179f945d809171a734d84cd2612345730d052e24d8449261024557c9040095a002564009567e4544009460025140184d83c1280184983812001846006114018440061040181e0f404a0a25c824942072388188d0009388144d2040380060d00092e0024b40182e0f008a0c34f82cd2e0834780cd0dc924f6e892d932475ec90d5623f51c8ed0d2373c48cc0094f00252c0094700250c0093f0024f40093b0024dc009350024cc0092f8084b80092d00613c0184b00611c018430060fc0183b0060dc018330060bc0182e0060ac0182700608c3b02200207c0081b00205c008137949616f15480016001854 14 16383 6 63 11 2047 22 4194303
def cc_19_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc330cc2e5b82d1b42c1b02c09d5f87c1f07c1f06d1b06c165581602b0a0280a0280a02800a00000 0x47e9723e2511e9248f01400309000c88006348d92e46a951062490f02885c1240e961ed4a0005587aca813a0b04204000c1c10008464526312831801e8bc0945a5722c2a87012c8740c42c05000cb115250489201c68c2062b0f61506f0a42924e001859148202700e0820422749d13242894a4c48505bc2728b13152494b304862303d11012 10 1023 4 15 10 1023 21 2097151
def cc_19_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xb60b60b60ac5ac079a7807807807047006e16c16c06c06065c25c05822982422022001e11e01c11c01251200a4005000 0xa58974941182480060b25c020994d3a6434d948d163734298c97800a5a00295a6125298091a5224597c8fa3723d82c565ef1516f45257d14156c4b65e12996c494e41210060b65a029006094ae02128007847012960522571449581200184400293000a4c94517000c548285625004800611046010824960450209341700085495517800c5a00315a54452948d3a3834d94c93a3a24d94c8fa5223991c8ca45231820565ee15193c535391494705164e141006134bd0490061164c04127c07844012002952271240028d2261249209324624c002952361288b449220028860092421497ac5049e01e10c04a3f25c8d44a22c12487c0a001824 12 4095 5 31 11 2047 22 4194303
def cc_19_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x84121007f157e05d097405c055c557014c452054804e10ba02e00b022c00ac12b00ac02b00ac026149800a70241080420008001820600006 0x770940009580024d04e020003160dd4500061327d04013404000c5e9e91768335d002d565534da00d267f3459b8d0400a5a00296400a569e894400a460029166d23e9288c8009597f45452e14d9f85267c1454f45056612d44c4940185d0021540184d006124018450061040181e13004800a5400609000a4075c940009580024f00181c12c04000a584b49400182c9d808001824002525fc1419cc0784b0129e8d7400b5a002d5800b559b0d3a4934200297a7a25d9e493a6124a9e091a3b2420028f800a3d002565fb1515944f51113557c4b6771299d4494e61210060b67402a0060a6720280060980182500609001821006078490129c01200184400291000b589a8d411e23c0060f2690309bcd7800b5a002d5a6e35297cd3a3934d9b497a6c25299492a6424994c91a3924194c8da60235830565f01514984f66b1399a04d5371315284a4f31210060f6670390060d4ba031284078480129208d2462449880a0018248fc97000a543804a1061242a40a001824 14 16383 6 63 11 2047 22 4194303
def cc_19_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x1601b005412a014049e0cf0248ca60500a8014009434a020144301430a00500088001 0x23f25c79494000958006070540100031616f4500061329004000611000949800504cb04d0021168d01e15004800c5ea2917400b5a002d6400b56a28d4400b46002d168325d0029565524da4c92692245984904009597fc545a714da445268f1456d05040185d0021540184da3812801849a3012001846006114018440061040181e14804800b5477c9400095814408000b58698d400183ca180c050010a2917400c5a00315800c55002d7a8a35d002d3800b4d9b88f689239a208d63b231002565fe1517304f687139a144d5701310060f4018390060d4018310060784f0128fd152823580061128245c8fcd72810380060d000a5c 13 8191 6 63 11 2047 22 4194303
def cur_19 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_19_20 (Nat.sub p 640)) (cc_19_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_19_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_19_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_19_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_19_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_19_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_19_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_19_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_19_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_19_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_19_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_19_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_19_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_19_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_19_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_19_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_19_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_19_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_19_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_19_0 p) (Nat.blt p 32)
def f_19 : Nat → Nat × Nat := unpackForestF 0xa3124d189168c29348040a30a2d1812a8d03d46048005a7d0ad768547342a35a149cd0c0c28526a00b439f1aed03172810713e3499f1a2cf85267d0813e14500527ce49767249d392469c894cec0827224b3902a9cc0f4e40a0014873804899daf4ced4a674bd33a5299c9ccd2d42690613393599c1c8028fe5a69d2d34d9692f4c40a25a4a52d2469691f4b44a65c4a12e02096892cb40a4014772b148958a24ac1224c8bd264529311f4988e6508b928048930a6c985064d0b9260410051bc2ad7a156a52424c855a348c9321568b0aa5e8552ec84526154b90aa558f12e4784a23c2491e0288552942a93a1549b0aa3e8551ec6a972354a90a92a85494c5e5262f2831781e8bc0942a4a22c2b91615485493452942290410a9258892744490a22293111418880f44404a152490ea5c8752a43a4a21d2490a82a85414c3407a150510b15c8580c42c0521504c00a33839a4c1cd160e493072458382541c1200129f0134f809a5c12972094a1013478111c4088d20426902038809a1c044b801293000587ca2ebe5145f26bafe0387c9a8bf4161f22bafc0387c8a73ea931f5480f91467c89f3e44d801286e9b4f74da5ba6d1de9470f4a347a49c3d24d1e9070e9b4379c243a653de4278f201874ca5bc2d71e16a0e994777c9e3a650dd327eee13c74c9dba64ddd62b8eb1547589e3ac061d3266e981b74c09802505bf6bcdfb5d6fdae37ed55cd070dfb526fd1cb7e8d5bf2b2df951719ae38cd51bf074df839708a4b84505bf070e025c6fc1b0024fdac692de2346b1a0b58965ac4a2d624e6b126b58579b5030d61526b0a3362971b1050d613e6b09b3584b9ad0b8d60190049db50921a8488d40485fe2f34cd717f8b2bfc525fe28aff141a08b0d04505fd272fe9357f498cdc5866e282fe9097f482cc1265fd20328d71946a0ca15c5fcacb20d71906a0c815c5fca8afe4f98d680bf9396262831253189280bf84e6122c30914184498c22405fc212fe10580292c01415fc200024dd68692b43415a12cad094579298b42465d1a02ecd01744b0ba14c5a122ae4121682bcb41525bdae2d05396829ab413e5a09b2d04b96825ab401900499a98d794c6a4a625e5312ea989714c4aab0028531292989395c4b8ae02853125298919584b8ac028531212985654c2a2a9a5c54d2a2980a94c052a794953ca0a980a14d2b8a602600497a66d394946899b424cd2ca669454568099a4a50d202669193347c99a3d4fc24266579332a49db5c4ec1c26653933294999464cca12664d93325c9a05c4cc0c8024ad2f69097b444bc241ead792d4987ab593d5a91ead44f56a093b5c49c1c1ead38f56949145848a28244930f56927ab484762823a9311d0807ab463d5a1231161188a08c24c3d5a0a2c498f56808a2303d52f224d00f54a48745843a2821c530f52b28545842a28214530f52a2843403d4a520c900f528c7a92e40da01ea4a4ff6a07fb483fda01ea0f8fa6b07d3503e9a41f4d00f50647a8313d8a49ec504f506000927361a71b0d08d84b26c2513bc9e1b08d8ec6807613c3611a9b0578e72987394439c0c1b0548d829c6c14a38d201b0518df2b86f92c37c0c1b0508dd4b86c13e3609e9b04b8d825a6c019004919a2944d107c68836344171a4940d104c0083b33c12184944c20ba6594932c25184170c207c6103631ca81840b8c54a06102630c2e184074010665ba512dca516e138b70945b8462ec2e16e108b705c5c2502dc130020acb504851a5128c2e964524a30b85184e2bc2e146128a308c5485c2a416152090a90385184229ca81460b8a54a05182628c0e80208c8947e44a3b2251b9369709b2504d92426c121128cc892824c35c2249f9124ec938a049a4c24d201124dc892664825c224979124ac8b6a045b4822da011249c892460081e1d1288e8174740b83a04e2042e1020f0810683a04a1d0230fc170740843a03e1e42e0f2130790883a03a1d01b0ec170740643a01c0040d8ac944562943815c158a10ac4e86d2b82b1321ac1c0ac138560943304019c260cc0c05608c3105c1881e0c40d056084300281581f0ac0e85d0602b0361642e0b2130590882b03215cae0ac074010262984814c22004d3c5027028134009a189a5204d2880124f12814094090024860123f0091d88a53045280012370fd2e07e4a03f2481f8280fc120048cc0229e1e12e008a480450c022821b35c0d8a806c0d00227e1a2580089d8591402c498162400b92005c5302c2b01604c0089b854940022661325c098ac04c0900225e1225000895838d401c6900e340079a003c4f01c2a00e03c00893834960022460104f008218040fc150580103b0081b818510110680605c0301e01c0d00c0680602c008198040bc090580102b00813806170030980184400c1600408c010240001f 10 11
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 660 bds_19 (dagTraceF m_19 s_19 7 f_19) (cur_19 0) s_19 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_0 : treeBlockF 0 32 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_1 : treeBlockF 32 64 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_2 : treeBlockF 64 96 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_3 : treeBlockF 96 128 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_4 : treeBlockF 128 160 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_5 : treeBlockF 160 192 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_6 : treeBlockF 192 224 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_7 : treeBlockF 224 256 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_8 : treeBlockF 256 288 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_9 : treeBlockF 288 320 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_10 : treeBlockF 320 352 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_11 : treeBlockF 352 384 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_12 : treeBlockF 384 416 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_13 : treeBlockF 416 448 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_14 : treeBlockF 448 480 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_15 : treeBlockF 480 512 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_16 : treeBlockF 512 544 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_17 : treeBlockF 544 576 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_18 : treeBlockF 576 608 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_19 : treeBlockF 608 640 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_20 : treeBlockF 640 660 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
theorem nj_19_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_19_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_19_1 h1 h2)
theorem nj_19_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_1 (fun _ h1 h2 => treeBlockF_at nb_19_2 h1 h2)
theorem nj_19_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_2 (fun _ h1 h2 => treeBlockF_at nb_19_3 h1 h2)
theorem nj_19_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_3 (fun _ h1 h2 => treeBlockF_at nb_19_4 h1 h2)
theorem nj_19_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_4 (fun _ h1 h2 => treeBlockF_at nb_19_5 h1 h2)
theorem nj_19_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_5 (fun _ h1 h2 => treeBlockF_at nb_19_6 h1 h2)
theorem nj_19_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_6 (fun _ h1 h2 => treeBlockF_at nb_19_7 h1 h2)
theorem nj_19_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_7 (fun _ h1 h2 => treeBlockF_at nb_19_8 h1 h2)
theorem nj_19_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_8 (fun _ h1 h2 => treeBlockF_at nb_19_9 h1 h2)
theorem nj_19_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_9 (fun _ h1 h2 => treeBlockF_at nb_19_10 h1 h2)
theorem nj_19_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_10 (fun _ h1 h2 => treeBlockF_at nb_19_11 h1 h2)
theorem nj_19_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_11 (fun _ h1 h2 => treeBlockF_at nb_19_12 h1 h2)
theorem nj_19_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_12 (fun _ h1 h2 => treeBlockF_at nb_19_13 h1 h2)
theorem nj_19_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_13 (fun _ h1 h2 => treeBlockF_at nb_19_14 h1 h2)
theorem nj_19_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_14 (fun _ h1 h2 => treeBlockF_at nb_19_15 h1 h2)
theorem nj_19_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_15 (fun _ h1 h2 => treeBlockF_at nb_19_16 h1 h2)
theorem nj_19_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_16 (fun _ h1 h2 => treeBlockF_at nb_19_17 h1 h2)
theorem nj_19_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_17 (fun _ h1 h2 => treeBlockF_at nb_19_18 h1 h2)
theorem nj_19_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_18 (fun _ h1 h2 => treeBlockF_at nb_19_19 h1 h2)
theorem nj_19_20 : ∀ i, 0 ≤ i → i < 660 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_19 (fun _ h1 h2 => treeBlockF_at nb_19_20 h1 h2)
theorem nc_19 : ∀ i, 0 ≤ i → i < 660 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 660 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := nj_19_20
theorem lb_19 : LowerBin m_19 s_19 g_19 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0x55555555aaaaaaaa
def s_20 : List Nat := [0xaaaaaaaa, 0x1111111122222222, 0x50505050a0a0a0a, 0x55005500aa00aa, 0x55550000aaaa]
def g_20 : Nat := 0x11151515000a0a2a
def ep_20 : Nat := 0x40000000a2000040000000a002000040404000a0a0811101010000000200000000000000000
theorem epk_20 : ep_20 = edgePack 0x55555555aaaaaaaa g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_20 : ∀ b ∈ bds_20, 0x55555555aaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 5 f_20) (cur_20 0) s_20 5 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 5 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xff00ff00ff00ff0
def s_21 : List Nat := [0x550055005500550, 0x330033003300330, 0xf000f000f000f0, 0xff000000ff0, 0xff00ff0]
def g_21 : Nat := 0x110053001100f70
def ep_21 : Nat := 0xa400000042000000e600000000000000000000000000000000001100030011000200110050001100040
theorem epk_21 : ep_21 = edgePack 0xff00ff00ff00ff0 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 5, g_5), (m_2, s_2, 4, g_2)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_5
  · exact lb_2
theorem sub_21 : ∀ b ∈ bds_21, 0xff00ff00ff00ff0 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_21_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe607303981cc0e216923481a40d00e707285940ca064072018c1c605d1ae81740b80dc02e01700b805c02b8b5c0ac0ada40d8001 0x38d001b2780fa4e0792103a8e81a46c0052e002968030b80185a0b82c050200240d0100580904404022028550130980884403c1e0010d00e0580582c0202e00e1500607800434014160030b05469e29b4b141a3894d0c00c9e23a4b0032388890c00c7e20a3b0031b87c8cc3b29e1d14b0d4a386850c3127e1813b0ac9b8544cc2925e0052b0889480149c212460c9210602782c12c1508e068430301f8140ec0906e0203300c178010ac0084e010230060f8030780183b4634fa05a5ceed1e496860064f9012580191e394860063f8a11d8018de144670314f7dca5bb251dc8286d913f6709dada4dd57266a212f00295a4c4a400a4e8512335c9080313cd009600c47304218030fcb607600c37288198030bc00856004270061180307c8803c3981b0060b8aa04c010240001f 13 8191 6 63 10 1023 21 2097151
def cc_21_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xacab0ac2749866094650941f6785e0781a4645906058060126444f23c0f0348c1300c00a81104001 0x400287e048f492005221f12078088a08e138943935c706a002971b928261286c0b8788c1991c00a344a250c80d0e9181c1205e8b0b914005262d24034240b0131211c2323c030489c90100a61b1245049498919291f242320127a024d518970092d0305c060b4051c20134 10 1023 4 15 11 2047 19 524287
def cc_21_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xe80e80e41e40e40e40d44d40c833a4380380380380302300300300300300186180180102100100082080080002000000 0xba102d85cb4152c83c010d2b93c014d00414038e792310357b895a0355b79520353b714a0351b6142034f8053a014d80d32034b80d2d034b2b12a034980d25d417b485aca15b0852be13af04ab811ac042030f8043a010d80c32030b80c2d0307ab01da457289509e8e006349c4e26934980e25834920a240248c4a22924864a21124 12 4095 6 63 10 1023 18 262143
def cc_21_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a08a08a08a08058008007a37626e466431b2e12a22811e51a21a01241201011001001000e10a20a00a00a0024020001 0x3e85c7c0a8f60f0021a2e81c78078010d1800e0043457038014a4029080c1e57024034a48c9080c1e0183a038e61d1880d2e01a5a0349558914305e820b502159fc293f04e7a094f2119dc2100c3e7607aea0f0021d004360186a010d0061900c260184a03079580eba01c01a782e4b1ac0a3384470278014d038963305468028164b1800a3693c00a680a4b1740a3584867058d014198203204c63088c40f0021a30038 12 4095 5 31 10 1023 19 524287
def cc_21_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a04d026813408e347022071008804402200fc57e03f01e06f007803c01e00dc56e0331055220210008004002000628300180003 0x9e23800a349d1389c134018389b0349924800a44360449635c9535000a5c942503c05c9123800a342c0348e4588d45000a4c8c2403204c2312e0192d0082e0082da134fa034b9f3479a34300a4f01a4b00a4701a4300a3f01a3b00a3701a339814f9714b93147921439013f8f13b8b1378a1330192f0092b019290092701923891210184f0184b01847018430183f0183b01837018330182f0082b00827018230181f7401e0181d018242301c8504c840448303c008346801c8003c008346b01c 13 8191 6 63 11 2047 20 1048575
def cc_21_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xb01b00b00b00ac2a82a80a0469c6806426406406026006006006006005655415404c44c04444403c438201c000000000 0x56048bb078010d02c1000c1c00c71708c006163002001c73808c6fcad00d5601a9c0353406a2d194200a74014d8069737122be0bd7a16af02b5d0520188c03114061f0043a0086c030cae4173d02ab704cbc088060f5181da70596a092c81e00434af078010d2b81656824ac038010d2a494d39210183cda048029c539300504003070031c52a3001858ba080061a0041401c73688c406a6d194a01a8c03514069736122b30bd6216ac02b558520189c03134061f5503da8078010e8021b00c3500868030ca98173b82aa404cb0088060f5181d 12 4095 5 31 10 1023 19 524287
def cc_21_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x87021c087021c08216080810562958015c1570154255014443570d403308cc03300c423100c402920a40251094021108401f0805e0100001 0x6f15c6e9546e13c6d81800c1400c3c84b4f8434b83b4780b437f24f7ea4b7c2477ba437a23f79a3b7723776a337594f7414b72947719437113f7013b6f9376d1330052f0052e0052d00c4f6b04b00c476704300c3f6003b00c375a03300c2f4482e4382b00c27390230c82200c1f6c81b00c176c013560380b82000c1c006386923000c2c3582000e396b23100d5e00d5d00d55611525f94a00d4600d3e00d3200d2e3892200c5600c556a84e5e84a6a0465884200c3e0043a0043600c326982e4102a688263482200c1e6101d6382c67824004346181c65129639216184a00c466482a0042600c1e3801200538639300702000c1c0063862a3000c2c340206183c0041400e396723100d5d6115a00d5600d550053a0053600d2e3792200c5e00c5d6684e5d04a660465584200c3e6583d6403c0043a0043600c350043400c326302e3f82a620263082200c1e6101d56014 14 16383 6 63 10 1023 20 1048575
def cc_21_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xdcd8d8d8d8d8b5a9a8a89389888179784e48483a383823202012100908080100 0x400511fe090018440f8103f0d71f66a0fa15c00c2e3e41403c060f61347a81c0060d03a0601c0200d8083c9161e28a0f014c00c263bc10034040ec04800c223a84f1d203001814739ae398d41c8278e113c 8 255 3 7 11 2047 21 2097151
def cc_21_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xf00e43e40dc2dc0dc0dc0d03d00d00cc1cc0cc0c81c80c80c80b84b80ac31e41c01c01c01c01c01c01c01c0046001000 0x8fa488f04800c448e01800c148d35c8cb508c2508aa38892408815c879548701800c14005348603800c340075e9235a0075691b520074e9134a007469034285a3d0063a006390063800636006358e95e8d95a8b9568b1528a14e8994a88946869420053e8593d0052e0052d00c3d004390043500c3100c2e1082200c1d00c1900c1500c118323882a3482138819348103800c3410010 12 4095 6 63 10 1023 20 1048575
def cc_21_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xb405a02d01680a835402887401a004e0a7011c78e0460628314082241020810408203c15d82dc41958c004081820810400008000 0x27c4713d2340049c4f04d276070018347d0a24e412003088280309912009c0826c6b93535098920400570030b934050130104c8d02626a8f01349781c0060d04a0412c45895a283d8530030992a040120180024b80125a0182e1181150cd3e846973f3479d1a1ce093e6e4973324798121cb88fe5a477292379411980253c0129600947004a18024fc0127a0093b0049b8024d4012660092f938970024b40309e0184b00c2380610c0307e0183b00c1b8060cc0305e0182e00c1580609c03046220220040f80206c0102e008137511c47c4d24a070018347211c4604d1c2471151346e11c4484d24207001834 13 8191 6 63 11 2047 21 2097151
def cc_21_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xa659e49c19c09c09a19a067a6606606606605c55c05c05635605605605604c54c04c04634223a405b040040040040002 0xb089e0024d2c02595f01800c0a4548e0014686003800c1a002510012496c45eb5a29570936b249569246b3122ca08e5da4636515eb20ad58855abc2a55d14eae0a6d6c4f80127400936868995684bab225a8a02e15011006076b0032018152c008d54932a84891823ca98140060923e4795002800c12534972984a91223ca58140060922a4794802800c124308f0030480092986090806078010255625ea912d54495a9e4a54e24ea512552491a8e48400a3e8591ec9c8f001274009390049b42c4c40124c0092500c16d180a8030534502800c13006094030480182100c0f0a404a824b940250 12 4095 5 31 11 2047 21 2097151
def cc_21_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1fc0f81f41f40ec2ec0ec0ec0d85d80d80d80d80c45c40b441681401011000c10c00c0042040040040001000000000 0xbfa285f4d40014997a450004a65e1162ee8a05d34c00ca65d8502e88b173450b91265c4900030992a12977890806078030259945ecc22d6591672a8b191456c8229639147188a17934ead1a6e249380149a00a4ca51248029170c48585241c21206088e7004637e15abe0ab5ec53aba29b7b13ebc89cda44cacc2632912977090dd41380309a0184c3d024806116e00856f041b702022c0785602563144b50a65a1142ce29963350 12 4095 6 63 11 2047 21 2097151
def cc_21_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xac0a8271c7007006656606605c554454054054048644244038638024a2402401a51a01a0105100084080042040002000 0x33c07800834d8a2f6bd14b5a4b5ab256d51276a4936f248b592429691cbcc8c74c2bda515ad20ab68c54b4428d79145d009f0024e80126d13132cf8975644b51e05c3002200c0ee740640302a5e011cba2e66c920014899a04800c2265cd73164b988250bc02e5d014258252f21214700f0bc04b1e8b99435c0052e64c940030b992050bf8ac5f44d2f48b98f35cc512e61c942ee0b973050c1924e04906f429368141bf89d6344da56252f11214680f0b804b168b18a45089126006132e408188458c3a28002932ec09971040004948024851803c2d012c1a28002933028a000b4c 12 4095 5 31 11 2047 21 2097151
def cc_21_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x980c90e481144841c202100fc37e03b11d80e032d11504a804c226011088804011e08e0470038012289004022000430200004000 0xa440051a6e40e3680680092900490a44078660251524cdc01400609372471b823400c1a4bc4a5ea2420181e00c091808f36825001924e39af710d6b866adc0352cf9a7570d377e493be2410051eef48eb78473bb238dd11b0028d40146947231d50a56a4526f628d5c141bd89b6884d65c252f412100c1eedc0eb6c073b5038d981b0060d403068770314800f0c404b28289ae258d81226b9142c0249ac350b509a59c5135049000a44b00a469c120030899435cc7a2c65d140014991224000c261741034205001824 13 8191 6 63 11 2047 21 2097151
def cc_21_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xc606302f0b780b423499a00cc16603205882c405c1aa11482a40500a8013049804a0a5005b42c01600b0030a1800c0060008a001 0x780d73be6a1de25cee92800617268252f912100c0f00604bca8bdcb45dfb1af7d4d77e86b9c4359c89aafccd4be46a3f0350f692f002974014b9522590052afa894bd24a3e8250f38af744577ce29de5149ea8a1748507562757c13699894be0487c20bc0185d00c2e208164030abdc052ed828f681412603c35012cb8a275857264471d44509891c74c5723e49000a4435824006110012a997450e681400609001249d8459eba28f40977944b5d5256e912acc08e5ee463d115ee80aef3c53b46295ce146af0a17304f801274009368b09972c4bb9425a9202e1a011006077920320181530808d8cd338c47000a34e281c0060d38447000a34be89a7040e00306800b44 13 8191 6 63 11 2047 21 2097151
def cc_21_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xa609c59a19a09a09a09625fc5455404c44063c23c02c82c02c02252202201851801040e10e00a20a00a00a0005000000 0x1ff2380028d1601387f80e00183463d161f903c0020d20545980d1460225e804975e5255728949ad24a5f8919372393f48c600156794555fd14e694529fc146590509fb13e0024e80093646c4c9fa12e7284b49702e0e80880181d7e0064018151a40456335c7bc971ec250790171e00504d84a4fc121258078390127991719435c7b8971eb25078c171df0506b05217d134798525d41416b04e9f11364d44a4fb12125407838012460d71ef25c7b89400185c778141ec35c7acd4000a5c788171dd0500024a40092125007837012002d71e64500025706845c790971e3250006571e2150 12 4095 5 31 11 2047 22 4194303
def cc_21_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xe80740378bb42d02e8032098c1c605f11fc0fc07e03c0de00e046a1b501a80c836402e11700ac31700a045002020e0860400c000 0x8808f21f1288784921d02800609000a34006090dc23000253000938006070400100028e1122300060b219020006090009294844861601e10004a2745e89514800b4d86cd2800b46002d162425e88896a2125687094800a4e00293400a3e86c8f5be14d600514009394804c54712d8684a6181254344840182d85c0a8018298540a001826006094018240060840181e0f804800a44834122080440024a4009212640783d01247cd720c0380060d20d248830910018444e44a4ff121006078018121acd32081380064d1fa45e7411759934d84cd2612345700d0400a4d84492a1024983c9220e24600291400a4453c9060215a804565e7156740545e7146800515381293f84840184d82c12a0a04982412207046006114018441fc1049801e0ec0498f1446b896204244758511d3154650d71633500029711825000617068050 13 8191 6 63 11 2047 22 4194303
def cc_21_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc05d06d07680aa2bd61e02f00741370db80dc06623301980cc05e22e05700a8454025142c01400a003081800c00210004000000 0x28d0e42300024e0460200028e1182300060b23b02011404000b5d8f4d6800b56002d5400a5e0029763f24e8b092a3e24687090800a3e8f48f40093948c4c54f12d8f04a63a1254584840182d0060a4018250060840181e11004800a44002d12371448d0d72202340060923425888092233048006112311288c04922f02800609000b5c3848c0009440024e0430200028e1152300060b22a0201080423845e8d914a3535a002d5800b4e002d3400b4586cd0a3225e8b896a2d2568b094800a4600291400a3e86c8f5bf14d608514009394884c54a12d8ac4a62912544c4840183d0020d40182d0060a4018250060840181e10404800a448985122302800609000b50 13 8191 6 63 11 2047 22 4194303
def cc_21_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc2fe03f01c8ce407203901c80d056803401a00d0063171818c0be25f02f817c0b42b0a9782bc05622b013889814c02018040000 0x16023c9804a25f1249480a24b02465cd41633400028f25d230810561b01484f44a1051200060f25c0302700704d0108109258d2416c08e5f12318dc4e6261319684ba591229600ba570229548e25423494c4e2521340060d13b1294084864f01e130048ac23c9344a0019249300a24b0249c51766f45a9d515a734559c8d7a7135d9c0d3a6f34d8d8926252410028f66e23a9b48e66b2389a88d800a350028d21c23180c565d71516bc5256b1417004f66713a9984e6611389784da5b1359584d15e1314e84a5011210060f65103a9400e64e0389280d8018350060d0ab0312680784a0128808e0ea2300024e00181c12404000a3847c8c00182c914080018240024a5251213240b40082590807849012002d7800b5d002d563d3528d4d2800b4600295800a5592093a2e24a91c91a222420028fa3d23d0024e5241315484b6461299104951b1210060f4008350060b64302a0060a641028006098018250060900182100607847012 13 8191 6 63 11 2047 22 4194303
def cc_21_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a08a08a07e67a27a07624784604414404214204014003e13453403402c4225220220185088080080080080004000000 0x27d258002951411289f016001854148041402381440827903c0020d27f45e9c11768035e9c8d768034e9fcd26753429ccd0400a5d8b896400a559f89467b15d694565911559e85453f12941c4840185d2f4164018559e01449f01e14004a7635c9d0d7000b54002d1000a349a44e2601349540e24d0349b04a5041212780784f0128808f26812897c49254028006092692389a08d17d13494c0e24c0344f88e1062300024e1041302740b04e0200060704c0109944a66412198c07a62012 12 4095 5 31 11 2047 22 4194303
def cc_21_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x9809429409409408a58a053c5014e14e042642042042042038538005a021001 0xa4c0a001824650d3000a4ca409000184ca3c1028845e9c51768b35aa28d66803569c4d4680346a24d1400a4da4892400a458b09063823989c8c59914da445268e14568c505b11395b04c5431294244840184da34124018452e8104a101e15004a763449d0d52202380028d1601385f44d0ac0380060d18f3580028f2852300060f284030a2d17a8a45d9fd1566f452a24d5a7f355a20d3a6f34d0028f6872390028d622231814565d81517104f686139a0c4d5641315084a5081210060f6820390060d4b103128007853012002d7000b5c 12 4095 5 31 11 2047 22 4194303
def cur_21 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_21_20 (Nat.sub p 640)) (cc_21_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_21_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_21_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_21_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_21_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_21_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_21_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_21_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_21_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_21_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_21_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_21_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_21_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_21_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_21_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_21_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_21_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_21_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_21_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_21_0 p) (Nat.blt p 32)
def f_21 : Nat → Nat × Nat := unpackForestF 0xa4c1451a9268d29347a40a3c2051a5168d09200b4fa0a2f505176826ad4134ea091cd044e68446142030a089ad040e4016973c34e9e1a4cf09467c4b13e0589e0aecf0546790793c051005a3cecd724a8ad3a35c92a2ac94d7a4a6bb2534e929a6c948ea4a473361299291c4948da68471342349289d4944e662253311219880f4c404a4a2712f92897c924944da5c4612e0309289acae4ba572452b82e95c114944d252471292349489c4a44d24a0752503993c0f4940e24b2512582892c124940d80168720a4e905234824a645041209259041548407a4105000a4b8e92747491a3a47b1d1298ec104744940148714c5e8dca245314a296b519a588cc2445297a2f251179248bc1445296a294ad14a528a494c540822924a00a3b8562f44c512158a50aa5e88c1442a96a154ad0ea3c8749443a4921d0510aa528551ec2a4a6190410a9258541542c07a1505000a3381da4c0ed160749503a4981d2440e91a0c4910624481c2540e126070910413881c2300253df88b3022447e228bf0979f84bafc1567f91c3fc0e1f829cfc1467e09f3f04b9f9078fc019004a5bb4d79da6baed35c769a93b4d45f126ced3507b92e3dc941da4bcf5b5c7ada83b4949da4a2ed250768a73cd141da292f125c789283c4541da0bceeb5c775a83ba971dd4a0ed05276828bb41400128ee4c5972628bac571c94ace9c5074cae392955c92bce495d724a7392519cd050e493e724973924b5c9032009436cdaf38a8e1c5070d9b5a6cdab3828e1c1070d9b526cd24b66905b3474d9a396cd1c3668d9b8470dc2346cc1d3660e5b3070da1286cc1b0024fd9d8bcd82446762935d1419d4b4d63506752b33a9399d49ad3a4869c2433a5799d2b4ce956674a933a519a1050ce93e6749733c0f19d0320093b669243341216e8bcb745a65dae2dd1656e8b0c935c649283241416e8acb745263dae2dd1458d26cb745062a2c3151416e49cc3c5861e282dc9096e482b724060e282dc8e5818a0b72315fe282dc5697d6a0b71565b89f2f51416e272bb4585da282ec5016e09cb8c585c6282e293171480b70425b820adc1000126eac45e562292d45315848cb3c5059ca62b0915582bcac15a58da82b05595f278af92c57c0c2b05495829cac14d5609f2b04b95825aac01900499a8a97953498a9a4454c1428a969454aca80285152928a9394b4b8a5a5452c1428a9294548ca40285152128a0a9450500092f49da7a4ed2d404b8a025049da3a768e13b4689d9344ec1c24ed0d3909093a4f49d25a68d71346a09a05049d23a64d01316a893a434bc1c24e8fd27476954584aa282541012746e93a3349c970024a52507085b5a42da9216d292107085b424792423c1210b2bc8e01842cad230d71186a08c25042cab216549154708594e42ca52249010b28c8715c438aa21c0610b2848603842c9e80248cd869e6c34b361a3a048e102468811384089a2040e0d86867f9443fc241b093cd84967cb5c3e5a81f2570f90a06c247361219ea4d0f50706c23f3611d9df160ef8a07794c3bc201b08dcd846676048360a79d24f0e90306c14b399ae1ccd40d828e7213c360a19b04fce12786c13b3609b9b6570db2a86d93c36c0c1b04ccd80366c013004909a28c4d109c68846344171a48c0d104c0084b33c121848c4c209c610463081e9924a4c90546103c31c981840b8c54606102630c1e184074010865ba312dcad16e178b70b45b8562ec1e16e148b705c5c2302dc130020ecb504851a3128c2f1640f0a30b4518562b01e1580b0ac0485601c28c291460f4a92525183c29c981460b8a54605182628c0e8020cc8969e44b4b225a39368e09b2704d93426c1a112d0c994904494f224a5928d70946a04a250224a391250c914704493f2249d9191608c8a0462402249b9124cc892420081e1d1188e8178830984184420c1e0e8168740ac4003c1d0290e81387b0b83d8541ec1e0e81287408c3c03c1d0210e80f4740783a01c0040d8ac8c4562b43813c158a90ac5286d2782b1421ac240ac178560b43305019c160cc100560ac3104c188220c40f0560a430038158270ac1285d0802b0461642e0b2150590782b04215c9e0ac074010260134f009a58a2570512a00134712d1c0964e04b2682583812c1a004d0c48050240240092588a4a0452480124310894084490024761f8280fc120048cc3c4901e044008a780452c366b81b3500d92806c1700228e011430c91c0640d00227e0113b0b22c0591402c4801604c0089b8044cc0225e11a4a09d200469182347c11a3208c970044a40224610134069270349081a4740db4006c9e0348d8022420104f05c1600412c0208e07154038260241100e088080440381e01c0b0020860103f02c160040ec0206e0285c0142a00a0f005058010330081780408c010240001f 10 11
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 660 bds_21 (dagTraceF m_21 s_21 7 f_21) (cur_21 0) s_21 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_0 : treeBlockF 0 32 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_1 : treeBlockF 32 64 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_2 : treeBlockF 64 96 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_3 : treeBlockF 96 128 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_4 : treeBlockF 128 160 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_5 : treeBlockF 160 192 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_6 : treeBlockF 192 224 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_7 : treeBlockF 224 256 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_8 : treeBlockF 256 288 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_9 : treeBlockF 288 320 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_10 : treeBlockF 320 352 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_11 : treeBlockF 352 384 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_12 : treeBlockF 384 416 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_13 : treeBlockF 416 448 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_14 : treeBlockF 448 480 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_15 : treeBlockF 480 512 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_16 : treeBlockF 512 544 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_17 : treeBlockF 544 576 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_18 : treeBlockF 576 608 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_19 : treeBlockF 608 640 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_20 : treeBlockF 640 660 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
theorem nj_21_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_21_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_21_1 h1 h2)
theorem nj_21_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_1 (fun _ h1 h2 => treeBlockF_at nb_21_2 h1 h2)
theorem nj_21_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_2 (fun _ h1 h2 => treeBlockF_at nb_21_3 h1 h2)
theorem nj_21_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_3 (fun _ h1 h2 => treeBlockF_at nb_21_4 h1 h2)
theorem nj_21_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_4 (fun _ h1 h2 => treeBlockF_at nb_21_5 h1 h2)
theorem nj_21_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_5 (fun _ h1 h2 => treeBlockF_at nb_21_6 h1 h2)
theorem nj_21_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_6 (fun _ h1 h2 => treeBlockF_at nb_21_7 h1 h2)
theorem nj_21_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_7 (fun _ h1 h2 => treeBlockF_at nb_21_8 h1 h2)
theorem nj_21_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_8 (fun _ h1 h2 => treeBlockF_at nb_21_9 h1 h2)
theorem nj_21_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_9 (fun _ h1 h2 => treeBlockF_at nb_21_10 h1 h2)
theorem nj_21_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_10 (fun _ h1 h2 => treeBlockF_at nb_21_11 h1 h2)
theorem nj_21_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_11 (fun _ h1 h2 => treeBlockF_at nb_21_12 h1 h2)
theorem nj_21_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_12 (fun _ h1 h2 => treeBlockF_at nb_21_13 h1 h2)
theorem nj_21_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_13 (fun _ h1 h2 => treeBlockF_at nb_21_14 h1 h2)
theorem nj_21_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_14 (fun _ h1 h2 => treeBlockF_at nb_21_15 h1 h2)
theorem nj_21_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_15 (fun _ h1 h2 => treeBlockF_at nb_21_16 h1 h2)
theorem nj_21_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_16 (fun _ h1 h2 => treeBlockF_at nb_21_17 h1 h2)
theorem nj_21_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_17 (fun _ h1 h2 => treeBlockF_at nb_21_18 h1 h2)
theorem nj_21_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_18 (fun _ h1 h2 => treeBlockF_at nb_21_19 h1 h2)
theorem nj_21_20 : ∀ i, 0 ≤ i → i < 660 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_19 (fun _ h1 h2 => treeBlockF_at nb_21_20 h1 h2)
theorem nc_21 : ∀ i, 0 ≤ i → i < 660 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 660 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := nj_21_20
theorem lb_21 : LowerBin m_21 s_21 g_21 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xffff00000000ffff
def s_22 : List Nat := [0x5555000000005555, 0x3333000000003333, 0xf0f000000000f0f, 0xff0000000000ff, 0xffff]
def g_22 : Nat := 0x111f000000005f7f
def ep_22 : Nat := 0xe000000000020000e000000000a0811100000000000201110000000005040
theorem epk_22 : ep_22 = edgePack 0xffff00000000ffff g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_22 : KnownBin bds_22 := by intro b hb; simp [bds_22] at hb
theorem sub_22 : ∀ b ∈ bds_22, 0xffff00000000ffff &&& b.1 = b.1 := by intro b hb; simp [bds_22] at hb
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_22] at hb
def cc_22_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa804f167813c09c0ce027013809c04e025092809404a024832409204902481240920431a18108184042020050007e0a9580d0001 0x44130108440400f00f83403c0b00d82c0301700b85402c0f00a8340224c00785c01c1500684c0181100582c0140700182400c1300284400605017a3e05a8c80392d0044a8159260504941385e04c1681185603a1480e04e0341280c8460281080983e0240e8080360120c80402e00e0b40201e00407649b4f908d2e3db478a4d0e21a4f86292e0ea4781c90dfda3f7c28eddba3773c8cdc614f6fc52db51476b650da493f6624ed8f1376044cd7712f5b24ad619274bc48d2884f47e12d160473f410cf203f3840ecc38372d00cca982f26e0ac8982719008c5501f0fc06c1881700204c0001f 13 8191 6 63 10 1023 22 4194303
def cc_22_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd00c82c80c80c41bc2bc0b81b41b01b00ac1a032202001c11c0142140101100100082080080080080002000000000000 0x7e4c1f120764b1e230744e1c130060b1a03c68481aa3066130182cf697bd25aea95ba252e293b824ad691b5242d28fb423acc8e72a38c68daf232b88c69a30a256a51568a53a1942804e9e936644b8212d720e9b8366c0b8402d6c079901956049401160091712422091602c548c1482c4ad712350 12 4095 6 63 10 1023 18 262143
def cc_22_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e67094a508ca308c221882208453e4c12144510440f23c0e1290a02449020453140411003100c00 0x848e1f234c45730954c0532f9447e491e03870051aa3cba4f2c134aa052c144aa112924a9a91a423e888cad94db4516c93dae4d6112dac495a82954085e01aa805a92309c4827240981026120a0d4279509a48258508e0a23920924e241208c0e22230760a21230824b1d038 10 1023 4 15 10 1023 18 262143
def cc_22_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x97240902028020080200801845856058122405004010040084200611806010440100020000000000 0xa923ea7232a513aa3136a212ea112d3212502122a005e9d05a9c056970529604e9504d9004c8f04a8e0468d0458c0448b0428a03e8703a860368103280026320257f01e0201d7d2487c2447935c783507725c762504f1247323872234491246f4586e4506d24c6c2406723c6713c5d23c6413c 10 1023 5 31 11 2047 20 1048575
def cc_22_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xe8dad8d8d8d8d8b5b0a2a0a099987c6a68616059515050423938383838150200 0x4f84c9e0893613268224c83c980689e09014221982493029284ba48914881d3302a0a11124120304c06098140a2242644044642790a172102a4184c820887e091751c33a30 8 255 3 7 10 1023 19 524287
def cc_22_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xd07a0340642c8190320640c8180af0de0b83686d05a0b41682d05053b4608b08e41822084006108200800000 0x180922fd220f148bd29978512dcae5b1541b280164a044965795cae2a95a532b0a21c014c74b58a95b112761a42c2475828daf8af5d95aba2ad7254ae0a75a94ab428d6650ac89f5893ab026d564c9fc970392da2055420a4d813038213602d00056502632024930794c4e2a0924904c4104876492991805014a426058052442614824 11 2047 5 31 10 1023 19 524287
def cc_22_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xf00f00e82e80e80e80e80e80d45d40cc2cc0cc0cc0cc0b46b40b40a44a40a409c21621011000c10c0081041001000000 0x6e854018346d05c6c8546c04c6b8441f82433a30671386985c690546884c680440582c6501c671292b1216502a6682665024018148923988a316e13d6493a87936861358585e8505d8485c8185a81056808557e0547a8527a04e7884d7804c7504a7484673045728446f8426f03e6e03d6d82e6b02d6a82c4082a6a0266782566024048226581e6481d0f124633500d924059241813c 12 4095 6 63 10 1023 20 1048575
def cc_22_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xf8f1d4d0d0d0d0d0d0a6a0a0a07d787878787878555050502d28282828282805 0xfe4820094bfd216e85afd095f62e3e84c7c888f80f1ee163d824798b8f2151da223602c68848ef171dc2a3b44476058eb091d02e39c5471098d70b1a0123905c718a8e2131c21638024 8 255 3 7 9 511 19 524287
def cc_22_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8608608227e27e07e07e07267017006c235c3022c22c02822612602032001651601601601601601600c50c0006000000 0x8aa3c3213c520281c0148d24a8ca468a829870215201a8c0160193c8aa300183c9a35e99b5a9735696b529534e94b4a9234691b429125a902568a23e65a3d8f93e8f13d8e93c58939319358e1328d9318b9308b03e6f03d8b02e8a02987822860215181a1b81680054670347f854338248803c668147f044872307e8548683c840547984c740446d02c69824840548384c830448282c820247d85c7904c738446e83c6c82c69024 12 4095 5 31 10 1023 20 1048575
def cc_22_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xd4198b30622c0378693238440880f11e03c0780f01e02c8504a014020440080100200400420800c218011001 0x13f4589f2281904f0222600a0182e91c3ec172100a8e204c7682202c0b07e04952239a8118d3c4fa9c27b14135648992944a87224d4d05ea602d52415a880a54304ea00254f411a780853b0368a01ace80b90e05539026090114e00799203b361489a8a24c8d72626a13015c978a84848d2582712b1349422c49d1424c299251408d098484942322401113c 11 2047 5 31 11 2047 21 2097151
def cc_22_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xa41482905209c5382704a2941282501f6344680b114124248090120240388700e01c03802284008010001000 0xae25cada54ac94cac140b3b5ab3356b1a5eb025aafa56af252aea4ead24aaba46ab2429c23e6e23d3492daa929aa12555921a783aa70398b0366e0318b0269d8251d1342e82453138a89248802486834a5b5ca5350a404ca384490834a302ca2824a102ca0824 11 2047 5 31 10 1023 20 1048575
def cc_22_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4548290520a0340280500a014028044688108610420840f89f03e0744e046b0a11402805004308010001000 0x601142fe0997b350bc8265e00f2ee0697602cba8125d0070060896f13cb709806c0b09204803014c2a2f60d14ae229b6914ac08a35f8516fa0bd7c05abd02b5cc14ae409d7104db801f4f00eada06cdf032b601722c0aad604c14022b500f5a4075f0468f8248b28a4590512c449961244 11 2047 5 31 11 2047 21 2097151
def cc_22_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xe81e80e41d44d01d00cc1cc0c81bc3bc0b81b80b80b41ac2ac0a81a41a01a009c19031201000c10c0042040001000000 0x67cd033a681a0350769a06785033808005344cb80c65cd03308a00514ccb00c6511432269992450c81ac638d40064998a02cc51a062d140060998902ce0a2f70116b7c8b3bd458dda2b6d914b688a3ab450d41ad694d5b1069d6a34dd2126d689264848ba3241d091ee6c8d73429ab5149358a2e645072a27393131c782d63415b1809d7204dc601f6200e7020657e031c3022610512f60898204c 12 4095 6 63 11 2047 21 2097151
def cc_22_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4690a42729c2709c2707a5e0709c0701a2681a064590604ae2809118c6018042100310c02100800 0x37e6b9b545cde1ae6a91634c8a9a7344dd11c6e48d370271b7134c902c6380d3168b9b535cd78926b40935e249ad124d51a6eccd174449ba0245d911d6c48db3029394141d809d6b84db1609380041c901d6b00db22091aa450d49a66401634e6a1a6340769226891433e2819d040 10 1023 4 15 11 2047 21 2097151
def cc_22_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0198720e02bc3782f05a2b03602c0580b01396514a0941282314608c1106203c4780e85d03a007800400000 0xef1a86080d2fe089c802cba0247640b3b0049bc35cd38227540f3a8069d302ce90126d51637e8a189044248127280d39669dc9342e401ee240d436059e345ef0a2977c56bba2addc14eed8a6e20516d2285da05eeb82d75815ba20a5d0046c4022f3c0fa80075ce036750197340bb9805bc702c4781571809b8a04bc40240d01170c07ad203bbf45c 11 2047 5 31 11 2047 21 2097151
def cc_22_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xb005802c015826913305902c41600b001800c00600300158aa815402905480a404c1a6013009414a024045342020e08310102002 0x7f0110030148ad1662a45188c575fb15a8a055a2515589017a2305d88813a2104d880131d104a87c11a1e04586c111730428680fa1703d8580f14403a8540da120358300d0f503282c0ba0602d8140b09702a810099ff0257f80901d0227f4079fb01d5e4d118635c5e4d217b34c7d08e1f32347c84e1f11346380d0e23447b8501ec25c7ac950e224c018510063407e5169f84567dcd79f635a7d4d59f035270cd397134d7bc935ed2454a88f5ea2397a48d5562317a0525e71411c44f5e61397944d4b3131770129db049630119710416300d9d00356f0111cb02c728071e0158788511a90447240b19114478114174014 13 8191 6 63 11 2047 22 4194303
def cc_22_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xf6f0f0d4d0d0d0ada8a8a8a87e78787878715450505050502d28282828282805 0x5e4264300f2130690482c808123f80721d692d9b417f02543811a190990c0444841a4100b2010490785c85026426110f80790382c8001241cd02116930834183c26c1a1160a099048448201e40e0d04f0490184c808224020f2000680f02c 8 255 3 7 10 1023 21 2097151
def cc_22_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x8018008007c27827806c66c06a16a06816806426406406216205e227c2221e21e01a21811801231200e20e0045040002 0x17b35c8b9171bc35c7781218e0348d4936332458b8126270417780ea39036420952353504211423334000cd722e45000c1722d45e7f51763e35e8f4d763c35c7d8d65bb3558ecd4a3a3518e0d423725d5809652e2558d89463424d8c89163115d2ec564751558c05462f05e8901762f04e8b412628042894105dd03a6340da1d0548440d1bf0448400d22905c8700d20e03489d1422605c8340d00305483c0d1a70448640f2140348280b2030246fd1421d358 12 4095 5 31 11 2047 22 4194303
def cc_22_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x91548024011c18e0470238110388044022011008412c59504a805012705302902460a20510088044020090008004001e08c0c018 0xb08d6ac1356b0096abc256aec93ab92429ec8f67923aadc8dab5235ac857ab115dab0572a615aa9455aa4155a8c5529d152a7053a9914da605329214aa4051a8d145a0c5127d1429f04fa7b13d9e84ba7912d5400e51103129c0a42d0212ac0767401a9cc066720189b405a6c01597c050090113ed150fb25c96493258244950d725335090117a2345d704d365d349970d15f034196c9765a2554d0936572499589155e2411ec53655149948514b914193416a4c0598bc15a230518bc11a4b045640551b50447805624f1448a4112260546f0d717b3505d00e1b545891c4f24613090c8e2422305e4131a70443e00f1210340780b04f0249411664e45193457a4c15d8b4555fb15277c5298f14692c15a2d055928139d704a9241197c0429200f94c03a9140d9030329100b89d02a90409826022900079fb01d 13 8191 6 63 11 2047 22 4194303
def cc_22_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xa825594241902228822088220755d0741d0741d0741764952044510405003c4d2340d0304c03000c 0x2822b940954a00a64fe0627e0280193400c924c2052782b93b9549d8a64ea510380293885c9c02a4de1326e0893082c0280e0ce4c011240a88382a01405c082662693393499c904d090266269319249ad254d491a69295329469909f4c44ca6125530126544148a8084a80328c011 10 1023 4 15 10 1023 21 2097151
def cc_22_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x84395c0e0702f570b85c2e170b84aa41048040174b051281249041190c06006000000000 0x15115ca84a65405129f0314f014a6cae534552952893b0189bc0a52e572962a94a944a500c526052912814293ca3cae51c552802993a8189b80a50e4d28826944120a252050e4d28c49545a46a28a550c51a8527d42132 9 511 3 7 10 1023 21 2097151
def cc_22_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xa14ae0af274b4da0c2602e570b84e1d4e070381c0a85028140a050168a00a00000000000 0x28824933814af91850e492660295fb50af52255a5328626932814a14a24c8052630295d234a44924c4052b827930014ad89e55e952b449156954acca45565529b299479449e00c4e2052b049557a46ab8a555a51aab2a95514caa4a2550062a70295115ca68a651c5127703138014 9 511 3 7 10 1023 21 2097151
def cc_22_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a69a09a09439215fa5e05e05a25a05a05a05a05a05245205205204e24e04e04c14c04a14814804611b61430c4063003 0x544572ab2a94014ca54a2014060380296e84cb70220160b05d27176b5abb1ab5d68faea47b632359e5195d257ae82b572956b90a95c653ae229570946b80a15be4dac626b6f12e9e496aa40e5120626102d10012962076db0336d01504808db0912d72896a35cb4da85a4172d10a167038b341a594530032780193c0fc125acd7ad56b568356b3da9598d3acb69564b46b21a158c8fa7a47b6393e9f09ed8e4bac62535b922ad490d8a0f48707231835b10189820743d02b46144ad09a4d6052bd4895794ca2c9a4d40528a289599249a40a57c9128926934014 12 4095 5 31 10 1023 21 2097151
def cc_22_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8550290d20a41482714c1981302604828c318230441234400708c1142204400801001081082000200000000 0xc01265fe912b44797d25cbe52a594532f46a16b95cb289a0c84b3014bd7f25abf52b5f894afb49d7c24abdd235ec90ade47d3da3dbd4ad5e655af229d78942bac9d5d44e6c726d3d931b1c935be4946905b78029bbc12902084a903217811b60ae570492b62696c244b9dae5ccd42b32594892c 11 2047 5 31 10 1023 21 2097151
def cc_22_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xc7188300da3b41606c0561ac1582b0560a8340a80500a01402804658c110620402800f85d13a007800400000 0x32e45ecb516b2b456ca914b2134ec18d372924dbe0926c9245ca09072723dc988d72515ac8c55b2214ec285372213ec844e719132c5c4c72004d23c1246b045c7c10713044c4855314144c701131a14cc6053313034c50d4312340c404f30f134c384b30d018c3005003144a444c2ba12000c4900604c06c0b31d45ec6d14b0924dc1492b19246c5c916f123eae48cb1615ec5456b11156c2c54b0a14ec245370813eb804eb071369f44cb0612ec144b5e704d64c114c302d10c094b301dc1006703015050046d7144 11 2047 5 31 11 2047 22 4194303
def cc_22_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xac140e80500985286504a0941282504628c04e8901201c4380700c1142280408800c21803004104200400000 0x33f248cf89130e148cf00633b014cb0d71961440141134845ed1514b4425ad0895b4124ed0093721245c1490b3d15ece856b39156ce054b37146c845173613eb884eb35136a484cb3412ec144b5e804d654114b501dccc0673201506804730248cbc9132c35cc904d295244a54d032435000c9300314c 11 2047 5 31 11 2047 22 4194303
def cc_22_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x8618608605f45e05c15c05c05c05c05c05255015004e14e04e04834614224200fa0c10c00c0082061060041021001000 0xc926c89775e4b5b4256d992aeca57b642bbb194ece0a56c451b0b285b093eb909d6c04da9d265af92ed78969720775d033ae01507408e28d3357471ab234c909a6aa0e35406940344d44a069e9734e4a94024cb28a608c49049049ad35ed65ad6b0d5b536a59a34ec25a6ea49375048b6623dd351ce988d6f6463a094ad00a4e4451b0928391136cdc9ade44babb2443883dd2c1ce940d48b0626201d1140ae5851347489a3044c3892686d431a2698c144 12 4095 5 31 10 1023 21 2097151
def cc_22_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xf9af41f40f40f01e82e80c88c41c01c00c00b82b41a83a80a029c19c09421601401011000c1042001000000000000000 0xe2897b8925ddb49575e252d1092b25246bd48fac0232e2055b6d155e1c53b3a14ae1851b15142e144fae813ae104daa6132e0c4bb5e12d31c0b4510252ec07780019dfc05426011c50d732c35cd0c52324134dd093771245d0c4eb78136bd04babf12231807450015b5c512ab254dd0d4373148af8482ab450dc4d02bd12000cd736f13800c5704b12413c0936d45ed7d1777d35edf0d777b35cd64d672b355de8d4b79351ddcd437625dbf8966d0255dd49477224ddc09176e15ed945776e14edb452768142d985074213ac8c4daf312eaf048b6c05d27416475055dac144c501d1280576915cd9c572b4248b6091003154 12 4095 6 63 11 2047 22 4194303
def cc_22_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xce998330641c4378af05e0ac9582b056094d20640480901200ad14020438451081100200308600c018001800 0x3a734de8cd2bb5346eccd17b225eec096baf256ea494ba824ee9c937a423ee8c8f6f612de884a7a11259f44855602de800a79f02537c086a2454e54922d8244dbc51395354a889739824ce5c912b024de549179423de4c8d78b14adbc51ab435ce0d17b6445dcb8d379d349e70d1753341e6c9779a255b589379924ae5892792248e4491b90245e3c912fc241e2856b89159db855b64151db851b881451ec1378e049e3411497041e2c92369144d9c5532c35cc50d430e138acc4c38204ce041101e02c 11 2047 5 31 11 2047 22 4194303
def cc_22_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xe40e40dc2d81b88b80b023203002c12c02812802802412402402402402402401051000c10c00c0042001000000000000 0x288124ef4093bc230f04d3bbf342ef892bbb246d444f6841357b80f59e035670510ed044f7917bdd45af6115bd7452f54d7bd1352f1cd3ba434df3c96bca256f2493ba824df248fbc7239ed48cbb3231f1853bc514df10532e2149b24517c3142f08507ba140d404f726135ee413540049490117b80417b40f59b035ed8933b424cec4933ae23ceb44a3ac124eac0a3aa02400c913a625ce9495003234 12 4095 6 63 11 2047 22 4194303
def cc_22_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x994a65128944a21901803c9e0e2692b5509a4c24512732d944a0421c8e07031110803203 0xf80a47be513d6689ee15cf6ca87b4173d90a1e7234f59a47824c289461e6944f30a27800c3cb4a9ea238efca07a64d3d2069e823cef8a0510483bd041de130f3492798093ce6a1e5a40eec98006933c84b801a4ca45a6594533514994a944ef49a77891289269e0034 9 511 3 7 10 1023 21 2097151
def cc_22_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c096396063a6015e15c15825805805044c24c04c04c04c04c04063c23c03a13a038134234034034034034001a000000 0x710263ff02c7fc04903517a0522940935e8106b501cd5a011a93e634e74e69afe0929fb924bc924674e482f248d9f391ab5214d64e28ab304f60089cc001355c02627bc134d082292a03d7fa072ff00d49e018bae2347e2498ed88d1f812e3b42447e24a8eb8921fb0a43f514474a4a8f20911f91253f12467e047af208d5f78a53ee14674a4a8f58911d312e3a625c594298a44501fd1ad3f93567f069cfdcd35e39a2ba33427e84bcfcc975f692e3ec25a7d64acfa8955f492a3e82527ce48cf1c915f311f3a323d5f025af944a5f2092a921212b405af8c0a5f10128ea021 12 4095 5 31 11 2047 23 8388607
def cc_22_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c326813009414a024051048414202100f847813c01e00f0078014a0a005002800e187003801810c006003001800228004000000 0x2100a90881321082212103484005907c0921322f41445d8606bb020d65ec1aac2f35185c6930a8d061412f41825d85049d0989260d9214192417f2474f288da128aeae81595a02ab090545cd0a6b701455d8252b044861182e94c05925c0ab0781452d026a320452cc05a4800960e12e41a25c566290b5c5100192a3b124c7ac48800c8d20b9aec1335a8366ad064d560c12f41725d82c49cfa092a0a9233a924282847d04c8f57e096c1212982224aa74484af016c1002981e04a3d4085d89a240c134816068ec4d41e711a40613880a2690100e20181a28014c 13 8191 6 63 11 2047 23 8388607
def cc_22_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xd85a0b40680c09802f0de0bc1782e0da1b407f8e09a1302600b0941188300410800840840080000000000000 0x7a0488eb88e21392a3d624487849b09c9161d91d3d0236762498ad08c07c01e44135e8806bb098d56099a93fa34a79e68d0fc95a1312ac3e24e87a49b0e8931f612543924687048b0dc911d812143623e82647abb44e561098afe12d86a2530d04955309096703d24406a5800b619814c32025206042e95151e711a3a535c79a268f304d1e592242d2388582690ac0d0019ae4291380064b909c9316c12a2ab154 11 2047 5 31 11 2047 23 8388607
def cc_22_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xe22f103881c40e207103881ac6cc2e60330168c6153001800c005a1ad01602a8250124111828c0460220510011e0800208004000 0x23111c4612348c027117c4d0c701a45524c2e847916c4a22d0924590288b00486fcd40bd9a024f0583c40906101022a9a545434649e4926b0904f111ca3923189e29b0ac5160589ebd213568c072c700c63aa2ec7345a8f28ad1dd1563b1af47535d8e869d1ccd362712ec2a25581449af449160111ec7223a8e24731c08e23791b46e2358da468ea48c5a28a4b1b1416a627b1a84ea3489cc681388ca26d1904d63189a30b13149c0b28a8144f08249830413e007b1780ea2e81cc5c0388ae06d1580d62981a17303174c6a91404d22781a3a6450852488b5c511b992a2a215c8844950a4919570a6b731455666983ec1721b22f41745d8a26b3138d45ef1a6c4d34989868b008d062092d4402598504ad05c9461412343f2457362badc85556b0a6c4b14a894293124522240a344714588c288b905052d82ea3405526809b114126220229440418384891085220d12a43c24c 13 8191 6 63 11 2047 23 8388607
def cc_22_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208208015565405025004e14e04c14c04823e53642e42452402402402401a51a01a01a01a01050c2006000000000000 0x1a70449048bd1d1176419af47635d90669d208d263c9a14773419024bafb0965ec12ac802518fe2bace8565958aac7e1518fa0ba75c164dd82ac7c0513f007a6940d63d1ae4540348f06b800cd50019a245503479c4691b04e23389a4620388b60690b4d51ea1a23a625c762498fc893616922c3b23d7a846aeb88f2358944661248c20511680923611c46b2346482691800e22c81a30e23c8ce2511984922f814458024628680d1c521a391cb782318a029b0b05160609ebd3135 12 4095 5 31 11 2047 23 8388607
def cc_22_36 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e18e08e08c18c08a157a5415215204664414404404024004004004003a338105a021001000000000 0x7ac488cb0d30de1a648f45e8ea8bb248d6a489acc833568ea6a320cd1a481a2bde24d932493260915f4120c0d23d7aa46acb85364b8a4c96145670282d204e58e8989c104d92a093250114e88209e303930a0631e8d123c1aa3ae23879c468c384e19209a17403831c068e949524689e48c1302f20992200b2438121b53589248bd2451764122ac734529206ad208d56479a747334d8a24bb0b89560411ec8e23991646aec08c5ac89ec8a13991226ac544c52802ca2b0513f209a6a0114fb01ec8603990a06a5f00c4019ae00335c 12 4095 5 31 11 2047 23 8388607
def cur_22 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_22_36 (Nat.sub p 1152)) (cc_22_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_22_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_22_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_22_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_22_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_22_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_22_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_22_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_22_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_22_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_22_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_22_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_22_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_22_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_22_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_22_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_22_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_22_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_22_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_22_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_22_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_22_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_22_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_22_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_22_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_22_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_22_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_22_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_22_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_22_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_22_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_22_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_22_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_22_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_22_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_22_0 p) (Nat.blt p 32)
def f_22 : Nat → Nat × Nat := unpackForestF 0x9289264a2459285264a1459281264a045002d3e42c5e90b17642b5690ad3a42a399184f24613090a8d64293990a4d64382c90e0924283990a0d400b4b8f8d3a3e3498f89763e2518f85763e1518f81763e051002d1e3d35c8a715a3c35c8a715629b5e8a6d7629b4e8a6d3629a3a8a68e629a388a68da29a358a68d235a388d68d22993a8a64e6299388cc4a2331248a64da299358a64d22fa388be8d22f9388be4d22983a8a60e6298388b04a22c1248b00a22c0248a60da298358a8d2a2a3468a60d000b43888d662793489e0d222351888d262234588852a2214988852222146888516221448881262204500293e21148864d7a1935d86495a1924e8649361da4d8768ea1924c86491a192458649121923e8644a6191258640a61902500292e0f35d83cd460f3498568e2159348560d20f3418524e20f24e84e9320f24983c5760f15183c1760f84c83e1120f82c83e0920f05100291e0e25c81ed5a0d25c81ed5607a5e81e97607a4e81e91a07a3e81e8f60792981e4960782981e09400a437f917a059348160d1fe4527f8d79fe35a7f8d5a019388064d2018388060d1fe3527f84e5fe1357fc0b1ff0247f80e5fe0350028fdf135a7c4d59f134e7c4d35fa9487ea511f125e7c4975f724a7dc919f723d7dc529f71467c4971f125a7c4959f12557c4951f12527c4919f123e7c44a5f11257c40a5f10250028edef9487be511dc45e771169ec95c7b2541ec85c7b2141dc456771149eb348770d79e92387a44d1e9034770d49e823c770969e5b50798491e6024796901dc2567708f9e425c7708e5dc14e770535dc14c770509dc141776d39e0034776d09dda4a77a091de230776919dc140770135dc0410028dddb24c73ed19da24c73ed15cfa5e762931cfa5a73e959d523c7544a1d51247540a1d502473e949cfa4e73e935d2a5c74a951cfa3e73e8f5cf92973e495cf82973e09400a3371ad25c6b4571a975c6a5571a929cba4c72e911c6a49726915c9a3d7268d5c6a4871a919c6a4571a911c684971a1140094f716921bfa5e6fe975bf9566fe539bf9466fe4f9bf9366fe4b9c084c702111bf8196fe0540094b6d6d79b5b5d6d6d71b5b526d6d45bc1366d6d41b5a5d6d6945b9b506e6521b5a4d6e2d01b5a456de4e1b594e6d6525b585d6d6144009476d2571ae2566ce571ae2556b8579ae15d6b8539ae1466b84f9ae1366b84b9ae12d6b8065ae01500250da535e694d69a53566a88e1aa2346a80e1aa034694d49a524d6a2501a524569c971a72546948e5a52356940e5a50350024fd9945e68c911a30446651499925a686d41992566649399924d67c9219f2446645799d8186760519915a664559991526645199913e6644d99912e664065990150024ed97a4865e9118fc5e63f1699635c63f1598fc5263e9358fa4163e8f58fa3563e5699235063e5598f93e63e4e58f84d63e104009376071798e0446071498d14c6069198c14c6069158195e606569893506260d1893406065598613c6184d18612c618061860146065498194e6065358193e6064d98192e6064b581819606054009335de9797fa4c5fe91177a5a5de95977a525de9397ca5c5f295177a4a5de91977a425de5697a3505de5597794e5de509778295de0940092f5b4d696d3565b48f96d23d5b45796d15a5ccd71733505b45596d1525b45396d14a5b45196d1425b44d96d12e5b81316e0445b40656d0150024ad6ba445ae5116235e588d6968b5c5a2d416885c5a214162356588d496683859a0d16234e588d296514c588d19623425884b9621295880f56203100249d2fb5a4bed592fa5a57ad415f23057a9112fa564be9395d2344be9095c13c4be8d95b13c4be8d559a485665212f95e4be57556a4a55a9195694a55a5192f95c54e5515394c54e5115381854e0512f95a4be5592f9554be5514f15c53c5314f14453c0614f0144be5492f94e5345714d1544be5352f94c52657149954526511498185260512f94a5225012f94651c571471544be5154224a5089194214a50e9014412050e4d1421465084f9421324be5113f15c4fc5513f14c4fc0613f0144be5092f93e4be4f52f92e4be4b53a95c4ea5513a94c4ea5112f81a4be0652f8184dc171370544dc131370444be0592f8154c0929302464c0529332404ce481331344c05193013e4c6491301324c04a9301264be050009234a4d25293454a4975292554b09312c2444a4925292454a452529b5c4a6d412914500213d2045949e511204514805792015d4801592004e4801192003e48c4f1231304800d92002e4848e1212304800992001e00212d16b5e45ad7516b5c45ad4916b514720d916b5045a97516a5146ad4116a4d466d0116a4545a5751695145a1391745045a124008473f7164fdc51452170fd95644d1411305c3f6554fd85e3f6174fd84e3f6134fd84c3f6118fd845438d250e0463f6110fd83e4301310c0443f60f4fd83c3f60d90984c426110fd83541ad2506b4141a1350734041a114fd8343f60b90384c40e1110383c40e0d0fd82d3f60b0fd826400131000444000f1000343f6094fd8243f6078fe0443f6074008433cb168f2c563cad78f2b5a3cad58f8a383e28d0f89383e24d0f2b523ca934f71403ca914f5a5c3d6950f2a393ca8d4f29493ca504f29393ca4d40083f387178f1144387148f0450386568ef350386558e194e386534e185e3b00b0ec024386168e18563a40f0e90343a40b0e9024386148e18463860f8e18363860b8e182d390d38e5034390d08e403d3860b0e1826386094e18243860780083b311178c445a37ed70c4459311160de35c311158dba3836e8d0db93836e4d0c445236ad70c4451358d14d623a3588d8d613a35e490d613635a490d6036311140d4c50352d30c435a34cd40d3340310d58c424d310904d14503108f4ce35033ed00ce14033ad00ce0403108d4c414d310504cb45032ed00cb0183104e4ca4503104c4c8450322d30c8358310168c7350310158c403e313140c53403120b0c40390020dcc30442d3178c21442d3148c104c2d2518bfc502fe130b49452d2178b485a2f6d40b48562e8130ba03c2e80d0ba02c2e8090ba01c2d2148b484e2d2134b483e2dc4f0b71302d20d8b482e2d2098b481e2d2074008332a8d68aa3562c8520b21442a8978b0a4c2c2910aa25a2a8958aa2522a8938ada5c2b6950aa24a2b0530ac1402a8918aa2422a84a4aa1250020bc9c2392a24909c2312704f89c13d2701789c05a294d70a5350270158a284c28a110a282c28a0909c052270138a082c2820909c04a27d1609f4502701189c0422700d89c02e2700989c01e0020ac9a94826a5108a35e228d6897b5c25ed409795c25e5408a356228d48959382564d08a34e228d2892c5824b1409294c24a5008a346228d088a25a2429408a2562284f88a13d2284f08a1322284c48c24a2309188c0162284c08a02e22a8c08a02900209c64a391928c48803c1924d886a3021a0f0649351921786485d19217082054208130820442080b082024192168648561921547e9291fa4847f1201fa094648541ec1707b04c1ec1107b03c1ec0b07b0241921486484e1e4170790541921346484c1d6170758541d61107582c1d60906484a1921187385c1ce150648451921107005c1c01507004c1c00b0700241921086483e1ba1506483d1920b86b85c1ae1506b84c1ae1106482d1920b0648261a0170680541a0130680441920946692919a0986482419207865024192074008231569686335015695855a4e15690855a3a1568d85fa4817e9105595e1785305e144156568559561565485594e16c5705b154156528559461565085593e1564e85593615857056154158530561441564c80081f0fe8f8541240fe8c8532300fe4e8521300fe4d83f92e0fe4b43f85e13c1304f0440fe1683f8561301304c0441300f04c0340fe1483f84e0fe1344892e126050489221220743f84c0fe1283f8460fe1143f8440fe1083f83e110130440440fe0e83f83610417041054104130410440fe0c83f8260fe0780081b0f89203e2440649781925a0ecd703b3500ec9703b250064958192520e48e0392340649381924a0d9160364500d893036240064918192420648f81923a0ce4f0192390648e03213c0648d82f95c0be5502f94c0be510192320ba4f0192310a85342a1450a84f42c1440a84d42a1250aa1102a0160648c02923006456825b5009654027240096480261200961401915608c4e02312008e480230380645382223006450820a300824b01913a07c4c01f1200644d81d2300764b01d1380640e81c1300640d81901e0668c01a1200661301901900205c180240048f8171240048c81602c00449814a300520b0011250041780105a048d70123500041580f04c03c1100f03c03c0d00f02c0041480104e0360b00104a0041180a85c02a1500a83c02a0d0010420040f80103a0224c00103601417005054014130050440140b00501c0040c80102e0040b40284c00a1100101e0060500101d00204c0001f 11 11
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 1178 bds_22 (dagTraceF m_22 s_22 7 f_22) (cur_22 0) s_22 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_0 : treeBlockF 0 32 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_1 : treeBlockF 32 64 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_2 : treeBlockF 64 96 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_3 : treeBlockF 96 128 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_4 : treeBlockF 128 160 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_5 : treeBlockF 160 192 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_6 : treeBlockF 192 224 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_7 : treeBlockF 224 256 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_8 : treeBlockF 256 288 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_9 : treeBlockF 288 320 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_10 : treeBlockF 320 352 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_11 : treeBlockF 352 384 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_12 : treeBlockF 384 416 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_13 : treeBlockF 416 448 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_14 : treeBlockF 448 480 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_15 : treeBlockF 480 512 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_16 : treeBlockF 512 544 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_17 : treeBlockF 544 576 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_18 : treeBlockF 576 608 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_19 : treeBlockF 608 640 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_20 : treeBlockF 640 672 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_21 : treeBlockF 672 704 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_22 : treeBlockF 704 736 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_23 : treeBlockF 736 768 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_24 : treeBlockF 768 800 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_25 : treeBlockF 800 832 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_26 : treeBlockF 832 864 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_27 : treeBlockF 864 896 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_28 : treeBlockF 896 928 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_29 : treeBlockF 928 960 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_30 : treeBlockF 960 992 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_36 : treeBlockF 1152 1178 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
theorem nj_22_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_22_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_22_1 h1 h2)
theorem nj_22_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_1 (fun _ h1 h2 => treeBlockF_at nb_22_2 h1 h2)
theorem nj_22_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_2 (fun _ h1 h2 => treeBlockF_at nb_22_3 h1 h2)
theorem nj_22_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_3 (fun _ h1 h2 => treeBlockF_at nb_22_4 h1 h2)
theorem nj_22_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_4 (fun _ h1 h2 => treeBlockF_at nb_22_5 h1 h2)
theorem nj_22_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_5 (fun _ h1 h2 => treeBlockF_at nb_22_6 h1 h2)
theorem nj_22_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_6 (fun _ h1 h2 => treeBlockF_at nb_22_7 h1 h2)
theorem nj_22_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_7 (fun _ h1 h2 => treeBlockF_at nb_22_8 h1 h2)
theorem nj_22_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_8 (fun _ h1 h2 => treeBlockF_at nb_22_9 h1 h2)
theorem nj_22_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_9 (fun _ h1 h2 => treeBlockF_at nb_22_10 h1 h2)
theorem nj_22_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_10 (fun _ h1 h2 => treeBlockF_at nb_22_11 h1 h2)
theorem nj_22_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_11 (fun _ h1 h2 => treeBlockF_at nb_22_12 h1 h2)
theorem nj_22_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_12 (fun _ h1 h2 => treeBlockF_at nb_22_13 h1 h2)
theorem nj_22_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_13 (fun _ h1 h2 => treeBlockF_at nb_22_14 h1 h2)
theorem nj_22_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_14 (fun _ h1 h2 => treeBlockF_at nb_22_15 h1 h2)
theorem nj_22_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_15 (fun _ h1 h2 => treeBlockF_at nb_22_16 h1 h2)
theorem nj_22_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_16 (fun _ h1 h2 => treeBlockF_at nb_22_17 h1 h2)
theorem nj_22_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_17 (fun _ h1 h2 => treeBlockF_at nb_22_18 h1 h2)
theorem nj_22_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_18 (fun _ h1 h2 => treeBlockF_at nb_22_19 h1 h2)
theorem nj_22_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_19 (fun _ h1 h2 => treeBlockF_at nb_22_20 h1 h2)
theorem nj_22_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_20 (fun _ h1 h2 => treeBlockF_at nb_22_21 h1 h2)
theorem nj_22_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_21 (fun _ h1 h2 => treeBlockF_at nb_22_22 h1 h2)
theorem nj_22_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_22 (fun _ h1 h2 => treeBlockF_at nb_22_23 h1 h2)
theorem nj_22_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_23 (fun _ h1 h2 => treeBlockF_at nb_22_24 h1 h2)
theorem nj_22_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_24 (fun _ h1 h2 => treeBlockF_at nb_22_25 h1 h2)
theorem nj_22_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_25 (fun _ h1 h2 => treeBlockF_at nb_22_26 h1 h2)
theorem nj_22_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_26 (fun _ h1 h2 => treeBlockF_at nb_22_27 h1 h2)
theorem nj_22_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_27 (fun _ h1 h2 => treeBlockF_at nb_22_28 h1 h2)
theorem nj_22_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_28 (fun _ h1 h2 => treeBlockF_at nb_22_29 h1 h2)
theorem nj_22_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_29 (fun _ h1 h2 => treeBlockF_at nb_22_30 h1 h2)
theorem nj_22_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_30 (fun _ h1 h2 => treeBlockF_at nb_22_31 h1 h2)
theorem nj_22_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_31 (fun _ h1 h2 => treeBlockF_at nb_22_32 h1 h2)
theorem nj_22_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_32 (fun _ h1 h2 => treeBlockF_at nb_22_33 h1 h2)
theorem nj_22_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_33 (fun _ h1 h2 => treeBlockF_at nb_22_34 h1 h2)
theorem nj_22_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_34 (fun _ h1 h2 => treeBlockF_at nb_22_35 h1 h2)
theorem nj_22_36 : ∀ i, 0 ≤ i → i < 1178 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_35 (fun _ h1 h2 => treeBlockF_at nb_22_36 h1 h2)
theorem nc_22 : ∀ i, 0 ≤ i → i < 1178 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1178 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := nj_22_36
theorem lb_22 : LowerBin m_22 s_22 g_22 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xffffffff0000
def s_23 : List Nat := [0x555555550000, 0x333333330000, 0xf0f0f0f0000, 0xff00ff0000, 0xffff0000]
def g_23 : Nat := 0x153f111f0000
def ep_23 : Nat := 0x2a000e00000000040c000e000000001030111000000000150011100000
theorem epk_23 : ep_23 = edgePack 0xffffffff0000 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_23 : KnownBin bds_23 := by intro b hb; simp [bds_23] at hb
theorem sub_23 : ∀ b ∈ bds_23, 0xffffffff0000 &&& b.1 = b.1 := by intro b hb; simp [bds_23] at hb
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_23] at hb
def cc_23_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc2dc0dc0d42d40d40d40d40cc2cc0cc0c42c40c40c40c40bc2bc0bc0b42b40b40b40b40ac2ac0ac0a42a40a40068001 0x101483e510e84c38110c2382e8d0a85c28150824c1e910682c18090415c0e550283c080d3434fced2f2347bad0ec24fa692e9247a290e823f9e8ee42378a8ce214f8652de1477250da13f5e4ed71375a4cd612f564ad41274248cf04f3612cd0473210cb03f260ec9037220cc702f160ac50271208c301f0606c10170204c001f 12 4095 6 63 10 1023 18 262143
def cc_23_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0c0969090828080808064606060604440404040404032303030303030060000 0x84d720b5080971fa507c171e85076061d014708e1ba346c0e1a834665719154620618014540f148304e57131544a5312144460611014 8 255 3 7 10 1023 18 262143
def cc_23_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xb086808080806460606060444040404040404040404016101002000000000000 0x3191c62234c2271804d2f81c5e034b82916c512d02459044ae49958912a814540249c8b13514260a64b1409409924102381446024 8 255 3 7 11 2047 19 524287
def cc_23_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8888200000 0x332e6550 4 15 2 3 7 127 15 32767
def cur_23 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (cc_23_3 (Nat.sub p 96)) (cc_23_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_23_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_23_0 p) (Nat.blt p 32)
def f_23 : Nat → Nat × Nat := unpackForestF 0xb4f02d2f285cca1400b47bc8e2f234bc4e2f134bc0e2f03402d0ec948b2512c848b21100a4fa8932a244a80a2a0240292c0a470290c0a3f028ee4c5893142494c92502484c921000a378c0a23024028cc094f0252deb5c7ad41ea5c7a941e85c7a140094774061d0140250daa386a8d1a8386a0d0093f605718154600618014024ec0937024cc092f024ad483c520c009274457111544453111444406110140248cf9483e510084f38130e0440212c08470210cba382e8d0083f28170a054020ec0837020cc7a4c1e910082f180b06024020ac08270208c395c0e550081f080f020340206c08170204c001f 7 11
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 105 bds_23 (dagTraceF m_23 s_23 6 f_23) (cur_23 0) s_23 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_0 : treeBlockF 0 32 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 105 (dagTraceF m_23 s_23 6 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_1 : treeBlockF 32 64 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 105 (dagTraceF m_23 s_23 6 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_2 : treeBlockF 64 96 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 105 (dagTraceF m_23 s_23 6 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_3 : treeBlockF 96 105 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 105 (dagTraceF m_23 s_23 6 f_23) cur_23) = true := by decide +kernel
theorem nj_23_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 105 (dagTraceF m_23 s_23 6 f_23) cur_23) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_23_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_23_1 h1 h2)
theorem nj_23_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 105 (dagTraceF m_23 s_23 6 f_23) cur_23) i = true := block_join nj_23_1 (fun _ h1 h2 => treeBlockF_at nb_23_2 h1 h2)
theorem nj_23_3 : ∀ i, 0 ≤ i → i < 105 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 105 (dagTraceF m_23 s_23 6 f_23) cur_23) i = true := block_join nj_23_2 (fun _ h1 h2 => treeBlockF_at nb_23_3 h1 h2)
theorem nc_23 : ∀ i, 0 ≤ i → i < 105 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 105 (dagTraceF m_23 s_23 6 f_23) cur_23) i = true := nj_23_3
theorem lb_23 : LowerBin m_23 s_23 g_23 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def g_24 : Nat := 0x111f153f111f5f7f
def ep_24 : Nat := 0x4a400000042000004e60000e002a000e0020000e040c000e0a0811101030111000201110150011105040
theorem epk_24 : ep_24 = edgePack fullMask g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 8, g_17), (m_15, s_15, 7, g_15), (m_16, s_16, 6, g_16), (m_13, s_13, 7, g_13), (m_12, s_12, 6, g_12), (m_14, s_14, 6, g_14), (m_19, s_19, 8, g_19), (m_21, s_21, 8, g_21), (m_3, s_3, 5, g_3), (m_18, s_18, 7, g_18), (m_5, s_5, 5, g_5), (m_6, s_6, 5, g_6), (m_7, s_7, 5, g_7), (m_22, s_22, 8, g_22), (m_0, s_0, 4, g_0), (m_10, s_10, 5, g_10), (m_23, s_23, 7, g_23), (m_20, s_20, 6, g_20)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_17
  · exact lb_15
  · exact lb_16
  · exact lb_13
  · exact lb_12
  · exact lb_14
  · exact lb_19
  · exact lb_21
  · exact lb_3
  · exact lb_18
  · exact lb_5
  · exact lb_6
  · exact lb_7
  · exact lb_22
  · exact lb_0
  · exact lb_10
  · exact lb_23
  · exact lb_20
theorem sub_24 : ∀ b ∈ bds_24, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_24_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x91c29181910287a6870285867e1e771c75086a2c631c6108562c560055824da04cc343e4434240ca36e8364235c235032c242b822b02288a1ea80ffb007e0001 0x81c0081009d6c008590085105d6e05d6d06c6d03c6906c6503c6104b6e04b6d04b5e05b5904b5205b5108b4a08b4607a6d01a6907a6501a610aa5d0aa550296d08169029651e1611d06e0986d1c06c09869098650986209861098600985d098550983d098350081e0081d0081c0081004b5d04b5a04b5605b55008290082104c6d04c6a04c6605c6504b6e04b6d03b5e04b5a08b5603b5205b4e04b4d04a3d01a390aa3501a310293d1a13902935049310483d0483a0983909838048360983519034048310081e0081d05c6a08c6603c5e03c5d05c5503c5204b6e05b6a06b6604b6203b5605b5503b4e03b4d05a3d01a390aa3501a310293d0b93902935059310583d0983909835058310081e0081d08c5e03c520294d089450384d088450081d0081504d6e06d6a06d6604d6208c6e03c6205c5e03c5d08b6a08b6603b5e03b5d03b4e05b4903b4203b4108a5e07a5d07a5c01a5907a5508a5201a5101a5003a4d08a450895e0295d0295c0895902955089520b951161500294d029450985d0885908855098510384d088450081e0081d01d6e01d6d04c5d03c5908c5503c5104b6d0ab6504b5d05b5907b5504b5101a6a01a6904a6601a6104a5601a550295d0c95902955049510485d0985909855048510081e0081d0aa3e01a320192d0a9250182d098250081d0081501d6e01d6d0ac6e06c6d06c6c03c6906c650ac6203c6103c6007b6d05b6907b6505b610ab5d0ab5504a6e01a6d04a5e01a5901a5201a5101a4a08a460aa3e01a320a96e0296d0296c0a969029650a9620c961131600192d029250986d0986909865098610182d098250081e0081d1106c0986004b6e05b6a1036604b6203b5e05b5a08b5603b5201b4e01b4d01a6a0aa6603a5e01a5201a4a01a4905a4601a4105a3601a350293d0c93902935059310a929019210583d0983909835058310081e0081d07a4c01a400494003d6903d6102a6e02a6d02a6504a6208a5a02a5602a4e052420ca3a02a3602966029650395e0695a06956039520594e0814a0e146059420193e0a93a0a936019320292e0492d0986d098650082e0082d0081d0481900815008110f84c098400495a029560294e039420a93a029360192e0a9220081e0081d03d6903d6102a6d04a6a02a6602a6502a5e03a520924a02a4601a3e01a320296e0296d0395e0495a08956039520594e0494a0c146049420193e0493d0193c0493a0a936049350b134019320292e0492d0486d098650082e0082d0081d0981900815008110a93405924098180081406c6c03c600596001b4901b4102a6e092620ba5a02a5602a4e02a4d02a4505a420aa3a02a360496e0816a07166049620395e0895a089560395202946029450193e0793a07936019320292e0592d0984d098450082e0082d0081d05819008150081108954049241186c098600895a029560294e089420593a029360192e019220081e0081d01b4901b410526a02a6602a5e03a5202a4d05a4a02a4602a4501a3e01a320496e0596a04166049620395e0595d0395c0595a089560595503154039520294e0294d0193e0593a0a936019320292e0592d0584d098450082e0082d0081d0981900815008112745f03c5b06c5703c532435f1f35b1b3571835303b4f1734b1534703b431425f01a5b1225701a5303a4f01a4b0ea4701a430f23f01a3b07a3701a330295f0d15b029570a1530294f0b94b02947039430293f0613b02937021330192f0c92b02927019230985f0985b09857098530384f0984b09847038430983f0983b09837098330182f0982b09827018230081f0081e0081dc545f03c5b06c5703c53c335fbf35bad357aa35303b4fa834ba634703b43a425f01a5ba225701a5303a4f01a4ba124701a439923f01a3b07a3701a339715f7f15b77157701530394f6f14b6c147039436a13f4713b3e1372e1330192f2d12b2a127019230085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b0081700813010120003f 16 65535 6 63 11 2047 20 1048575
def cc_24_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb4b8d9e0ec90d6401af45d7806b0195702ab40d5806ab0343a4925f48e0a4505139e6eb6a9fad313c75c61e398f00076042b2015800a4102c4c16000a810540026080026 0x2f5bc1eb586d6707ac60b1bc163702c6b8c8d40b19c163302c63098c40b17c162f02c5b118b40b15c162b02c53078a508dbc2db5bf3670b6c60ed7c2dad8bb57076a60ad3c15a72f34d154de069ac553381a63074be0696c552b81a530549e0a9383d2687a4c0349606924152382a45034860a9080d2081a400b47e068ec3d1b81a33052de0a5ac14b382963052be0a56c14ab829530529e0a53814a68293f0527c0a4ec149c829330b2640a4c40c978292b152540a49c149301923010de021ac043380863010be0216c042b808530109e0213804268084c0109602124042380845010860a1080420898400107e020ec041b808330105e020ac0413808230103e02078040d80817010260a0481e2c0085c130a0125b02cb43d164092c00e57044aa01b400b4b8ec95024be36174072d82259188960492809248164802818089540b4b8e49500d260aa44092f8d45d01cb60896409258164a1b89204920010382604004b60a934010d8175b82eb686c6d078d21b1941e3084b6d056d212d9415b085b590b6a22a9b40d348aa65034c22a974552a8296d622d20a595b8b0b61596a2a2021b804368086c010d202195a03100861130c002174042a8081e080242317c462d86c57118a616d7c2dad85b570b6a60ed3c15a585b470b6862297c0d2d88a57034a62293c0d2588a4703486168fc0d1d85a37034660a57c44ad82957112a60a53c44a582947112860a4fc2c9d8293701266064bc549582927032460217c042d80857010a60213c04258084701086020fc041d8083701066020bc041580827010460207c040f0081b0102e0204c180909818010281b1b01e3001b49036820a938152682a45014842a8e8151b0496e622d4c059824b10395e112b4225581ca9029460528a064f83c9d0793603264024b804968082e0504402074040c8081501022f15bc1eb586d6707ac6171bc2e3585c670b8c60f17c2e2d85c57078a62adbc0db58ab67036c60ed7c0dad8ab57036a616d3c0da581b490b68e06d0c0da082a6f744d60a99dc13182a5f174b60a95c1d2982a4f0549a1692c2d2502a470b48c0a9140d1f8aa3b0546e068cc2cb78496e0b2d6165a82cb3b31660b2c6125881caf8395e0b2ba0e5702cad8595a0b2ae225582caab2154072a60e54814a78294e0529a064fc0c9f0593b0b274164dc549b0193303264164bd78970592d010de021ac043380863010be0216c042b808530109e0212c0423808430107e020ec041b808330105e020b80415808270104608088040f8081d0103602064040b80815010260204476b783d6b0dace0f58c56378ac6b158ce2b18c1e2f8ac5b158ae0f14c0db781b6b036ce06d8c0daf81b5b036ae06d4c0da78ab4e0369606d1c0da181b42054de329ac15338ca63054be2e96c152b83a530549e2a92c552502a471548c2a90c0d1f81a3e0347a068dc151a81a33034642a5bc24b70a96b152d42a59c64b30a963092c40e57c1caf0a95b112b42a55c44ab03953072a42a53c2ca70794b0f2942a51c3ca30a9430b284064dc0c9b029350325e064b80c968086f010d60219c04318085f010b60215c04298084f010960211c04218083f01076020dc04198082f0105c020ac041380823190440207c040e8081b010320205c040a80813010220f5a41eb081b6d036ca0a998153283a5e0d4b41a9581d2905a4e154942a9182d2101a3e03474068d80d190296d052ca064b414948192503242020b4041480825010420207814090bc5f078b61b15c1e2981b5f036b606d680dab8ab56036a606d3c0da581b47036861697c2d2d85a570b4a60e93c2d2685a4b0b48e169141d2181a3f03476068dc0d198295f052b60a55c14a98294f052960a51c14a18193f032760a4e4049b8193303262064bc14958592a0324e064980c918085f010b60215c04298084f010960211c04218083f01076020dc04198082f010560209c04118081f0103c0206c040b80813050242f5bc1eb586d6707ac62b1bc56358ac67158c60f17c562d8ac57078a60adbc15b702b6b586d40ad9c15b302b63096c40ad7c15af02b5b116b40ad5c15ab02b53076a40ad3c15a702b4b0f6940ad243da402b470568c0ad0c2da102b4156680069bc0d3581a6a034ce2a9980d3181a5f034b60695c0d2981a4f034960691c0d2181a3f0547c068f414b78296b052ce0a58c14af8295b052ae0a54c14a78294b152940a51c14a3029430327e064f80c9e8192f0325c064ac149481923032440648404378086b010ce0218c042f8085b010ae0214c04278084b0108e0210c041f8083e0107a020f0041d808390106e020d404198283201062260c004178082b0104e0208c040f8081e010360205c040982812520b8261401eb703d6d078d40f1a4263303c61098ac0f15425ae85b59506aa12d441da688b45094ba06964552a81a51034920690414ae8b959052aa1254444a483941090ba261644c2a848510103c02074242e898550103a0205426b704d6d098ba0f164462a83c51096d416da425b304b61096ac88d5425368aa65094ba129680d2c81a58094ac1e9543d2a01a51052ba1256930aca5158092ac0a55414aa04951090da26194242e89859130aa12144040f0081d460d8261802c1e898350103a02054263705c6d0b8ca131882e2d08c56446cc16d941daf05b5d076b816d6835ab05b550d6a80ed4825a704b4d0b47a068e4551a81a310527a164e9089ca01380b26c0a4d4149a059310b09a261142c1e898391306a160c4040f0081d 17 131071 7 127 11 2047 19 524287
def cc_24_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x86818307828182018181759873057281720171817180710170026f815fa05f805f015e815e015a875a01568755031feb109e10800f820f01080e07810701000e 0x4926027cae4e97c552f09e0492c130300205004a60092401028c059ab8b28395e0d2b41a5581ca944146b828a064f83c9d0793603264dc4bad8968082e1004402076d00d008191303002058040a80814010221b5f01eb80497cae2d13858004b603c6c0d8d8035801eb00096c07ac15d5b98ab6d646e0d8da1b1b01e3486c65aa8c40f1841e3002b6d096d20ad9425b0d435da66aa2a9b40d348aa65034c20a5b42cb4829650b2c34856688a88086d010d20219404308081e0e0253c5b004a600924094f9389d268aa0194c0f289304f1889600924074d8229905caa0194c0f289284f01c960396c112b00e5433ab783d6b0dace0f58f323785c6bca8ce1718c1e2f85c5bc88ae0f14c55b781b6b156ce06d8c1daf81b5b156ae06d4c2da781b4b036921ed1c0da181b41054df8c9ac1533e2263054be2e96c152b83a530549e16938152682a470548a1690c2d2101a3f154762a8e8151b8aa3603467845bc24b75d16bb22d56059e80b34b163092c40e57c1caf4915b112b52055c44ab03953072a40a51c14a3029450327e064f83c9d8793a1526e1e4d80c99819320b25e164b82c968086f010d60219c04318085f010b60215c04298084f010960211c04218083f01076020dc04198082f0105c020ac0413808230c0440207c040e8081b010320205c040a80813010220f5a41eb0c546d828ca0ad9815b283b5e0d6b41ad581da904b4e6269510d1825a10aa3d034722a8d40d188296d052ca0a4f4149c8293505262020f4041c808350106202078140907a4c03480261022a3c04c70058d9111a0163204c60034d01e9903d2601a40862d00a590042609840016d806900163e31478058e8131c20a3404c600f4980690014be40170010f8261c0042609840 16 65535 7 127 11 2047 19 524287
def cc_24_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xe58f72c039503c38ee180f0a07771d8371c0c1dfa1afc036c24a69f4f87a0fdad26b57a328078cde656a010b5880083f021c860bc504a281b14098802058061402020002 0x9adcc55a982b304d62118ba0f164462a83c51fa6d5e8d9815ab02b550f4ba069643d2a81a5103472068c414ae82959052aa0a544149e82935010ba02164042a808510103c0a0484c3006d7c07ae1f51f02e383037c056f00add02db803b5c0d6a9f04e0149a0087c130e0031b01e3002e7c62cf00b9d02f3806c6c078c1e8db02db00297cf22e0021f04c380086c130c00b5bc16b77156d058de0b1b8363686c6c058d60b1a4163382c65058c60b1881e3083c60098be0f16c362b83c53056dff8db415b582b69056ce0ad9415b185b61096bfecd6fc1ab84b530769e22d2c45a383b43054de2a9b40d3581a69054ce0a9940d3181a61094be0696c652b81a530749e0692c452381a431947e068ec3d1b81a33052de0a5b814b68295f052bc0a56c14ac82953092a40a54414a78294b112940a51c14a3029430527e0a4ec149b829330325e0a4ac149381923010de021b804368086c010d6021a4043380865010c60a188043089860010be0216c042b808530109e0212c0423808430107e020ec041b808330105e020ac0413808230103e02078040d80817010260a0480d1c0083c130601653024a47614409280064f0549a0084c058dc131a8263302c62078bc23168462b03c52096dc12d8845ad08b560969c12d343d2681a490f48a0690414a6b11490528adc506689cb91310109c021340426008490108bd01080420898400107a020d4040f0c012098be0f16c262b83c53096be12d6c25ab84b530769e22d2c45a383b43054be0696c252b84a530749e2292c452383a431547e2a8ec3d1b8aa33052be1256c14ab809530529e2252c14a3839430527e2a4ec149b8a9330325e2a4ac14938a923010be0216c042b808530109e0212c0423808430107e020ec041b808330105e020ac0413808230103e02078040d80817010262c0481eb483d61054dc0a9b4153280a62114b40a95814b302965072bc1a56834ab039520b29cc452a20a3059420327c2a4e8549b019320125c024b40417028220103a02064040a8081109ade0f5ac1eb484d6707ac60f584263784c6b098ce1318c1e2f88c5b118ae0f14c25b781b6b096ce06d8c1daf81b5b116ae06d4fa9a781b4b0f68e06d0c153782a6d094d6129a8153384a66054ca0a97c452d82a57074a60a93f112582a4770486068fc651d82a37034660a5bc14b70296d072be0e57824ad8495a092ae225581ca9839520929e1653824a58494a0928fcc51824a1849420327e064f8249e8193c09276124e8249b8a9360926bc84d00c99819320925fc44b824968086f010d60219c04318085f010b60215c04298084f010960211c04218083f01076020dc04198082f0105c020ac041380823140440207c040e8081b010320205c040a80813010220f5bc46b703d6b07ace0f58c1eb108c6f118d62319c463183c5f078b60f15c1e2988b6f036d622d9c0db183b5f036b60ed5c0da98eb4f036961ed1c0da182a6f114d6229a8153388a66114c60a97c1d2f02a5d054ae0a9541d2983a520549e2e92c15238ba430347e2e8ec151b81a33112de125b834b58696a112ce1a59844b184962052ae0a55814aa8894f0b29c2252c44a5089471728c2250c2ca10193f0327c224ec449d089371526c064cc0c990392f0725c0e4b404378086b010ce0218c042f8085b010ae0214c04278084b0108e0210c041f8083b0106e020cc04178082e010560209c04118b8220103e02074040d808190102e02054040980811078be0f16c1e2b83c53076be0ed741dad83b57116aa0ed4c25a784b4b0968e12d0c1d2f81a5b074ae0694c252781a4b094941291c252301a431947e068ec3d1b81a33052be0a56c14ac80957052a60a54414a78294b092940a51c14a3029430527e0a4ec149b829330325e0a4ac149381923010be0216c042b808530109e0212c0423808430107e020ec041b808330105e020ac0413808230103e02078040d80817010260a048263708c6a118cc131881e2f03c5a078ac0f1481dad03b560568c0ad143d2681a490f48a069040d1c81a310529a0a52414a2829410527a0a4d40426808490108a02104040f0281205ade0b5b816b586d6a05ad21b5a016b382d6605ac61358816b0ee560078de0f1ac1e3383c63058be0b1781e2e88b6f116d622d9c45b182b5fda6ba0ad6c15ac82b57056aa0ad4c2da883b4f0769a0ed2c1da388b4507686229bc0d3588a67034c60a97c552e81a5b034b20a95c152a81a53034a20e93c0d2583a4703486328fc0d1d87a37034660a5bc14b58896a052ce0a59814b18295f052bc0a57414a78294e052960a52414a183942052820a4fc149d8293705266064bc14958292703246021bc043580867010c60217c042f0085d010b80216c042c80857010aa0214c142900851130a00213c04258084701086020fc041d8083701066020bc041580827010460207c040f0081b0102e0204c140902d6e05ada1b1b41e3486c65078c20f1641e2884b6d0b6d212d942db085b590b6a22a9b40d348aa65034c22a974552a8296d052d20a59414b08295d052aa021b4043480865010c20207814090bd6f07ad61b59c1eb185c6f0b8d61719c2e3183c5f0b8b61715c1e2982b6f096dc0adac15b502b67d66cc0ad8c15b102b5f076bc0ad6c15ad02b57116ac0ad4c15a902b4f0b69c0ad34553781a6b154ce0698c1d2f81a5b154ae0694c2d2781a4b0b48e0690c151f82a3d03476068e4151b8aa3503466068c414b78296b052ce0a58c14af8295b052ae0a54c14a58594a052920a51c14a302943052820a4dc149b029350325e0a4ac149381923010de021ac043380863010be0216c042b808530109e0212c0423808430107e020f4041d8283a01072260e0041b808360106a020d00419808310105e020ac0413808230103e02078040d80817010260a0484c0c008140d8b8125b348b468164092c0225601ca801b680f6c9309a015320497ca82e80a5b188b402964092c00a9f2f1380297c622f00a5d024b80496ca62c8021f04c3807b6c036c00a9b251300296c072d00a5901cb00395c112a8129f2913a0595cbe2a8124b02c940492462240129f2893a0595c9a2a80653054a23112c0925016490249009030c02f0125c180b209868010c93c5900da00094c 17 131071 7 127 11 2047 19 524287
def cc_24_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x8541c2805f440f902750f2cfb547406e6b348519028be145e022ec096a18b00a57812b8094e1ca20a51002840940049f023fa01fc00fc047d023b071d408dc1c6b06006b 0x193c0081c098100086c05d6e05d6d06c6d03c6906c6503c6104b6d01b6901b6501b6105b5905b5101a6d01a6901a6501a6101a5d01a550296d93169029659e1610086e0086d0086c00869008659d06200861098600081e1001206c6c03c6001b4901b4105a4e05a4201a3a01a360496e9316a9b166049620395e0895a08956039520194e0194a02946019420193e0193a01936019320592e0592d0082e0c8220081d0081900815008119f56f03d6b06d6703d6305c6f05c6b05c6705c6303c5f05c5b05c5703c5305b6f04b6e05b6b05b6a05b679c36605b6304b6203b5f03b5e05b5b05b5a05b5708b5603b5303b5201b4f01b4e01b4d01a6f01a6b01a6a01a670aa6601a6301a5f03a5e01a5b01a5701a5301a5201a4b01a4a01a4901a4705a4601a4301a4101a3705a3601a350c96f9116b0c967751630395f0e95b0c957039530594f0594b05947059430593f0293d0593b9a139059370293505933059310192f0192b0a9290192701923019210086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083d0083b00839008370083500833008310082f0082b00827008230081f0081e0081b00817008130f01204d6d04d6904d6504d6108c6d03c6908c6503c6102b6e02b6d04b5e04b5208b4a08b4607a6d01a6907a6501a6101a3901a310296d0296902965029610293d029350086d0086900865008610081e0281202d6f04d6e02d6d04c6f03c6b04c6703c6302c5f02c5d02c5b03c5902c5708c5502c5302c5104b6f04b6b04b6704b6302b5f02b5d02b5b05b5902b579835502b5302b5103b4f08b4b08b4703b4304a6f01a6b04a6701a6302a5f02a5d01a5b01a5902a570aa5501a5301a5103a4f01a4b08a4701a430ca3f01a3b07a3701a330296b0496a02969029670296602963029610295702956029550294f0294b02947029430293f0293b02937029330192f0292b02927019230086f0086b00867008630085f0085d0085b0285a00859098580085700856008550085400853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008130281203c6c06c648424802a440595c8b1540294c31148029440594002a7c8e2700297c3117802974059700594c8a1440087c0987006d7c03d7002a7c822700197c0197802974019700193c0a934098180081407a3c0594c9314892144059400a938019308f1580595044144098480084486144009248f25c5c254521748e13c0592c098180081407b5c01b500595c5c1488514000b6001a4c07a4c04c6e02c6a02c6604c6203c5e08c5a08c5603c528b36a8a3665c34e3134d8924e07a4d07a4c01a4907a458824201a4101a400294d0494902945049415f1393b1310084d0084900845008410081e0e0128614c0092405a5c85254361740396c069648413c3112c0092401a4c0aa440c9740396c069648213c0192c0194c0a9380193004d6f03d6b03d6906d6703d6303d6104c6f9646b9546704c6303c5f08c5b08c5703c5304b6f01b6b9436701b6303b5f01b5b08b5701b539134f01b4b07b4701b4302a6f04a6e02a6d02a6702a6504a6304a6202a5f08a5b08a5a02a5708a5603a5302a4f6324b02a473a24301a3f0ca3b02a3701a330296702966029650395f0395e0695b0695a089570695603953039529014f0594e8d14b5914a8c1478714683143059420193f0193e8113b0a93a801370a93601933019320492f0492e0492d0086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082e0082b00827008230d0220081f0081d0081b0081900817008150081300811 17 131071 7 127 11 2047 20 1048575
def cc_24_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x85c1e1681848260b8d82e020a0381a1e05827ce91f2037c605ef057b60ded807b601eb8477475a5ef6920992a4575ad4e1e467a505a8331ccbd1e223a474a80edcc05eb012080009 0x3767cbd178029740087cb50700986800864ba164bd27c5b27002974531648a1440087cb407009818008143167c4157c06c7c03c707a37c07a7c01a700296cb91600087c098700086cb306003c6001a60ba16c5b278b92740297c0087cb20700081c09810b002c0081c8e26a7926603a5e03a525e24a4024601a3e01a320296e0596a05966029620395e0895a08956039520294e0494a04946029420193e0a93a0a936019323112e5b12d0082e1e0220081e0081d0081c0081900815b701200811098100986800864b101c0d81406c6c03c6007a6c01a601086cb002c0081c00810b116cb01600086c0086005d6e05d6d08c6d03c6906c6503c6104b6e04b6d04b5e05b5904b5205b5108b4a08b460aa6d01a6907a6501a610aa5d0aa55b516db4169b3165b21610086e0086d0086caf01e0981205d6f05d6e05d6d08c6f06c6d03c6b03c6906c6706c6503c6303c6104c5f03c5b06c5703c5304b6f04b6e04b6d04b5f04b5e05b5b05b5904b5304b5205b5103b4f05b4b08b4a08b4708b4603b430aa6f07a6d01a6b01a6907a6707a6501a6301a6104a5f0aa5d01a5b0aa570aa5501a5303a4f01a4b08a4701a4305a3f01a3b07a3701a33be16f0296dbc16b59169bb16702965b8163b61610495f9515b78157049530394f0894b08947039430593f6513b3f137059330192f0a92b0a927019230086f0086e0086d0086c0086b00869008670086500863ae06200861098600085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008131b0120f82c0081c04a6e04a6208a5a08a5605a4e05a420aa3a0aa360496e0296a02966049620395e0895a08956039520594e0294a02946059420193e0a93a0a936019320492e0492d0082e1a0220081e0081d0081c0081900815ac012008110981004d6f03d6b04d6703d6304c6f04c6d04c6b04c6a04c6704c6605c6503c5f05c5b05c5703c5304b6f04b6e04b6d03b5f03b5e04b5b04b5a04b5708b5603b5303b5204b4f05b4e04b4d04a6f01a6b04a6701a6303a5f01a5b08a5701a5305a4f01a4b05a4701a4304a3f04a3d01a3b01a3904a370aa3501a3301a310496f0496b04967049630395f0895b08957039530594f0594b05947059430493f0293d0493bab139049370293504933049310192f0a92b0a927019230086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083d0083b0483a00839098380083700836008350083400833008310082f0082b00827008230081f0081e0081b00817008131801203a5a03a5605a4e05a420aa3a0aa360496e0896a08966049620295e0395a03956029520394e0294a02946039420193e0a93a0a936019320592e0592d0082e0b8220081d00819008150081103d6f03d6b03d6703d6305c6f05c6b05c6a05c6708c6605c6303c5f03c5e03c5d03c5705c5503c5303c5205b6f04b6e05b6b05b6a05b6706b6605b6304b6203b5703b5605b5503b4f03b4e03b4d08a6f01a6b08a6701a6303a5f01a5b03a5701a5305a4f01a4b05a4701a4305a3f05a3d01a3b01a3905a370aa3501a3301a310896f0896b08967089630395f0395b03957039530594f0594b05947059430593f0293d0593ba9139059370293505933059310192f0a92b0a927019230086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083d0083b00839008370083500833008310082f0082b00827008230081f0081e0081b00817008131701208d6e03d6208a6e08a6202a5d03a5a03a5602a554a24a0ba460496e0896a08966049620295e0295d0395a039560895505954029520294e0394a03946029420193e0a93a0a936019320892e0892d0082e008290b82200821160200081d00819008150081108d6f04d6e08d6b06d6a06d6706d6608d6304d6203c6f08c6e03c6b03c6703c6303c6203c5f05c5e03c5d08b6f05b6b08b6a08b6708b6605b6303b5f03b5e03b5d03b4f03b4e03b4b05b4903b4303b4203b4108a6f01a6b08a6701a6308a5f08a5e07a5d07a5c01a5b01a5907a5707a5501a5308a5201a5101a5003a4f03a4d01a4b03a4708a4501a4305a3f01a3b07a3701a330896f0896b08967089630895f0295d0895b08959089570295508953a71510394f0394d0394b0394708945039430593f6413b0b937059330192f0a92b0a927019230086f0086b00867008630085f0085d0085b00859008570085500853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008131501204a6e04a6208a5a08a5601a3a01a360196e0196a02966019620395e0895a08956039520594e0a94a0a946059420193e0193a01936019320492e0492d0082e0c8220081d00819008150081101d6f01d6e01d6d04c6f03c6b04c6703c6304c5f04c5d03c5b03c5904c5708c5503c5303c5104b6f04b6d04b6b04b670ab6504b6304b5f04b5d04b5b05b5904b5707b5504b5304b5103b4f08b4b08b4703b4301a6b01a6a01a6901a6704a6601a6301a6101a5704a5601a5501a4f01a4b01a4701a4301a3f01a3b01a3701a330496f0496b04967049630495f0295d0495ba5159049570295504953049510394f0894b08947039430a93f0a93b0a9370a9330192f0192b01927019230086f0086b00867008630085f0085d0085b00859008570085500853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b0081700813140120ab4e01b428226a0ca660aa4e0aa4201a3d01a3a01a3602a350296e0196a01966019620395e0895a08956039520594e0a94a0a946059420193e0193d0193a019360a93504934019320a92e0a92d0082e008290c82200821130200081d00819008150081101d6f01d6e01d6d08c6f0ac6e06c6d06c6c03c6b03c6906c6706c6503c630ac6203c6103c6004c5f03c5b06c5703c530ab6f07b6d0ab6b05b6907b6707b650ab6305b6104b5f0ab5d0ab5b0ab570ab5504b5303b4f08b4b08b4703b4301a6f04a6e01a6d01a5f04a5e01a5b01a5901a5301a5201a5101a4f01a4b01a4a01a4708a4601a4301a3f0aa3e01a3b01a3701a3301a320a96f0296d0a96b0a9690a967029650a963a31610495f9415b0c957049530394f0894b08947039430a93f0a93b0a9370a9330192f0192d0192b019270a925019230086f0086d0086b00869008670086500863008610085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008131201208d6f04d6e08d6b06d6a06d6706d6608d6304d6203c6f03c6b03c6703c6301c5f01c5e01c5d08b6f08b6b08b6708b6308b5f07b5d08b5b05b5907b5707b5508b5305b5103b4f03b4d03b4b03b4708b4503b4301a6f01a6b01a6a01a6708a6601a6301a5f03a5e01a5d01a4f03a4e01a4b01a4901a4301a4201a4101a3f01a3b01a3701a330896f0896b08967089630895f0295d0895b089590895702955089530e9510394f0394b03947039430a93f0a93b0a9370a9330192f0192b01927019230086f0086b00867008630085f0085d0085b00859008570085500853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008130e8120085c0985004b6c05b68a036404b6003b5c08b5401a680aa6401a50 18 262143 7 127 11 2047 20 1048575
def cc_24_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xf683f601e620e502d61e9fed8f2158ed5801472236a1006d 0x395c0081c098100085c03d6e04d6a03d6603d6203c5d03c5903c5503c5104b6e04b6204b5e04b5d03b4a03b4607a5d01a5907a5501a510295d6915902955ca1510085e0085d0085c0085900855c905200851098500081e2801207a4c01a4003d6903d6104a6e04a6203a5a03a560396e0296a02966039620295e0395a03956029520594e6914ac7146059420193e0a93a0a936019320492e0492d0082e0b8220081d00819008150081103d6f03d6e03d6d03c6b03c6a03c6903c6704c6603c6303c6103c5704c5603c5504b6f04b6b04b6704b6304b5f04b5d04b5b05b5904b57c835504b5304b5103b4f03b4d03b4b03b4708b4503b4304a6f01a6b04a6701a6304a5f04a5d01a5b01a5904a570aa5501a5301a5103a4f01a4b01a4903a4701a4301a419f23f01a3b07a3701a330496f0496b04967049630495f0295d0495bc6159049570295504953049510394f0394b089490394703943039410b93f6713b0b9373c1330192f0e92b0b927019230086f0086b00867008630085f0085d0085b00859008570085500853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b00817008132701204a6e04a6208a5a08a564c24a432460496e0296a02966049620395e0895a08956039520294e3114a44146029420193e0a93a0a936019320492e0492d0082e008292602200821250200081d00819008150081104d6f04d6e04d6d04c6f03c6b04c6703c6304c5f04c5d03c5b03c5904c5708c5503c5303c5104b6b04b6a05b6904b6704b6604b6304b6104b5704b56c135503b4f05b4b08b4703b4304a6f04a6d01a6b04a670aa6501a6304a5f04a5d01a5b04a5a01a5901a5804a5704a5607a5507a5401a5301a5103a4f01a4b08a4701a4305a3f01a3b07a3701a330496f0496b04967049630495f0295d0495bc4159049570295504953049510394f0894b08947039430593f6613b42137059330192f0a92b0a927019230086f0086b00867008630085f0085d0085b00859008570085500853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081e0081b0081700813240120086c00d6e00d6d06c6d03c6906c6503c6104b6e04b6d04b5e00b5904b5204b5105b4a08b4607a6d01a6907a6501a6104a5d0aa550296d3116902965371610086e0086d0086c0086900865c206200861098600081e220128426a7c26605a4e05a420aa3a0aa360296e3116a30166029620395e0895a08956039520494e0294a02946049420193e0a93a0a936019320592e0592d0082e008292102200821200200081d00819008150081104d6f03d6b06d6703d6304c6f04c6e05c6d05c6705c6504c6304c6203c5f05c5b05c5a05c5708c5603c5305b67c136605b6503b5f03b5e05b5d03b5c05b5b05b5a05b5706b5605b5506b5403b5303b5204b4f04b4e04b4d04a6f01a6b0aa6701a6303a5f01a5b08a5701a5305a4f01a4b05a4701a4305a3f05a3d01a3b01a3905a370aa3501a3301a310496f9616b7b167049630395f0895b08957039530594f0594b05947059430593f0293d0593bc0139059370293505933059310192f0a92b0a927019230086f0086b00867008630085f0085b00857008530084f0084b00847008430083f0083d0083b00839008370083500833008310082f0082b00827008230081f0081e0081b00817008131f012 16 65535 7 127 11 2047 20 1048575
def cur_24 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_24_6 (Nat.sub p 192)) (cc_24_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_24_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_24_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_24_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_24_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_24_0 p) (Nat.blt p 32)
def f_24 : Nat → Nat × Nat := unpackForestF 0x192547242963355c728d8c564062fe2159016bf8418b01b360139016b75c5bef53e5716bae2cf745b2e53a57163b70255c586bcb6d7969af2cb5e586c0b658160af03d5c18805abd6012ab27202d4ea49c80b4ba72a202d1e94ac80a5fa32c20295c0523d03649aadf3a58674314d3669b2cd344e4051fcc355012bf011ae0233c0367922912451201a7c014f8e4b91c4f200a5c0147886d510d9a2127442428028d0c532112a4213c80287044f2009dc0137012b6f0db5f23e3e138786b6f2db1e4b83c357012aeec511c5a7ba0427128ce24d1c4970095301296db581b5ae809476b6cc024fda0b43416448ade911bd2233a4457484d69098d20b7af27c5e2a8bc4f120b5ad1455a25ab406920b52416751adca31b9463128b5d516aaa256544a8a41664f2d8989d130aa2613c482c6944f120ada4157012767f1a90e3c21c68432d07edbd0234201703f6ce024dcf4b217d6f3b4a85e9ace52a17a63342c268564d0a89a0622f2cc5e550c0b5181662f25c024cc049595b6a2b6800249ca42e14355028be4a56494ac0135f230d840d98809c90138026b63858470370e06c026ae324e4641a01353026962c54009a38125f132c00495c4436083660247e1c51808ad859460b2680454c1d310396a072cc044ec0d3501966032a8044cc04090003f 8 11
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 fullMask g_24 ep_24 203 bds_24 (dagTraceF fullMask rootStock 9 f_24) (cur_24 0) rootStock 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_24 ep_24 bds_24 203 (dagTraceF fullMask rootStock 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_24 ep_24 bds_24 203 (dagTraceF fullMask rootStock 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_24 ep_24 bds_24 203 (dagTraceF fullMask rootStock 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_24 ep_24 bds_24 203 (dagTraceF fullMask rootStock 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_24 ep_24 bds_24 203 (dagTraceF fullMask rootStock 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_24 ep_24 bds_24 203 (dagTraceF fullMask rootStock 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_6 : treeBlockF 192 203 (dagCheckNodeV4 fullMask g_24 ep_24 bds_24 203 (dagTraceF fullMask rootStock 9 f_24) cur_24) = true := by decide +kernel
theorem nj_24_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_24 ep_24 bds_24 203 (dagTraceF fullMask rootStock 9 f_24) cur_24) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_24_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_24_1 h1 h2)
theorem nj_24_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_24 ep_24 bds_24 203 (dagTraceF fullMask rootStock 9 f_24) cur_24) i = true := block_join nj_24_1 (fun _ h1 h2 => treeBlockF_at nb_24_2 h1 h2)
theorem nj_24_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_24 ep_24 bds_24 203 (dagTraceF fullMask rootStock 9 f_24) cur_24) i = true := block_join nj_24_2 (fun _ h1 h2 => treeBlockF_at nb_24_3 h1 h2)
theorem nj_24_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_24 ep_24 bds_24 203 (dagTraceF fullMask rootStock 9 f_24) cur_24) i = true := block_join nj_24_3 (fun _ h1 h2 => treeBlockF_at nb_24_4 h1 h2)
theorem nj_24_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_24 ep_24 bds_24 203 (dagTraceF fullMask rootStock 9 f_24) cur_24) i = true := block_join nj_24_4 (fun _ h1 h2 => treeBlockF_at nb_24_5 h1 h2)
theorem nj_24_6 : ∀ i, 0 ≤ i → i < 203 → (dagCheckNodeV4 fullMask g_24 ep_24 bds_24 203 (dagTraceF fullMask rootStock 9 f_24) cur_24) i = true := block_join nj_24_5 (fun _ h1 h2 => treeBlockF_at nb_24_6 h1 h2)
theorem nc_24 : ∀ i, 0 ≤ i → i < 203 → (dagCheckNodeV4 fullMask g_24 ep_24 bds_24 203 (dagTraceF fullMask rootStock 9 f_24) cur_24) i = true := nj_24_6
theorem lb_24 : LowerBin fullMask rootStock g_24 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def wg : List Gate := [⟨GateOp.or, [0, 2]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [2, 0]⟩, ⟨GateOp.and, [5, 6]⟩, ⟨GateOp.and, [0, 7]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [1, 10]⟩, ⟨GateOp.or, [8, 9]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.or, [13, 4]⟩, ⟨GateOp.and, [14, 15]⟩]
theorem wfits : Monotone2 ⟨wg, 16⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 16⟩ (List.ofFn x) = Nat.testBit (4007717568 * 2 ^ 32 + 4007698560) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4007717568 * 2 ^ 32 + 4007698560)) (11 - 1) := by
  rw [show canon fullMask (4007717568 * 2 ^ 32 + 4007698560) = g_24 by decide]
  exact lb_24

end PEqualNP.Outside.L_meta_123290

theorem PEqualNP.Outside.L_meta_123290 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717568 * 2 ^ 32 + 4007698560) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717568 * 2 ^ 32 + 4007698560) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_123290.table2_from_lowerBin (4007717568 * 2 ^ 32 + 4007698560) 11 PEqualNP.Outside.L_meta_123290.root_lb PEqualNP.Outside.L_meta_123290.wg 16 rfl PEqualNP.Outside.L_meta_123290.wfits PEqualNP.Outside.L_meta_123290.weval
