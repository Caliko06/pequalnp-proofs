import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123278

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

def m_1 : Nat := 0xcc00cc00cc00cc00
def s_1 : List Nat := [0x4400440044004400, 0xc000c000c000c00, 0xcc000000cc00, 0xcc00cc00]
def g_1 : Nat := 0x40000004c00
def ep_1 : Nat := 0x48000000040000004c000000000000000000000004000000080000000000000000000000040000004000
theorem epk_1 : ep_1 = edgePack 0xcc00cc00cc00cc00 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_1 : KnownBin bds_1 := by
  intro b hb; simp only [bds_1, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_1 : ∀ b ∈ bds_1, 0xcc00cc00cc00cc00 &&& b.1 = b.1 := by intro b hb; simp only [bds_1, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_1 : ∀ b ∈ bds_1, canon b.1 g_1 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_1, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_1 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_1 : dagCheckRootsV4 m_1 g_1 ep_1 0 bds_1 (dagTraceF m_1 s_1 4 f_1) (cur_1 0) s_1 4 = true := by decide +kernel
theorem nc_1 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_1 g_1 ep_1 bds_1 0 (dagTraceF m_1 s_1 4 f_1) cur_1 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_1 : LowerBin m_1 s_1 g_1 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_1 kn_1 sub_1 gl_1 rc_1 nc_1

def m_2 : Nat := 0xcccc0000cccc
def s_2 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_2 : Nat := 0x40c00004c4c
def ep_2 : Nat := 0x4840000000000000000000000008000000000000040c0000080800000000000000000000040000004040
theorem epk_2 : ep_2 = edgePack 0xcccc0000cccc g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_2 : KnownBin bds_2 := by
  intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_2 : ∀ b ∈ bds_2, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_2 : ∀ b ∈ bds_2, canon b.1 g_2 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_2 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_2 : dagCheckRootsV4 m_2 g_2 ep_2 0 bds_2 (dagTraceF m_2 s_2 4 f_2) (cur_2 0) s_2 4 = true := by decide +kernel
theorem nc_2 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_2 g_2 ep_2 bds_2 0 (dagTraceF m_2 s_2 4 f_2) cur_2 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_2 : LowerBin m_2 s_2 g_2 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_2 kn_2 sub_2 gl_2 rc_2 nc_2

def m_3 : Nat := 0xff000000ff00
def s_3 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_3 : Nat := 0x150000005f00
def ep_3 : Nat := 0x4a00000000000000000000000000000000000000040000000a0000001000000000000000150000005000
theorem epk_3 : ep_3 = edgePack 0xff000000ff00 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_3 : KnownBin bds_3 := by
  intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_3 : ∀ b ∈ bds_3, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_3 : ∀ b ∈ bds_3, canon b.1 g_3 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_3 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_3 : dagCheckRootsV4 m_3 g_3 ep_3 0 bds_3 (dagTraceF m_3 s_3 4 f_3) (cur_3 0) s_3 4 = true := by decide +kernel
theorem nc_3 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_3 g_3 ep_3 bds_3 0 (dagTraceF m_3 s_3 4 f_3) cur_3 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_3 : LowerBin m_3 s_3 g_3 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_3 kn_3 sub_3 gl_3 rc_3 nc_3

def m_4 : Nat := 0xaaaaaaaa
def s_4 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_4 : Nat := 0x20a0a2a
def ep_4 : Nat := 0x820000000000008002000000000020a0a0800000000020000200000000000000000
theorem epk_4 : ep_4 = edgePack 0xaaaaaaaa g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
theorem gl_4 : ∀ b ∈ bds_4, canon b.1 g_4 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_4] at hb
def cc_4_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682b1560ac148a80d009c3382704e09c1382704648c1182304607c8f81f03a2740e81b1341680c841c001 0xf138749a360b1a048b8305ca226d212680893c40981c130d088602c2c12125308288304c1422040402249fa3ff91df28df4467893fb89dda4deb267512fa495c849df246e03f641db00dd6066a82f50159e09ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_4_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707062606052494841404040404040242020202004 0x3d299e140ec26741038251b924d8146a09330719034c00c5e052c2616244a1a44ed02607928308ca64451210310014 8 255 3 7 10 1023 17 131071
def cc_4_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_4 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_4_2 (Nat.sub p 64)) (cc_4_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_4_0 p) (Nat.blt p 32)
def f_4 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633c838c834053fbc18bc14053b0537b2440533052f052b97489740943c94300527814c814480188014052375387534043f682c6824043b04375d440433042f042b43484340413c413004272c4c2c442c2c2c240423214c2144041f144c1444041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_4 : dagCheckRootsV4 m_4 g_4 ep_4 64 bds_4 (dagTraceF m_4 s_4 5 f_4) (cur_4 0) s_4 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_4_0 : treeBlockF 0 32 (dagCheckNodeV4 m_4 g_4 ep_4 bds_4 64 (dagTraceF m_4 s_4 5 f_4) cur_4) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_4_1 : treeBlockF 32 64 (dagCheckNodeV4 m_4 g_4 ep_4 bds_4 64 (dagTraceF m_4 s_4 5 f_4) cur_4) = true := by decide +kernel
theorem nj_4_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_4 g_4 ep_4 bds_4 64 (dagTraceF m_4 s_4 5 f_4) cur_4) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_4_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_4_1 h1 h2)
theorem nc_4 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_4 g_4 ep_4 bds_4 64 (dagTraceF m_4 s_4 5 f_4) cur_4) i = true := nj_4_1
theorem lb_4 : LowerBin m_4 s_4 g_4 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_4 kn_4 sub_4 gl_4 rc_4 nc_4

def m_5 : Nat := 0xf0f0f0f0
def s_5 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_5 : Nat := 0x10505070
def ep_5 : Nat := 0x40200000000000400020000000000000000000000000100000200000000010505040
theorem epk_5 : ep_5 = edgePack 0xf0f0f0f0 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
theorem gl_5 : ∀ b ∈ bds_5, canon b.1 g_5 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_5] at hb
def cc_5_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_5_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_5_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_5 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_5_2 (Nat.sub p 64)) (cc_5_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_5_0 p) (Nat.blt p 32)
def f_5 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_5 : dagCheckRootsV4 m_5 g_5 ep_5 64 bds_5 (dagTraceF m_5 s_5 5 f_5) (cur_5 0) s_5 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_0 : treeBlockF 0 32 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 64 (dagTraceF m_5 s_5 5 f_5) cur_5) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_5_1 : treeBlockF 32 64 (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 64 (dagTraceF m_5 s_5 5 f_5) cur_5) = true := by decide +kernel
theorem nj_5_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 64 (dagTraceF m_5 s_5 5 f_5) cur_5) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_5_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_5_1 h1 h2)
theorem nc_5 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_5 g_5 ep_5 bds_5 64 (dagTraceF m_5 s_5 5 f_5) cur_5) i = true := nj_5_1
theorem lb_5 : LowerBin m_5 s_5 g_5 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_5 kn_5 sub_5 gl_5 rc_5 nc_5

def m_6 : Nat := 0xaaaaaaaaaaaaaaaa
def s_6 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_6 : Nat := 0xa002a020a0a2a
def ep_6 : Nat := 0x2000a000000002000000820000a002a00080020000a0008020a0a0800000020020000200000000000000000
theorem epk_6 : ep_6 = edgePack 0xaaaaaaaaaaaaaaaa g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 6, g_4)]
theorem kn_6 : KnownBin bds_6 := by
  intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_6 : ∀ b ∈ bds_6, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_6 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 m_6 g_6 ep_6 0 bds_6 (dagTraceF m_6 s_6 6 f_6) (cur_6 0) s_6 6 = true := by decide +kernel
theorem nc_6 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_6 g_6 ep_6 bds_6 0 (dagTraceF m_6 s_6 6 f_6) cur_6 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_6 : LowerBin m_6 s_6 g_6 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def m_7 : Nat := 0xcccccccccccccccc
def s_7 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_7 : Nat := 0xc040c004c4c4c
def ep_7 : Nat := 0x4048400000040000004c00000c0008004c0000000c040c0008080800000000000000000000040000404040
theorem epk_7 : ep_7 = edgePack 0xcccccccccccccccc g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 5, g_1)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_7 : ∀ b ∈ bds_7, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_7 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 0 bds_7 (dagTraceF m_7 s_7 5 f_7) (cur_7 0) s_7 5 = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_7 g_7 ep_7 bds_7 0 (dagTraceF m_7 s_7 5 f_7) cur_7 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_7 : LowerBin m_7 s_7 g_7 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xf0f0f0f0f0f0f0f0
def s_8 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_8 : Nat := 0x1010103010505070
def ep_8 : Nat := 0x40404000000020000040200000002000400020000000000000000010101030100000201010100010505040
theorem epk_8 : ep_8 = edgePack 0xf0f0f0f0f0f0f0f0 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 6, g_5)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_8 : ∀ b ∈ bds_8, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 6 f_8) (cur_8 0) s_8 6 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 6 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xff00ff00ff00ff00
def s_9 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_9 : Nat := 0x1100150013005f00
def ep_9 : Nat := 0x2004a000000040000004c0000000000000000000000040002000a0011001000130000001100150010005000
theorem epk_9 : ep_9 = edgePack 0xff00ff00ff00ff00 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 5, g_1)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_9 : ∀ b ∈ bds_9, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 5 f_9) (cur_9 0) s_9 5 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 5 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xffff0000ffff
def s_10 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_10 : Nat := 0x153f00005f7f
def ep_10 : Nat := 0x4a4000000000000000000000002a000000200000040c00000a0800001030000000200000150000005040
theorem epk_10 : ep_10 = edgePack 0xffff0000ffff g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 5, g_2)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_10 : ∀ b ∈ bds_10, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 5 f_10) (cur_10 0) s_10 5 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 5 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xffff0000ffff0000
def s_11 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_11 : Nat := 0x111f0000135f0000
def ep_11 : Nat := 0x24000000000000000000000000e0000004c0000000e0000020a000011100000130000001110000010500000
theorem epk_11 : ep_11 = edgePack 0xffff0000ffff0000 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_11 : KnownBin bds_11 := by intro b hb; simp [bds_11] at hb
theorem sub_11 : ∀ b ∈ bds_11, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp [bds_11] at hb
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_11] at hb
def cc_11_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe40e40dc2dc0dc0d42d40d40d40d40cc2cc0cc0c42c40c40c40c40bc2bc0bc0b42b40b40b40b40ac2ac0ac0a42068001 0x1e35c3a6a06c0f0d01a164582a8a04c0b090120e13c1a2602c170502a062380a4600c13010226834fce69790d1ee9a1dc24fb64975091e8921cc23f8e477188de2919c014f76296e851dc8a1b813f6e276c04dd6899ac12f56256a049d0891a004f3e0967011cc8219803f2e076500dc88199002f1e0563009c48118801f0e0361005c08098001f 12 4095 6 63 11 2047 19 524287
def cc_11_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0a0a08480808080808080808080565050424040404032303030303030060000 0xfc533e144f4063c014d91635450d09333240c81331040bc062e014a80f290309c57261549453241448c0622014 8 255 3 7 11 2047 18 262143
def cc_11_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0a6a0a0a0a0a0a0a0a076707062606060604440404040242020202020200400 0xc68e31234c24e30134be0e2f034b4d72cb50b0572b950ac172a850a60a29024a04e279349c0e26834969725254920a24024889221a44841220844 8 255 3 7 10 1023 18 262143
def cc_11_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8888200000 0x332e6550 4 15 2 3 7 127 15 32767
def cur_11 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (cc_11_3 (Nat.sub p 96)) (cc_11_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_11_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_11_0 p) (Nat.blt p 32)
def f_11 : Nat → Nat × Nat := unpackForestF 0xb4f02d2f285cca1400b47bc8e2f234bc4e2f134bc0e2f03402d0c0a4f0292eab5caad42a95caa542a85caa1400a47a40a290240290e69389a4d268389a0d00a3f909724254900a24024028ec0a37028ce0a4882912084882110094f78531e14478061e0140252c09470250c093f024ed8c58631418a4c62901884c6210009375c0617014024cc092f024ad483c520c009274457111544453111444406110140248c084f0212ceb5c3ad400847340f0d0340210c083f020ecac582b1400837240b09024020cc082f020ac693c1a4c008271417050540208c081f0206c2a380a8c008170413010440204c001f 7 11
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 105 bds_11 (dagTraceF m_11 s_11 6 f_11) (cur_11 0) s_11 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_0 : treeBlockF 0 32 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 105 (dagTraceF m_11 s_11 6 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_1 : treeBlockF 32 64 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 105 (dagTraceF m_11 s_11 6 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_2 : treeBlockF 64 96 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 105 (dagTraceF m_11 s_11 6 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_3 : treeBlockF 96 105 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 105 (dagTraceF m_11 s_11 6 f_11) cur_11) = true := by decide +kernel
theorem nj_11_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 105 (dagTraceF m_11 s_11 6 f_11) cur_11) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_11_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_11_1 h1 h2)
theorem nj_11_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 105 (dagTraceF m_11 s_11 6 f_11) cur_11) i = true := block_join nj_11_1 (fun _ h1 h2 => treeBlockF_at nb_11_2 h1 h2)
theorem nj_11_3 : ∀ i, 0 ≤ i → i < 105 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 105 (dagTraceF m_11 s_11 6 f_11) cur_11) i = true := block_join nj_11_2 (fun _ h1 h2 => treeBlockF_at nb_11_3 h1 h2)
theorem nc_11 : ∀ i, 0 ≤ i → i < 105 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 105 (dagTraceF m_11 s_11 6 f_11) cur_11) i = true := nj_11_3
theorem lb_11 : LowerBin m_11 s_11 g_11 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xffffffff
def s_12 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_12 : Nat := 0x135f5f7f
def ep_12 : Nat := 0x4c2000000000004c002000000000020a0a0800000000130000200000000010505040
theorem epk_12 : ep_12 = edgePack 0xffffffff g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 6, g_4)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_12 : ∀ b ∈ bds_12, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 6 f_12) (cur_12 0) s_12 6 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 6 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xffffffff00000000
def s_13 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_13 : Nat := 0x111f153f00000000
def ep_13 : Nat := 0x42000000000000e002a00000000000e040c0000000011101030000000001110150000000000
theorem epk_13 : ep_13 = edgePack 0xffffffff00000000 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_13 : KnownBin bds_13 := by intro b hb; simp [bds_13] at hb
theorem sub_13 : ∀ b ∈ bds_13, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_13] at hb
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_13] at hb
def cc_13_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe40e40dc2dc0dc0d42d40d40d40d40cc2cc0cc0c42c40c40c40c40bc2bc0bc0b42b40b40b40b40ac2ac0ac0a42068001 0x1e35c3a6a06c0b0d012164582a8a04c0f0901a0e13c1a2602c1305022062380a4600c170102a6834fce69790d1ee9a1d824fa64974891e8921d023f9e477208de2919c414f86296f051dc8a1b413f5e276b84dd6899ac12f56256a049d0891a004f3e0967011cc8219803f2e076500dc88199002f1e0563009c48118801f0e0361005c08098001f 12 4095 6 63 11 2047 19 524287
def cc_13_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0c0969090828080808064606060604440404040404032303030303030060000 0x84d720b5080971fa507c171e85076061d014708e1ba346c0e1a834665719154620618014540f148304e57131544a5312144460611014 8 255 3 7 10 1023 18 262143
def cc_13_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xb086808080806460606060444040404040404040404016101002000000000000 0x3191c62234c2271804d2f81c5e034b82916c512d02459044ae49958912a814540249c8b13514260a64b1409409924102381446024 8 255 3 7 11 2047 19 524287
def cc_13_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8888200000 0x332e6550 4 15 2 3 7 127 15 32767
def cur_13 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (cc_13_3 (Nat.sub p 96)) (cc_13_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_13_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_13_0 p) (Nat.blt p 32)
def f_13 : Nat → Nat × Nat := unpackForestF 0xb4f02d2f285cca1400b47bc8e2f234bc4e2f134bc0e2f03402d0ec948b2512c848b21100a4fa8932a244a80a2a0240292c0a470290c0a3f028ee4c5893142494c92502484c921000a378c0a23024028cc094f0252deb5c7ad41ea5c7a941e85c7a140094774061d0140250daa386a8d1a8386a0d0093f605718154600618014024ec0937024cc092f024ad483c520c009274457111544453111444406110140248c084f0212ceb5c3ad400847340b0d0240210c083f020ecac582b1400837240f09034020cc082f020ac693c1a4c008271413050440208c081f0206c2a380a8c008170417010540204c001f 7 11
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 105 bds_13 (dagTraceF m_13 s_13 6 f_13) (cur_13 0) s_13 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_0 : treeBlockF 0 32 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 105 (dagTraceF m_13 s_13 6 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_1 : treeBlockF 32 64 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 105 (dagTraceF m_13 s_13 6 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_2 : treeBlockF 64 96 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 105 (dagTraceF m_13 s_13 6 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_3 : treeBlockF 96 105 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 105 (dagTraceF m_13 s_13 6 f_13) cur_13) = true := by decide +kernel
theorem nj_13_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 105 (dagTraceF m_13 s_13 6 f_13) cur_13) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_13_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_13_1 h1 h2)
theorem nj_13_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 105 (dagTraceF m_13 s_13 6 f_13) cur_13) i = true := block_join nj_13_1 (fun _ h1 h2 => treeBlockF_at nb_13_2 h1 h2)
theorem nj_13_3 : ∀ i, 0 ≤ i → i < 105 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 105 (dagTraceF m_13 s_13 6 f_13) cur_13) i = true := block_join nj_13_2 (fun _ h1 h2 => treeBlockF_at nb_13_3 h1 h2)
theorem nc_13 : ∀ i, 0 ≤ i → i < 105 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 105 (dagTraceF m_13 s_13 6 f_13) cur_13) i = true := nj_13_3
theorem lb_13 : LowerBin m_13 s_13 g_13 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0x6666666666666666
def s_14 : List Nat := [0x2222222222222222, 0x606060606060606, 0x66006600660066, 0x666600006666, 0x66666666]
def g_14 : Nat := 0x6042602464666
def ep_14 : Nat := 0x240424000000420000044200006002200440020000604040202020000000000000000000000000000000000
theorem epk_14 : ep_14 = edgePack 0x6666666666666666 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_14 : KnownBin bds_14 := by intro b hb; simp [bds_14] at hb
theorem sub_14 : ∀ b ∈ bds_14, 0x6666666666666666 &&& b.1 = b.1 := by intro b hb; simp [bds_14] at hb
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_14] at hb
def cc_14_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9604b025812c096047123811c08e047023811c08e047023810c486043021810c08604302180fc47e03e05f00f807a0a9500d0001 0x3a1301c0880d83c0681a026170120a80883c0401a0161700a0a80484c02022006090030280292d008950424981f24a0f05e0642d030158170a40b04e054250281180f0840703e0341d0180d8070640302e014168080780203b87b4fbfda5de8d1ee068768a4fb0525d6891ea048748a3f9f91dcde8de3c4671a94f890a5c3651e0b2870013f7b09dbb24ddc3266d612f66495af049d55246a704f4ec25a6411d200868783f4001d9d20dccd0665e02f2901590e09c6a0462c81f1100d84605c010260001f 13 8191 6 63 10 1023 21 2097151
def cc_14_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4348290501a01402804c2981302604c09811122044088100a0040080100200384700d85a085808008410001 0x1e22e3c13c726b8e0d51aa2c3445066498c8901792e2e254566b0a8d4149a428340060580c0b2192f4225a804b2fc961f12b3d252764a2e8941b9273624a6248cc0909691f2c23a4e46c988c920970412d4a05c180b5280f24019420247c04510162002c 11 2047 5 31 11 2047 19 524287
def cc_14_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8190320640c80f51d0b81700e01c0342680d01a0302600c0180300600c0180300584b002a02104008000800 0x348af6615aca2ad8854b08a76014abe28d7850ae89f5c13ab626d684ca28970512db00555c0a52813050214a02d18055100a20024aa09950112881e50034784b104942c0975712d4824a0848ab02f5305aa40ad3c14a70274d04a9808d2c10a501f4903a9006d1c0ca3013240258a03c080760a2e4113c 11 2047 5 31 11 2047 19 524287
def cc_14_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x901012004007c2f81f03e07c0f81f03e07c0d15a0321640c8190301128200400800841002004000400000000 0x8113200447f0b1f8247b071d85c75151d02c73091c81c030d00c146f4f5ad3a854da0d3582179f45a7c159e85279139e04a77119c442700f9bc3d6e0b91c2a6d0981c226c079ac1d684f19d34645318d44 11 2047 5 31 9 511 18 262143
def cc_14_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c138260cc0981302604c098111201400801001f0be0782f01e03c0704d85a08580800841000100000000000 0x8f02499458984509714c961408b0448c024910448f2508c2408b2300313c0303c9f35e9e35a9d3569c3529b34e9a34a95346943428823e6c23d9313d5c13927135921319005a8e0568d04a8a0468903e7003d8902e8802985022830218603c8403c 11 2047 5 31 11 2047 20 1048575
def cc_14_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xec1d827a4e094528240c808c310610c20840f89f03e07c0e89c0b80700e01c0380700e004c08010020040004 0x19897b252d64256c74a58c93b152562246bf4854a8f9bd1e9692dbe2537a4956890db03ab5073120d9bc18c4826a804b76111ec0a3901486049080d1ec245984cb20895e0b2b81239038ba2b57255ae0a55b946b627d6a4f6209ab5932b40bd6216ac02b56852ac09d5612aa82354842a806d100d69c172482aa604c1a08a940f3581da369144d1284a450144 11 2047 5 31 10 1023 19 524287
def cc_14_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x9813024148090120240480809001f0be07c0f81f03e078245880100200308600a1140280500a014028050005 0x378266e81cda079b20d360166b82403088060539cad72956d429b9c52b8ca370945df0bdb816b6c2b6b052d509da81374c1f5483ad206ce20cb44172582ad004c1e08b3c0f6701dcb251944923c1261a5cc24a9824a3009246024 11 2047 5 31 10 1023 19 524287
def cc_14_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0350aa0540a81502624c0981286504a0903202404808c318220c21802368600821001843004108008410001 0xff044f6344ef034fc25cfb250fa15cf9150f63488c024ef348ed04c0324c0304cfe45efd45af8456f7452f535ef4352ea34ecf34df324dc524995245f2241f114d6014931145f0141ee05eec052eb04ed504deb03eea039e3032e1031b702a8a026e8144e0014e605ce404ce204ce0048 11 2047 5 31 11 2047 20 1048575
def cc_14_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8218017e17c17a17a07a07627607607607607607227014183e13c13a1381380361341321320301300300300300018000 0x23e090de3447f8223bc0d1bc6a1191388c09a448111da068ff25c8f22f47514a386bd1b35a8d1ab45cd4a0269cd434d4d91ec588e62a46abf2311b89ec504e62626a5e1318882d44015a180950b04975823350105d606d0603573022374051c8068e20447b022374141c003872028870af43454a1829d0b14d750a2b38509702748d1368502f42416a100ad07052830233a81160a07cab03a8201b1e00ca0605c4d02a8101305408a0203cce01d 12 4095 5 31 11 2047 21 2097151
def cc_14_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xba0b81b807de7a17a07a07817807807617414584404214204014003e13e03c13a13a03a03a03a0381342340302018000 0x3c258a692cd30946962bd4a15d998aac8454a2229ce71425d09d2404da920ad33055a402751c1368c0990904aa282351011682088dc042a001f2c40ea7e06c7d0329f01714c0aa7a04c190229e00f484075fe0888f024019ae00c172668bd2345d9d1aec6cd65f06ab393519c12eb249653a4ab372519b0ae9985647c2ab351519a02f4ac1766809d33049970214b01062007ce50325c815238098820492f05c9682e00c151ba070412506f0263d811244288030149892ccc0946542bb2115a970ab4b05561a294ec1469582f4a81765209d0704a9402335810a4e07cad03a9301b1e80ca4a05c4f02a9201305c08a4603d2101d 12 4095 5 31 11 2047 21 2097151
def cc_14_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a08a08058007e17e07c17c07c05164e14e04e04e04e04e02362012001c21a11a01a01811801230e20e00e0026001000 0x16115cb00aa57c4b2bc0315d0140189a00c492ec4b574256ad11ed608eae446d70235b70af5ac56ad42ad65152b20a758c52ac428d5c142ad89f5684f6b225d5812d2d00ed5c066ac02a070117781a4f117a548bafe34daa1a4d4cd162e6829f24da9124d449158e4824314da80a4d3c514c42834b05aa502ccd015a540a334046a4822c380e9dc06c3c0249782250c0d25a0a8f6044700204480f1d0060de04c9100e50c13a440851203ea10192ec0a92204c7b028 12 4095 5 31 11 2047 21 2097151
def cc_14_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8140a70cc1981300cd18028450090920202400708e018230060082100200400801000100000000000000000 0xbfa40bf1400193c0193ccbb5ecb35ac8b56c8352c7b4ec734ac4b46c4342c325ec2a52bda3eaca3dc195ec0952c014abe946be13ead93dbe12ebd929b9122b8121bd03d2483913835bc831bba34b7924ba95cb993cb893cb7948b693cb612cb494cb4144b3818b3014 11 2047 5 31 10 1023 20 1048575
def cc_14_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c1382704e09c07e0f01c1304600c01803004108010020040080100200210308600821002002104000400000 0x6ac97b544a5a924ad412369c8fb4c47b7b235ac11969457b482b5a3156d10a968453b402959f146cf0a16744daf626b9c12eac096970077360339a01506808e605130e46984124ca9ae650d43260b992050c6a2c631143160998a040bf89261c923084918213c 11 2047 5 31 11 2047 21 2097151
def cc_14_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xb03586b0560a4548290520a414829052090b202214218410809c1011c2304600a11022003084104200400000 0xc2124b6a50de028dd824db25cdaa54bf924da028d9824d8934c1124cc15ce0b5ee0352dfa5edf25adea56dd252dca4edc24adba46d9242ce23ead23dd815ad7956d393ad3139be136ad131be126ce9251682dd7029d682523821ba944b6124af924b9924b8934c3934b6150b792caf938 11 2047 5 31 10 1023 20 1048575
def cc_14_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xe83c8780f00e01062003e17c0f05e03c0780f01e0344680d0190b20602c01803005c2b81700740c010410801 0x77cd40064980314cf3a2f79916bca8ade4452ee1a771cd37c649bb8249c4922f88907c02b5de156ee8a772c537ba27ddc139eb8997544c7502557d126ed8269341246208bda041ec0a6758533a6279d2134e880c7400539a25803144018927289378c495d7246ea922f5057b9e2b5ce156e60a972c53b9429bc913ecf09d7204dab8265c712ee30969780778a033c401507808f08522da46998144 11 2047 5 31 11 2047 21 2097151
def cc_14_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0540270cc1943282504628c118230422841006004008010008c100200400800841002003086004408000800 0xff934e6924ec134eb144e6948fc93cfc134fa818fa014af928ff25afea56fe24efda4dee245e3242d4a3ac0236fd15efb95afb156f9952f9146ee145f893ed013af8136b1932f792ee312d3001df7019f68150a811f5a48f5244f4848f4044ef934bf134bf924f0924 11 2047 5 31 10 1023 20 1048575
def cc_14_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xa01a00a007187006e16e06c16c06a16a06a06816806426406026005e12f82e02e02e02a22a0281280280280280014000 0x315c87917a1045d88cd7607359794d5622351884975be2596449562025187c57a1615d87c53a1e14986450a171417f44e9de1366bc4b974122874174530590f81561c0518685721815c00c5516c1285b44f18713483c8d0031241045421525d83896a1925685c955aa23a6048da1615e8545761414e7cc52a1314673050a1213e6884ea111365944ca1012e8384b54c0594c01446201d8340660c01505c046090388200d1df134828d7a0735a818d5a053527bcd39ca34d63c8f60423980c8d5b22317f0529fb149774519ca1417744d9f21350dc0f6020398040d44b031 12 4095 5 31 11 2047 22 4194303
def cc_14_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xd2069024c124092048064012009003259804bc15e02e05700b805a0ad01506a02500280110c88044021041bc0c00408104080001 0x25734d954d2a6d3469acd166a25e9a49766825c98896a612569809565f25496494a5824e95c9365623e9548f5b212d9484aa511299404a24d1269304964b124570484bf02d9180aa450299100a23f0268f80963d0241c40858412489d17a1545d79cd363b3498e8d160534165c936392498e0915ba2418d056a3315987c55a1515187c51a321456ac4a98312610c136370498d81144f0418685122a124860551cd13861c4d16f1306c44b1771205b44f20f12c8a853a0f1427fc4e9e11366c44ba291220f05623425e8cc9761e255838949fe24a780919b023e5d88ca321568785563114e7dc52a3014673c50a2f13e8b84f62d13c6904ea2c1368ac4d6281345ac4ca2712e8384b54d0594c41446601d89806625015064045df1346605100335c 13 8191 6 63 11 2047 22 4194303
def cc_14_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xd8d8d8d8d8b5b0a9a8a1a0a07d78787878555050505050502d28282828282805 0x4bc9725d2512e12496c144b40900348801a349512e4a69517f249240289041249e5724e2a8af92c91c0c4800524a4b924a549209448e4908c0492195c908aa0e44b24103120014 8 255 3 7 10 1023 21 2097151
def cc_14_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xae9582b0560ac1392704e09c130650ca094128250234440805001e13c0514a0140280500a014014a28002800 0x29034ea3cd3674345954d0a8c25ea2496a88256a1494a842469d09168323e9548f5b812da084a68112558c484c502da000a67f0251e00867d1489f05127b0489e81100324c00c9327945e9e116a774569d914a7434e958d367524e9609367523e9d08e66d2329ac8c67314d680525891459c85067104d2ac124950459c01066e24c9b0932672549504a24f1249280a24302499c952661289944926402898c0925e25c94c4a24e1249240a242024 11 2047 5 31 11 2047 22 4194303
def cc_14_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0130a604c09052024048088510220440880750d0981300600a1140280408801002003086000600000000000 0xa7c2453c1129c0714d834a609c52e4d29d6bd4d35aa65ab52cd4a8369d2bb4da412551e9267548d2ba419d51b5088d58f27b4a939a509ab3c4c49b07b49839a481a9520c66e46936244a38a451a5128b25145124a1c1450c0925e4b933a5457c942fe4907205046024 11 2047 5 31 10 1023 21 2097151
def cc_14_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x8407e37e07c17a17817807807807804d64c04a14a04814424214204203e23e03a238138036136036034134034001a000 0x99cd52bf138af84d26745000cd700325cae517aab45db00d769a3599dcd56bd351af0d36bb345ae897aaf25dae893ab9249ac890ab0241ae0575a4159644556b7151ad8174b1059274156b5051acc972b125c5bc5219814400c9516c12861049003234aa84d16d13c23c0907b12cab8d76a935aac8d5ab0355abc97aae25dab493a8524aab091a59242aac8faa923d7004f5851356e84b6a8129a9c4956512131c0b6a602aa940a6a4028a8c09aa2025a840907a021 12 4095 5 31 11 2047 22 4194303
def cc_14_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e08e08e08838808618227e27c17c07c07c07c045c4023e13e03e03e03a2381380380342340340302300300018000000 0x25e35cb740e2dc034660511c223c61c4d1c212d8a44956f34cb2d17aae45db7cd76de3559e4d36db349b68d1696341b4096acf259ae895aae251ae891ace24565c536d914ab60526d7148b5851ad5145b50511a21417044b58612527c136d3049b48114ad041acc912c5124ac49507b02823c09184124aa84f16c12cb1493aaa242b40d7acf35dae4d56a9352b3895ab9255b3493a8924ab3091a62242b2c8faa923d6f84b6ca12ab244a6c8128b1c49ac6125b104916b1213240b6c3029b080947d021 12 4095 5 31 11 2047 22 4194303
def cc_14_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x8218018008008007a37a07a07a07a04f64e04c14c04a14624414024003c23c03c03a13a03a038138038036136003a001 0xcd700335c99c952fb028be8092fd45ebb5176fe35ebbcd76fe34ebf4d26f2342bc0d06fc25da2496677255be4946de24daec916f815d7dc565e5155bdc546f605d424164f8055bd4146f335cbc4d70e00483fc110033543740e0ef03400cd12ec04477c4d1cd23c378132ee45dbad16af2456bc1156ef35ebb8d76ed34ebacd369623dba88e6e92359648c60513dba04eae7139b984e2e5136b904d6e31347304c51d04d3d01151703db880e6e10353580c65e454 12 4095 5 31 11 2047 22 4194303
def cc_14_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e08e08838808808808618227e27c17c07c045c4023e13e03a23a03a03a03a0381380380342340340302018 0x25e25cc6c4a31a1243fc1111f14c3d81111f03d5080d4e034cc2d17aee45dc38d6b0d359bf8d5aee351bf8d1b0c345b7c976bc2559e493719249c609168524179c53717149c58515f31413f81371504ac5012713048c4811b11045c40111070414780f4f5035bccd1301034bc4d51cd13877c4d0ef034bb0930dd23cc04d3aec342c3917b0d45dbf5156eb452c30d5afd355c2cd3aeb34da688f70a239c248d66223181c4f708139c1c4d5cf13146c0f70603ac140e704038c0c0db02035c000d0dc031 12 4095 5 31 11 2047 22 4194303
def cur_14 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_14_24 (Nat.sub p 768)) (cc_14_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_14_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_14_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_14_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_14_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_14_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_14_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_14_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_14_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_14_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_14_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_14_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_14_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_14_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_14_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_14_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_14_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_14_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_14_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_14_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_14_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_14_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_14_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_14_0 p) (Nat.blt p 32)
def f_14 : Nat → Nat × Nat := unpackForestF 0xc68946344931049388245c40a4e205171009588049c402462011b1008b88044005a7e0117b008bb80356c01a76008e70046b80139c009ae000eb0007380038c001b6000d70169d80034005a5dead3af56937aa5dbe8145f4092f54a37a95dbd4a8dea176f50a200b47bcdae5c315af16b970c55b85af5c2d76e169d76044b85a6dc28e6e146b7093ab849cdc24e2e126d70935b849a5c20e6e106a00b43b49aeda4d56dc0716e034b49a4da4d16d229569149b48a45a451ad228b69144b4824da41140149f6135eb09aed8495ac249d61246b091f5844aac225361128b0893584496c549d61124b0814d84094014975ab5daf89c57c4d2b56a35ab4dad5a2d6a93ab54935a95dad4a8d6a176b50a200a47acd2e542d5ab14b950b55a852f542976a149d50a46a851f5544d2a147b50929a8492d420aaa105350828a8413542096a104800a43a782453c112926bd4d838a6c1a524d6a926ad4b938a5c9a524d4a9227349135a481cd240d40147f3fb4e9fda6d1a5228d2893fa5ea28945144927f4b53fa56a181450c0927f4a53fa469fd1f4fe4a67f24b3f8299fc128028ee7a2913d1449e8244f4112708bd3845a9c22b4e114a7047d382399c0a6ce05067009b380410051bcdc9323d68d3624c8f5a2c7a97a3d4bb1ea5c98d2a4c64a2632493182898c1247a96a3d4ad1ea558f52a4b49725a2512d124968144b40923d4a51ea4e8f526c7a8fa3d47b29a5c94d2a47a4aa3d2531e928938ae49c5523d24d1e9258f49248e972474a92392891c9247a0aa3d0531e828900ae48055240031200148f41347a0963d04800a338d9a4c6cd16364931b2458d824c6c1140129f12a5e8952ec4a55a2529d129468949f44a4f625279129368949ac5253a29245129348949744a0662502a0094b871aec38d461c4bb0e251870a74385261c0bb0e051004a3c345720c4ad0c15c8312ac1857a0c2bb0614e830a34184fa0c26d0612e83d1a4184b60c03306015004a1c02d7a0807104034805ad402d5a016a500a398051ac020e60106a0093f7fc9a3da969ed4acf6a4e7b526bda579f8278fc1347b4ad3da559f4030fa0147b4a93da519ed27cf69367b4973da065ed02a0093b7a1243d0911e8090f404476a2f3b5169da8aced45276926bb4905e1248ed15a77da83b4559da27ced13976826bb41040126eec14c711233ac531c448ae215e7409e3a04d1d0030e8014710ad388559cd258e2152710a7388535c427ce2136710973884b5c4032e201500499b84521ad6bcd6b526b52f35a969ad4acdd8286ec1235a949ad49cd6a4a6b523366971b34a8d98286cc1235a909b1268d695a6b4ab35a0a5ad04a0092f6692f3349499a494cd2466691f3348f59a2bccd15a668ab3345499a29ccd14a668a33345099a26ccd12e6680cb3405401256cc1445e5af2f2d69926b8c93506482e324141796acbcb525e5a72f2d298a8b0c5450628263141017968cbcb4261d242f2979794a4c22485e4af3044f1792a4bc94a5f9202fc5017928cbc92e5e494af20f579062009275dd1a2ac969752b8ab2565cc9e2ac8d971278ab2355bca42ac5796c278b612c558ad2ac55966298b31445980c2cc051562a4ab14e558a52ac5195d2b8ae954574962ba0615d028ab1425589f2ac4f55625cab12d5580caac05401246a7b4953da2a9e9254f48aa794953ca280213d3c4b29e2514f0af2785753c0ac9e04e4f026a781313c08c9e045508272840c93c0889e03e4f01b2780b93c04c9e01e00425a66d75336a299a5d4cd28a66575332a29984e4cc2480211d214b290a514bc2e2425592d0b8909554842f2421752109c908464841f2420d92105c908264840f2445112103a0084347c24221179108a48835e441ad220d59182708c134441a92208e51046a881394409aa24111100b4880560041fa02579012a48094e404a6a02179010b480856404292021190107c80836404172020990103c0083b3fc221d5178ea8b47ca5c3e5281f2570f92a0754563aa291ecd20ea6bc753523a9269d4904ea29a751413bda41d4178ed098750523a81f1d40e40106e74144338ad1cc170ce2ac7204c338a31c4130ce28a700483382f1ba130dd0386705a3382b1ae0f0d70686b82c35c1219c148ce09c6704d3381f19c0d8ce05c670263380f19c074010665ea5e32894194490bd4b45ea562f52917a938bd4945ea463012e180950c0250601242f52117a4a4bd24a0082f2ec2214a568a52ac5294a294a314a4f8a527a5285e2c826164110a50b4528562b81615c090a50a45284e2942514a118a5084528362941714a098a503c0082b281a4140d10a029050144221af110d68886ac44352221a7110d28968b04b450258a612c5008868c443422209e9104c4910884405a23d281101588809445a4022d181101188805c440290041390c0f06b26c4203c1ac9a8d61787e0983f0441f8160fc0906b0b4358561ec0e0d61486b09c3584a1ac230e4170720a83902c1c8120e40706b0843583e1ac1e8d60b86b04c3581e1ac0e80208c5a2bc3393c19c9a0b45685a2ac3194c18ca20b45485a29c2d14a168a30b45085a27c2d13a1689b0b44c80103e2292e1149688a178540982a0441142d08a15850078280341142908a13845094228461142108a0f845074228361141908a0984503c0081b0912f04896841278122590912c048958244a41e13c09128848940386b81c35409127048928328b0194500c9260649002448c122420b92e05c9502447c1223a0a1ac050d4028690143400911b0488c82403c120190040b8440b00224c1002c008928041781a0980d0440681e0340d0020b4010560082900413802094010460402e0201501007808034008210040f802074010360202e0101500809804044008190040b80205a0101e00c0a004074010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 796 bds_14 (dagTraceF m_14 s_14 7 f_14) (cur_14 0) s_14 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_0 : treeBlockF 0 32 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_1 : treeBlockF 32 64 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_2 : treeBlockF 64 96 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_3 : treeBlockF 96 128 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_4 : treeBlockF 128 160 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_5 : treeBlockF 160 192 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_6 : treeBlockF 192 224 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_7 : treeBlockF 224 256 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_8 : treeBlockF 256 288 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_9 : treeBlockF 288 320 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_10 : treeBlockF 320 352 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_11 : treeBlockF 352 384 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_12 : treeBlockF 384 416 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_13 : treeBlockF 416 448 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_14 : treeBlockF 448 480 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_15 : treeBlockF 480 512 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_16 : treeBlockF 512 544 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_17 : treeBlockF 544 576 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_18 : treeBlockF 576 608 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_19 : treeBlockF 608 640 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_20 : treeBlockF 640 672 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_21 : treeBlockF 672 704 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_22 : treeBlockF 704 736 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_23 : treeBlockF 736 768 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_24 : treeBlockF 768 796 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) = true := by decide +kernel
theorem nj_14_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_14_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_14_1 h1 h2)
theorem nj_14_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) i = true := block_join nj_14_1 (fun _ h1 h2 => treeBlockF_at nb_14_2 h1 h2)
theorem nj_14_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) i = true := block_join nj_14_2 (fun _ h1 h2 => treeBlockF_at nb_14_3 h1 h2)
theorem nj_14_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) i = true := block_join nj_14_3 (fun _ h1 h2 => treeBlockF_at nb_14_4 h1 h2)
theorem nj_14_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) i = true := block_join nj_14_4 (fun _ h1 h2 => treeBlockF_at nb_14_5 h1 h2)
theorem nj_14_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) i = true := block_join nj_14_5 (fun _ h1 h2 => treeBlockF_at nb_14_6 h1 h2)
theorem nj_14_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) i = true := block_join nj_14_6 (fun _ h1 h2 => treeBlockF_at nb_14_7 h1 h2)
theorem nj_14_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) i = true := block_join nj_14_7 (fun _ h1 h2 => treeBlockF_at nb_14_8 h1 h2)
theorem nj_14_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) i = true := block_join nj_14_8 (fun _ h1 h2 => treeBlockF_at nb_14_9 h1 h2)
theorem nj_14_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) i = true := block_join nj_14_9 (fun _ h1 h2 => treeBlockF_at nb_14_10 h1 h2)
theorem nj_14_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) i = true := block_join nj_14_10 (fun _ h1 h2 => treeBlockF_at nb_14_11 h1 h2)
theorem nj_14_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) i = true := block_join nj_14_11 (fun _ h1 h2 => treeBlockF_at nb_14_12 h1 h2)
theorem nj_14_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) i = true := block_join nj_14_12 (fun _ h1 h2 => treeBlockF_at nb_14_13 h1 h2)
theorem nj_14_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) i = true := block_join nj_14_13 (fun _ h1 h2 => treeBlockF_at nb_14_14 h1 h2)
theorem nj_14_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) i = true := block_join nj_14_14 (fun _ h1 h2 => treeBlockF_at nb_14_15 h1 h2)
theorem nj_14_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) i = true := block_join nj_14_15 (fun _ h1 h2 => treeBlockF_at nb_14_16 h1 h2)
theorem nj_14_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) i = true := block_join nj_14_16 (fun _ h1 h2 => treeBlockF_at nb_14_17 h1 h2)
theorem nj_14_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) i = true := block_join nj_14_17 (fun _ h1 h2 => treeBlockF_at nb_14_18 h1 h2)
theorem nj_14_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) i = true := block_join nj_14_18 (fun _ h1 h2 => treeBlockF_at nb_14_19 h1 h2)
theorem nj_14_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) i = true := block_join nj_14_19 (fun _ h1 h2 => treeBlockF_at nb_14_20 h1 h2)
theorem nj_14_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) i = true := block_join nj_14_20 (fun _ h1 h2 => treeBlockF_at nb_14_21 h1 h2)
theorem nj_14_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) i = true := block_join nj_14_21 (fun _ h1 h2 => treeBlockF_at nb_14_22 h1 h2)
theorem nj_14_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) i = true := block_join nj_14_22 (fun _ h1 h2 => treeBlockF_at nb_14_23 h1 h2)
theorem nj_14_24 : ∀ i, 0 ≤ i → i < 796 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) i = true := block_join nj_14_23 (fun _ h1 h2 => treeBlockF_at nb_14_24 h1 h2)
theorem nc_14 : ∀ i, 0 ≤ i → i < 796 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 796 (dagTraceF m_14 s_14 7 f_14) cur_14) i = true := nj_14_24
theorem lb_14 : LowerBin m_14 s_14 g_14 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0x5a5a5a5a5a5a5a5a
def s_15 : List Nat := [0xa0a0a0a0a0a0a0a, 0x1212121212121212, 0x5a005a005a005a, 0x5a5a00005a5a, 0x5a5a5a5a]
def g_15 : Nat := 0x101a101a125a5a5a
def ep_15 : Nat := 0x2404a400000000000004800000a000a00480000000000000000000010101010120000000000000000000000
theorem epk_15 : ep_15 = edgePack 0x5a5a5a5a5a5a5a5a g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_15 : KnownBin bds_15 := by intro b hb; simp [bds_15] at hb
theorem sub_15 : ∀ b ∈ bds_15, 0x5a5a5a5a5a5a5a5a &&& b.1 = b.1 := by intro b hb; simp [bds_15] at hb
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_15] at hb
def cc_15_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xae15702b81542aa051128814409e14f026853409614b02485240920470a3811c08e047023810c4860430208504082031400e0001 0xe8440b0483a11070120a83c13068220b028120c02d1704a2a11024120984408048221103812078440e0481613028220483c080680c0b414129093d1f26a3c1346c250d0461908a2c110501e890351005a1a0a83013038250404806078080eed34fd9697b0d1f55a1e924fcf4979891f1521e223fc1477808dee519dc14fb72976652ac8a3d5146a82874e4fe909dd1937a02673e4be7895cc92a9824f1c49a3091c404f850970211de821ba03f6507ac60ed741ba80354e066940bd1815a0027390467007cd40d958192a02e4604c04088001f 13 8191 6 63 10 1023 19 524287
def cc_15_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9826098260982067c5f07c1c36c5a1681a0681a0681a0608ea344d0340d0340d034067180330c003 0xfc5cf854f44cf044ec2ce824b12c0920dc4cd8448034883c74443824d13dcd35c84ac446c03dbc35b82ab426b01e081d0d2c0928a45ca0549c4c9844943c90346044883418245c44803c1424 10 1023 4 15 9 511 16 65535
def cc_15_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa06358c2308c2308861184210806007c5f047910405004010034cd0340d0214801c4521404101000 0x2f944c49330a40c0532f140a20f2c814b0102a94484052e23eb68cad14aae51ab13ea84ca992aa449a883e9e0f6482a8209998193e046784c9a4d261289649249449013238445c0a068201c4907120840d210148a4f22130864920844 10 1023 4 15 10 1023 18 262143
def cc_15_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8020080200699a0681a06459051540501404c530485204812044501401003c41e040010000000000 0x80098fe111f81e3e8347c058f6091dc923cb5c786a8ec4e1d49a2884467068de491ac1a3502067068e6d35c9a2b894a7028cdc4e9b49b3612a6924cd01299823288366406a680648408b2044 10 1023 4 15 10 1023 19 524287
def cc_15_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xac6b0ac2b0ac238886208821184210806007c5c3431003c4f03c0f030cc0300751c0611080400000 0x914693a52a70a34d9269124ad80f54c1acd0190d023224a25820498146b058d44f2402207024974952a91a509f491329125d1a4b5a41ea90352e0531e085340ea18158d2591655228a444944682990e1321822190281b0403a51075a03382c842b90654208a23303c 10 1023 4 15 10 1023 19 524287
def cc_15_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa82a0a82a0a46278460180200801885c5705c16158160545231b06014450140500c8300c03004801 0x24c125fa5cbe4a9244d2f4945e124bb05174092d8a258a54b628d6251674955a9267107ab40d6d00c8d811b1291600d164122c1341d08958092c5a754b4daf47b5c8d6b4a6ca94532093561062c1ec10357005aae096a4965313ca52694457284aa4d924 10 1023 4 15 10 1023 19 524287
def cc_15_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0e0e0d9a7a09998988a88887a78786a68684c4848484848481e111010020000 0xb0089c09237d2257954de291ba51370246d844ae289ae4e3589a6a148d3289a24a340926735ccd6a13a56254aa65a4cca489924a3209263828c6049284930c9461124 8 255 3 7 10 1023 19 524287
def cc_15_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_15 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_15_7 (Nat.sub p 224)) (cc_15_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_15_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_15_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_15_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_15_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_15_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_15_0 p) (Nat.blt p 32)
def f_15 : Nat → Nat × Nat := unpackForestF 0x36e48db9136d48db5136c48db110074f01d2c0747d64e3593401d0f4d48d3510064fd04a341240192f375ccdd400647c69331a44c64a31924c60a318240190c063fc24a30924018ec0637ba972ea54ba4a2e924ba0a2e824018cc054f0152ed146b449ad019015280547abd3ac034ab8f6ae35ab536b024ab1040546a94b00543014fe953ca54d0053b014de855ca15500533014bc052b9a52a69469a49a6819014a805278f92a58408f91a3d3e930523d328f4ba40448f08405268d4b0052389552254889510044f8613218440112e095c8254209440111dec4c7b111ec3c7b0d1ec2c7b090044375d71d75477491d538754d0043f66d359b456652999466f491993a664d9992a6b0d1a82066499984a670d19846010f59044010ed7a4c5e901794c5f5117940010dd463e518c9454a59051604051519453e555114532514a94526510f804354f13004334b4d12d284b490042f475111c4c47110042b414f105304149108144111004273a170e8543a130e8443a0b0e8240108c041f36130d8440106cb13d2c4d4b04a2c118b03d2c0d4b02a2c098b01e010640417241709054241309044240f090340104c8834024f4803c024d4084d1c1107024021280846021145c2d17094084415110083d13110083511110082d0e1103824020a80826081302044080f0203402094142d05094082402078081d01044001f 8 10
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 225 bds_15 (dagTraceF m_15 s_15 6 f_15) (cur_15 0) s_15 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_0 : treeBlockF 0 32 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 225 (dagTraceF m_15 s_15 6 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_1 : treeBlockF 32 64 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 225 (dagTraceF m_15 s_15 6 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_2 : treeBlockF 64 96 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 225 (dagTraceF m_15 s_15 6 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_3 : treeBlockF 96 128 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 225 (dagTraceF m_15 s_15 6 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_4 : treeBlockF 128 160 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 225 (dagTraceF m_15 s_15 6 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_5 : treeBlockF 160 192 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 225 (dagTraceF m_15 s_15 6 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_6 : treeBlockF 192 224 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 225 (dagTraceF m_15 s_15 6 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_7 : treeBlockF 224 225 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 225 (dagTraceF m_15 s_15 6 f_15) cur_15) = true := by decide +kernel
theorem nj_15_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 225 (dagTraceF m_15 s_15 6 f_15) cur_15) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_15_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_15_1 h1 h2)
theorem nj_15_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 225 (dagTraceF m_15 s_15 6 f_15) cur_15) i = true := block_join nj_15_1 (fun _ h1 h2 => treeBlockF_at nb_15_2 h1 h2)
theorem nj_15_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 225 (dagTraceF m_15 s_15 6 f_15) cur_15) i = true := block_join nj_15_2 (fun _ h1 h2 => treeBlockF_at nb_15_3 h1 h2)
theorem nj_15_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 225 (dagTraceF m_15 s_15 6 f_15) cur_15) i = true := block_join nj_15_3 (fun _ h1 h2 => treeBlockF_at nb_15_4 h1 h2)
theorem nj_15_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 225 (dagTraceF m_15 s_15 6 f_15) cur_15) i = true := block_join nj_15_4 (fun _ h1 h2 => treeBlockF_at nb_15_5 h1 h2)
theorem nj_15_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 225 (dagTraceF m_15 s_15 6 f_15) cur_15) i = true := block_join nj_15_5 (fun _ h1 h2 => treeBlockF_at nb_15_6 h1 h2)
theorem nj_15_7 : ∀ i, 0 ≤ i → i < 225 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 225 (dagTraceF m_15 s_15 6 f_15) cur_15) i = true := block_join nj_15_6 (fun _ h1 h2 => treeBlockF_at nb_15_7 h1 h2)
theorem nc_15 : ∀ i, 0 ≤ i → i < 225 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 225 (dagTraceF m_15 s_15 6 f_15) cur_15) i = true := nj_15_7
theorem lb_15 : LowerBin m_15 s_15 g_15 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0x55aa55aa55aa55aa
def s_16 : List Nat := [0xaa00aa00aa00aa, 0x1122112211221122, 0x50a050a050a050a, 0x55aa000055aa, 0x55aa55aa]
def g_16 : Nat := 0x110a152a110a552a
def ep_16 : Nat := 0x400000000420000044200000000000000000000a0408000a000811001020110000200000000000000000
theorem epk_16 : ep_16 = edgePack 0x55aa55aa55aa55aa g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_16 : KnownBin bds_16 := by intro b hb; simp [bds_16] at hb
theorem sub_16 : ∀ b ∈ bds_16, 0x55aa55aa55aa55aa &&& b.1 = b.1 := by intro b hb; simp [bds_16] at hb
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_16] at hb
def cc_16_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00d0028013c19e04e06683340980cc026013009413f2df80f817a0bc05e00f007803c01e00f007413a01d00e4172031200e0001 0xf8241c0480809010120ba38142522648478250e8461b074340d864168c02a1604c2a09448120801e0203a200700c160112c080880e0d010120604a0b08c140e8241b0302a0504c06078080ede34fb969770d1ec5a1d524fa54974891e8521cf23f9b477348de4d19c814f8f2971851e14a1c113f81276fc4dddc99b912f71256d849da491b404f67096c21298023ad04658086ae0fd581da783a4e06e880d90819a082f3e0565e0a8b81393026230464007c440f0781b0e02e1a04c04090001f 13 8191 6 63 10 1023 19 524287
def cc_16_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x94e4188a2084610805f17c1f07c1f0749d0704fd384e0380e0380d1340d016050104310c03000c00 0x504d2004c7e111a034660d0202c760d128344a0d1a01d6605420247a4b5e12574129c846700f5b83a6c0d9a835640d1882650095801e0c0494028540c16a4a589195a3a528d9412e484b4c0294e085283448071113c424d01020 10 1023 4 15 10 1023 18 262143
def cc_16_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x9826094650761d0705b1685a0681a0681a0645184050040100388e0344c1300c00a8200440100000 0xba8d2fb4eb2d36f24d94916e14d58514f049b6106c81ca60d24944a2092a84aa811a9836920d5b82aa409a801e1404a48389853258404a8d1293c9ad2a5346928fa1a3d904f549358e4a63121360e62831860718824 10 1023 4 15 10 1023 18 262143
def cc_16_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x84a108421084210841b66c1b06c1b059542501404c530394e0380c22c4a1280a0280a02441800400 0x100131fc203e95c7c2a8f64f1e89a3c81878028ec971d52a1e83874050e6090600e0301004248e0d21bda03703c6d060780a1ac0c3501466088be5518c12330465f08aaa0e9941b1d02a6404cc407830092f848 10 1023 4 15 10 1023 19 524287
def cc_16_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xeae1e0cbbab8b8b8b8b8b8878080726260605250505050505026202012020000 0x1400e27c1a12834470893a0a270121b8482908932972612a4b928962488c11254144a0249209122110780e060108e0b91a1422ca64514489279104d21c0c4301484071060d06c0e05010 8 255 3 7 10 1023 19 524287
def cc_16_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0d0c2c0c0b2a2a0a0a0a0a0a076707070707070464040404024121010020000 0x2f8245e844bb071740d1542c25054b74716c8d2d49c5a134b3071640d2c1a457b44ae2915a512b02455844a9251504929c14530243a0b0581528c1451024 8 255 3 7 10 1023 19 524287
def cur_16 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_16_5 (Nat.sub p 160)) (cc_16_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_16_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_16_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_16_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_16_0 p) (Nat.blt p 32)
def f_16 : Nat → Nat × Nat := unpackForestF 0x2f448bd110074fba0e2e83401d2c0747b28e2ca34b24e2c934b20e2c83401d0eaf48abd12ad48ab512ac48ab110064fa64a29924a60a298240192c0647a20a288240190e7c389f0d0063f9c0a27024018ec0637949725254944a25124940a25024018ce444891110054f0152e345c8d1400547865321944864f219348606218140150e0c38830d0053f014edfc4c7f100053778571e154784f1e13478061e014014cdce5c73951cc2873090052f014adb7486dd01b43c6d0c005276a061a8140148c044f0112d8846620d9882663091881e0112804475bd396e4d5d8d16d4d5b1040446590700443010fc043b501294046500d9402651091401e010e8043745d292d4c4b1011746458f9153d454a51521450c40436430700433010bcfc4c3f110042b304b4c1253b0d0c04a30118c03d300e8c036300d4cc1d33054c03430098c01e010a80427279289e46278e8a830278d89d2e270840426250d0901c0108c853c214d0041f1f090484a121187024120e84836120b4482a178e04826120944d2913484482401078401c0106c04170104c084a02118083a020d81c44070d0082a02098102402078081d01048001f 8 10
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 191 bds_16 (dagTraceF m_16 s_16 6 f_16) (cur_16 0) s_16 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_0 : treeBlockF 0 32 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 191 (dagTraceF m_16 s_16 6 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_1 : treeBlockF 32 64 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 191 (dagTraceF m_16 s_16 6 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_2 : treeBlockF 64 96 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 191 (dagTraceF m_16 s_16 6 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_3 : treeBlockF 96 128 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 191 (dagTraceF m_16 s_16 6 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_4 : treeBlockF 128 160 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 191 (dagTraceF m_16 s_16 6 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_5 : treeBlockF 160 191 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 191 (dagTraceF m_16 s_16 6 f_16) cur_16) = true := by decide +kernel
theorem nj_16_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 191 (dagTraceF m_16 s_16 6 f_16) cur_16) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_16_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_16_1 h1 h2)
theorem nj_16_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 191 (dagTraceF m_16 s_16 6 f_16) cur_16) i = true := block_join nj_16_1 (fun _ h1 h2 => treeBlockF_at nb_16_2 h1 h2)
theorem nj_16_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 191 (dagTraceF m_16 s_16 6 f_16) cur_16) i = true := block_join nj_16_2 (fun _ h1 h2 => treeBlockF_at nb_16_3 h1 h2)
theorem nj_16_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 191 (dagTraceF m_16 s_16 6 f_16) cur_16) i = true := block_join nj_16_3 (fun _ h1 h2 => treeBlockF_at nb_16_4 h1 h2)
theorem nj_16_5 : ∀ i, 0 ≤ i → i < 191 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 191 (dagTraceF m_16 s_16 6 f_16) cur_16) i = true := block_join nj_16_4 (fun _ h1 h2 => treeBlockF_at nb_16_5 h1 h2)
theorem nc_16 : ∀ i, 0 ≤ i → i < 191 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 191 (dagTraceF m_16 s_16 6 f_16) cur_16) i = true := nj_16_5
theorem lb_16 : LowerBin m_16 s_16 g_16 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0x5555aaaa5555aaaa
def s_17 : List Nat := [0xaaaa0000aaaa, 0x1111222211112222, 0x5050a0a05050a0a, 0x5500aa005500aa, 0x5555aaaa]
def g_17 : Nat := 0x1115002a11550a2a
def ep_17 : Nat := 0x400a0000000000000000000004002a004400200004000800000a0811100020110000200000000000000000
theorem epk_17 : ep_17 = edgePack 0x5555aaaa5555aaaa g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_17 : KnownBin bds_17 := by intro b hb; simp [bds_17] at hb
theorem sub_17 : ∀ b ∈ bds_17, 0x5555aaaa5555aaaa &&& b.1 = b.1 := by intro b hb; simp [bds_17] at hb
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_17] at hb
def cc_17_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb205806c015c1ae05702b815c0ae05312981481a405202805400a005002687340980cc025832c0960490a4812408e129780d0001 0xf0380380700c85c0301500b83c02c0d00a1280241700885401ed200734001a0c00581c0060900384c00c110021440060501e25e0769481ca3a06e8d81b15a0685581994a0625181713e05a4c80412d0044a8159260524941285e0441681005603e1480e84e0361280d04602a1080983e0200e8060360140c80482e0100b40281e0040761a34f850d2e0c347812d0dff24f7d692df024776a90dd323f7228edbb23767c8cd8b14f61452d7b1475ce50d6a13f5604ed4f1374ee4cd3112f4624acfe1273a048ce284f36e12cd204732a10cc203f2de0ecae03727a0cc8c82f2040ac6b82716a08c4c81f0c806c1f81700204c0001f 13 8191 6 63 10 1023 22 4194303
def cc_17_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa952749910a03d72e1ab160b562c4c8501d3864c18303c60c0c10080 0x1f244f4a242093a4b8a024e09e4c05352b8f014c82660492f0486814b016540b286913b449824480f230690950 7 127 2 3 10 1023 17 131071
def cc_17_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4b48290501a0140270cc198130241480901186304608c118201be17c0f05e03a1740e05c0380684c8580818 0xc6d231344c29230244be112e15cb20d25014ac932aa40a44927b489cd02683c860525138900b2302c88d021930060b0182cbc97aea5ab695ad252b093aba4aa891a9a42a28fa823a988da5a32804b8292d9213a38428a0ea1036820b8482d8207a0019560494811 11 2047 5 31 10 1023 18 262143
def cc_17_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xe41e40d83d02d00d00d00d00d00d00cc1cc0ac8a429c29c09c0903900900900900900804800800020000000000000000 0x18220e04078078fa0c01c260201c75460f44a9e4933c03e77064ec0a9d0133981e040240e130780e291240b050de131b8220681c6b0b8d4151a42634044974bd2c94a511d49a369229d2250a409d471368d25d184b50092811228b0bd1016a1c2b410528109d00135fc263f04a7c08cf6115c822388427007cda0e9b01b338326604c80095940f0101d 12 4095 6 63 10 1023 19 524287
def cc_17_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xe83c87906e2d82e69c0342680d01812c2504909011e130650890920240480710c1180300600c004a08000800 0x9005164264e1244d0488c052d0af5995ab22ad5e54ab8a75694aac28d5250aa09f5193aa226d424c994970412da00b53e15a78254e8469b07d340ca3415460294104c10085040b3301598488b8112552e3d04479088a40f1e022190347d28838051d8a205814750491ed01d0221783c7308858050a8124504c89088b857218264284484079060d0980e03044 11 2047 5 31 10 1023 19 524287
def cc_17_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xc81902d2d62a8350290d20a02860f09c1380700e01822c2504a014028040880100200400800840c208810001 0xc11730054bf0b2f824bd0705128524900c340d0800c14d553b5142ba4f6d93ad14db3d359a4b8b522ce17b345acc15b1852c513b104ac211af042bb0fae83db90b99c2ab80982822b707ad81d5f110852cb1532c144590d12814ab572a954a75729954a553291444d0f0512c430517c5c 11 2047 5 31 9 511 18 262143
def cc_17_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xc4178ae0dc0b4350e9097e2c050490920240388700c1180300600c0180300600c004a0801002000200000000 0x6fa40de461b60936c986e34003279b40500c1e7fb5efe6b5f2d5be1a97bb4ef6695e8d27cda478b46f0685dcd07b1a06c23eb747bd64f68c9ca6135ea263d016b8c2b7004add08db20faec1eec82ed8053a208b3c10c701a4202dac0d30c0a69b40d2079a00f32c2665044c9059900931c0e61840 11 2047 5 31 10 1023 19 524287
def cc_17_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xf87c3e1f0f86d34391c86430380c058a673089441309040a00e27030980a223100800400 0x1fad73f1a87d95cfa2a1ce093d5a67aa4cef699e413388246f044df049de93370267484ae608db80fb4c197102aed04d1e069100b21814e9681ca133949073a50e6461c817389a07083c 9 511 4 15 10 1023 19 524287
def cc_17_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x9689609229208e257c5415405215014e14e04a24814804804234204204204013e13e03e03a238138038005a040040002 0x90a39902318e83e8d8328f82e180228981a6d016791348e8148d924708249e25e9ca5a9c25699a529924e97a4a9724694a4281a3e5d23d2892d9412a939299312892926911258f124509218e04e8d0428903a888396c8365d0316c826830254d81e17012638148b95c5e8146b04c8992469024680348834887b44638485e8386181c77b487ab40058188c15a8b1568a94a8a1468913e8893d6c1355b1324812a229268705e8685a86056858528504e8484a8404683842830366c0358282e3682a82026080228181e5b01d80b4880344 12 4095 5 31 10 1023 20 1048575
def cc_17_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xd42bf9702e05c0a89502a0540a8150205400801001c2342680d01a0340414708e01c0288500a000a00000000 0x60295b45aad22b564d26ae6835615aaa0ab5105367c29552146a80a2c684f9a82649112a2389353417a980b54b056a302951413a8809b4303e8381d5080d9780654102e388155000982a0453f01e9f00ecec4a2742493724c9b1224d44a268248e7024988944c0491e40992d25c9612a4ac4a254248df024290920504f1b402924348919a01340f13803830010 11 2047 5 31 11 2047 21 2097151
def cc_17_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xb035851d201400801001c2342680c09802c2580a094028040880100200400801001082003086004400400000 0x324c018265b117ad68b566456b2a29574d3a7e69b6424d97924bc4916c64836214d568a4950516c228360139af898d7813a8a09b5e03eae81cd480caa00631402a6e813274078620254f044ac1aa3d40d29c0295515ca98265441329e6914e048a501e5240d29005947024018223d4d01860601c018 11 2047 5 31 11 2047 21 2097151
def cc_17_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc5706d0d81b01602b0d60ac158281ce19c13066015c28050081100200400801001082004006104408000800 0x180354bf89a54c0d2a20896e344a700e5d84a2ea248bd028779a4078083068b582456c09a4df8d06fa29d7c14dae8a2cf850a2a274e01364f0970cc48af60bd7a05abc82b5e014aee08d5d045ba01f4240eae606cc4032b90171f80aae204c1b022b800f4f8076dc6896d044b512e5a4942d02b9671506f812018d10b20680614c 11 2047 5 31 11 2047 21 2097151
def cc_17_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xf83f03e07c0f81f03e07c0f434d280d00a0130a604a19412064046188308600c00800f082e04004200400000 0x185401814cf15dcb15ad1156d0155cf85ecf05dce84ebc04ace046a3042cd83e8583acd03663032cc82e4102acc0260f822cb81ecb01db6844c9938c9134a7b4c7904cc6018039442501403b40b6a5cc305cca35ec8b5ac8356c7b52b834ea234d7ba3dc7239c6a3594a31c5949c51412c13dc4939c413554931c385ac2856be84abe049af046a2041af036bb8358e02e6a8224901a24816b705c77834 11 2047 5 31 10 1023 20 1048575
def cc_17_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xa60a60a03a00a009e19e06ba6816806806616416406405c45c05c05c04c84a14a04a04a046244109e080061060041002 0x6f84a37a248c70281301070c57b842bba5155cb0a961c53aac2851813a7409b2804b86c245c1056d282af0013af4095bf046a60216f00fa1a075bb036668196e80b910055b9026110116e007b2c03b6d04473812084d7362691b03442f8220d40435c475ad2361a81d6b00db0c05d550228b80d390058b82b80335cd391c00c1734a8bd9745ddb1aee44d66cc6abb5351da12ece4965f24abb3251d90af6bc577562b8b31592d8aaea854b522a3a8150d302f67c1774c09da5049d10216801070a07d540328b01538c0993e03c34012d182e6841729e6916e344 12 4095 5 31 11 2047 21 2097151
def cc_17_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e08c18c08c08828428028008008007c27a17a07a047a4224203e23c13c03c03c03c03c03c00d80c0082061022020001 0xc4d3b82b9db15401892758063ac25843014eb09575449816039fb35afd1ab7748f7b2475f8236fb11afd057be22b5f0156f50a97a453bcc295e5146ef8a17784fbba27bda12eec896a84077b0035d7019ea00c74c05ba402bd101405008db8d134e089c404ad382353cd73708bd9e45db61a6f3cd2b9c693cd348e61a372cd17946898f3417f926f249279048b332412f0a6f1c5278c28aaf141e182d7081674c0ad9e051d302370411788691a3044d082a170570422a14e040 12 4095 5 31 11 2047 21 2097151
def cc_17_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xd40d404e24814804804024003c13c03813803803023003003003003003001c51c01c01c0142140140140140140140005 0x115b5e8a9ad44ad5a246a510b4e881a543cd261d6910d34685da142ad061168103a3e7691ec2056a0e2ad0594a824a34104f9de27b0412e81c94bf0489f62430203e80c1ec040f06d072260357fc193fc0c5fd060498190dc08bea4d1f9278ea8187dc9e3ea921f3030f90147bca63dc511ed258f60187ac0a3d0061e7028f215c78caa3c44b1e1030f0014 12 4095 6 63 10 1023 21 2097151
def cc_17_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xf3f0f0f0dbd8d8bcb8a3a0a0a08480807978786a6861595150503b2a1a181803 0x10fa4c81826402102166990e04c86c20432972184a9069488289242c932050990004085126c269160d2550912683d2841ad020c0310524000c9e0064f20669102b400351e0a44d0380201c02a47c13402d22006802683c 8 255 3 7 10 1023 21 2097151
def cc_17_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xe80e80e80e80d84d80d80d80d02c04b82b80b413603403403403403402052002002002002001040c10c00c0003000000 0x23e2b91e9548f00c476052382b91b954859a443ed004d0780683002c0c0860501424130b5a981ab4be96a5d4ad2d24a965234b08fa5747b03a35765194a457a512bb2395c918ad48a55a442ab21954908a947e53a3a2951c9468d8a146a4da0726b1a12e764969280a4390425181d8cc0cc6405410023183488bda245c9122d091160448a5ae450d42270b91305083c9243ed322307111034 12 4095 6 63 10 1023 21 2097151
def cc_17_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x882028020074dd0705b16c1b06c1b04e121481114411040500401004006a14450104400c4300c003 0x25e4912514c9709e3c44925b030fc9247dc9a4acd2255689272588b922494551ed2912a04894c223b65524d46926a34941a549ed1a4e4952624692ca549451a49095240462540c874045db2a8ee15c770ae3c44e24107120034 10 1023 4 15 10 1023 21 2097151
def cc_17_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x9409408e38a28818618604be4a04a04a04a04a04a04a03e63e03e03e03e03a23a03a03a03a0305300300094042021001 0x87cd027e03c9f40c01c0181280500312401c1329d45aa7115a9b349a60d068024d9e892a96246a509169015ea3c5768a15ca2056a87156a1855685154a0c54a8214ea005367f13e8d84ea7c13677c4ca7b12e9e84b58a04d57c114a901d9e4066780150540467324c9c8911f523c83c492710289c00926c04c9ac1026925c9a09520a12499c0a2660249d897a7525a9d095a6f2529b893a6d24a9a891a652428d08f9dd23d9604ea571398204d9dd13182049a351251440b66402998c094670219789524e15c8b8571ed124 12 4095 5 31 11 2047 22 4194303
def cc_17_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xbdac1a86a0a82a090e40886208060080200611615816058160390e0304c0284a0280811084000800 0x2aa45eaa516aa8456a9d14aa134e9ecd36a624d9b49261a245a8c906a214ea08536a213ea844e696132a504c65912a82449aa004d1f812454045a7c10693144a345329a35487c4d299034a5c5329514ca34d5293348a4812291044a245528e34aa34d1a8c04aa2c11a89154a105728415c0780e05903400c51281044 10 1023 5 31 11 2047 22 4194303
def cc_17_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xec2e81e02dc1d42d40d40d40d40cc2ac8a81a80a802a0280280280280280145140140140140140140083041001000000 0x25c1387884a216348a10572891541280518c14c018112b62441d4092b934aae0d1ab7239ad48c65b12a8304998c03d1dc0d41c01cb4d16ad2456b44d26cd341b3093aca24da849167a2429688ea0b236b2457ac415ab0c55ac0152afc51aa1145af84fa3a13aaf44d9e6132af04ba7a12d62c135600452b4076bb01aae8066b4018acc05ab2015ac40501b011abcd12ae248ab4912ac048aac1120a124a940a2a402400c9300314c 12 4095 6 63 11 2047 22 4194303
def cc_17_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc191720640c43883105e2bc16895c281484808f09e0382510909201c4304600c01803002204008010001000 0x526d32e147170234b7c1c5bc0d05906940a4c0791e5960e6810637335eb8dad5c4d5add6a55e34ea01a6c428f6dc4736da3599518d9852aca29351146a00a0d444dabf26a2c03db681d5b20e6d80716b836b581adaa0d0710635c818abcae570062162695b818ad80c0ea0b2d06a967a34b381a56a062972694a944b2c2255ed12c827963934b180c58a052c203160814 11 2047 5 31 10 1023 21 2097151
def cc_17_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x8408408028007c27a17a07a047a460441440421366341340340340340340321320301056040040040002000000000000 0xbf8912fd12800cd72fb13400c572f945ebad1770735db8cd66a8355c18d470534dc10d170325d9d496625255c00946ff249bf0906fa15ebc4576fa14ebe4526f4142bc85065d12a83849af805d2201645b055bdc146f515cbcc57293348abcd11f52488b89102604817c1100315400c49021120bc0976ea25abd095af2255bc457af015dbbc53ac014abb851a83142bb44fa4213abb04d9ea132bac4baea12d2580a43b0212bc076e9019ba00541f011b940e2e4034 12 4095 5 31 11 2047 22 4194303
def cc_17_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xa6053029814c0a604e1660528249324011048414202101080801400200100080014b0a005002020e087003021410a00500106002 0x2634cc748e31c234c6c4e31a1341705303d0106b00f83d032c3517af045dcf4d773c355aa8d373b34ace8d2738348cdcd1b36345cd4d12dd341cd0967322518ac9372f24acb89272d248ca891b29245c949126f241c5056b13159be855af0151be851b121451781372004ac7c1271e048c6411b18045c5c1108204125c0643c011c54912f5144bcc551ed128c5097b1325dbe4956ea25297c8ea10236c4855af9155c4453ac414ac4051a88142c3c4fa4613ac384d9f1132c344baea12d2cc0770c019c2c05422011c2412308044a24d528945076d1520f124c080a30102476c9725e138 13 8191 6 63 11 2047 22 4194303
def cc_17_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe4b42ac29859029008827457407407017006826806805455405405405403c6342340340340148140140140140005000 0x35934dd5cd2b74346dc4d177025edbc9776e25cda096b67256d9895763254d7094b5b24ed649375823ed5c8f6cd149a605066512dd504ab53129d484a34f126d384974d12477c4857e04955c1052902dd200ab47029d180a341026d000973f0242f008684454c9c95339348c98912af344cc49232c244c901231d044ce51528435ca38d3739345a4cd7330238cac8d323038c700d32835477095333244cc4d23303448b891322048c6c111f535ccb08e32b234bec4d321038c680d1dc450ca09232834e930d0b2723dc988d71513abec4d8980190f804724348c8cd1322248c849105f044 12 4095 6 63 11 2047 22 4194303
def cc_17_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c4e21d08843e9f0f1783c19ac86432190a549209008040200ba582c160b0582c0d44404 0x6c497361499b0128d7c926bc0a35d049ad25400d220068d3564b9aaa54828926940a343049a895cd40aa3c44b349031a101487d2059e522cf27309131d312e6969534a251a492437c1268a573442a85e92cd0c0c684050f5480bf8485fc9c9da4c6ce0734c831 9 511 3 7 10 1023 21 2097151
def cc_17_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xf01e03a1740e81d03a06c4734e01b0b60682b8d7024548090120240480900d29a01cc3806080600000000000 0xde0d30f204cde8d2b79346de08e772231e3917b8d45ae2115b87452e18d6b84356e08d3b5834de0c93b5b24de0c8fb82239dd08cb71231e045363a14986851780141dfc13b7e04ddf4131090493c41177c042dec10777040dd493365244d909537324cdc81036d254d584a351124d300a345024db49536c128dac4936a028da40936225cd6893355128d404934b028d1009365030d688f764235b404e69a1316000e558031 11 2047 5 31 11 2047 22 4194303
def cc_17_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xe41c8342e42b0d602c0542a8150271ce0982760e01c0304600c0180300600820e11823004106104408010001 0x1c2a44e809473e4939e051ce8243c826186103624b9b6a5478894414490bd0506f824e64ae73055216491cb02ce54101de923a569dd234de09a2eaed0ba34bdd125ae852b73894b9b48dc1245e691f6ae8f6d12934d9419b496f2e4a79424af312160424ab21052f05bc9829e481298808790091c7844e30ae7165438a0b9c4850e15a26f4103856a1bc83000d260069337808061b4c 11 2047 5 31 10 1023 21 2097151
def cc_17_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a045022811408a0450200b0008001e88e827403a01d00d066803401a00d006803011800c0060004b01040020000000000000000 0x3bc14ceec510c712cee8063b9014f68d77d035af78d5bdc355f6c97bda25df6493bd824df5c9339c24af5891bd5245f489135c242f448fbd023dcc8576fc1559bc4b7cd12af304a7c9128f1849bc5125f10491ea1214cc0b7bf02aef80a7bd028ee009bb7025ed8090c6021d84d1361348ec8123b1044eb0063ab014ed116bb3456ec0d7baf35aeb8d5bad352e68d3b5934de9492ba4249e0c91b59241e0c8db9b2358844f7aa139ea44d6361313dc0f7a8039e9c0d507031dd48d373244 13 8191 6 63 11 2047 22 4194303
def cc_17_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xad56295489d4e22b1088399c0e06230164b058218e47038150a050168a05028140a05005 0x1efa5cf28947ba973d348801a54f512270a913cf251e4124f0c14778093d44b9b0a4cf389478e493c2051dd824f5126fa69173329b7f14500d1a7964a3cf499e7244f2d1e41e493c1051dd024bf52a3b8573cb495e524692ca6dfa517c8299e39447b496780063b9029e1a4cf09227824a3c024873824 9 511 3 7 10 1023 21 2097151
def cc_17_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f68c18a18a08a08a08a08627a67817807807807806e56e06e06e06a23b83a0381380361341321301300300300018000 0x3f645e7b48bb020d76039aab8e34d80c693014d15d69a0bfd25a7f84b2f98959ed128be62467f648a8ac536020a4c031454842823fc13601024bff045216082f7c911ee92a3f904c7f0080d84931c29221ed12841e24831c0a0738121db1547e8490fcc900fa9183f202c7e2040fb8921f69203fd35e7f86baf94d55e81a93fb2567ca4aafe8939d11253f72466d0484fd88f9e811eb3415d5fe2aa9844e4fd898a7512d7ea252fc0494f889093902d7de052fb009466810b6d3546da8a000cd700192e22e2547ca8bcf45175f51aebaf3597106aafa4d45f41a6be73457cc4bcf6c975f31273e52497bc484f70905f20aea4615944a2aaf8c545300949fa1217c40ba4341647c82abe1051 12 4095 5 31 11 2047 23 8388607
def cc_17_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208207c37a17817803de3c03a13a0381342321320301300300300300300300094061060041040040040040040040002 0x2af35483c0b1074151448aa16e35484a8bd045176131af41335d84c69d094d260b1a14143418484bae88965c412ac1f25180e49af9c915d991eb842358382bab10565540aac1b15167829ac105156909ca9c1318340ba5e8164b302ac190513040725680c60b9ae41535c29c0905b4110019aa0033448248bb04116a0b22b4144558266bd048d76089a741034d75a47b03c8e60711ab5c2315ba27b0344e60609aa8313131e07b02c0e60501a9460316c48a8d88d72008a6400140 12 4095 5 31 11 2047 23 8388607
def cc_17_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x9619609419409029008c28a18a08a053c5204e24c14c04c04a14a04a048148046113a1200e20c10c00c00c00c00c0006 0x6c44b8a10572139a216d04486669509cd18a71a642f45e8248bb0c8d6a189acc263568246a3098d1a181a2c0825d7d04aae389361f124c3d245738482cf4575828aaaaa14d8782930ec515600a096c04d8740950e41261c02443704686c08b0d4110bc020c17344866091054d51b092629334029e6810c917a18a2ec254558208a50c0d5a129aac2f34e82069aed0935c3122baf23d85c4730b48d5b4118ad314953a282b8c4f61609cc2b13551026260c124ad82099103d8540730a40d4a601880335c84e07000cd71b692a38524484625108849210814420024 12 4095 5 31 11 2047 23 8388607
def cur_17 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_17_33 (Nat.sub p 1056)) (cc_17_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_17_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_17_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_17_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_17_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_17_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_17_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_17_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_17_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_17_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_17_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_17_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_17_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_17_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_17_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_17_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_17_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_17_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_17_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_17_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_17_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_17_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_17_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_17_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_17_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_17_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_17_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_17_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_17_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_17_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_17_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_17_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_17_0 p) (Nat.blt p 32)
def f_17 : Nat → Nat × Nat := unpackForestF 0x21aa4986a9161a94986a5161a84a86a1261a84886a11a1a84586a11000b4f86612214c5e85317614b56852d3a14a398528d6149398524d6148398520d400b4b84e0e20cb4e832d260ca5d8404a2101248400a2100248329460e85883a1520c95d8325460c85d83214400b4782ed720545682ad7205455814d7a0535d814d3a0534d8148e6052358144e6051358140e605035002d0dffb5d7fed55ffb497fed15ff9497fe515ff849800532001407fe11400a4f7d8d79f635d7d8959f624e7f0131fc0407d8919f623e7d84a5f8a487e2901f882c7e2081f61257d80a5f6a487da901f602500292df0b5d7c2d45f0b4d7c2d15f0a4e7c2925f095d7c2545f085d7c214400a477be971db3567ba971db35576c979db25d76c939db24d76c931db24676c915e9a4d7a6915db24476c8f9db23d79c931e724476c4a9db129794929e524676c4a1e394c78e511db12676c495db124780931e02447804a1e012476c0a9db02976c0a1dc94c772511dc818772051db02676c095db02400290dd3c5a74f159d8848762111d3b5e74ed69d3b5674ed49d5818756051d393974e4d5d383974e0d400a3f724d39c934d724979c925a724959ce92873a491ce82873a091c9252724919c923e730571cc1547244a5ca82c72a081c91257240a5c90250028edc784871e111bbc5e6ef169c495c712541c485c712141bbc566ef149bbb5a70ad41bbb566ee8f9bba396ee535bb9416ee139bb84d6ee131bb8426ee105bc34a6f0d19bc2396ee10000a376ea9319fb466e4931b904067ed159fa5e67e9759fa5c6d2951b49286d2491b48286d20919fa5a67e9599fa556ca0c1b223567e951aea5c6ba931ae9286ba491ae8286ba0919fa5267e939ad25467e9359fa3e67e8f5aaa5c6aa9519f92a67e4a59f9286a0571a815467e4999f92567e491a4a5c692951a49286924919f82a67e0a59f828684571a1154684061a101467e0999f82567e09000a3362ed758bb5562ed298bb49672d158bb4862ed198bb4562ed118ba596669118ba51660d219834462e9298ba4962e92195a386568d18ba4662e9159334e64c8f59323562e91190b48642d1190a486429118b84a62e1258b8486348e18d2346344e18d13462e1198b84562e1100094f62a91185a5e61697585956616539859466164f9859366164b9858196160540094b610121840445eed757bb515eed357bb455ee975808286020917ba515ee9257ea445fa4a17ba415f64d17b94e5ee5257b85d5ee144009475ea571742565e6571742555d05797415d5d0539741465d04f9741365d04b97412d5d00657401500250d6ab5e5c80e1720345aad696ab565bc8e16f2345bc0e16f0345aad496aa395aa8d56a83a5aa0e56a8385aa0d96a8355aa0d00093f56316958c56562d256735459c8d167034562d0558a4e59611158a4d5625796293c58a4d16281858a0515895a56255960818582051589525625195893e5624d95892e5620695881956ad295ab4656a8e55b24456a8c558818562059588155620500093b556d1155a48556911558485561114fc5e53f1694fc5653f1494fa4d5480a15202453e9054f93e53e4e54f84d53e104009374f11693c4564f0d254cb545320d13c34152e5313c24652a5313c245522d21488485221113c15e4f057545b4a516d194584a5161193c15c5125513c15a4f05593c1554f05514215c4f05493c14e5021113c14d4f04f93e83c4fa0c13c1364f04b93c12d4f00653c0150024cd31a5e4c696931a564e0931382444e00a1380244c694931a4e4c69293584c4d610131a464cc971332544cc0a1330244c6909318294c60940092f464d69193564649692f2484649592d93c4b60611924a4649191923e4648f529b484a6d11298484a61111915e4645752434a490d192424a49a8d12424649052924146490129240464645711915a46455919155464551191524800e1200344645391d95c4765511d8184760511914a4645191b95c46e551191424644d91912e464065190150024ad16348458d1116244458121160443fad78feb5a44cd711335044c171130503fad58feb524440e1110343fad38feb4a43e930feb493fad210d84c436100feb464309710c2543fad090b24c3fad050924d424915091263fad00fe95a41e940fe956418d01060183fa529052403fa518fe92e3fa4a502b4840ad00fe83e3fa0f4fe83c400d21003403fa0c8fe8313fa0c0009273a2d68e8b563f24f0e8a363ee4f0e8a353ea920e895e3e4060f90143a2568e89563d6530f59443d64b0f58183d6050e89523a2538f38183ce050e894a3a2518f015c3c0550f012c3c0060f00143a2508e893e3a24f4ed95c3b6550e892e3a24b4e881a3a2064ea92a3aa498e88183a2058e88153a20500092338cd28e334938cd20e334638cd14e334438c924e324538c524e314500213ce2348370578dc15d370158dc04e370118de92837a490dc03e3700d8dc02e370098dc01e00212cd2b5d34ad44d2a5d34a944d295e360d20d834434a574d623a3588d8d603634a570d295234a544d295034e8e0d284e34a12400847346170cb156342170cb15532c178cb05d32c138cb04632c0f8cb03632c0b8cb02632c078cb01d00210cc2b5e3244e0c913430ad68c2b5630ad48c2a3930a8d4c601830a524c294130a4e4c293530a168c305c30a1580083f2e1168b84562e0d24bfb542fe4d0b83412e0538b814d2e0178b805a2e0158b80522e0118ba9282ea490b803e2e00d8b802e2e0098b801e0020ecb6b442da110aec5e2bb168b3a5c2ce940b395c2ce540aec562bb148aea4d2ba904ae94d2ba504ae9392ba4c4ae83e2ba0e40083727d1689f45627cd24ac35427cd049f15a2aa5709f1562a61309f1462a21309f14529cd20a704827c1789f05a27c158a383c28e0d0a382c28e0909f05227c1389f04d27c0f89f03627c0b89f02627c0789f01d0020cc8d25e2744a09d1242349688d2562689309a2442684a09a1242349488d24e2604a0981242349288d246254970952542544a0951242349088d12a2344a48d12823449891b48246d008d12523e8e48fa3123e0b88d12423a0508d04e2364908d0420020bc8195a22e57081956206528819462264908193e2064f487b4821ed108185e206168818562061488184e20612881846206108818362060b8818262060780082b200d20803441b0d786c35a1f4d707d3501f45707d1501b0d586c3521b0d386c34a1ea9306c3491b0d207904c1b0d186c3421de9306c3411da0986c3401b04f46c1311d2d006c05a1c8940722301ca4807205c1b015870b401c20f06c04a1bc9006f2301b01186d3401b64c06d0141b00b86c02900209c6b03416c5385b1421a4d006903c16c4d86803c16c4d45b05e16c1685b05618e1306384418e0b06382418e0705b05216c1385b04a1861005b04617a1705e85417a0b05e82417a0705b04216c0f85b03d16c0b85b02616c0785b01d00208c4d15e1345684d156160530581441345484d14e1345284d146154570551541345084d13e14857052154148530521441344e84d1361344c84d05a1341584d04a1341184e1241340f84d03200207c4c2440ca97832a5212a97032a3a0ca8d83294e0ca5083293a11ed00329360ca4b83292d0ca1784484c1121103285a0ca1584184c1061104183c1060d0328520ca1383284d0ca1303284a0fa0c0328460ca1143992a0e64983983e0e60c83982a0ea8c0398260e6078328440ca1083283e0dc130370440ca0e8328360d0170340540d0130340440ca0c8328260ca0780081b0bed202fb440be9202fa440be1102025e0809682e15c080958202520b20d02024e0809282aa4c0aa90020246080908291240808f82023a09ad2026b4009a0f0202360808c8251380801382402c0801082302c0800e821b400864c0200360800782001900205c1ea4407a5100125e0049481d25c0048e81c13c0048d80115a06a570011560045281904c0045181792405e0900113e0044c81602c0044981502c0044941334804cd10130480041781183c0460d00105a042540010560041480f0380041380e01c0041280104602c1700b05402c0f00b0340041080a1280040f80885c0221500103a01ad2006b4001a0c001036016070010320040b80102d00c13003044004078019440060500101d00204c0001f 11 11
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 1087 bds_17 (dagTraceF m_17 s_17 7 f_17) (cur_17 0) s_17 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_0 : treeBlockF 0 32 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_1 : treeBlockF 32 64 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_2 : treeBlockF 64 96 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_3 : treeBlockF 96 128 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_4 : treeBlockF 128 160 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_5 : treeBlockF 160 192 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_6 : treeBlockF 192 224 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_7 : treeBlockF 224 256 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_8 : treeBlockF 256 288 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_9 : treeBlockF 288 320 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_10 : treeBlockF 320 352 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_11 : treeBlockF 352 384 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_12 : treeBlockF 384 416 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_13 : treeBlockF 416 448 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_14 : treeBlockF 448 480 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_15 : treeBlockF 480 512 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_16 : treeBlockF 512 544 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_17 : treeBlockF 544 576 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_18 : treeBlockF 576 608 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_19 : treeBlockF 608 640 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_20 : treeBlockF 640 672 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_21 : treeBlockF 672 704 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_22 : treeBlockF 704 736 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_23 : treeBlockF 736 768 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_24 : treeBlockF 768 800 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_25 : treeBlockF 800 832 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_26 : treeBlockF 832 864 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_27 : treeBlockF 864 896 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_28 : treeBlockF 896 928 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_29 : treeBlockF 928 960 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_30 : treeBlockF 960 992 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_33 : treeBlockF 1056 1087 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) = true := by decide +kernel
theorem nj_17_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_17_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_17_1 h1 h2)
theorem nj_17_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_1 (fun _ h1 h2 => treeBlockF_at nb_17_2 h1 h2)
theorem nj_17_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_2 (fun _ h1 h2 => treeBlockF_at nb_17_3 h1 h2)
theorem nj_17_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_3 (fun _ h1 h2 => treeBlockF_at nb_17_4 h1 h2)
theorem nj_17_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_4 (fun _ h1 h2 => treeBlockF_at nb_17_5 h1 h2)
theorem nj_17_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_5 (fun _ h1 h2 => treeBlockF_at nb_17_6 h1 h2)
theorem nj_17_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_6 (fun _ h1 h2 => treeBlockF_at nb_17_7 h1 h2)
theorem nj_17_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_7 (fun _ h1 h2 => treeBlockF_at nb_17_8 h1 h2)
theorem nj_17_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_8 (fun _ h1 h2 => treeBlockF_at nb_17_9 h1 h2)
theorem nj_17_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_9 (fun _ h1 h2 => treeBlockF_at nb_17_10 h1 h2)
theorem nj_17_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_10 (fun _ h1 h2 => treeBlockF_at nb_17_11 h1 h2)
theorem nj_17_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_11 (fun _ h1 h2 => treeBlockF_at nb_17_12 h1 h2)
theorem nj_17_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_12 (fun _ h1 h2 => treeBlockF_at nb_17_13 h1 h2)
theorem nj_17_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_13 (fun _ h1 h2 => treeBlockF_at nb_17_14 h1 h2)
theorem nj_17_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_14 (fun _ h1 h2 => treeBlockF_at nb_17_15 h1 h2)
theorem nj_17_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_15 (fun _ h1 h2 => treeBlockF_at nb_17_16 h1 h2)
theorem nj_17_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_16 (fun _ h1 h2 => treeBlockF_at nb_17_17 h1 h2)
theorem nj_17_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_17 (fun _ h1 h2 => treeBlockF_at nb_17_18 h1 h2)
theorem nj_17_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_18 (fun _ h1 h2 => treeBlockF_at nb_17_19 h1 h2)
theorem nj_17_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_19 (fun _ h1 h2 => treeBlockF_at nb_17_20 h1 h2)
theorem nj_17_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_20 (fun _ h1 h2 => treeBlockF_at nb_17_21 h1 h2)
theorem nj_17_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_21 (fun _ h1 h2 => treeBlockF_at nb_17_22 h1 h2)
theorem nj_17_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_22 (fun _ h1 h2 => treeBlockF_at nb_17_23 h1 h2)
theorem nj_17_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_23 (fun _ h1 h2 => treeBlockF_at nb_17_24 h1 h2)
theorem nj_17_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_24 (fun _ h1 h2 => treeBlockF_at nb_17_25 h1 h2)
theorem nj_17_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_25 (fun _ h1 h2 => treeBlockF_at nb_17_26 h1 h2)
theorem nj_17_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_26 (fun _ h1 h2 => treeBlockF_at nb_17_27 h1 h2)
theorem nj_17_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_27 (fun _ h1 h2 => treeBlockF_at nb_17_28 h1 h2)
theorem nj_17_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_28 (fun _ h1 h2 => treeBlockF_at nb_17_29 h1 h2)
theorem nj_17_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_29 (fun _ h1 h2 => treeBlockF_at nb_17_30 h1 h2)
theorem nj_17_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_30 (fun _ h1 h2 => treeBlockF_at nb_17_31 h1 h2)
theorem nj_17_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_31 (fun _ h1 h2 => treeBlockF_at nb_17_32 h1 h2)
theorem nj_17_33 : ∀ i, 0 ≤ i → i < 1087 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := block_join nj_17_32 (fun _ h1 h2 => treeBlockF_at nb_17_33 h1 h2)
theorem nc_17 : ∀ i, 0 ≤ i → i < 1087 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 1087 (dagTraceF m_17 s_17 7 f_17) cur_17) i = true := nj_17_33
theorem lb_17 : LowerBin m_17 s_17 g_17 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0x3c3c3c3c3c3c3c3c
def s_18 : List Nat := [0x1414141414141414, 0xc0c0c0c0c0c0c0c, 0x3c003c003c003c, 0x3c3c00003c3c, 0x3c3c3c3c]
def g_18 : Nat := 0x101c143c101c1c3c
def ep_18 : Nat := 0x8000000042000000c20000c0028000c0020000000000000000000000000000000001010140010101000
theorem epk_18 : ep_18 = edgePack 0x3c3c3c3c3c3c3c3c g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_18 : KnownBin bds_18 := by intro b hb; simp [bds_18] at hb
theorem sub_18 : ∀ b ∈ bds_18, 0x3c3c3c3c3c3c3c3c &&& b.1 = b.1 := by intro b hb; simp [bds_18] at hb
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_18] at hb
def cc_18_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00d0028013c19e04f02781342980cb065812819403f2df80f817a0bc05e00f007803c01e00e827403a01d00e4172031200e0001 0xf83c1c488328f4611a8203c04078280f078250e8461b07c340f45c1e0b03515064260a848130801e0203a200700c160112c0908810090101e0604a0b08c140f81c190302a0504c06078080edc34fb769768d1ec5a1d724fab4975491e8d21d123f9f477348de4d19c814f8f2971851e14a1c013f7d276f04dddc99ba12f73256e049da491b404f67096c21298023ac84657086ac0fd401f2703b4d06e940ccec191d02f39056600a8bc1392826230464007c440f0781b0e02e1a04c04090001f 13 8191 6 63 10 1023 19 524287
def cc_18_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa82a0a45cd6c5a1681a0681a06459064181420f13c0f03c0d2340d0304c030048100310c03000c00 0x80f2493d904d6384d8a12a20468611600447e0f9f03d680a9e8267807838126609139346a111903c70129b8466c0f9a0326609938256207830124e0a16a405810149445c9295a46548f942324e4b9212d260a5302148071114c425101020 10 1023 4 15 10 1023 18 262143
def cc_18_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c630886208818a60171585605455054150360c12c4a1280a01cc52104310c021080200802000800 0x8c9123340bed3ac34da8926f241ba8f6e235b653559453c126d041b0071f040aa0a2a24aa691a7a3e7c8f5512da449688292a08630449e071f84c7c532605c961521044080d208448c1123044840b60825 10 1023 4 15 10 1023 18 262143
def cc_18_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x841f27c1f07c1f069582601805894250140489204812048120480c62c4a1280a0280a02441800400 0x3f818fc053e24cf6903d04cf210240302a0703810ec0a3a824260703010e40f38830de5737154da5336144d60635014cc112f954c60f33046be117283e8a0c9c02ac809b101e1804af848 10 1023 4 15 10 1023 18 262143
def cc_18_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0e0e0e0c4c0c0c0c0c0c0969090827270706260606060606036303030290500 0x9e2993a50270264d840994b9309525c944b12495051280924824488441e03818042382e468508b29914512249e44134870310c05011184235c836a892102081c40834 8 255 3 7 10 1023 19 524287
def cc_18_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xf8f8f8f8f8f8c7b2b0a993909082808072707062525050505050502612101002 0x17c922f5225e148bb288ba152e8245c844540788a0c118225b05cb50a0b8112cc1c59034b00915e112b41456024380b056152a52654244a72514c4929414520242a078680c2841450024 8 255 3 7 10 1023 19 524287
def cur_18 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_18_5 (Nat.sub p 160)) (cc_18_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_18_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_18_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_18_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_18_0 p) (Nat.blt p 32)
def f_18 : Nat → Nat × Nat := unpackForestF 0x2e648b9912e548b9512e448b9110074f01d2ed45cb51400747b20e2c83401d0ebc48af110064fac0a2b0240192c0647a49329244a44a29124a40a290240190c063fa00a28024018ee6d4c9b5026c4c9b1000637949725254944a25124940a25024018ce444891110054f0152e345c8d1400547865321944864f219348606218140150e075c81d520438810d0053f7e061f814014ede64c79901e44c791000537014cdd42875090052f014adc43c710c005276a571a9546a531a9446a061a8140148c044f0112d8846620f98826630f1881e0112804475ad396a415a8f56a355a535684101119601c0110c043f550a1464a519194525510a4043e4f070043b010dd2c5c4b15004333c4f4f1353c13518443c128f0463c115042d41094f0443c0f8f03d3c098f01e010c8042f010acc44a31118c43e35110c43231098c83c31078042a0109c9a4a2c900b040269189a3e295109a32264b8982101098901c0108c854c21510041f1f0f0484a121187244120f8483d188f46235120f04835120c8503c120a8482601078401c0106c04170104c084a02118083e081102024020c8082a02098103c02078081d01048001f 8 10
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 191 bds_18 (dagTraceF m_18 s_18 6 f_18) (cur_18 0) s_18 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_0 : treeBlockF 0 32 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 191 (dagTraceF m_18 s_18 6 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_1 : treeBlockF 32 64 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 191 (dagTraceF m_18 s_18 6 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_2 : treeBlockF 64 96 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 191 (dagTraceF m_18 s_18 6 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_3 : treeBlockF 96 128 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 191 (dagTraceF m_18 s_18 6 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_4 : treeBlockF 128 160 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 191 (dagTraceF m_18 s_18 6 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_5 : treeBlockF 160 191 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 191 (dagTraceF m_18 s_18 6 f_18) cur_18) = true := by decide +kernel
theorem nj_18_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 191 (dagTraceF m_18 s_18 6 f_18) cur_18) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_18_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_18_1 h1 h2)
theorem nj_18_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 191 (dagTraceF m_18 s_18 6 f_18) cur_18) i = true := block_join nj_18_1 (fun _ h1 h2 => treeBlockF_at nb_18_2 h1 h2)
theorem nj_18_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 191 (dagTraceF m_18 s_18 6 f_18) cur_18) i = true := block_join nj_18_2 (fun _ h1 h2 => treeBlockF_at nb_18_3 h1 h2)
theorem nj_18_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 191 (dagTraceF m_18 s_18 6 f_18) cur_18) i = true := block_join nj_18_3 (fun _ h1 h2 => treeBlockF_at nb_18_4 h1 h2)
theorem nj_18_5 : ∀ i, 0 ≤ i → i < 191 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 191 (dagTraceF m_18 s_18 6 f_18) cur_18) i = true := block_join nj_18_4 (fun _ h1 h2 => treeBlockF_at nb_18_5 h1 h2)
theorem nc_18 : ∀ i, 0 ≤ i → i < 191 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 191 (dagTraceF m_18 s_18 6 f_18) cur_18) i = true := nj_18_5
theorem lb_18 : LowerBin m_18 s_18 g_18 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xcc33cc33cc33cc33
def s_19 : List Nat := [0x4411441144114411, 0x33003300330033, 0xc030c030c030c03, 0xcc330000cc33, 0xcc33cc33]
def g_19 : Nat := 0x13043300134c33
def ep_19 : Nat := 0x48000000042000004c200000000000000000000204000002080000000000000000000010040000104000
theorem epk_19 : ep_19 = edgePack 0xcc33cc33cc33cc33 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 5, g_1), (m_0, s_0, 4, g_0)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_0
theorem sub_19 : ∀ b ∈ bds_19, 0xcc33cc33cc33cc33 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_19_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe807403983c03e007003783b81d816c03601ac1d606a07501906c806403183881c0160030017c1be05e06f01606ac12da40d8001 0x74d101f4540780e01c0340640b0160400500d012024050110120440585501504c04c1100083c0440d01002c0340b00a030020110060240200d0060340285100905c01c1500083c0140d00402c00605800815098d3c2434b080d1c1b34300693c00a4b00691c00a430068fc00a3b0068dc00a3300653c0194b00651c019430064fc0193b0064dc019330024bc0192b00649c0092306813c1804b05c11c0f0430380fc0c03b02c0dc030330020bc0182b0060a8018270060980082300607c0181e0080765434f92cd2e3c347848d0e0924f00292dfd24700290dee23f0028eddd2370028cc0194f74852c0194772050c0193f6e44ec0193769c4cc0092f0064ac0192700248d9f04f65812d8c0475d810d6603f5640ed440374800cc0082f40c0ace402a30009c9002600208c6f01f1200780181b00605c280130040480001f 13 8191 6 63 11 2047 22 4194303
def cc_19_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8404105e0aec17603b01d02e027003801c00d04660b301980c816013001800c005822b044c42400e107002841400a00404086001 0x600d1f15c7a550212c5e1100c1403121c83403141c0406c131a844010f1a034030e180440310178305a1716054010f1583401092395e8c56a29568454a094e80529f94678508053e034e80d36014c80d2e524b4112c034a80d2603495d85e74169b85666149904e62129704654108043e030e80c36010c80c2e520b40c1e030753948035112938034d110243ed01185c42140e834 13 8191 6 63 10 1023 18 262143
def cc_19_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e0c60630118084242021010418204005e86f017413a01c82e017003801a08d00680330455228010108004001c10428200004000 0xa28d2f04cbe572e84cb8112d82cb00b29838acd72ab54a4122883ca6d12804ca28d2803ca4532785c9c152682c940b3734fdad2f5347c8d0c0e4f0192c0e470190c0e3f018ec0e37018cc0d4f0352c0d470350c0d3f034ec0d37034cc052f034ac0d270148f084fb412ec847ae10ea03f980ee5837920cc042f030ac0c2a0309c0c260108c0c1f03078101d324b00c1472112214c86510812c701500c141a4b00c14 13 8191 6 63 10 1023 18 262143
def cc_19_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8604302102fc37e03f01e84ec27603b01d02dc36e03701a844e226013009024801e18e046042c11408a003861c00c0830c102002 0x7d2345b1500185c7c04c7a04c790444a13801834752444d1400184c7403c7205c710548d15e8a15a89156881528514e8214a81146801420093e0193a01936009320192e2912d7f05e7e05a7b056780527704e7604a73046700420083e0183a01836008320182a0182901826018222902102020018160181569230683406c05c6b050512346904c670385103c673446845466038650346003863348623445f0585103c603445e03c 13 8191 6 63 11 2047 20 1048575
def cc_19_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e0cf027032068e0c6061870c086043020850017a1bb089524802208d106803401610a0450028012085102801400610204100002 0x9a240992309f4589e450982309d14c0184c9c04096134951349a3409414499030962309502094234983449715c931540082e0082dbf34fbe34bbb347b3343b124fb024bab247a3243a123fa023b9b237922330094f0094b00947009430093f0093b00937009330092f9112e0092d0184f0184b01847018430183f0183b01837018330182f0182b018290182701823018210081f0081b00817008137d0348f3488e3447c054018448c14c8b1440185c750348735c8635474044018348415c831540184c5814801844 13 8191 6 63 11 2047 20 1048575
def cc_19_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x9048233037cba9d0da6c34584ab5428540a04ca6122662c94476381c0a8420b040040000 0xba340b9340bd25cbc25096134ba240b723496230b6020b6234b7344b5020b9454b8238b4234b2144aa240a9240af35cae350a8240ad15c0185cac05096134a6134aa340a5134a904096230a6030a5244a8354a714ca4144a2134 9 511 3 7 11 2047 20 1048575
def cc_19_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8424202082f447a03c05e00f007803811c00dc16623109880c40600ad0d680b405612909480a40500a50d2809404612204044000 0xe135ce03500195cdf150cf044dd24cdc244ce0540082400824d8458d74500194cd6140c7034d425cd3254c60440082400a48b2144cf13400a50ce240ad15ccc04ccb04400a38a2134c714400a40c62309d14cc405cc30540083ce335ee235ade356db352da34ed934ad5346d2342c123e00a3d0193d019390193501931d105ed005acd056ca052c904ec804ac5046c20420083e0083d0082e0082ac10299102800822008210181e0181a0181601812 13 8191 6 63 11 2047 20 1048575
def cc_19_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc3f81f80f80f41e83e80e80e41e01dc1dc0dc0d81d80c84c80c80c41c01bc1bc0bc0b81b80a84069040001000000000 0x1fa6810005c7f8283ec0d1f6688fd4547e01c3e80d1ee068f40407901a3c8111e82a8f304c788223c00d1da068ea030740223a00d1d4288e905c7382a3980d20469f0134b7f1a3be4d0c0149e00a4b0052380290c0147e00a3b0051b8028cc0329e0194b00ca380650c0327e0193b00c9b8064cc0125e0092b0049380248df009ef604b7a823bbc10ddc07eec03b7581bb940cc0104e008264881280607c0303c0181b00c0b80604c0302400824 12 4095 6 63 11 2047 21 2097151
def cc_19_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xf02f00f00ec1d85d80d02d00d00cc1b85b41b40b40b01a82a80a80a029c19c09c0981902900900882022000000000000 0x1ee1a002148888910552382646c447806800851da1a0021484869085122c2e454547306800850012444434004a1101021c26434440047109110012042030830b9051523eaf4795a8eaad1a54a32a74614a8ba8d14508019f0033d0066cc14d5229a0033200e5c01ca8039300722898bd1216a1e2b430528589d0a12a0e23410420046cc10d403170062a00c4c01888010f0021d 12 4095 6 63 9 511 19 524287
def cc_19_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x8628608228208017847807617607416e368368068066166066052a5205205204c34c04c04824424024004003c201e000 0x4bc549f8992e1527a264e0548b054c4098e40f0f8129c0a9310d26c284c84c9a8812c1724e264881c988693213a602149c3d910752f0da5c1ac542a6184c710787a094b05c958992a0724e2a0024400468e60a008100061c910a80085284af501529329b2152a7ca34f1458a274c24d8e0970f1229d8bd3a176722e4dc5a9a0ad331565a2a4a4529409d26134011f4103a9286c008ca48170062a00c4c2a08a460f4841d 12 4095 5 31 9 511 19 524287
def cc_19_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xae1ae0aa2a62a226fa6e06a26a06a06816236206206015a35625225205014e14e04c14824614410dc0c0082061003000 0xa88220020d1da0500d02000c0e4b0172700a96515ab20ab58c53ac429b45145908a14604e99026c7612e2009158417ac00b55f056af02957411a8a08a0083e8501d5700d8010655b02e00c15006098620455a01e9080ed60520032895505ca822a544d129406949034a89a8540d0290088008304e8121340b0030214c04ca49a25248c2946a14824400526002132ae8bd5645aaa22b54d14aa46b54f356a29a748cd369c49a00a496a9228029040329a8214900ca2d34506960b547056a30274a01368c07d450399f0194f00c62e054c50263980f0fc04a640a943044988225045126a0a936014 12 4095 5 31 11 2047 21 2097151
def cc_19_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xc80c61b2aae2aa2aa0aa0a626be6816806236016005c25a15815425024c24c04824804420dc0a1081061041021001000 0x98822600136f00957f046bf022da00fafa0651b02a658131e407886024008347801404008003039780440040a618576ee2b58a156c40aad9c53a802851a13a6509b1e04b8842458705ec302ee1413b0809b8304caf02560811b0208b7c044948210020fa180757b036004195e80b80305401826198115e407aee03b2b344b71a05d0142d40992b348b889c0064d2aa0b949034b722a5280d001090a202425016006042d46a955244b40225300d2ea8b573456b91af5c0d6ade6ad6d352ad1a7498d35b447a00a39b611a8028c40327b6b13900c9aa004c6d20bd67052b18255881268c08d26041a301b5740d632054c90263b80f10404a540294305c9f81a4f4112540913601c 12 4095 5 31 11 2047 21 2097151
def cc_19_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xb81b61b60b41b40b02ac2a8275a7406e36e06c16636225e25c15a123c2201e21e01a21a01621601410c4063003000000 0x18b044c482a4a80e001068f70280c8100060725609951044cf0af6745771a2ab77152b28a552c51a3c274d01363f09711848b380ad8d055cd82758012b3408d370420041f4480eb3206c00832cc0170060a80304c3a022cb80f5dc077248a938354a501a5240d2708a192340a401a0021015a0485b02c00c08002d70010b98d45ebca2ee54d76e06b354355ca1a8e4cd372268b9025d0052cb78954014a20195d450ac8065571e2a38e05ec382ee3813b1a0938a042c4020d900ea8e06d1d02a668131ec0788a0258b05cbf81a624172fc08800854c002254411238054cc0263d00f11004a6c0816803ca0818600172560997801c 12 4095 5 31 11 2047 21 2097151
def cc_19_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xe02e00e00e00e00a5ea029e19c19c09c09c09829429409219209209018658418408404dc4a14a04434214013c238201c 0x380031bf014e3a2d7191580169200b4100d270069340348baa24200d1d0068db822bdbe15ade8ab6f05480328c019450049f0064e80326c0093200c976a84b4030740183600c170060890403bbb019dd00a8c40440348801944d88a0006d23680b9b3050d809a6b405360689ad344d8a2a0024f35e269ae018d600a002493708b5b7456005a4802d040349baa24a00d230069176c2bdb515ad90ab6ac5480329c0194d0049f0064e80326c0093200c976a84b4030740183600c170060890003ba9019d400a8a8046588a96e340d28285a80f2586b95505c0042c2c8090b005801810cba2f6191774c6bba4355ab9a6e8cd274468b6d341719268029274248a00a4100ca6e805240328a88141cf02d6741671c0ad86051c7023670116d207d420328f815344098fe03c47012 12 4095 5 31 11 2047 21 2097151
def cc_19_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xda0a3ca209e29c19c09c09a192492092092057e5225014e14e04e04a248148048011c1000c20a10a00a0081004000000 0x1ed45ef622d7a115bca8a5e435af09ab002d380169be024e00526f808f80147200a3200518806534032920194500ca08064f40326bdf04d85024b54117bc0820082a00413006078030240195ced0a67600d3b0689da45400daa7640e3ae069dc45deda2a802d64016a201a5e00d2e806957964a401a3a00d1b006558032abd614edf0a575451b6a2840093e00c9d0064d8012640192ee58968060e80306c0182e00c11228077a8033d30151d008806950032a9b114000dae7381339a08000924e8a2ef41154016b200b5100d2ef2c968034ac01a5500caf0065779e29dbc14ae60a36ac5080127c0193a00c9b0024c80325dcb12d00c1d0060d80305c018224400ef280679202a3301100cae71453386069c3244e29aa006d1388091c2044 12 4095 5 31 11 2047 21 2097151
def cc_19_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e067c6416216016006006005c25a15a05a05815235205201bc1a01a01a01a01a0124120101084080080061022001000 0xc5e0031760835d7e4d65e8355814d460434d804d160025e0029760024e00292400a420029040195d006564019550065440194d006515ff05d448164de0557f81440082a0020980181e00604800b447d4d0000b487e0171f70507cc0d1f33447d5151f40387c80d1fc45a7ed159fa35e7e4d69f63567c4d4800b4e002d3400a4a002925e0246002905e02360028d40194d0065140193d0064e4019350064c4da03d7c00e5ef0354100c40082a0020980181e0060480195c7ac541ea05c7a4141e334478915000b4479c0e1e603478c0d000b50788d0000a4c 12 4095 5 31 11 2047 22 4194303
def cc_19_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xb21b20b20b20b01b00a46a40a21a20a018e955d5215014e14e04e04a24a04a013c120120101084080080061022001000 0x524d121b0288688fa1923285c4b4b712519c0a61502185cd121534487cd361e34a874d1a1c345860d121612d2d0494660298500863145d8b916a3a4568e1156334548c8d7a3135d8c0d3a2e34d7c48f400a398b08d400a310064f62a1390064d5ab1315b40f62803a89c0e6240388880da2003584c0d1290313e40a8b30261900781b012003151f5340002d720e05c83414000c5e0031761135d840d55ed34d83cd260c3457c4d0400a5a00296600256002946002460029140195d0065540194d00652401945006504e304d82c1260a0454301040082a0020980181e00604a0334480915000b5481c0e20603480c0d000c50808d0000b5c 12 4095 5 31 11 2047 22 4194303
def cc_19_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xca05d21a52d006413201804bc15e02e05682711380190cc806012a194048864011a18c045042801400a003081800420200082001 0x1a504d4c01157403d5f40d4ff02a8fc09a3e01e08404a4945e8c11764a35e8c8d764a34e924d263a3428e0d063334092097400a597a095400a51840936012457ec8f5e1235006575be1590065564715176c525d01417184e5b713191817a4505d90817160059550156410529001463d050690135910455cc0f54f0353f80a8bb0261a8078200128ecd721d0348e4d721c0348680f21a23c8640d23734e8d8d35f523d8b48d62b1396c44c63504e8d01096e03d8a40ea230368840d6180343f40a8b90261a00781f0128bd15000b5487c0d1490348bd15000b448780d0b70348b5150fc0382d00d06701c8ad1506601c078041490348a51514a0343f00aa260268940781e01288d1521f25c8789312a23c88515149344 13 8191 6 63 11 2047 22 4194303
def cc_19_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xb80b61b41b4079e7617416e368368066164164029e2422021c21821421401401400c4082004000 0x9c0812c05c94117a3145d94cd6a52359928d5a31351928d1a51345844976042557b493400a4996091400a41770565d115100653657149006515bc1416981759305555c136560499541155e0414080a8bf0261b8078260128ecd12393548bcd015505c4d81422f4544a80e14a0340940812b04c94d17a5245d9251562e452944d5a49355940d3a2e34d7f0935e42457e48f400a3993c8d400a3171c525b81410064f64e1390064d5b51315d4135520455c00f64d0399300d5370314040a8be0261b407824012002d722f34c002d722f34c2f4170ff0501ac070210104d9172352302f45364414590c1246b0418d0d015505c6945717414c4e015151044 12 4095 5 31 11 2047 22 4194303
def cur_19 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_19_18 (Nat.sub p 576)) (cc_19_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_19_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_19_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_19_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_19_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_19_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_19_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_19_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_19_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_19_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_19_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_19_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_19_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_19_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_19_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_19_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_19_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_19_0 p) (Nat.blt p 32)
def f_19 : Nat → Nat × Nat := unpackForestF 0x12aa45954a4caa1265508a00b4f9322f4991764c6ad2634e9311ac984e64c07326035005a5c7ad3a3d6931ea5d8f4a8c7a17a3d0bb2194590c24c7a1723d0a51e8518f81347c07a3d0a000b478edae42715a396b909c558d1a7468d363409d1a04284e2a426d7a136bb09b4e8be2a426d362d8a909a358ae2a4264e6298a90983a84c1cc4a09a2503d0983888e2a4260da218a909835851a6c28d2a1468d0a34586c144328fa194650a34485da24284b6156890a02184c1a002d0e0a6bb05355829a4c1a1720d0a10534582824c141140149eff35d8181c40c0d1fe6a2ff34d80c1a404d01fe68aff24e7f82ebfc1440148ef7c5a7be2b3ded79ef6b4fb85c7dc283ded59f28a8f90387cda23e40d1ef6a4f78397bc1a8028fdde8bcef45a7a4a83d2171e90a0ef4567981c3cc0d1de8a4ef35a78c1a3c4d01de6acef23e77826bbc1040146ee9c5d74e2abaf151d7070ec34475c1a3a6539d328ce981974c0a80252dc98bae4c55724a739a131cd080e494672496b92065c902a009436ea2d375159c26a8e104870d22384111ba2bcdf8186fc0a374569ba2acdd1526e80cb7405401276d445a6a22b350579a82b4d985c6cc28350559ac8a8d83446b09a358061ad688d60146a0a93504b5a8032d401500499b40d75a50a0d0355681a4b40d15a048ad014900427b2e579972bacb85665c2732e1199706ccb82e65c0f00212d8d6bac6b51635a6b24d018d68ac6a5d634a8b1a1398d0920084762c2e2ee559890b8bb9555dc2f2ee1757709cbb84d5dc262ee1197708abe84d5f4232fa1157d064bb8445dc1b2ee0b97703cbc0445dc0e80210d678b4ba05059e2b2ced7971270b3b5a59dab2dd151676a4b3a3559c9cad4d51670bcb404459c290020fd5a2b4ad156568a72b45355a0bcad05a5682b2b41495a08cad036568172b407801076ac1485162f28b169550b8a2c565162928ad69506a0a8340515ab28a93545282a604c5142d290d4149460a42445142b28a0f9450720083750c2224257941288909524fc262425193d098909454842f242175210b89c0544842d26a14135080908564842aa5c13931068970424b81b25c0d5210a89505c4a826254071210a49084e49c2a2421352106c9082e4840f2441512103a00833410af208569042ac8d84c46c222085490429c8214a410a322a171150a8821424102f20816911068880404102b21a1310d088820524102720812909088840304102320a171050a882042004159cad3ce56967f85c3fc281cad1cfa8a87d0383eda21f40d0e56867284f3dc1a1ca12ce508e781543c0261e4110f008878034394219ca0fced0687283b3941b9cc510e60b8740343982a1cc0d0e50660082a305af182d68df6b86fb5037ca8182d58dc4986e244305a9182d38c16946b45835a281ac500c168c69a5c34d2a182d08c10bc6085a33c9a19c900c10ac6584c32c22182148c109c6084a31ca218c8c0c108c6185c30c2a182108c105200827245a7922d2cbc4b85e250245a3974900b48a85a2382d5a216c8d0b50405a234245a19645109149e48a4b2b1ae158d40ac2b85605024523952d00a908052354290a614c0c0a548852144245219444d09147e48a3b2722c1391409c2984e0402451b932d009906049b4424cae12a8c0950404a23424caa1228cc9125c00826239a411cd10702bc4594c22ca20e0568702ac38152219ae10cd507029c4195c20caa0e05287028c381421c02f0e01687d4683e04c1c02b0f213079088380521c0270e0128754883a03c1c0230e2170710a8380420040f892d3c496963585c1ac28092d1c6909832c5419da20ca0e06506824b43189a40c4d104909e3034416cae0bc1305b0982d84416c1609212c4908e2c02c124218aad70556a82483f14da209a530514682803c1342e09a1504d0582483b1241b8940b0490660081e0a4af052568292ac2194c10ca20525482929c1494a0a4a307a5703d2a8149420a42f052168390681c0400a42b068130340881a0340a42905213829094180440bc180521182b0b8158540ac1a0521082905a0081309ca4004d3c252700134b0842e044090210a0013470722a0380e01d6880e034009a180413c190580104b00823820550100980a04404022024110100680802c008218040fc0d0580103b0081b808510040b8040340102a00c0d0040680202c00819804074010240001f 10 11
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 601 bds_19 (dagTraceF m_19 s_19 7 f_19) (cur_19 0) s_19 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_0 : treeBlockF 0 32 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_1 : treeBlockF 32 64 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_2 : treeBlockF 64 96 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_3 : treeBlockF 96 128 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_4 : treeBlockF 128 160 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_5 : treeBlockF 160 192 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_6 : treeBlockF 192 224 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_7 : treeBlockF 224 256 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_8 : treeBlockF 256 288 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_9 : treeBlockF 288 320 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_10 : treeBlockF 320 352 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_11 : treeBlockF 352 384 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_12 : treeBlockF 384 416 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_13 : treeBlockF 416 448 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_14 : treeBlockF 448 480 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_15 : treeBlockF 480 512 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_16 : treeBlockF 512 544 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_17 : treeBlockF 544 576 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_18 : treeBlockF 576 601 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
theorem nj_19_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_19_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_19_1 h1 h2)
theorem nj_19_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_1 (fun _ h1 h2 => treeBlockF_at nb_19_2 h1 h2)
theorem nj_19_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_2 (fun _ h1 h2 => treeBlockF_at nb_19_3 h1 h2)
theorem nj_19_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_3 (fun _ h1 h2 => treeBlockF_at nb_19_4 h1 h2)
theorem nj_19_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_4 (fun _ h1 h2 => treeBlockF_at nb_19_5 h1 h2)
theorem nj_19_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_5 (fun _ h1 h2 => treeBlockF_at nb_19_6 h1 h2)
theorem nj_19_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_6 (fun _ h1 h2 => treeBlockF_at nb_19_7 h1 h2)
theorem nj_19_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_7 (fun _ h1 h2 => treeBlockF_at nb_19_8 h1 h2)
theorem nj_19_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_8 (fun _ h1 h2 => treeBlockF_at nb_19_9 h1 h2)
theorem nj_19_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_9 (fun _ h1 h2 => treeBlockF_at nb_19_10 h1 h2)
theorem nj_19_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_10 (fun _ h1 h2 => treeBlockF_at nb_19_11 h1 h2)
theorem nj_19_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_11 (fun _ h1 h2 => treeBlockF_at nb_19_12 h1 h2)
theorem nj_19_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_12 (fun _ h1 h2 => treeBlockF_at nb_19_13 h1 h2)
theorem nj_19_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_13 (fun _ h1 h2 => treeBlockF_at nb_19_14 h1 h2)
theorem nj_19_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_14 (fun _ h1 h2 => treeBlockF_at nb_19_15 h1 h2)
theorem nj_19_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_15 (fun _ h1 h2 => treeBlockF_at nb_19_16 h1 h2)
theorem nj_19_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_16 (fun _ h1 h2 => treeBlockF_at nb_19_17 h1 h2)
theorem nj_19_18 : ∀ i, 0 ≤ i → i < 601 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_17 (fun _ h1 h2 => treeBlockF_at nb_19_18 h1 h2)
theorem nc_19 : ∀ i, 0 ≤ i → i < 601 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 601 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := nj_19_18
theorem lb_19 : LowerBin m_19 s_19 g_19 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xcccc3333cccc3333
def s_20 : List Nat := [0x4444111144441111, 0x333300003333, 0xc0c03030c0c0303, 0xcc003300cc0033, 0xcccc3333]
def g_20 : Nat := 0xc1133004c1333
def ep_20 : Nat := 0x4002000000000000000000000c0022004c0020000c00000008020000000000000000000000110000401000
theorem epk_20 : ep_20 = edgePack 0xcccc3333cccc3333 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_20 : KnownBin bds_20 := by intro b hb; simp [bds_20] at hb
theorem sub_20 : ∀ b ∈ bds_20, 0xcccc3333cccc3333 &&& b.1 = b.1 := by intro b hb; simp [bds_20] at hb
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_20] at hb
def cc_20_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa05406a014c1a6053029814c0a604f127813c09e04f027813039804c0260130098047163811c08a14406201100860a9680d0001 0xf0380380700c85c0301500b83c02c0d009348022d000803001c17006854018130058440140700414c00e510018240060501b95e06a5481a14a0645181793e05c4c80292d0044a8159260524941405e04e1681285603e1480e84e0361280d04602a1080a03e0260e8078360120c80302e00a0b40201e0040767734f9bed2e69347976d0e5124f92492e3f2478d690e2e23f8888ee16a377d68cdef14f78e52dda1476f250dab13f6704ed8c9375f24cd6f12f57e4ad3e12746e48d1684f42e12d060473d410cec03f37c0ecd40372f00cca902f26e0ac818271b008c5181f0fe06c1c81700204c0001f 13 8191 6 63 10 1023 22 4194303
def cc_20_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd41a0730e03bc28f910201400708d09a0302600c0142242480900e21c0304600c0180284500a014028050005 0x1f0347a501fa5078130182c060b3f25efa96bda59f4963c256ea94b9a51dc943524ed292b2246c690b023ebe8eaca36b08c9d12e084b6a85aa215a704e9210a303a800d9d82e0c0b5d81e74065581252045c0446c51130143c051984c629718024200516a50580b1502c4c141204c46111103c420d1001c 11 2047 5 31 10 1023 18 262143
def cc_20_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xd8d8d8d8d8b5a9a8a89a98989182808072696861604b48483a31302921200b01 0x2f358bad42e348b6d02d03c82052ba50ac0b29834a85429140a054279389805261409a9425854940b242508e0b21940880921b408ad021150824c1e94c 8 255 3 7 10 1023 18 262143
def cc_20_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x846108420180200789e0745856016258151541412a8a0280a01cc611806018060090200802000800 0x3e22e7c13ce88b9e417298227714cec2895c162902a54014e8278fc0f3800a70044e429bc451680274d04290075080d9f8172d022ae035bc05b69ae6c354d60693c053422c67450cc49994903112e61254 10 1023 4 15 11 2047 19 524287
def cc_20_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xc85887105e2bc168ac0d61a83502a0540a05402804e19c138241c8090108e10420841081c2b80700d09a001a 0x9f0a838050280a4e3403007934530b00a15024200904c0725026498441c0811c172342a0f01c8b4b91495028144405c870a90c13214220801c744b0f894288ad50956a029d3c50a749d4d9369925d304b4e89281122970bd2c16a542b490529109d2012a3c23460428907d080ea0c1b410328104c74096000f0101d 11 2047 5 31 10 1023 19 524287
def cc_20_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xf41e83b1741e81d03a0740d4ba8331641c81886e1dc0b05602b0d22a0340270cc18c71821107e08208400800 0x5f14cbd288b40f2e8ae5c954b82996e511040a3c844b5079640d2c81e5994cb1088ac052bca625014ad488d6132b01e5403ca946950532a92e5384c5a0494a5311c0a6b95ed42b5a655b38a96594eca29b8a53310a561946c228b8251300a15f93ebc275764dad8994012e0525b6817ac0295704aab08d4c0fa90194c82a980527609814109d8168102a40050e02e19834 11 2047 5 31 10 1023 19 524287
def cc_20_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xf81f03e0763ec1d060d400801001e13a1740e81d03a060ac0170a45404800f09e03822282104004208000800 0x6ea586e25008020018148115a801567f14e7e1426f93d6c93a7c9367b9355212e171227a85e7985a79056768527604e7584a74846718427003e6f83d6f02e4102a6d826048226d01e6c81d6b14c6a9443c85c6914c689446813c679342a0145683466b5c66354578485604435834039441e0146383463a4464b4d643455a84e598425783a630365382e528224d01a1e01603944278140414c0414c 11 2047 5 31 10 1023 20 1048575
def cc_20_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xa1a09290908280797871706968686868684c4848484140404040401d18180a01 0x7f834fd2a9d4053eda07d03cf8079ec123d00e7884cf0089de0b3b81275040e80b9ce153981672824e4039c4973852a01834 8 255 3 7 10 1023 19 524287
def cc_20_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc3f83e0e8ad0198730660c45807005e1bc160ec0580a85502a05219c5306604a190308e0085e04208000800 0x8e8248e9448fa4d8f2458b84e8a8428483e7d8328802a8e0264e01a22816208148c2488ba308a0248a2308ab40898448903c883408783c8614486a4085a3083a4c8413483a3084b408315c0193c0183c99b5e9935a96b569635295b4e9534a9434993b4892b4691342903418db408223e6d23d8d13d5e1392c9358c9318b05e888528704a850468283e7003d8282e820297c8227b8214d81a200167b0148085c 11 2047 5 31 10 1023 20 1048575
def cc_20_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc588b10620b87702e029a500a014022340280100200400610c01612c0580a0940280408800e108a10001000 0xa005c9f85490b4894b409e14c9d94405018a895ea7952a714aa6946a593ea513d821356c9324e92a23126a485ea405aa3856a2052a184ea104aa08469f0429e836820359d02e4202a9c826098229c01e6c81d9b3489ab449a0448c02498b5c983509795c9715094b4c94a4c90b4c9304c860349225c91a5488048858448682490a4c8484c 11 2047 5 31 10 1023 20 1048575
def cc_20_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xe03c03616c0d4398b30622c03802f0d833bc684d0162282484900e2182300600a11402802182100200000000 0x2d03caea5c89024ada349a15cad14cac15c93134aa844aa94cab25caa05487824baa5eba25db7a5cb725ab6a56b6255b5a54b5252b4a4eb324ab2a46b02429c23e6fa3d3012daf929af1255b121ae05aac856ab84ea9842a583aa5039828366f831828269e8255301e1781280844a80447a014720147f84ca625c7d0247c0347a050a304ca28447b01c720387501c 11 2047 5 31 10 1023 20 1048575
def cc_20_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c1440a20110088042090448003e09a14c046002e09700b0230a1410a0048224010088004002000c105042801400a0050000a000 0x94b40750300414c0e018bd05401814d3b49d2b41d224dd1a45d095ecf952c014dbc94ace946cd945a993e7e1324f12a24926cd05ecc85dcc05ccb05ac9856c9055c3854c1852c104ec004dbf83e9f03abf03671832be82e4602abe0260a822bd81ebc81dad834bbb48bb344ae858ad0549a04470a5483024b8834b8a34b9b4ab9346ae84ab8046ac03eab032a602a830265501e1881270a548c0247125c7125cb425cb3a549304cb225cb1a54b1128b092486824 13 8191 6 63 10 1023 20 1048575
def cc_20_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x88202801e2781d1741d0705c06c58354d505414150140501404c5304c05e14050140230802000800 0xc4854cf04cc4054ce04ccb854cb854c5834ca850c604cca040c305cc084cbd01cc8124c5834c8a39c7a31c713dc6935c604ec5042c083dbd03ac4836c4035aa02e7e8224f81a25816c305cc284cc201cc085401844 10 1023 4 15 10 1023 20 1048575
def cc_20_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xe3dc03806c2d81b0350e62cc198311620c03786f05e0b83702e0582ac3504ee1a130248c710c118020830803 0x3ae693d4341e9126f44917a02b5cf156e70a77345375228b79142a709d4384d95c25c34122e602f72c16b940adc9052e40236a41178a07d4203ae201b3ac0cb8605c9002ae001306c08b7e03d7901dde9246f0913720b9b5344d681a6d4d43580890d0243581a6bc1335a6a1ac2440192600c133768bdba45adc22b6dd14b6c6b5b4356d49a75ecd376649b6624992922ec89076229ac4149320a2ec05075c0b5ab056d50276081375407da9039ce81966c0c69a0550a0265580f0c804b220a990044d311a63c152520698e05404022634153180a9a2044c5822680513280a995014 11 2047 5 31 11 2047 21 2097151
def cc_20_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xd83b0360682d019096e2a1540a8131260482885009e1382684c09612c0504a014028038c608a114028021802 0x13c053b86a9b9244ed0226bc0d3d28b5e7456f31af78cd6bc46ade1352df9a7600d365647be0239ef91ad808c4d427bde139ee89ab004c7b60bdd9052e70257341275408d80041d501b7200d6ae05cfe0225000d13805a42069d6234ea89a74c5100e09984014d102e6780d33808984048ca80e6d41138e4b9c625472014484d200e289c2258e09280780830c0b997054 11 2047 5 31 11 2047 21 2097151
def cc_20_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e0440e08704082041020810018004002000fc16272f09780bc05a12d01680ac213108044001820a085002800c20408104080001 0x32a101da078d00307d82e30a131ec038fc13462c223f6935fa48afc9497dca0bec135ec094fa8467d022bb40f9f3064a802a44c13162078360247125c3d0140f894026040f604400c0a416d760a6ab04a5981d28c02575eb2b50295680caabb25399f284a793a4449b1604b8352450105e8042ec00139ff09aff04c724253fa119fc08af904460c213e20f944074f80363b4193de0b892054f702607c113da079eb03ac2b447a0283b813185690f29387909a372171ad0689304c 13 8191 6 63 10 1023 21 2097151
def cc_20_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xb40ae3ae0ae0a83a61a2267e6606226205e25c15c05c05a15815611fc1a21811611410e30e00a20a0062060022020001 0x87cd221e3403d80c21c14c86c510200181d09618504c6d41122b35d8a8d56292598989462515e8905760d1557ac549d014a6b85195c13e4084c8a212a15449a230568341562204e72c12a2104665810a2003e5200ea1d0363cc0ca1a02e2580aa1902609c08a1801e7ac075973546b40d1974506b00d1340441500500335c00c1720d45e7b51761635d78cd65b8355854d461434d84cd161225d5b89652d2558449461015d3505647815583c5460e05e8081760e04e8341260504280c105cf03a6ac0d95902e400088a101a144058e20547ec111fa0447e4151f8044820911f70541f00920605c7d40d20405c7d0110030547d8111b5044 12 4095 5 31 11 2047 22 4194303
def cc_20_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xa205102881440982cc02600b20560ab01484a014e0a6053009804a089704802010e0860430018008103041020800208100002000 0x23e05c8f41523c04c8ec1100a01c9248f64623a9e88da782359dc57a7615d9d45726f15a9b855a6d1559ac5526415298c53a6014d97c5325914a96051a5514594c5124c14292c4fa4913d9204ba4612d2d80764101a9000663f0188e805a390158e005009011619152350507700f18635c6e4171180241e41721845e8051763635d8d0d55bb34d8ccd2632345784d053324d8c4926302455a89047e14d8bc5262e1453385062505a8901660e0568041460e04688c115db03e6840c95102a458098b401e0dc04a2c154384170740248a091227124818112040546100e0e1254 13 8191 6 63 11 2047 22 4194303
def cc_20_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0e0e0e0e0bdb8b8b88e887a7878787878784e48483a38382a28282828050000 0x9795c975549714496c189681495d5c959549414c91d2c908188ec1491d2a951269495c945549414c93d2c93818934149295400d3491d4400d249155c9115490d4c9094410414 8 255 3 7 9 511 20 1048575
def cc_20_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a045010c88403e11f00e847403029800c006003001800c004c52600d186802c21600b005802c01600b0028c1400a0050000a000 0x15d35eae5ad56ed66b66b158b56ac1a955cd46ac6a153b4ea99a5544d26a16914e346a6da152ed069568149a5aa452b5168fa4847b4794aa34a35184fa4b27b4612ea2c94cf448a782434303ea141ed080f0840722c8359fc194fc0c67d0612a1449ec9e4d8552792793a154988a64ae512450311f0149d0aa4e653272289388189c00a4d4572612992b1449289e4880623d0292512d9b092cd4572692993414499c9e4cc062650293115c984aa4b8512430311e014 13 8191 6 63 10 1023 21 2097151
def cc_20_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xf0f0cdbab8b8b895908280797871706968615951505050502d28282828282805 0xa811629f450a60d329e04ca7410290148a384929a458a651429824ca1c13280040a404aa96126a50d4292250a40d028e24000c4f00313ca28d6289350a20d22873400408f283358a08d4281348a00d005a03c 8 255 3 7 11 2047 22 4194303
def cc_20_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x88442211076ba1d0c56030180c060275148832980a45028140a02d140a05028028000000 0xae1172be348af4d12bc048aec112a5458a69142b824ca2813283040abd172b535cad0d42b305cac814294358a488d2a4458a65142af24ca2413282040a508f6ad235aacd72aa354a8cd32a9038aa00d2a5458a91142a324ca2013281040 9 511 3 7 11 2047 22 4194303
def cc_20_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xd6da0740661c8390320640c8180b00600c01802b2d60ac1582b04c598130241480900f1983300600c0161016 0x5f0d6af76ad7925ebbd2d5dc95aed4a57624ebad255d091ae34856223e9251edb64eada2734613692498d1849ac524a3002db8814dbe09482043279249ec924f24d2d70b96b050b50a65a65129226969018b440a59ed72ce6a927938b341c5980d2ca03164814abdac570d429869151b401681e0200c26a2b93a154940a64b85100a03020814b08ac582542dd4956e246b6d1f5b48f68b46b23232b64af5b056ad52ad68152b2ca759052ac728d63142b149b5164d6c425d2312d2f00ed86066c002a09811 11 2047 5 31 10 1023 21 2097151
def cc_20_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8740a70ce09c08d900a00400801002002ca580b012224048090120240480710e01c03807004508010020002 0x151b40c001e5fe0c01c0302781400c9262ed27156838124dbf12562691b1148b8815ec3cad61855b062a58194ec08a6e024fac62757f136930995fa4bafc25a6001dbec0cdf40541502333a34bd9a45ead12674917a048bcc225e20a2f00497504cba4205ce972e64a947124b94145c8092e149170240 11 2047 5 31 10 1023 21 2097151
def cc_20_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xc03802e15a1b408f110201400708e01a1340604c0180300600a1140280500a014014a2805002400200000000 0x324c00c5331d01801cd133745ecd916b31456cb914b2d35aca4d5b1c34ebf4d372824dbac9269c245c8c9072123dc7c8d71e14ec0c5371e13ec704e713132c444c6dc12aa3449b1b04d24012464045c68105d103968c0c718134c588d2a3134c505331214cc381730d050c2c5330a13cc244d308018c1c0530535cc10d501e0381ac0d003144 11 2047 5 31 11 2047 22 4194303
def cc_20_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xd03a03025e1bc17813e2604c0981302604c0790f01e0306600c018030048c90120240480900660c010420002 0x19f924d011ce7c8c73d27b8e9350700e6aad2753683a924ed4526e38916fc4856ea3aa3d1b6a057b4d2b5a6156d1ca968c51b1c28ba293eb209d6884da59265a192ebf09698807742035a0819cf00c67605b3a02b9c81406c08e6a973344a19985ccc828658d133007197834cb1a86565432a0a193a5cc992a4b89128e24992828c9012644d325c68190040 11 2047 5 31 10 1023 21 2097151
def cc_20_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x8004002000f437613b01d02d8429112088823831a08b085802c01600908480240120090048010508003041020800010000000000 0xd749735c2540788f00834074c120b2240d64d2b5834674c8e4c6231de116b76456dd4d7b7435ddc4d736e35adb4d5b6c355dacd5368352d0cd3b0234dd9c93765245a9c8f764239d8c8d6e3231d4852b51149c7851b02141c784db46135748125a40411a80f76003ad7c0e75e038d6c0db5a035d5c0d08c031a604d340018cfc06354234c884d33e018c504d312144cf40634f018d380532c144d2c4f34a134d240634801493c4a298348c745104f014 13 8191 6 63 11 2047 22 4194303
def cc_20_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x942c80a4011c18621d98d846812e1950890648024010088004001a18d005062801400a003861810c004081820c00600300006000 0x38204ce041138003cdfc0d02001c1f0542270581301037c34ddecd16270491bc107b345dec5157ae359eb4d47a625de2896bab256ea0957a715ee98577a514ee90537a214cd1c52ba1146e805179f144c1850b9e13ee6c4f79a13cb404eb98136e544d78c1349904cb8b12ee284b62605981c144ce01de1406b84019e0c0637e016df40577a01407c0470b344d64110b2034dc8d3377050d600d372354c2cd2304354d880e35d034dccd2b72346c10d5370038dbc0d30535cd840e35c034c14d736a038da40d250344c60d33660409409336235cd84d506b034 13 8191 6 63 11 2047 22 4194303
def cc_20_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xf87c3e1a5d0682e770b845a211080c01e2f078384d06028940a050280140000000000000 0x73a5339c28949134e1c0c700052b86a1c8258e652871e57397299cb14499c9e70c0637f029c9840e441471c1039469bc9345e4124d5a9078f29bc69458a024c1010403249c494ce20a270e4f3862682a014 9 511 4 15 10 1023 21 2097151
def cc_20_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a28818808808428408408408407c449a4233e23643603412e32a22a02812802612032001c21820e50e00a20a0005000 0x315ced81402645ced91707905cee0937b7245ed8527a9141ef917b8b45df18d776e359cc4d57c5351f10976ef259ac4957c3251f04937c0245efc57ba715defc53bbe149eac50ba8141ef417bbc05deec170960591e0157ba052ee4147b5050c1455394134df005393134130053a314ce484d3b2050dec05391134e40513b0134ebc0e399144ae04d3ac15ce384d3aa15ce344d3a905000c5538f134e8d1530535ccb05139d13ce5c4d389018e080537334de8cd170b14ce704f396134e2006381014 12 4095 5 31 11 2047 22 4194303
def cc_20_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xe2dc03806c2d81a0b30e41c4378af05e0b07602c0580b01602c04e584d082008da180300600a114018811001 0xf2917ba645dcdcd37ea349f9cd1768341f98977e5255ae8937e2249f84916ed241f5c56bd6159efc55ba6151efc51bd51451f8137e0049f7c11492041c10573dc050abc4d3da038f084d3ac144ea85507905c09814304354f500e3d3034abcd63cf348f38d03cd03cf300c30b14ccb05126713ca484d02001815005074158f75177db455f64d67d8351f5c97bd625def89578a252f5455bbe155f4853b4d14af4451b0f142f404fad813af2c4da6f132f284bb8a12d8a416609051350077c9019f20054270119d0953c245cee014274450edc1000335c 11 2047 5 31 11 2047 22 4194303
def cc_20_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e04605f10f807c03e01f00e457203901c80e407203901a0ac8264031056881e60e0070038014208083041800c00018000000000 0xff80c2011a54003467fe47aff48d5aa09ca961313ac0726980c5fd92e3fa2547f2250fe0490868123f415c7e62a83904b1f900c3f10142524807541208a0a03ee34a7da68c7544e48e098c2c45a8548ad038d36061a542834684a68b08c97a1112ec1f25c8324b506095a0b92ac162548204a503c93a07126c0d23e81847ad4c5258a8a0ae312d8122550204a60389440412680624aff0491260909d404934a0825800b5fb8153f60297ea050fc0099f7812bec0241c6042fa4171f402826a4547608b89a8971f20143e3024 13 8191 6 63 11 2047 23 8388607
def cc_20_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x84422110884395c0bd5c2e170b85c2e12a9041200f2783c154a050281404c0b040200200 0x20f25483a4a20e1248360a20d02482a9720512880a491fd0287e60920aa5c8284a2099248240a208824006911ff9240068d205a5c814951471247f20a1f902480c572029547fe5312792c7f0061f8814546901aa14862c50200840 9 511 3 7 10 1023 22 4194303
def cc_20_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x8008008008007847807617227207016e16e06e06a26a06a06242fa2832421c41c01a11a01811231200e2045040040002 0x87c2b90f45421e02e43b05000649800c9321782025c1441d46990bcd309302642f23984c462d984f59009ac4045e87e8b50e915a1ca2943734e81a69b0e093a07926c3823e86e4730a08ca12918c3614d590292a705161a8a0b6513d63e26b0d013a19826c3204c2840924941161882143004185c081090912010923ee024802248450092101264001248560a0fb4092149263fe12484e498ff449213020420354848691078952058944061247f6050fd0092109a5420346 12 4095 5 31 11 2047 23 8388607
def cc_20_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x9409406966806806426216016006005a35a05a05625605605224664604604604604603c53c03a107a060060060003000 0x2351af46935a8cc6ad18cd4a269a740e34d8b049515c9261c12340e24187046d1388d5b38a6b2114554e27b1804e62f89aac613125607b1780e62e81a93e0318864b91681421491a4272448866891581222a8224530288a40484981307502041525c83c4a893c4a1470920e402821a04912c962251282982488920591200809092445b45a8b28ad160d3a2b9a6c3734581868515097a2892d45025689e4a513891a1b922c4d23e81847ad545258b8a0aeb12d89825311c4952c8909d704934e0825980b623014c450251d604310cd1221024441044 12 4095 5 31 11 2047 23 8388607
def cc_20_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xb79682c0d80ac339260cc09813024144284308210420786f01e011620040080100184300600630c018001800 0x48745e8e68bb244d76349acc3a35591c6a3234d36451a2c8925e8f24bb22493a43924c7c2428f44832185756c0acab11559022a2f94535e00a2af712d52224b200174a402c92d0558fe0a28a812505020c7d25c8f64b9090d22219a20f604826808800c9523b0264750401e80504600900191a2b82508e00591bc0823c1aec7235a8f86ad1e8d563c92f47825d8ee49d13c92a3a1234102428e647d1c88f5ec0acbad1515da25b1c44a637092a641212d405b1b40a6360128ed0218d00b919c142121a64650388c80689405323100c461014 11 2047 5 31 11 2047 23 8388607
def cc_20_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xd41a8350681cc388b10620b49606c058043880100200346680d01a0286484900e21c0380700e01c009800800 0x26713c55e4b12209508c01249724d91048af68525d78a08f412c9426bd280d76439aac7235293e4ad21c9564f12745124a93a48d06490a4e11f47223d7b22b2eb85457c09ea931355de25b26c4a64d092a6f1212dc05b2640aa4c014c9602892a04d250096498120f302183c6a92400e24781a41e4509184a122c140019ae00325c9100509d0552428a648414452426920c0624100a0e1454 11 2047 5 31 11 2047 23 8388607
def cc_20_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe05f02d890d88214005e86e837013801b04cc36603301902c806403201786bc05e02f01780b035412a014829440710204004000 0x1300d365f9a54be34697a68b3311766522d4d045699c8ab334d7a661aeccb34e99469b18c8f66491ccc8235820462da04f66389ccc613560c2627840f66281d4c40399860713080da6081acbc0343060630551525282a15504496a6912e41425202244334495c0912a41125aa2a41535c84269b2d4d16121ae4ad0389500689a8572571a44ad3442680883d8d325491c4a82341c48a08b0160aa9a022c3492e068329493652122c9c45e8f08bb2e8d765c1aac4034d96e6952d8d265a1a44b334696468b2c4d12319a0ca125a9404b322495a3c128c8924693e48af98575e08aaaba14d9602932bc515680a0a2b0594160a24cc136560254ab04995409129c11a53022ca30442880831f49123d92a497028 13 8191 6 63 11 2047 23 8388607
def cc_20_38 : Nat → List (Nat × Nat) := unpackCursorV4 0x920c806383142880c20a0830408204005e08c0c1920c005042801010800304180081040020010008003041800c00018000000000 0x19ae00335c8866a9230d520f12a304454656488cb0510caa2e1b905c46a2b87a0530cb82a1b504497249b22c9162d11cc2b2317b8292ec8505bb89eb2a13546a09a628114f401e9f30359ba8bd32d1766f1af4cd35d9bc69d374d26681a14ce3419b84bb1449661d12acdb25197049b2289162c91cc2a2319b42bad34565988aacd91517b6292ec4505bb09eb291359b00bd35c1766b02e1cb0593700ab35414a6a028cd305046809a84c114f381e9b40359a26b92f80d2679ae4bd0340066a93000d0019a24bf03435a0693009725f92618423c 13 8191 6 63 11 2047 23 8388607
def cc_20_39 : Nat → List (Nat × Nat) := unpackCursorV4 0x9009008a38a08a08a08a08438218204fa4c14a14624224204204203c33c03c036336034134001a 0x82a4b93e00a27b8123054509e60993c8100c302e4ea45e9988bb3b4d6a761accde3569986a3378d1a759a2cba25d91a4ab1009367b124cf524589e482f74565d98a8b3714d9e82933c4515a38a0a3605d4280aa6ec13678024cef045392083344d12679aa1b905c32a0a06100e0d681a4243409d007939c0c1858a64e50189c802861413276a2f4ec45d9ba8ab32914a759ab4dd3559d469d328d362d924c2c2418d247b3a48e67311ac192316f029acb4515b709ece31399c426ac3c4c4f48269b60453c607b3840e67001a996031 12 4095 5 31 11 2047 23 8388607
def cur_20 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_20_39 (Nat.sub p 1248)) (cc_20_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_20_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_20_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_20_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_20_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_20_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_20_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_20_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_20_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_20_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_20_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_20_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_20_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_20_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_20_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_20_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_20_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_20_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_20_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_20_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_20_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_20_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_20_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_20_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_20_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_20_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_20_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_20_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_20_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_20_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_20_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_20_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_20_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_20_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_20_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_20_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_20_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_20_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_20_0 p) (Nat.blt p 32)
def f_20 : Nat → Nat × Nat := unpackForestF 0x27b8289ee09277a499de916779499e4132790409de516778499de11400b4f9c117a7045d9c0d5a7034e9c08e67383c9ce0c2702359c8062720149c04e6701359c00e670035002d2e69b4e9a6d2669a5d9a69466995d9a65466985e9a61766985c9a614a698519a614000b479a2d725e45699ed725e455978d7a5e35d978d3a5e34d9788e65e2359784e65e1359780ea5e0399780e25e0369780d65eb4d97ad2a5eb4697ad165e034002d0e51b5d97214251b55946d2a51b4996ad1651b48946d1a51b45946d125194994651656b4895ad125184a946126518489508e25423494611a518459489365224594611000a4f926d7a49b5d92695a49a4e92691a49a3e9264a6499259260aa4982992e9364982892609a4982592609000a4b8fed764783891e0d23fb518fed3645a509161423fb458fe93a440288fe9263f95d90453241144904062410148fe5463f85d8fe14400a478fa972363568f6972363558d897a3625d8d893a3a84c8ea102362468d88fa3623d8d84a63782c8de082361258d80a63602500290e2eb5e8bad6a3385c8ce1422eb568c80e2320348bad4a308188c20522e9398ba4d62e8398ba0d400a3f88b16a2d05088b15a22b4e88ad362a8488aa11222a5e8a40a22902488a96a22a5688a94a22a4688a8fa22929890962242508900b22402088a4962282988a09400a3b882d12208488821121745e85d16a1d95c8765421d85c8761421745685d14a1723e85c8e61714d85c5061704e85c1361704c85c10a1704185e8e6170400028ddf645a856141f6456852931f634684c932130407d8d16123487d8979f625d840d2a103467d89720d2548344a20d1248340a20d0247d8969f62567d8955f62548229720892882249208828822091f62527d8939f624d7d88f9f623d814972052547d84a9f61297d84a20295c80a551f61267d8495feb4a802101feb467fa8f5ff0307fa8d5f61247f0971fc2547f04a1fc1247d80a9f60297d80a1f895c7e2551f88187e2051f60267d8095f6b4a7dad19f60240028cdefb497d0171f40507bed15efa5d7be955f18287c6091efa497be915ef8497be1140094f791175ee050791155ed038790d65e4351790979e425d790559e98387a60d1e414e790519e413e798d21e63407980f1e60307904d9e412e790065e401500252ddab5d76ad45daa5d76a945e145c76a935daa4576a539da94976a179da85d76a171da85276a145db24d76c915db14976a140009476f5175d90506f5155d793475e0e1bd3596f4d45d615c6f4959d495c752141bd2556f4579bd15d6f4539bd14d746d15bd14c6f4519bd1456f4511bd13e738531ce1446f44f5bd13c732941bd13672c531cb1446f44d5c6b4d726101c6b457220a1c6a4971a535c704071a515bd1346f44b9bd12d70c531c314470c4f1c31346f4069bd0196f4061bf84c6fe111bf83c6fe0d1bd0166f4055bdb4d6f6d15bd01400250dabc5a6ee141abc566aed79abb5d6e4d29b93466aed71b78386de0d1abb5a6aed59abb556aed51b48386d20d1abb526ae935b30406ae915aba396ae8d5b0b5c6c2d51ab83a6ae0e5ab8386b8971ae2546ae0d9ab8356b0d29ac3466ae0d00093f672d25aa234672d059ca4e6729359c95e69c061a70146725699c9566904f1a4134690061a40146725499c9466724f99c9366724b99c81a6720659ea3967e4919ea3167a4f59c8186720599c8156720500093b6351798d45a66497199250664171990506351599783865e0d18d452634d699535065454195050634d598d24d648971922546480a1920246349059134c6348f5900406348d58d13e63a0618d1396341358d0410024dd8c1345f4d258b2345f4d058a14c5f49198914c5f49157d15e5f45698685c61a1417d15660e5318393c60e4d18381860e0517d152608d71823545f45397d14d5f44f97f83c5fe0c17d1365f44b97d12d5f40657d0150024cd6fb5a5bed5979b485e6d11798485e61116fa5e5e00a1780245be9696fa565be9496fa4e5be9297484c5d21016fa465c8971722545c80a1720245be9096f8295c0921702405be0940092f580929602465808f96023d5805796015a5ac1716b0505805596894c5a2511688185a205160152598d71663545980e166034580539648185920516014a580519601425804d96012e58006560958582541600150024ad5db48576d115d8485761113eb5e4fad695c24c4fad653eb58564d7159350564171590504fad593eb5255e9313eb5155a8d53eb50550d71543545500e1540344fad393eb4a54716151c505469313eb494fad214ec5853b1414e84c53a1013eb464fad094c4585311414c24c4fad054b1264fad014a3504fa969492504fa959483404fa529472404fa5193e92e4fa4a543b5850ed4143b4850ed013e83e4fa0f53e83c500d6140350500d21403404fa0c93e8314fa0c0009274f64f11c2364f24f11c2354705791c15d470571381544e0531381444e0061380144705691c156470555361254705513295c4ca531329444ca4f1328184ca0511c1524705393095c4c25511c14d4705312d15c4b45512d1444b40612d0144705291c1464ac5712b1544705152a1264705112695c49a5512694c49a4b12681849a0511c1424704f9251544704f51c12e48e5111c12d48457121154484531211444700691c0194700611d85c4761511d84c4761111c0164700551c01400248d1735d46a1411735545cd251734545c9251724545c5251714500213d16154430d750c35543096513a4444e4910c2514305790c15d4301590c04e4301190c03e43cd210f3404300d90d94c4365110c02e4300990c01e00212d06b5d41ad4506b4d41ad1506a5d41a9450695d41a5450684e41a124008473d6d74f5b553d6965042443d69450305c3d65590205c3d6554f585e3d6174f584e3d6134f584c3d6118f58453e6934f9a453e6524fc1343e6504f984d3e6118f98453e60c8f58443d60f8f58363d60b8f58263d6078f60443d6074008433b3168f40503b3158ecb5e3c84e0f21343b2d68ecb563b2d48eca393b28d4ec9393b24d4ee3543b2178ed0443b21480083f37ed24eaa343aa4d0dfb413a6510dfa4d37e914df95a37e558df94e37e534df85e37e168df85637e148df84638c970e325437e0f8df83637e0b8e0a58382940df82637e0780083b378920de244353178d4c5a372170d4c56353148d4b5a36ad40d4b56352934d4a41352534d494135e130d485a358d40d6244352158d483e3520e4008372f2d24d32342f2d04bca4d2f2914d10442f2578d01442f2548cf04c2f2518ce04c2f2514bc85e2f2174bc85c32e150bc85a328140ca0402f2158bc8553108e4c81243108c4c413d3104d4c404e3160d0c40423100d8c40352f2150c205c308130c201c2f2148bc84e302150bc84d2f20f8bc8362f20b8bc8262f2078bd0542f2074008332ecd20bb3442a6978a9a5d2e0d28b83462e28d0b80462a6970a9a5a2a6958a9a552a6950a9a522a6938b3a5c2ce950a9a4a2a6918b0a5c2c2950b09282c2490a9a422a64a4a99252ba970a985a2b68d0ad14c2a6158ac15c2a6138aa25c2aa530aa0542a61080082f270578a80442705489c14a270518a625c2704f89c13d2701789c05a270158a284c28a1109c0522701389c04a2701189f85c27e1509c0422700d89d94c2765109c02e2700989c01e0020ac9a348268d109a044208d788235a25cd709735025c57097150208d5882352208d388234a25293082349208d209304c208d1891a5c24695082342242930823412389348e24523a5108e026208d008213d2084c48ba4822e8c08205e224d008a2302241108903c20814887b4021e0f08204a216900861442168c08204620cd008413420e8c08315c2080b88202900209c6c95a2021706c9561fe0d06c94e1fa5506c9421f4d007d03c1b24d87c03c1b24d47b0481b21787a01c1b21686c8561dc130770441dc0b0770241b21486c84e1b2128750401b21187205c1c81507202c1c80907201c1b210870a5c1c29506c83e1b20f46c82e1b89606e2501b20986c81e1b2074008231485786a94c1aa5105215a1485586794c19e5106793c19e4d052152198d70663541485385214d18cd346334518e910630361485305214a14851852145148510521421484f85e94c17a5105213a1484d85b95c16e5505b94c16e5105213216a0f05205e1625305903c1621105205215e5305204a15a9105603c14811853a5c1528d05414c14e1305203e14a5305203200207c4015a1005584014e13e150401421004e84e3401004d84d14c1004b84012d1001784005a1001584984c126110400521001384004a1001184685c11a15040042114970452541000f84285c10a1504284c10a1104003a1000d8400321000984001e00206c1d25e0749683e13c0749641d2580f21701d2560ec5303b1440749483a13c0749443794d0de514380440de0581d2500d6d7035b540d60d01d24e07492832c580cb14032a4c0ca9001d24607490830a5c0c29501d23e0748e82d3580b4d402d3480b4d002d03c0748d81d2320ac9402b02c074168291500a60d0291400741582795009e4e01d04e094940261400941502502c07410823a5008e0b01d03a082d0022024086d00209500824c01d0360789401f03407a5001e04c0740781d01900205c1c0440045781b1440045480114a06613001146060970180240044f8011320589401602c0044981502c0044940105e004168130500041581004c0401101003c0400d01001c0041480f0380041380e01c0041280104602c1700b05402c0f00b0340041080103e0040e808348020d00080300040d80505c0141500504c0141100501c0040c80394c00e5100102e0040b40101e0060500101d00204c0001f 11 11
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 1273 bds_20 (dagTraceF m_20 s_20 7 f_20) (cur_20 0) s_20 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_0 : treeBlockF 0 32 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_1 : treeBlockF 32 64 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_2 : treeBlockF 64 96 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_3 : treeBlockF 96 128 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_4 : treeBlockF 128 160 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_5 : treeBlockF 160 192 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_6 : treeBlockF 192 224 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_7 : treeBlockF 224 256 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_8 : treeBlockF 256 288 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_9 : treeBlockF 288 320 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_10 : treeBlockF 320 352 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_11 : treeBlockF 352 384 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_12 : treeBlockF 384 416 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_13 : treeBlockF 416 448 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_14 : treeBlockF 448 480 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_15 : treeBlockF 480 512 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_16 : treeBlockF 512 544 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_17 : treeBlockF 544 576 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_18 : treeBlockF 576 608 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_19 : treeBlockF 608 640 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_20 : treeBlockF 640 672 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_21 : treeBlockF 672 704 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_22 : treeBlockF 704 736 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_23 : treeBlockF 736 768 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_24 : treeBlockF 768 800 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_25 : treeBlockF 800 832 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_26 : treeBlockF 832 864 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_27 : treeBlockF 864 896 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_28 : treeBlockF 896 928 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_29 : treeBlockF 928 960 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_30 : treeBlockF 960 992 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_39 : treeBlockF 1248 1273 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) = true := by decide +kernel
theorem nj_20_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_20_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_20_1 h1 h2)
theorem nj_20_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_1 (fun _ h1 h2 => treeBlockF_at nb_20_2 h1 h2)
theorem nj_20_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_2 (fun _ h1 h2 => treeBlockF_at nb_20_3 h1 h2)
theorem nj_20_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_3 (fun _ h1 h2 => treeBlockF_at nb_20_4 h1 h2)
theorem nj_20_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_4 (fun _ h1 h2 => treeBlockF_at nb_20_5 h1 h2)
theorem nj_20_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_5 (fun _ h1 h2 => treeBlockF_at nb_20_6 h1 h2)
theorem nj_20_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_6 (fun _ h1 h2 => treeBlockF_at nb_20_7 h1 h2)
theorem nj_20_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_7 (fun _ h1 h2 => treeBlockF_at nb_20_8 h1 h2)
theorem nj_20_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_8 (fun _ h1 h2 => treeBlockF_at nb_20_9 h1 h2)
theorem nj_20_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_9 (fun _ h1 h2 => treeBlockF_at nb_20_10 h1 h2)
theorem nj_20_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_10 (fun _ h1 h2 => treeBlockF_at nb_20_11 h1 h2)
theorem nj_20_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_11 (fun _ h1 h2 => treeBlockF_at nb_20_12 h1 h2)
theorem nj_20_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_12 (fun _ h1 h2 => treeBlockF_at nb_20_13 h1 h2)
theorem nj_20_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_13 (fun _ h1 h2 => treeBlockF_at nb_20_14 h1 h2)
theorem nj_20_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_14 (fun _ h1 h2 => treeBlockF_at nb_20_15 h1 h2)
theorem nj_20_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_15 (fun _ h1 h2 => treeBlockF_at nb_20_16 h1 h2)
theorem nj_20_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_16 (fun _ h1 h2 => treeBlockF_at nb_20_17 h1 h2)
theorem nj_20_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_17 (fun _ h1 h2 => treeBlockF_at nb_20_18 h1 h2)
theorem nj_20_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_18 (fun _ h1 h2 => treeBlockF_at nb_20_19 h1 h2)
theorem nj_20_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_19 (fun _ h1 h2 => treeBlockF_at nb_20_20 h1 h2)
theorem nj_20_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_20 (fun _ h1 h2 => treeBlockF_at nb_20_21 h1 h2)
theorem nj_20_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_21 (fun _ h1 h2 => treeBlockF_at nb_20_22 h1 h2)
theorem nj_20_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_22 (fun _ h1 h2 => treeBlockF_at nb_20_23 h1 h2)
theorem nj_20_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_23 (fun _ h1 h2 => treeBlockF_at nb_20_24 h1 h2)
theorem nj_20_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_24 (fun _ h1 h2 => treeBlockF_at nb_20_25 h1 h2)
theorem nj_20_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_25 (fun _ h1 h2 => treeBlockF_at nb_20_26 h1 h2)
theorem nj_20_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_26 (fun _ h1 h2 => treeBlockF_at nb_20_27 h1 h2)
theorem nj_20_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_27 (fun _ h1 h2 => treeBlockF_at nb_20_28 h1 h2)
theorem nj_20_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_28 (fun _ h1 h2 => treeBlockF_at nb_20_29 h1 h2)
theorem nj_20_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_29 (fun _ h1 h2 => treeBlockF_at nb_20_30 h1 h2)
theorem nj_20_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_30 (fun _ h1 h2 => treeBlockF_at nb_20_31 h1 h2)
theorem nj_20_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_31 (fun _ h1 h2 => treeBlockF_at nb_20_32 h1 h2)
theorem nj_20_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_32 (fun _ h1 h2 => treeBlockF_at nb_20_33 h1 h2)
theorem nj_20_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_33 (fun _ h1 h2 => treeBlockF_at nb_20_34 h1 h2)
theorem nj_20_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_34 (fun _ h1 h2 => treeBlockF_at nb_20_35 h1 h2)
theorem nj_20_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_35 (fun _ h1 h2 => treeBlockF_at nb_20_36 h1 h2)
theorem nj_20_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_36 (fun _ h1 h2 => treeBlockF_at nb_20_37 h1 h2)
theorem nj_20_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_37 (fun _ h1 h2 => treeBlockF_at nb_20_38 h1 h2)
theorem nj_20_39 : ∀ i, 0 ≤ i → i < 1273 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := block_join nj_20_38 (fun _ h1 h2 => treeBlockF_at nb_20_39 h1 h2)
theorem nc_20 : ∀ i, 0 ≤ i → i < 1273 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 1273 (dagTraceF m_20 s_20 7 f_20) cur_20) i = true := nj_20_39
theorem lb_20 : LowerBin m_20 s_20 g_20 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xff00ff00ff00ff0
def s_21 : List Nat := [0x550055005500550, 0x330033003300330, 0xf000f000f000f0, 0xff000000ff0, 0xff00ff0]
def g_21 : Nat := 0x110053003500f70
def ep_21 : Nat := 0x2400a400000042000000c200000000000000000000000000000000001100030030000200110050000500040
theorem epk_21 : ep_21 = edgePack 0xff00ff00ff00ff0 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_21 : KnownBin bds_21 := by intro b hb; simp [bds_21] at hb
theorem sub_21 : ∀ b ∈ bds_21, 0xff00ff00ff00ff0 &&& b.1 = b.1 := by intro b hb; simp [bds_21] at hb
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_21] at hb
def cc_21_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9604b025812c09604b025811c48e047023811c08e047023810c486043021810c08603f11f80fc07e03e05f00f807a0a9500d0001 0x361301a0880c83c0601a026170120a80883c0401a01a1700c0a80584c02822006090030280292d008950424981f24a0f05e0742d038158170a40b04e054250281180f0840703e0241d0100d8070640302e014168080780203b89b4fc19a5dfad1ed668765a4fae525d5c91e9a48743a3f9ad1dcb28de3c4671a94f8a8a5c4251e122870113f7cc9dbbc4ddc8266da92f64895aee49d55246a584f50025a6a11d260868c83f4281d9ee0dce10666702f2a41591c09c6a0462c81f1100d84605c010260001f 13 8191 6 63 10 1023 21 2097151
def cc_21_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa81502a04c49813026048290120240480901012003e17c0f81e0bc0742e81d0381700d85a085808008410001 0x1f9ae3e3507a4b8f0941c91c382346a8b0d11419926322405a478b44f1411e2813c060580c0b2092f4025a764ace8949b9273624a6248cc0909791f2e23a58472ac8e1511b292324e462988c120970412d4a05c180b5280f24019420247c04510162002c 11 2047 5 31 11 2047 19 524287
def cc_21_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xd05a0340680c84f51d0b81700e01c0380700e01c0380700e01c0342680d01a0302584b002a04008000800000 0xc0532f944b8572d954d257b415ace55b3152ca53b214ac651b1142c24faf13aba4dad1328a4b8292db00aab8294a09828214a05a30154405100249a1726054921324044508e16a30b04bab92d484941122ac17aa85aa815a9852a413a884aa011a78429c0fa583a940da38328c09920258a078101d869221244 11 2047 5 31 10 1023 18 262143
def cc_21_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x94128250424841082103e27c0f81e0bc0742e81c0b80700d09a0302030000000000000000000000000000000 0x3f84c7e088fa0b1f0123c82c78048ea0700c1a16a306f0b8dc151b0aa018148d473188c62cad449567227ad64ea1c9b42935830bd0216a002b3d8527a09cee129d8233a0427307ce40f5c4172382a7004c0e089b40f3581d 11 2047 5 31 10 1023 19 524287
def cc_21_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c128a504a0903202404808c318220c4088108600be11f0380608a1140204400610c01042002104000400000 0x13e4e2789a49024974912a0f249200193c030794ed7a99ad50b56a06a53ad3a71a54db469a6851e8f9b51ecc93d5e272544d66098cb05e940a52612a44234803e7307b200ba3c14c3822850425a092100a4505c880790c0f210244101c 11 2047 5 31 10 1023 19 524287
def cc_21_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xd01a0340680d0171ac1561ac158291520a414829052094928250481900378600a11022004008010001000000 0xbe09d7a10af01d5d836ba05cd8089bc2e4201c750716c172d42a5905cb10a9600b2bc1214238cd473988c72caf65152c92959051b1c9f6313d8f26ad64cb142f6205dc30b98416b002b5f855b90a97014adc275a04ab308d5c10ab41b47835ac05c960aaac1304822aa03cd6076a0224b824a56b948d428cae51150 11 2047 5 31 10 1023 19 524287
def cc_21_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xc41883105e2bc1782f05e0bc1592b0541a8150290d014ac885101e2344588a09021c2380608c014228021802 0x6e928dc249b2973612a6b928d62492409254125415ce04bdbe96b792b6da52da49daa92b512369a42aa47ce48f4bc96e9129d124ab4487402d67856c70758c0e6401b390319004d5a094a0125f0548a08982552080a5e1547502976152e82a4402486068dc151b82a41050be09982101bc2e3601c 11 2047 5 31 10 1023 19 524287
def cc_21_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xec1d83b0760e45c0770bf87c0f05e03a1740e81d03a0740e81d03a060ac0170ae05c0b81702e058215010801 0x3f0d41f66800324c0182642517a108b503456812293e0d39c669b0124d6a924a6c91600482ff14d320a48c4515fc282fd05a7d02b3e4139d209af903e7c01cbd40c9e6062c802a488133d8131e8098ef03c7701a3b40b1d8048eb01c0182200c051d029ae214a7a8a33cc515e40bcf105a7802b3a8149d209ce804d7381f2b80e9cc06c740327281713c0a9c804c0f0227180f3880755008897024 11 2047 5 31 11 2047 21 2097151
def cc_21_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0bc0380700e0125230c6088308600c00801002003e17c0f81f03e01f0380700e01c03807006404408000800 0x9123890a34901388f9347e03492b5e9235a91b568f35285b4e7434d4ea3d8ea398e23569a311b93d8d9398d135311318b04a8a8497c846740417c83688035758147b0347a044758483a8288c15a8b9568b14e8a94d7c145711426493a499368a05e8985a8905688852880467c0458783e5a03a870363b8328682e2882a860260a8228581e7101d83a5c832508295c821507d8547e03449024 11 2047 5 31 10 1023 20 1048575
def cc_21_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xe83c0b806e1dc1b83706c1d42de9b0341680c8590301600c0170ae05c0b81702c102c0000000000000000000 0x3f00d0dc8a8a80443712e00cd70060b93645e9422ecfcd76486b3033559f1a8cf4975be4b2a12559e128cec926744833915d340ac8ec556702a33705e9802ecdc13a6c0933304298820c5c0e9f406ccf02e448114d0172640b8030544101400c0525e2bb2715a998ab4c455594274941369802f4bc1765c09d1104a968233a810a5807cb803a9581b1ec0ca5405c5302a9481305c08a5003d2701d 11 2047 5 31 11 2047 21 2097151
def cc_21_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xac0aa1aa0aa0a62a60a22a20a017187007007006e16c16a1681680680398361341340321320320301300300300018000 0x62695c14cad8a2564910062482d130bb1255d091aba47b5823ab911b5c08d6de2bd6c15ab58ab5a454ace29d6514ab20a357c50abc27d5d13dad0975604b5980728c0312d00ed5c066ac02a07011a90141bc9512e0486f450a0a2f4bd1761269b54349a99a2c78d06a24b35025153926d3c9269c48adb241208a6d345269828a66141a502d5241666e0ad2f0519b82352011596054960269a0224c8151d607084030a50af5245766c2ab271528c0a53f4519a027c8b132a402b4d81568e09d1304aa30233c410a8a07cc203aa201b2040ca8605c5502aa101307408a8203d2701d 12 4095 5 31 11 2047 21 2097151
def cc_21_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0340270cc1943282501b8302600b096028250090920240480710e01c0304600a11402044008010020040004 0xbfa38be93c0193c0193cc7b5ec735ac6b56c6352c534ec4b4ac2346c1b42bd23ead23dc115ac0156bf14ebe142bd93eaf13dbd92ebd129b9122b8121bc83d2583915035bc031b4124ba94cb993cb893cb7018b6814b512cb4138b312cb195cb1154b0818b0014 11 2047 5 31 10 1023 20 1048575
def cc_21_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xc4588310620c41882b3522a41482905012bc500a0102200400708e0182284500a01402801202004008000800 0x570532b22599d14ace0a366c4fb342659912eac891570532d025828138da12d6cc95b6449db1242d811f6bc8f6f446b58232d70af6ac56b542ada5152d20a768c53744299a114acf8a36785173028997142cb09b5e84d72a25d5812d6681ca340c4bc03b94019c980a8240472209190044c089262c4d2fe24988458c3a286181330a08181250 11 2047 5 31 11 2047 21 2097151
def cc_21_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0380300600b85686c0d80b00b5941261444788d11812c2580b0122240480901202402905008110018430003 0xbf924de028dd824be924c594ce3a5ee125ae0a56e0252dfa4edf24adea46dd242caa3eaea3ddc94adc146d813ad7939bd936ae931bd926cb1251782ddb829db02523821cea44b5124ce134cd944ba934d0244b3124cc944b9924b8934b5148d694cd6144d494cd4144d3818d3014ad944ad944b3140cd93cd0130 11 2047 5 31 10 1023 20 1048575
def cc_21_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x9b530250ca09032024048090120240480900f95f03c1742e81d0381700e006b0c0180300600c008810010801 0xf922f7c516bd88adeb452f09a7730d37d449bbe249c2122fa4907d0473e7231f30ad78c55bc429dd014df109f7844e7b8265da131dc0975d048bc009a5104918822f7c107ba299db14ceb09e7544d3a8259d3018e900a00c512cc25003124e7926f2c92bb848dda245d891d5f08dbb22bdd815aeb8ab74454ba029dcf14de709f65c4eb9a26d5f132e609772c4b4c403bca019e480a83c0478c499c5244e201470c093022498b134 11 2047 5 31 11 2047 21 2097151
def cc_21_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x983286504a09412825048190120240198300600c0180300600820e1144280408801002004004204200400000 0x3b6511d4290b41308052d400959ff49cff24d78522b96909b947cbb2327f4af3f8569fb2acfd1527e4a33c2515f827cd093a7dc9b2ca4c9f625ce592d1900ebea065f402a0a8117c12e3de941ee0b8f68507949a2b6d118b268ada4c795a83c8940034980194c 11 2047 5 31 10 1023 21 2097151
def cc_21_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xe81c8790701e01c0380700e01b87706e08e9182304608c11823046078af01d0b816c2d05a03400b008410001 0x21e2b80195400c92436976154b50fa568752ac3857a1b2bb0d14e7e8a5432519d12850c13e6949d42e4d9692650b12e854968cc076140330981505c08c1c8e20d468f29348301c4160d209250ae2445fc922b8d02116bd0835a83dab414d49f669ce7b4d82124c0e9058a47b032398151ab748c5ff294ff149788a339e505e226cfc9356c8952fc4983707b0203980c1a89e0c5d4248ee934 11 2047 5 31 10 1023 21 2097151
def cc_21_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xd00d009da9c09c09c09c09c09c07547217017006e16e06c16c06c06c06c03d83c0382380361341321320320038020001 0x91cd364534a95cd1a5534595097a5125a94095a4a25292493a4724d9188fa4523d81c535e71456e84b64412990c4955f12134c0b64202a9040a6400288fc09a3e0258f4090740218b517a1b45d7c8d363b3498e8d160a34163c936392498e0915c02418d056a3315989455a1b15189451a32145104136370498d8114530418805121e1547504e16a1288d097a3325d89095615252804929e62466d08e9822368c855a241558c4539fc14a8c0519d81428bc4f9ab13a8b84d96c1328b44ba1512d1a00762c0198ac0541d011790511e51346044900335c00c5722445e8591762935d840d65ec3558a0d462725d7089658d2558989462515e8705762514e8905261f1428745060013a78c4d9b312a60049a2305d1541643b0558881462015c 12 4095 5 31 11 2047 22 4194303
def cc_21_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4348290520a409d93024148088510220440788f01e03c0780f01e028a408800c21041842084004208010001 0xc9326845e99d16a6645698d14a5e34e918d366225a98095a5f24e9249365f23e9788e6572329548c65d14d684525841459705065b04d2d01249b0459681065824c958932530289480924f23c9384a24d1249300a24b0245a04e18b13400c912481445984a17f12400c8d15c14c2480907512c 11 2047 5 31 11 2047 22 4194303
def cc_21_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xc4188310620b49682d05a0ac55829150198520a30c608c1182300fc1c0380510a01402805004308010010801 0x13f1289f4924f80a27b0493c1289dc920ea0a092048bf924825262b65120927acd1355989650cd6a856ad4234ea09a6cbcd16456853fa5e9e92d4f295a764a53aa4697922ce88fa4547b0414d7a0a2b7c4b673255391299c4944e049a6f24b37124594909aa0b66d053360251dc10cd41226908930a349949c4c84d2616a001a4c 11 2047 5 31 10 1023 21 2097151
def cc_21_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c08c08a18a057a5605605605225205205205205204854614604604224203e23e03e00f80c10c00a10a0062060060003 0x6f0b953b5da8dad558d5aaa6ab54a5ea9d2ed4c93a7649552a46929215488faa347ae012da88955424a6a02514f926a7892d3a49169242a805d4e82a9b60b69c0534d8251ec10d304e29726930a34a509c5264d2920714883462c9a490931684794193992098d32d7a966b54ab56a41a94e8d3a4769b4224aa0924cbe91a474832fa369d51ab144f68f27547139a349c5184da8b26b4513465c9893a0f689073440352b818c9e8d2584692b244a0ca249e9228109140044 12 4095 5 31 10 1023 21 2097151
def cc_21_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a28628418408404dc4c04c04c04634414214204204204201761601411401210e20e00a20a00a0062041021020020001 0x15215c1b81515204d2f41148212cb28d7ac835daccd56a3352a18d2a62346b1c95ab3255b1093a7a24ab0c91a51242b088faa323d7084b6c1129b004956c1215441753b05537c0b6bf02aaf80a6bd028af009abb025ae8090810219848d2b7038ad80d00335c00c972b345ea91176b835da58d6666355ad4d46b425eaa4976b424eacc926ac242aa89068523a9808dab215d6ac5658d155ac4546b005d308164a1055abc146ad25caac970840482a011003254aa01508202825c090032346044916a12c 12 4095 5 31 11 2047 22 4194303
def cc_21_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x9604b025812c096046163011804d026013009804c02505280940461230108425810088003041800c006001860c00210100080001 0xeb23cb744a2dc124b6c0a2da024bdd176f545abed15af9455be0d7af735dbd8d3af534da408f6f423abcc8e6f2238bc48daf0235bbc8d24a2318284f6ec13abac4e6ea138b9c4dae6135b944d1d11314780f6e003ab7c0e6de038b640dad8035b5c0d0ea0312a0112a835c210d32c9149aa0506c245ea9d1766834db54d26d4345a40d06ca25ab20966b4256a9c946b4246b1c9158f14db4c526d2145694504a704db4412ad0049b3c122ce046b34116cc0442e0106ad244aac952c905493c8e2c6138b144d16a12860449097024 13 8191 6 63 11 2047 22 4194303
def cc_21_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xc40ed1d0381700d85b0341680c8542a80500794f01e03c0780a2940280500a00a5140280500a014028002800 0x30445ebd91770535ebe0d770534ec10d26fb342be4d070325d9e896666255c089470115d7f0565ec155c00546ff05d44c16503055bf8146fc35cbe8d700335400cd1261234bb84e2e9134b900e2dd03493c8f2ed128ba0492e3028b70092ee238bb48d1e5134b880e2db0347508f2e9128ba0492e1028b68092e4238b8c8d2e2138b844d0fc034 11 2047 5 31 11 2047 22 4194303
def cc_21_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x6c0d81a0b40680d01a03404147c2f05e0306600c01612c0580b01602c00a80840080000000000000 0xc6c0a31a024c3d17af745dc48d6b11359c14d5af7351c14d1b103459a093719249c60916762417c853717149c58515fa14142413715049c5011511041bf0d12fa35493c8e2612347504e1e51343ac0e0fc034c384a30d124c4917b1145dc11156f5452c40d5b04355c3cd3af534da588f70c239c2c8d6512318404f70a139c244d5d81314900f708039c1c0d4f103100cd700335c 11 2047 5 31 11 2047 22 4194303
def cur_21 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_21_24 (Nat.sub p 768)) (cc_21_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_21_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_21_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_21_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_21_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_21_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_21_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_21_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_21_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_21_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_21_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_21_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_21_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_21_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_21_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_21_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_21_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_21_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_21_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_21_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_21_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_21_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_21_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_21_0 p) (Nat.blt p 32)
def f_21 : Nat → Nat × Nat := unpackForestF 0xc6814634093144938a245c50a4e28517140938a045005a7e0f17b078bb83b56c1da761a4a30d24983a39c1d1ae0e4e70726b83839c1c1a802d2efe69d7f349bf92edfc946fe2bb7f151bf82edfc1440168f7e35cb5e2b5f4d72d78ab6bb5eb5daedaed3ad769b6ba3ab5d1cdae8e2d746d6ba35b5d1a5da8e2ed4696b93ab5c9cdae4e2e825174124b5c9b5ae4d6d726970a38b851a5c24e2e12696b83ab5c1cdae0e2da2516d124b68145b4092d706d6b835b5c1a002d0ecc69366345b30a4d98516cc09566049b302459811acc08b6604400527d74d7ac90a95d35dae92b58a4e2c52695d24eae9235748faba2535d125ae8155740a6ba0515d026ae812d740900149757b5dad81c56c0d2af6a357a4eabd24d5e576af2a35785dabc2880291ead4b94db56aad2e536d569b4bd54054a6d2ed3693a9b48d4da3ea6d1ed364aa9b2534d928a6c935364969b2494d829a6c1280290e886bd4b938a5c9a510d6a886ad48938a449a5220e29106944352a209d5104e68827144136a209ad104d288073440350051fcd8d6a6c6ad3634ea0ca24d8d3680091400449b12f4f64a27b2493d8289ec124d896a6c4ad3b9289dc924d894a6c48d3623e9b0954d84a66c251361269b092cd84926c053360250051dcd2122690892d45e96a2d4b515a642713213496a294b496a616a12d2569691f4b48e65a29b2d14196826cb41040146f2c24c8f5a34ac9323d68b1ea5e948144a40923d4b51ea5692d1e4964a24b2492582892c1247a94a3d49d241448f526c7a8fa3d47b1e9298f492c7a0aa3d0531e8288f41347a0963d04800a338d9a4c6cd16364931b2458d824c6c1140129f15a5e8ad2ec5655a2b29d159468ac9f4564da2b25d158198ac0a80252e226bb113518892ec449462229d111498882ec441440128f1015c84d2b43c572134ab0995e84caec2653a1328d0993e84c9b4264ba1325b0981984c0a80250e036bd01b5a80dab4168e20b4690583882c1a406d4a0925101a4980d20c068e60346b0183980c1a8024fdf44b4fa2567d1273e8935f42bcfa15a7d0ab3e8549f428cfa13e7d09b3e84b9f4032fa0150049dbbf179df8b4f6a5c7b5283da171ed0a0efc5677e293be935df482efa3977d18bbe569e46a0f225077cab3be4f9df272ef84d77c208024dddd298e4a4676ca6392915c92bce495a724ab3a44f1d2268e912c7480c3a4051c92a4e494e724a6b924f9c926ce492e72496b92065c902a009336d92f386931c3488e182870c1236c969b64acdb2526d92736c929b648cdd8286ec1236c909b6294db1466d814b6c0940125ec9a5a64d2b32693993484c9a3e64d1eb26579ac298d614464cad326559a6298d31446980c34c051932a4c994e64ca6b2653193294d013064ca332651599294cc9466649f3324c99925cc994464ca13264d99325cc981964c0a8024ad90090c80445e1af2f0d69786acbc35262c9a2f0d3978694c2c586162830a13185080bc3465e1a12f0569814a0bc1565fd1c2f05397d278bc1425e0972f04a57807abc03100493aac92975298ab2465cc9e2ac8d971278ab235558af2da0616d028ab15a558ab2d44b1562a4b4138558a72cc4b156294ab146580ae2c055160030b0014558a12ac4f95627aad94c56ca22ac4b959488ab12d5580caac05401246a6349531a2aa40a14c4b2a625153124a989154c292a614500427a82579412baa0856504272821194107ca0836504172820994103c0084b4d9aea6cd45364ba9b2514d924a6c905362ba9b1514d82726c1240108e9a05c49cab264171272aa9385e49c2ea4e1392708c9383e49c1b24e0b92704c9381e49c0e80210d1a6bc8d35a469ab23e8e11f4688f93847c9a234d491a4728d2354689ca344d40107e8595a42cab2165390b29a8585e42c2d2161590b0a48584642c1f2160d90b05c8582642c0f0020ecf88bc7c45a4112e208941042b8821503e22b1f1148f849a7c2413e0a69f0504f80b47db503eda01f0158f807c7c0390041b9ec130e228c7a04c388a29c4178e20b4710563ac1e1d60d0eb058758243ac0e1c4148e209c7104d3881f1c40d8e205c710263880f1c40740106667a5e33d2d19e958dc2506e12433d2919e938d64b86b254358941ac490cf49467a4633d2119e4a4cf24a6785a33c2b0020bcaa472552312a8af154548aa294551462a89f1544f4aa0bc5505d2a82e154168c1080550562a82a974138ba0845d03a2e81b1740b8aa0a8550522a82716a170b50a85504a2a82315e170af0a85782c2bc12154108aa06c5502e2a813154078010565404423daf11ed68a26b851350288ae1445408f6ac47b522789c13c4d08f69c47b4a23da311ed088f27a4793125d2411e178950784785223c251249008f08c4782e23c1480209c6b47235a311acad1141706b2ac4403c1ac9b10c0f06b26a420481ac2f1040706b0b4358561f0260f81107c0583e0241ac290d6138780583c0241ac250d611875038358421ac1f0d60f46b05c358261b82e0dc1506b03c361541ac0e80208c5a2bc2d15a168ab0b45485a29c2d14a168a30b45085a27c2f94c17ca20b44e85a26c2d95c16caa0b44c80103e2292e1149688a178450b4228561142908a13845094228461142108a0f84c0b8260541141d08a0d848098240441141908a0984503c0081b10924084910244bc1225a0f1ae078d403c4b81e2500912b048948384701c23409127048928328b0194500c9260649002448c122420911f0488e82d278122390911c0488d8244641413c091188488c02403c120190040b8440b00224c1002c00892804178020b40105606026030110180780c0340082900413802094010460402e0201501007808034008210040f80a0b805054028260141100207401036008190040b80205a0101e00c0a004074010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 796 bds_21 (dagTraceF m_21 s_21 7 f_21) (cur_21 0) s_21 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_0 : treeBlockF 0 32 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_1 : treeBlockF 32 64 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_2 : treeBlockF 64 96 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_3 : treeBlockF 96 128 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_4 : treeBlockF 128 160 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_5 : treeBlockF 160 192 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_6 : treeBlockF 192 224 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_7 : treeBlockF 224 256 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_8 : treeBlockF 256 288 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_9 : treeBlockF 288 320 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_10 : treeBlockF 320 352 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_11 : treeBlockF 352 384 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_12 : treeBlockF 384 416 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_13 : treeBlockF 416 448 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_14 : treeBlockF 448 480 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_15 : treeBlockF 480 512 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_16 : treeBlockF 512 544 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_17 : treeBlockF 544 576 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_18 : treeBlockF 576 608 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_19 : treeBlockF 608 640 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_20 : treeBlockF 640 672 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_21 : treeBlockF 672 704 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_22 : treeBlockF 704 736 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_23 : treeBlockF 736 768 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_24 : treeBlockF 768 796 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
theorem nj_21_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_21_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_21_1 h1 h2)
theorem nj_21_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_1 (fun _ h1 h2 => treeBlockF_at nb_21_2 h1 h2)
theorem nj_21_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_2 (fun _ h1 h2 => treeBlockF_at nb_21_3 h1 h2)
theorem nj_21_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_3 (fun _ h1 h2 => treeBlockF_at nb_21_4 h1 h2)
theorem nj_21_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_4 (fun _ h1 h2 => treeBlockF_at nb_21_5 h1 h2)
theorem nj_21_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_5 (fun _ h1 h2 => treeBlockF_at nb_21_6 h1 h2)
theorem nj_21_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_6 (fun _ h1 h2 => treeBlockF_at nb_21_7 h1 h2)
theorem nj_21_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_7 (fun _ h1 h2 => treeBlockF_at nb_21_8 h1 h2)
theorem nj_21_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_8 (fun _ h1 h2 => treeBlockF_at nb_21_9 h1 h2)
theorem nj_21_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_9 (fun _ h1 h2 => treeBlockF_at nb_21_10 h1 h2)
theorem nj_21_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_10 (fun _ h1 h2 => treeBlockF_at nb_21_11 h1 h2)
theorem nj_21_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_11 (fun _ h1 h2 => treeBlockF_at nb_21_12 h1 h2)
theorem nj_21_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_12 (fun _ h1 h2 => treeBlockF_at nb_21_13 h1 h2)
theorem nj_21_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_13 (fun _ h1 h2 => treeBlockF_at nb_21_14 h1 h2)
theorem nj_21_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_14 (fun _ h1 h2 => treeBlockF_at nb_21_15 h1 h2)
theorem nj_21_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_15 (fun _ h1 h2 => treeBlockF_at nb_21_16 h1 h2)
theorem nj_21_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_16 (fun _ h1 h2 => treeBlockF_at nb_21_17 h1 h2)
theorem nj_21_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_17 (fun _ h1 h2 => treeBlockF_at nb_21_18 h1 h2)
theorem nj_21_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_18 (fun _ h1 h2 => treeBlockF_at nb_21_19 h1 h2)
theorem nj_21_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_19 (fun _ h1 h2 => treeBlockF_at nb_21_20 h1 h2)
theorem nj_21_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_20 (fun _ h1 h2 => treeBlockF_at nb_21_21 h1 h2)
theorem nj_21_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_21 (fun _ h1 h2 => treeBlockF_at nb_21_22 h1 h2)
theorem nj_21_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_22 (fun _ h1 h2 => treeBlockF_at nb_21_23 h1 h2)
theorem nj_21_24 : ∀ i, 0 ≤ i → i < 796 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_23 (fun _ h1 h2 => treeBlockF_at nb_21_24 h1 h2)
theorem nc_21 : ∀ i, 0 ≤ i → i < 796 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 796 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := nj_21_24
theorem lb_21 : LowerBin m_21 s_21 g_21 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xf0ff0f00f0ff0f0
def s_22 : List Nat := [0x505505005055050, 0x303303003033030, 0xf0f00000f0f0, 0xf00f0000f00f0, 0xf0ff0f0]
def g_22 : Nat := 0x10f1030030f5070
def ep_22 : Nat := 0x20040400000000000000000000e0020000c0020000000000000000001001030030000200100100000005040
theorem epk_22 : ep_22 = edgePack 0xf0ff0f00f0ff0f0 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_22 : KnownBin bds_22 := by intro b hb; simp [bds_22] at hb
theorem sub_22 : ∀ b ∈ bds_22, 0xf0ff0f00f0ff0f0 &&& b.1 = b.1 := by intro b hb; simp [bds_22] at hb
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_22] at hb
def cc_22_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb205806c01600ac15602b01580a61d302903480a4052027873c09e04d0a6813019804c025832c0960490a4812408e129780d0001 0x1e13803807806c0d00ca2c01845002e0800540700992e01225402205003c1300702200c13000604801c1700302a0041540060280f49281d92303823e06e4640d85681a0ab03114e0602840bc4e81689b00812d0042540ac4981489282705e04a0b40901580f82901d04e0340940581180a02101003e01a07402c0d80501900902e01005a0140780100ec3434f84a69705cd1df61a1be224f7a4496efc91dd8121b9b23f710476dd88dd9f119b3314f62e296c3051d758a1adc13f566276a304dd36099a2d12f42a2567c049ce80919c604f3660966a011cca02197803f2cc0765280dc9781991a02f20605635009c5a81189901f0c80360fc05c0080980001f 13 8191 6 63 11 2047 23 8388607
def cc_22_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa89a98919090827971706968685a514948414039383130292821202020202004 0x1f23c781278533a489c92430125005350b99934c81a2e0511029713cb016540b28091301c8c264411210790034 8 255 3 7 10 1023 17 131071
def cc_22_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa85502a0521a4148290520987286504a094128250405801001f0be07c0f05e03a1740e05c0380684c8580818 0xc06b97cd42e09a59458b08a15c132180a5425ca64a9489328922500249a2792852240164602c888a10c50018160302cc44bd8496af12b5d252b649d6892ab123552429e47d388ea611b4b2328025c144b6482f470528a0950811a08170902d8203d00065580929011 11 2047 5 31 11 2047 19 524287
def cc_22_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xf41f40d48cc2c42c40c40b83b80b80b80b80b80a84a80a80a80a029c19c09c09c09c08858808800a0080041001000000 0x1fda04213a8326d0413a04214003a7e06cfa07810090385c28038b84d0541c3c85c780a82e071d42e3a05473078e40d1bc2e370544d278d6171a82a3484c68088220725d254b2469447d268ca48af48952902951c51a34974612d4024a0448a2c2f4505d890b91016a182b428557c0a8f6149e8273b84a7608ce2109c01f3683a6c06cce0c99813200256503c040758c2225014 12 4095 6 63 10 1023 19 524287
def cc_22_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xe01b0b50ea0d02d69a0302584b0141280484808e11a1286408708e0182300508a00860080000000000000000 0x9e13457034460145003cb415eb315ab2156af152ae14ea914aa8146a7142a613ea513aa4136a11326512e0812da005a9f0569d04e9c0429b03a9a0368d02a8c029410260802141016660159823c84054830545c04c952444d0248205435044871542601480154150147f0348f4507e0543204c7d0542c0142a0240605406054260508204c870400705c0401c 11 2047 5 31 11 2047 20 1048575
def cc_22_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4b482904e2983302604c09428d1009e13c0780f01a2340680d01a0340490808c21422044008010010810801 0x30c2e61054c105980092fc0e5ea5cbc4a8060d00c0a5d13db6275a44db409ae785ecd0b59815b1c296304ec50958811af8215d83eba07b720b99c155c0260a0456e07ad80eb18444a029624f2c09a5695cac2a9564f2a89a2b84c1e2588605140120612ca32b944551200a3185c 11 2047 5 31 10 1023 19 524287
def cc_22_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xb81686c0d80b0158681d009852847f0e0182300508a014020440080100200400040000000000000000000000 0x1bc278da02c6d1a0371141b6480d902c6b8ae00c4f0060790035e7f9ad3e8d59f26a4f634e7a9a53c0d19de684d523e5b91ebb84f9d627ae713c5289c9304d5cc264e513172098384179be0a4dd04a6c0233580f97607ad602e6a814b48089a00429a01e1680934c0f1a2078ce01c6582632811192058c8024 11 2047 5 31 11 2047 21 2097151
def cc_22_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xe070381c0c26030180b1582c160b0582491180c0200c4603018048188c06030180482001 0xfe35cfd350fc15cfb150f8138f7134f4458f3450f214cf1140db0240c13ced25cec254500242e010ea14de9145e204ee0042de03ad90362e01ae80164d13ce3248e202ce013c 9 511 4 15 11 2047 20 1048575
def cc_22_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e08458408405585405215015004e14e04a24814804804614604604604034004004003c23c03a13a007a060060022001 0x484972404a91f1288f09236c0925c4bd2d25d9612e4ac96a544ad292559412a49c94a4c49d2324a9112347490a0847cba23d27896c704a63624aa11218981d4480e5ac06cba0316b01341c0959c028bf0148b228450971a6048d1034670284344e218268bf0382689e0304c0220411915e8c0a945c52a2a28d1313e8909eb544d56c2649b12e1789144417a200b50f0568702942c13a14095090468402141c0d9aa06b0602e368154140981a0450401e5b00ec0852202288e3024 12 4095 5 31 11 2047 21 2097151
def cc_22_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xb03602c0580b0160272ca2903202404808c31822095828040861082100184300410801002000200000000000 0x9f8509e83c9e0349d82c9d0249c81c0f1382e134018440b82001814a415ea39529b14d9814aa2146a11454e12e18122a085ea005a9f0569c0529b84e9b04d9a83e8403a9a0365f0329982e3882a990260a0229881e9801d5e2546b8248a02a6b8265e254718245ea5c5ea5c92a5c92254 11 2047 5 31 10 1023 20 1048575
def cc_22_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xe47c83716e0bd1782e0dc0b43682d0562ac158291501a0138641c6117c280408610c01801102000200000000 0xaa82c544152a40695d35ca782e53c13a8c0855503aad81b4580a9b804c8f01a2200b36c0908602955450aa026548d42a26814e034a712053d140064994d0240182659517ac88b562459b0a2c57d15abc8a55c451ad22852cd3a6269b5924d91924bc0916b04835714d548a4958516ac2835305aa802b53013a6e09b4c03ea581cd100ca840631502a6c0132380688402d490449f80a5191428a0994304c 11 2047 5 31 11 2047 21 2097151
def cc_22_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xa609689609229208e257c5415215204e24c14a14814804804424404403e33e03c13c03c009a061060060041040040002 0x600d26fe6837c04ebd0215f80f8660657502aa6813580912f80497a134aa01a64cd7b206b58f356c51a959cd3a6c69af623dc491ce208d63a4625b13dc389d6184e70a27184136c089adf44d14e2637b05ebc8295d012ae60934c0469b020d300dadc06a9d01e188094e4052920b975134a281a50c112720913f01caea2c58d142da4b96c2545f814054062ee2b576156ba0a75cc5369628b301428b89d3744d92025445126b902f5c416ae00ad6f052b702352c116d607d0a03ab501b3140cad205c7702ab401306808ace03d3001db1a2e58cd72ba8b96005c 12 4095 5 31 11 2047 21 2097151
def cc_22_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xd41a0740642c05802f0de0bc17050f200400800e11a1340680d01a020a400800e11c0380510a014001400000 0x3054b1a284fc1017a4b8ce0281300c00c0534e8b3a5451d21aee8cd573a2bb9515ad08ab67c556f229d471428c09d37c4d92225447126cf02f6741773809d6f04acd8234e010b3407d0e03acc81b31c0cb3005c7b02acb81307c08b2c03d9501dc909c6444d2c00b98e238c691a6304e316269520342e09a0789329a04983458c122815c1313c03833010 11 2047 5 31 11 2047 21 2097151
def cc_22_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e18e08e08e08838618418408408218204bc4a04814804804424404214204013e10ba0a00a0062041040040021020001 0xd002a6f04e37626939038aea2c2f095050041c5459e1228f04d77806abbf15edf0aeea45572a2a57714aa98a32804b86c245bd056d482aee813ae2095b9046a00216e00fa20075b7036668196d80b910055b5026128116d007b2a03b520340322a18c1100c2b80335c0182e6a517b2c8bbb235dc81acd7cd57626a3b025d9592cbe89575e4a3ae15d598ac9785575a2a3ac149d58a0ea817b3c0bbaa04ed4824e8410b3e0837603aa801b27c07868025a6344b18222f4153440b9a005c 12 4095 5 31 11 2047 21 2097151
def cc_22_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x9609609608c58c08c08c08c08067e17e07c17c07a14f64e04c14a14a04a04814614414210bc081080080042040021001 0x780573be2a9de12cee80c770053b44b9d9254ec12675c91022050500240189a00c49018241d523de991d7b88dbd846beb15ef40ad79c55bca2a5e414ef10a578451bb6285d613eea89ef504bba625a930291b810a84077a4033d101505008d80171c6049cb018038aa1280500e8a1b445ecea2ed94d379e693ce345c51a0c009379a493cc24593920f28567922a26214de40a4f1c5155e283bf05adf02cea815b3a0a3aa046de822dec0fa900651902a708132480689202d5d044e21a270c511780b9a2044 12 4095 5 31 11 2047 21 2097151
def cc_22_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xa05402804c2981302414808c3182114018010006d0c014228040880100200210400800841002000200000000 0x1ff470fd1487f52a3f84a1fa498fc92c7dd203ea510032780193c849af41ed6a0e6ad06b52831a7416d2a0668d01b428092d400959fe49cfda427cd1f3a88f5f8294fb1467d09f3ac4f5f425cf99297b8913d8485f207a368391301abe20c5ef278f693c7a80c3d2051e6278f193c 11 2047 5 31 10 1023 21 2097151
def cc_22_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x983302604c090520240480900758e01c0304600c014228048490101200400801001082004002304008000800 0x1ff1348700621b0148b092a2b2468a48fa2823d7cc8d5d323289c57a2215a88455a2015287c53a1e14a87451a1a1428644d9f31358604b9d312d294076170198580540d011850122130448440a2100248048d1ff23482916209450820132070407dc4920502881009201250 11 2047 5 31 11 2047 22 4194303
def cc_22_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x8804401f0cf807c03e01f00e457203901c80e407203901a0ac826010a9848224012007083021800c006003001800420200082001 0x9012e47e951d8498fb9248f81447a0923b4b91d2548e526470910500491a15c8ccaa464532312880892c13496072040e803c1c8129adad4d4d5a6969d33b429992f4ca976624b92ea5a9712b4b69565a4a92aa52951274a29365049925a4a9292348e916414891e2428611f3aa8f629275141397d09b3aa4c5f424d0c92513c16c6e0aa360531a8288c01345e0962e048338212500c870045de249152447bc923da4d226299129448900c44605201268ef138 13 8191 6 63 10 1023 21 2097151
def cc_22_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8255942058020080200801b56c1b06c1655816058160581153c8f03c09624090240902040800000 0x1d94a930a4c981224be0a25e048ed25c949264909123a051198247692e4b2932584892b828958124a6972524a8eba448e4144640924f4b92725475d2249a0a24c048f1a409111e492972484a8ec24c7d4924700a23104921a449192548a91a4447d212328a8953ea498950321d011 10 1023 4 15 10 1023 21 2097151
def cc_22_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xe81d03a06a5d41a0730e60c4578ad15a0b41682b1541a815010d1c2304584b01221c41142004000400000000 0x2802793f9349f8964fa0627c02801944761263c64f1ff268019249c80c4e44b0430293913a9c49b02a0728b69b453459e526cea92a8848d43245a14af50456a812ad3d9529e8a74f25367827d0d13a9dc9b3b64ca7625d3a92d29c0ece806a73033380189bc0b4dc0566d0280a011919a23cc8d26349922a34911224d0951e346931a54799243b29525349924a448ec144680926449531a46 11 2047 5 31 10 1023 21 2097151
def cc_22_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1dc0dc0d42d40d01cc1c81c80c80bc3b42ac2ac0ac0a03a00a001a21411401400c20c0081080080080002000000000 0x7dc4929d450a700629a35000c9300314ca591629545005cd305c1440f00403c03a5f80da91458a411405704cac117aaf45aab5166ac458aa515aa6452a91146a0450a5cd3a7634da7c9364b2498189169e241a6c56a99156a6053a7a14da604fa97139a204ca861318ac4a9f6126a5013a9304da48130770491581168f042a381068d0402580643b0117605128914c9c40628714ca1006283014 12 4095 6 63 11 2047 22 4194303
def cc_22_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x84042021010807053801b82dc06a13501a0252028014008864402200e0c7003801c00b0c5802c00e207002061000800400008000 0xb00936bf245af88f642235af44a9f9126af00aabb0262600643e01178c4f01501810c0501e120b6cd36da345b5c96ad6256b5493ad424da5c916752428b08e9f8236b4457acc15ab2c55ac8152b1c51a97145b084fac113dae84f21e13aae44dab8135adc4d1e2132ad84ba7512d25c0a43d0212a4076b5019ad00541a011ab9172b2048ac4112ae35ca5817291050a95172ab05caa8142a8238a9c8d29d158a684d2a535ca5417290050a8c8eaa2236a744eaa1136 13 8191 6 63 11 2047 22 4194303
def cc_22_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc1981fa3a2702e01c0323640c0570ae05c0a0d40280500a0102200400800e1144280500a014009008410001 0x2ea35eba4d6ae6356b84d4ab634e9e4d360c23db808e6df2358f08c6d514ab50526981469e450698136b1c4d45b03db780e6dd0351c40c5fa234af84f1d714cb645327e124b6006289134a1c5127e148b4c122d2044b404f2cf134b38062cd014b284f2c9134a95162ae45015c13017040af8d32c625cb14951d72447e44d1de128b100a2c30247fc4d243234 11 2047 5 31 11 2047 22 4194303
def cc_22_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xd81b0360663cc1982f25c1b81702e0544a81486904e2983286500fe1c0380700e0144280500a014001400000 0xab9142fd04cbf0102f6354768972fa028be409201134990936f6245bd40aaf40267984f0260181280500312401c1730b459c211470735dc18d56ff25dbb896b04256c089570115ebfc576fe14eb2052afb1469ec50af813ebdc4f6f313c8804eaf2136bc44d6f01347944caef12ebb84b5c905d6ac154af01dbb4066ec01507c046e805cb9c142e5238b908d29a134b8c0e2e2034 11 2047 5 31 11 2047 22 4194303
def cc_22_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e14f027811c88c0c6023009a04c026013008c3460230110284142021005ac2c01600b004061c10c086002821400808208100002 0x31f2341fc0d320349c78d071d24dc70916d813aa704d9cb04d2041142601ccc91672e451cb4d772c355cac97b2925dc3c956ee252b5c92a9b246ca055b0f155c9c53acc14ac9851a82142c944fa2213ac904d9e8132c8c4baee12d728175ac0552cc0772201ac840671b018c6805b19015c6005025011a684d315038c500d00335c00c5730f45ebbd1771635dba4d66a9355c4cd471225d9749660e255c449471015ec045771014ec3c52704142c08506d613aa644db0e05d2201645e055c341470a344ab851309044768552f613cc145730315c0a01206304400c55300054 13 8191 6 63 11 2047 22 4194303
def cc_22_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xd22d00d00d00d00cc1cc0cc0c42c40bc25d85425015004c13c43813022c12c02422401c21811411400c2081002000000 0xd70d375934add0d1b72345dc497b7025ddbc9736925ada095b67255d949535e252d7493b5c24dd6c8fb5923d99c4f5fb1358f04b75612ad544a752128d3c49b4e125d34491db1214740b74802ad1c0a746028d0409b40025cfc090be02118c1130035c0a0d332a049c001072345ebfd176b034dcf4d273c345b84d061224dcec9273a2459549072b15aca456710156bfc54710146ca05146204dce412b38049cdc12336046cd4117340441ec106a5144c800631f0181fc0f331344cc09132f044c780631d0187645731c018c1451303154ca8152d91489f84e2a5458764951e613c8044d04a01472c57006054 12 4095 6 63 11 2047 22 4194303
def cc_22_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xfef8eae8e8dad8d8ae9a98987c7878555050505050502d282828282828050000 0x1b225cd8d1e6c44a361249b0028d7c1200691354251ad25400d1a6b0973574a9aa24c7dc926940a343048fe23478c9e6a88f75346b5e92d7f092ea2573502a8ef12cd240c6840534c4b9a5a54d2894692490db049a295cd10aa17e4b343031a1014 8 255 3 7 10 1023 21 2097151
def cc_22_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0198720e21c0380300600630c01612c0504a00f29e03c0780f01e03c0514a00861000100000000000000000 0xdf8d400324c00c931d7344e1d17b8645ae0515b80452decd3b5b34ddfc96b7d256df093b5d24ddf08fb7b239dd08cb72231de85361e14981851779141b684e68a131de01350a0493c011777041d989537524cdcc93353128db895358128d444934c028d140936e254db44a36c124dac0a36a024d909735a23cd5c4a350124d2c0a344024d688eb662369a04b5fd125 11 2047 5 31 11 2047 22 4194303
def cc_22_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x8608608225385015004e14c14a14a04a04624604604603a63a03a03a03a03a03620b60a00a00a00a00a00a0024001000 0x73cd639d6a1d7b5eeb9ad756d5ba66a5c7b4ed71a6f3092b97493be246d7120ef88db9046b6d949a2ca0c184f7a5273d013586898cd24b5fe24a7b03de7c1cf380d508063b1a34dd51a6e691363491ca828e50126c89736e4a8ef1287dc9217e0a0db049c592ce2890734d6b996adcc34ee5da6ef6d1759685cb25ee4d2d72495b914a5c8246ded22f1e8fb5947b2592de3894f1a495e22429182de3014f12094c5043c295ce10a8706173820a1bf234 12 4095 5 31 10 1023 21 2097151
def cc_22_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c1306604a19412064048088508610420841080da1a0340680d01622c0580b016018a284500a014028002800 0x77c973bc4b801a54338141c609003469dcb5ded5ad77ad5bbb6abdd25eee52ef7093b91495dba46d792176c8fbb547b2a92ded094f66495e52429382dec814f62094c7043d685ceb0286fc8d3aa271d4934ea01c74e0d1ff269d2358e8da83b0d03a2079d0830 11 2047 5 31 10 1023 21 2097151
def cc_22_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xa01a00a009e19e09a29a09a09629419409405dc5c05c05c05c05c05065005004c24a14a04624604604033e13c13c001e 0x3632387984f3c725438c093d724df1c914ce12cf84d7be035df18d57b5352e68d2b7f346f7c95bc6255f7893b9324af7491b69242f708fbb523d9ac4f6021359744b7db129f68495e81214ac0b7d902af600a7d6028f5409bd4025f4c090cd021db8d537e234f404e3cf134f380e3cd034db9143ca05000cd700325cf1c0a1d9454f14163c40548044d0bc454f1917bb645df44d77ae359e04d57cc351f2cd37c9345f2097bba25df2093bc6249ef490bbb241e648eb7d236f0c57622159838557c2151cb0527061419a84b600125f04175100593e8157c0051700125a3041 12 4095 5 31 11 2047 22 4194303
def cc_22_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe05a16c05582ac05602b01580a22d102881440a20510288130594146111488414202004f827c03e01e04f0074106d0204004000 0x9f88f1ff8943fe1247ee050fc0091571a8330158660492a84905fd11c3f92347f0270fdc4d0a901a13923c7e6250fc8491f88143f00242c66a070c160e192495b24165e092c241060822ec0e45a82a8ad049156089af41035d81e69d038d35d311ec0d23a81847302c8e20511b40923580a468d788c5970acb081515c227b0084ea0089cc001387fa26cff04d5fd89a27b1313840b2694144c501ebf603a7ea072fd00e1f781b3ee0357da0684e00c5b222a3ea0506c86b87691405ea283dc45e7728bafacd75f49aab8734d7d0692f9cd15d31a0be125a7c04b2f20959dc928bc82467be48acb4565838a8a1214d7cc292f94515100a09c10593480a2400135f2024be304521c082ef8911de12a3d7028 13 8191 6 63 11 2047 23 8388607
def cc_22_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc3f83f07a2f41e83923fa7c0f05e03a1686d01813005c29152024030c600c01802c2298500a000a00000000 0x27e8b9065170b002e419349826682fa8935e5122c2345e81e8bb090d7a089aec2434e846693054d0a091a0c2225d7264b2e0495610928be924d79248b080575660acaa915583e2a307817a0e82ec1c05c2e20b257c1560d82941a0518300a1058d720391a41435c80c46904c140019aa408234006688df88d20209c3ff1347f4070fcc0d20412e36323c806250ff8491fc8143f202480e081020d36031a2b31149614282710124d3020c04238806468a684d1fc01c3f1034 11 2047 5 31 11 2047 23 8388607
def cc_22_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e08e08838808808808428408408405965615415024464404404404404024004003a33a0381098061022020001000000 0xd909721f01443d0248740310e40521822f41045d8666b50c8d66121ab41035184868d0c4d15f592ebcb25570e49b0f09261d922b9124156029b0e05261b8a2ac81412ca09b0d81261a82296f04182c689050d50b002e13f0506c6470df88d13f09c29a1342720705480d21689e42c13454a6b10a80f21481815d3588668bd0c917611a2ac0e4528626ad08cd56181a740e34d75c47b0bc8e61711ab692316642b2c2c5457489ec2b13985026aa084c4e282c9a705132007b09c0e61301a9400310066b800cd720c82836e254 12 4095 5 31 11 2047 23 8388607
def cur_22 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_22_33 (Nat.sub p 1056)) (cc_22_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_22_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_22_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_22_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_22_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_22_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_22_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_22_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_22_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_22_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_22_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_22_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_22_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_22_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_22_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_22_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_22_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_22_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_22_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_22_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_22_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_22_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_22_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_22_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_22_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_22_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_22_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_22_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_22_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_22_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_22_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_22_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_22_0 p) (Nat.blt p 32)
def f_22 : Nat → Nat × Nat := unpackForestF 0x21e82887a0921aa4986a9161c8188720521a94986a5161a84986a11400b4f84d17a1345d84cd5a1334e84c8e6132358584f21613484c4e61483c8520c21313584c0e613035002d2e0c34e830d260c25d8309460c15d8305460c05e8301760c05c83014a0c051832d260c050002d1e0b35c7db15a09b5c826141f6c557dad79f6b5d7dad39f6b4d7da8e9f6a397da8e1f6a367da8d60334d80e102033457da8d201a388068d1f693a7da4e5f69387fc4a1ff1247da4d9f69357da4d1fba387ee8d1fb9387ee4d1f683a7da0e5f68387e04a1f81247e00a1f80247da0d9f68357da0d000b437c6d75f50507c6d55f1b497c6d15f19497c6515f18497c611400a4f7a6d79e9b5d7a6959e9a4e7a6919e9a3e7a64a5e99257a60a9e98297ae935e98287a6099e98257a609000a4b780d75e693879a4d1e683879a0d1e0351780d35e5050780d15e024e78e0a1e0249788161e2054780575e0151780175e005100291ddf25c762d59de25c762d55d8a5e762975d8a4e762919d8a3e7628f5d8929762495d882976209400a43738d79ce35a758171d6050738d59d393874e4d1d383874e0d1ce3527384e5d0b58742d41d083c7420c1ce1357380e5ceb5873ad41ce0350028fdc4b5a712d59c4b4e712d35c4a5e7280a1ca024712969c4a56712949c4a467128f9c4929712495c48297144b1c512071209400a3b6ef179bbc5a704571c1150704171c10506ef159bbc526ee969bf3506ee959bba3e6ee8e5bb94d6ee505bb84d6ee10400a376ea9319fb466e69319fb4567e9799fa5d67e971b52546d44a1b51246d40a1b502467e9699fa5667e955b323667e951afa5c6be8f1af9286be491af8286be0919fa5267e9399fa4d67e8f9ad25467e8f5aba5c6ae9519f92a67e4a5a9a3d6a68d59f9286a0571a815467e4999f92567e491a4a5c692951a49286924919f82a67e0a59f828684571a1154684061a101467e0999f82567e09000a33668d259a3456689259a2456681299a0496681219a0466681159a04400253d8c45965ed1197a4465e1118c451630d758c355630979950546309758c1566305398c1466304f98c1366304b98c01a6300658e34963e8d18e3416389358e2456300618c0166300558c01400252d86b5d6280e18a03461ad4586a5d61a9458694e61a5258685d61a144009475d916584b44612111764515d8d757635560a57176256606571762555d8579800545d85757614e5f81317e0405d85197c8285f20917613e5d84f57a2455e80a97a0265d84f1761365d84d5761345d84b97612d5d80657601500250d6eb5e5bad697385c5ce1416eb565c48e1712345c40e1710345bad496ea395ba8d56e8395ba0d40093f568d355a3455b05316c0185689695a2565689395a24d5a4121690445685796693c59a4d16681859a0515a15a5685596493c5924d15a15256851961a5c586951618285860915a13e5684f55da4d5769155da3d5764a95d82a5760995a13c5684d95a1355684d15a12e5680655a0150024ed5884856211146c5e51b1695735c51b16546c585541715505051b15953a3854e8d146c5254ad7146c515428e950a365424d946c5051a93546a415391414e01851a5694d35051a5594693e51a4e54ac5852b1414684e51a1354684c5211614845051a1094684151a100009374dad3536b4551253136a4650e53136a454da579418185060513695a4da5593e13c4f84d13e12c4f80613e0144da5493694e4da5353693e4da4d93692e4da4b53681a4da0653893a4e24d9368184da059368154da0500093345cd691735645cd393425445cd091725e45c97531a4a4c69191725c4bc9312f2444bc0a12f02445c9691725645c955172544ac9312b2444ac0a12b02445c9491724e4a49712925445c9351724c498971262544980a12602445c929172464909712425445c9152124a4849192123e4869112123245c9111ea5c47a9511e82847a091172424709711c2544709311c24445c0a91702945c0a11895c4625511894c4625111702645c095170240024bd0b24a42c9191524442c8f90b23d42c5791194c446511118184460510b15a42c5590b15242c5390b14a42c5190d8184360510b14242c4d90b12e42c0650b0150024ad09848426110f8b5e4200a1080243e2d68f8b563e2d48f8b4e3e2d2903c5840f1410384c40e100f8b464080a1020243e2d08f8a5a402940f8a563fe8e0f8a4e3f8950fe1283e2908fca4c3f24b0f894a3ee900f89463ea510f892e3e24a4f883d3e20c4009273de4f0e8a363da4f0e8a353a2578f48183d2050e895a3a2558f313c3a2548e894e3c64f0e894a3a2518ee15c3b8550ee12c3b8060ee0143a2508eba5c3ae950eba4c3ae910e893e3a24f4e892e3a24b4e88193a20540092338ed24e3b4538e924e3a45396060e395938e544e394938e5140084f369164e1b44386510da451368d74da355368578da15d368158dd9383764d0da04e368118da03e3680d8da02e368098da01e00212cd4b5d352d44d4a5d352944d495d352544d4949352504d484e3521240084732b164d334432b144cab5d32ad54d105c32a558d005c32a554ca85e32a174ca84e32a118ca83e32a0d8ca82e32a098ca81e32a074008432f2d78c89383224d0bcb5a2f2d58c5a383168d0c59383164d0bcb522f28e4bca352f24e8bc9392f24e0bc936305160c14502f24d4bf3492fcd04bf03e2f24d0be0242f2178bd1342f21480083f2ce568b39562ea4d0b394e2ce534b385e2ce168b38562ce148b38462d8970b62542ce0f8b38362ce0b8b38262ce0780083b297178a5c5a2c6d70a5c59297160b005c297158a5c522bad70a5c512b60d8a5c50296934a5a41296534a59412a9140aa04c296168a8b502a2d00a585629b140a724029a090a583e2960e4008372921109815e260548a2c5028a13098146286130981452601789805a27e140980562720f09c8342720b09c824272070980522601389804d2600f8980362600b8980262600789801d0020cc8da5e2369748da5c2369688da562369548da542369488da4e248970922542369288da4623c9708f25423c4a08f1242369088d9292364940082f208578821522085288b4502085188a25c2084f88213d2081788205a208158820522184e0861342081388204a208118820422080d88202e2080988201e0020ac809482025106ab5e1aad687db5c1f6d407d95c1f65406ab561aad487b9381ee4d06ab4e1aad2878c581e31407894c1e25006ab461aad086a93e1d8970762541aa4f47414d1d0514740161aa4f06a9321aa4c46a9301c49207102c1aa1787013c1aa1486f13c1aa1286cc501b29006d3401b20b06a8461ae5706a82e1aa0a4008271a60f05b1361a20f05b13516c1786701c16c1685b056190130640441900b06402416c1485b04e16c1285b04617e1705f85417e0b05f82417e0705b0421789705e25416c0f85b03d16c0b85b02616c0785b01d00208c4d15e1345684d1561604f0581341345484d14e154570551541544f0551341345284d1461345084d13e1344e84d136144570511541344c84d05a1341584f1341341384d0421340e84d03600207c4c23c0ca92832a4612a91032a3e0ca8c83295e0ca5483294a11f140329460ca4b83292d0ca1783285d0ca1703285a10e100328560ca1543e93a0fa4d83e84e0fa1083e83a0fed003e8360fa078328540ca1483284e0f01703c0540ca128328460e4170390540e40f0390340ca1083283e0dc170370540ca0e8328360d0170340540d0130340440ca0c8328260ca0780081b0c61102025e0809682fb5c0bed40202560809482e1340809382024a0af1602bc500ae130202460809082825c0a09502824c0a0910280240808f82023a09a4f0202360808c8251480801782402c0801482302c08012821c50086500200460800782001900205c1f23c0049281e14c0049181ca440724900123e0048c80115a06a170011560644d019034004538011420044e81713c0044d81602c0044981502c004494140480041781301c00416801056040130100440400f0100340041480f1380041380d83c0360d00104a02f1600bc5002e1000104602a0700104202297008a540220a00103e01c130070440040e8061300040d8010320040b80102d00c17003054004078019540060500101d00204c0001f 11 11
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 1087 bds_22 (dagTraceF m_22 s_22 7 f_22) (cur_22 0) s_22 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_0 : treeBlockF 0 32 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_1 : treeBlockF 32 64 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_2 : treeBlockF 64 96 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_3 : treeBlockF 96 128 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_4 : treeBlockF 128 160 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_5 : treeBlockF 160 192 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_6 : treeBlockF 192 224 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_7 : treeBlockF 224 256 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_8 : treeBlockF 256 288 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_9 : treeBlockF 288 320 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_10 : treeBlockF 320 352 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_11 : treeBlockF 352 384 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_12 : treeBlockF 384 416 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_13 : treeBlockF 416 448 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_14 : treeBlockF 448 480 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_15 : treeBlockF 480 512 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_16 : treeBlockF 512 544 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_17 : treeBlockF 544 576 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_18 : treeBlockF 576 608 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_19 : treeBlockF 608 640 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_20 : treeBlockF 640 672 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_21 : treeBlockF 672 704 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_22 : treeBlockF 704 736 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_23 : treeBlockF 736 768 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_24 : treeBlockF 768 800 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_25 : treeBlockF 800 832 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_26 : treeBlockF 832 864 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_27 : treeBlockF 864 896 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_28 : treeBlockF 896 928 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_29 : treeBlockF 928 960 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_30 : treeBlockF 960 992 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_33 : treeBlockF 1056 1087 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) = true := by decide +kernel
theorem nj_22_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_22_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_22_1 h1 h2)
theorem nj_22_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_1 (fun _ h1 h2 => treeBlockF_at nb_22_2 h1 h2)
theorem nj_22_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_2 (fun _ h1 h2 => treeBlockF_at nb_22_3 h1 h2)
theorem nj_22_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_3 (fun _ h1 h2 => treeBlockF_at nb_22_4 h1 h2)
theorem nj_22_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_4 (fun _ h1 h2 => treeBlockF_at nb_22_5 h1 h2)
theorem nj_22_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_5 (fun _ h1 h2 => treeBlockF_at nb_22_6 h1 h2)
theorem nj_22_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_6 (fun _ h1 h2 => treeBlockF_at nb_22_7 h1 h2)
theorem nj_22_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_7 (fun _ h1 h2 => treeBlockF_at nb_22_8 h1 h2)
theorem nj_22_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_8 (fun _ h1 h2 => treeBlockF_at nb_22_9 h1 h2)
theorem nj_22_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_9 (fun _ h1 h2 => treeBlockF_at nb_22_10 h1 h2)
theorem nj_22_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_10 (fun _ h1 h2 => treeBlockF_at nb_22_11 h1 h2)
theorem nj_22_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_11 (fun _ h1 h2 => treeBlockF_at nb_22_12 h1 h2)
theorem nj_22_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_12 (fun _ h1 h2 => treeBlockF_at nb_22_13 h1 h2)
theorem nj_22_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_13 (fun _ h1 h2 => treeBlockF_at nb_22_14 h1 h2)
theorem nj_22_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_14 (fun _ h1 h2 => treeBlockF_at nb_22_15 h1 h2)
theorem nj_22_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_15 (fun _ h1 h2 => treeBlockF_at nb_22_16 h1 h2)
theorem nj_22_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_16 (fun _ h1 h2 => treeBlockF_at nb_22_17 h1 h2)
theorem nj_22_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_17 (fun _ h1 h2 => treeBlockF_at nb_22_18 h1 h2)
theorem nj_22_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_18 (fun _ h1 h2 => treeBlockF_at nb_22_19 h1 h2)
theorem nj_22_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_19 (fun _ h1 h2 => treeBlockF_at nb_22_20 h1 h2)
theorem nj_22_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_20 (fun _ h1 h2 => treeBlockF_at nb_22_21 h1 h2)
theorem nj_22_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_21 (fun _ h1 h2 => treeBlockF_at nb_22_22 h1 h2)
theorem nj_22_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_22 (fun _ h1 h2 => treeBlockF_at nb_22_23 h1 h2)
theorem nj_22_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_23 (fun _ h1 h2 => treeBlockF_at nb_22_24 h1 h2)
theorem nj_22_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_24 (fun _ h1 h2 => treeBlockF_at nb_22_25 h1 h2)
theorem nj_22_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_25 (fun _ h1 h2 => treeBlockF_at nb_22_26 h1 h2)
theorem nj_22_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_26 (fun _ h1 h2 => treeBlockF_at nb_22_27 h1 h2)
theorem nj_22_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_27 (fun _ h1 h2 => treeBlockF_at nb_22_28 h1 h2)
theorem nj_22_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_28 (fun _ h1 h2 => treeBlockF_at nb_22_29 h1 h2)
theorem nj_22_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_29 (fun _ h1 h2 => treeBlockF_at nb_22_30 h1 h2)
theorem nj_22_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_30 (fun _ h1 h2 => treeBlockF_at nb_22_31 h1 h2)
theorem nj_22_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_31 (fun _ h1 h2 => treeBlockF_at nb_22_32 h1 h2)
theorem nj_22_33 : ∀ i, 0 ≤ i → i < 1087 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := block_join nj_22_32 (fun _ h1 h2 => treeBlockF_at nb_22_33 h1 h2)
theorem nc_22 : ∀ i, 0 ≤ i → i < 1087 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 1087 (dagTraceF m_22 s_22 7 f_22) cur_22) i = true := nj_22_33
theorem lb_22 : LowerBin m_22 s_22 g_22 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xff0000ffff0000ff
def s_23 : List Nat := [0x5500005555000055, 0x3300003333000033, 0xf00000f0f00000f, 0xff000000ff, 0xff0000ff]
def g_23 : Nat := 0x1100003f1300007f
def ep_23 : Nat := 0x2000040000000000000000000000000000000000000000c0200000811000030130000201100000010000040
theorem epk_23 : ep_23 = edgePack 0xff0000ffff0000ff g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_23 : KnownBin bds_23 := by intro b hb; simp [bds_23] at hb
theorem sub_23 : ∀ b ∈ bds_23, 0xff0000ffff0000ff &&& b.1 = b.1 := by intro b hb; simp [bds_23] at hb
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_23] at hb
def cc_23_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa05502a81540aa0520e901480a4052029013459a04d026813019804c0260130098047163811c08a14406201100860a9680d0001 0x1c4580368a00681000c02e01705402c0780540d00a00e01003001c0b80341500602600b044014038020570038aa0030240060280e05681b0ab03314e0642840c04f81709900512d0042540ac4981489282705e04a0b40901580f82901e04e03a0940641180982101203e02207403c0d80481900602e00a05a0100780100ecee34f9ba69733cd1e521a1c9524f90c4971c491e2d121c4723f84447701c8ddf5919bcf14f772296e8451dc50a1b7313f6b4276c944dd76899ad612f56a256a3c49d1b891a2d04f42e09683011cf50219cb03f36e0766500dcbb01995d02f27c05646809c6c0118a301f0fe0360e405c0080980001f 13 8191 6 63 11 2047 23 8388607
def cc_23_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd41a0730e03bc28f900a003c2780f01a2302600b0960244480900e21c0304600a11402044008010020040004 0x1f0347a481fa3078170182c060b3da5ef496baa56e894b8a4ee092b5246d290b423ece8eb2a39c88e31236be8caea31b08c1d12e084b6a85ea014a684a8e11a203a800d9d82e0c0b5d81e7406558125204540146e171aa38680d0d014620917954200516a30580b1502c50121301c461311044420f10034 11 2047 5 31 10 1023 18 262143
def cc_23_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c21284201801f15695054132485204451038ce0380c22c4b02c0a12446318060108401003104801 0x1784f1f81e5a014b408970536d8a2d604ea80853c0ea401b3f02e5a0451806ac80b57148ac2414c052989054230a4069440b279184e02c922412809249a04c450962812048231184502c840890c4c208903d14c 10 1023 4 15 11 2047 19 524287
def cc_23_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0d0d0bbb1b0b0b0b094909090828080808080805d5149484841404032302905 0x3f1247d244f80895c053c9ae78350ee4b9d8943991c72234de8b1b914369266c240d60992c053311e6613cbc4798c0f210126115cc02a9180e2081a43014 8 255 3 7 11 2047 19 524287
def cc_23_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc188b00de1bc168ac0d80b01586b0560a07402804a3941282504a080b002003e1782f01e03c0704d09a001a 0x9e4503404c0a0143103c9a15c2c0142a024260509403c930342801c9123890234140388e05c8d0548c03c8b0341a01c0a0281001c8405c830545e23866230a215ea01529f14a9d1469c13a9b1369912e9812d3a125021229705e9605a95056920528f04e8a04a89046880428703e8603a8503682032810263a0258001e0201d 11 2047 5 31 11 2047 20 1048575
def cc_23_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xf81f03c1761ec1d83b0760d8bb0341680cc388b00e00bc3706b1d60a45482714c19812862189e0c218011001 0x2f8ae5e9546307974572e4aa5c14cb728886052d4ae28814b3268f8172c8265704caf2695c4a2c11c5685c6b06956571380a5485c630494c11298265395ca50a88a05354af6a15dcf2b99c56b34ab66155cb2a99454b24a76314ac528d8050afc9f5e13abb26d6c4ca00970292db40b56215ab02755042a807d480ca64154c0293b04c0a084ec0b4081537089420d0980a0a014 11 2047 5 31 10 1023 19 524287
def cc_23_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c1460220510088042090448003e09a14c046002e09700b0230a1410a0048224010088004002000c105042801400a0050000a000 0x6f8540183433230080206d054018148cb4a8c3468ba398aa318995e889528814a869466f13d6c93a85936849355212e171228405e8385d8305c8205a808568005579054770527584e7384a73046708427003e6f03d6e82e4102a6e026048226d81e6c81d598346ba486b2445a858590543e044039541e014688346893469a4a692465a84a680465683e558325482e538224d01a1e016039542b8140415c0415c6415c639543584c6215c619546113c6093425814 13 8191 6 63 10 1023 20 1048575
def cc_23_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xe8743a1c1e070363b0d868741a06730180c049a412072381c0e043201008040200100000 0x7e134f9049ecd03fd1d7f236fd253f6487e8277c042f7075ea0db7c16ed02af404de6096940f17812f10b9e00f3bc0e76a38ec071d4173a42a7401ce50b9c81538c1671024 9 511 4 15 10 1023 19 524287
def cc_23_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8007e17c17a143c3e23c13a13813233202e22c12632222012001a31a01621601221201011001000e10e00c1063003000 0x8f01e00c4f0060793b35e9d1ad4e0d5a6e6a53434e999a54b8d1a5a6852c25a9512b46c8f9b647b2913d5e09c9884d6502632605a9182b47c13a3a0851c03e7001ec700ba360530b02284810a6c0688002cff0547681a3f8151fa0a8fc0448b1223ec150cc048fa0548a0223e411224269020548180a3dc151d8028f603487a283d41521c098f40548601e3cc15214079050548282a3e4092060a0fa04c810203c4171be078da01c 12 4095 5 31 11 2047 21 2097151
def cc_23_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xafaa0a8262982609060280200709a1681a0681a04912048120388e0304c0284a0280621806010402 0x56cd2ab468d59239ab118d5456aa82ad5214ea88a15404fa9e27b1b1356c8992704a88824d4e05ea682d53015a960a54a04ea482551811a8a085440368d81ad040b90c05540026088114fc079b203b3d1489e0a24e417256469250249b11a4d40d2440493245898a284c05325e2812b2509202210c0524e07925250920a24845124447120138 10 1023 5 31 11 2047 21 2097151
def cc_23_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xd84d71a0321602b85702e0544a0530a60444804f09c1342604c0161282500a01401c6304600c018018c20802 0xafa284d4532ea6b573356b912f5bc96adc4ad6d252b61275a492ad048d672429f91f3788f4d025b66129b2892ad8486c60bd61052b002557811aa00754f0398e01b3780c63804d440255400f0c004ab82693604c2f012560912ae248ef0148a02e54c8e21c068e8014860124280d1de0910301c9581a4d88d2908b147450740203b0072862b9421540500c1788e1e20b905054 11 2047 5 31 11 2047 21 2097151
def cc_23_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xc4388310620c4170ee05a14f4905202023c2780f01a2302584a094028038c700c1180284500620c008800800 0x74028bda38bd2300d02001814c915ec8152bf94dbb94ac6946c5945a893a8e9365512e19122c505ec485ac3856c0852c004ebf84dbf03ea283abe83670832be02e4402abc82609822bc01ebb81d78234ba050b204c78248b8a4cb82449c85c928249a834b5a5cb52549102476a3c3183cb22549c944b1034938248f024 11 2047 5 31 10 1023 20 1048575
def cc_23_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1b8360e82cc398320e21b87684ff1e0382700c1180300508a0121240480901012004008010020019411001 0x6744933c6a19c340cc09c664493306819a4500192665c4a006099b645edaa2d6cd167648b1b0456d6a296ad1474c8a19534ebc1a6e94936d24932e245d2120e8c5358c2926a145d10a0e7c16b360ad9604ec0026e580fb2a0738d032c5818d780ba1a0449d01a2380b64c1132226988014c7a286381331809988050c301e6140d30805983024c100e3b48e26c46803044 11 2047 5 31 11 2047 21 2097151
def cc_23_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xe81c8790720d87b036039a6c2d81b0341680d01813005c291520202400784f01c11141843006008210020002 0x1d8061bc15cdd8aa050063942b5c9156e38a77185372a28b77142b009f4404c93e2544d126e282f71016b860adc0052df8236541177c07d4903ade81b39c0cb7405c8a02adc81307408b7003d7701dda22e6d0d73588b9b105cce8226bc8e35c469a1058ce02a6780d3586b99a05cd40126a049354475a9236cd02763c10b42075a7036af81743c0893c0344c0169a81a12c053428a1a004c 11 2047 5 31 11 2047 21 2097151
def cc_23_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x8808617c57c07a17a078164a6216206206206016005c25a15a058152317e1411211200e20c10a1081080080080042002 0x90812778973ba4a9530389001a488093b2049d9144ed926f68917a209dcf042e401d65c0daa6055d80265800f0d4049da4986b04cd89227444a39c049ce128e791c6800d39a049e935ef31ad794d5bc06a5b834ebf9a6cd08f7be475dc239eb91c7588dbaa46bd4234b39189c44f7a6273d213560098f4017b980a5c704ae3024e5811afe08396036df81ad480aa3e04cac01e19809608053260b9c8238c701a630113040918801ce101e7040d3588b1b4450 12 4095 5 31 11 2047 21 2097151
def cc_23_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e046063010c3801c002000fc17e03f01f80fc07e03e0581cb825c02e01700b021510a0050028010107043801c00e0070010a002 0x12b03440c0c16202c448081f405c3c00f1ec01c7e04d0f90447e4d25f73417d8535f51457d0135ec04a7cc119f20457340f9910325880b9f102228406852016020570260187b00d00301482d1660945182097607255804575eb15a81455a03155730539901425844f9111322804a85012680817a0105d800139c004a7fc119810427f80f9fd03d7f00f14b03a7ec0d9fa0357c00d0ee0327bc0b89202a7b80981f0227b4079eb01d7a08e1e72346c4171e423878c8d1e21387844d19e0344d88d197034 13 8191 6 63 11 2047 22 4194303
def cc_23_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xb01b00ae1ae0ae0a83a4269e6806616606226205e25c15c05a158121c1e11c11631221011000c20c0082080042040002 0xef02801c5521b2388688c0280203c00f12b0348b11662945189c9762625589457a2415d834555eb1527285299f1465544e9261362d04b83812288c15a0d055880139c404a87c119890428780f94d03a8740d9040328700b89602a86409825022860079eb01d6780d105254494091054504900907c04400cd700305c835179ed45d858d75e63596c0d56153518509756f2594e09561325184893611245840574ce1591d45560f15183817a0205d83813a0d04981410a030417240e99b0365500a9230262c4078360127e40d1f8024828911b40447dc0d0080547d80d1f5034818171f3024810171f203400c151f40346d114188040 12 4095 5 31 11 2047 22 4194303
def cc_23_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xc006002d8b642b205806a08ba65c02d05602b0054129054029c14e00b7050228014008084001c10c085042021000800400086001 0x9001723f0548f81323d0440280706613055c0e0530408e892a3924655c0a459021a38d6a8c356a24d3a883429288f64823aa188da83235a0457a8015d9f45727715a9d855a751559d05526e1529b453a6a14d9a45326314a98051a5d1459505124d1429304fa4a13d9244ba4812d5580e5150312d80764301a908066410188f005a3b0158e0050090116c4170f14548cc1416402c3c49713905c15c0521845e805175b634d8d8d2635345780d063425d8c89553b24d8c4926302455b49047b14d8bc5262e1453285062505a8901660e0568041460e04688c115d003e6480c96302e44c088a201a154059ac0448ac9122a1448a05500705c818112040548888e2212346080e1ac458 13 8191 6 63 11 2047 22 4194303
def cc_23_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xf865b2190c0e02e370b8585d0e070381c0e070219008031180a25028140a005000000000 0x4be5725e2a92894c92c9e4880623d0292d840964144ac0825c4952d2469611f4ae8ca4b25b2a92556014a2c086532b929154944a64a04f24f0312701492ca20064d0032492395c918aa48a5324428821814 9 511 4 15 10 1023 21 2097151
def cc_23_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xf0e2e0e0e0e0e0bdb8959090909090906d686868454040404040401d18180300 0x27f4953f2469f0aa4f65327a2893c8189e00a4e65726b2992f1449180c47e052732b93914c9c4a24e00626f0293615c9acaa4cc512450311f0149a0ae4ce55266289328189900a4c49025847930a30 8 255 3 7 10 1023 21 2097151
def cc_23_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x8608228207e27c17827617607607227207207207206a437a3032c22442402211c31821801611601410e30e00a2005000 0x53c8f2930614e240a48100064f003279488300411e5228f06307949a3aa491b5224a68424358b5eac1ad556d5aaa6a553b4ea99a5540d1a9f6854ea4aa6d235328fa4947b4d13e9309ed344ba9925343122a0c90d300fa9707b4b03c2181c8c40d6950654a031a40184b8512822691d01496c9a0a60527e2992d134a3428472052592692c144a2c9a5140e26128931134a1c9e4ac4d2552894293ca10184fc952824913e1549b0a64be5124703120014 12 4095 5 31 10 1023 21 2097151
def cc_23_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1b83706e0c8b80aa3540a427e8f01e03c060cc0180300600c0104200400800c2180300600c018030012801 0x2be15caf45529c134af0062bb01418c0f0100309cc5727c15494453266144028060430141784e2d535ab4cd5ad134eb40d0acf23eb388f6992359208cacb15eb2056ac7156b1854ac514eb1052abf146ae850ab9136a644d6b812e9204b55903945c0c4bc01dadc066b6015044046b4244acc122b2044abcd72ae350ab4172ac050aa40e2a8034a95162a4450a8c932a204ca841029c234 11 2047 5 31 11 2047 22 4194303
def cc_23_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xb01602c04e59c1382704e046c881101e23c0688c0961282500a00e31c0380510a0140280500a014028050005 0xb7c972de2549888f2dd028b70092ec34abacd1aea25eba496ae6256b8c94ae024eb6c92ada246b6490ab823e9288f6cf13ab384e69a1369284c69a126ae44946802db600a6d7025208086b415cb50142a3134b480e29e134a1c49285134ad0912cd048b30112ca018b24052c3458b09142a324cb04132c0040 11 2047 5 31 11 2047 22 4194303
def cc_23_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xd80d80d02d00d00d00d00bc5bc0bc0bc0bc0bc0bc0a85a80a802a02412012002002002001821801800c30c00c0003000 0x2fd2a801924becae5f4552f92797c13412c0a5e8172f30a97903cbc41a0280730b49b7e24ac8d23642917202bd8f95dc78ae63056b172ad8b155c50aa61a54b0c29d8594dc289f60e4f7062795d13ac149b6044d6ff26926932bf8975f84b4c003b7b81abd80cdea062f002d77815bb80a0260465046945a4cba02e5ce1428247972828b90124a08e2e207170834 12 4095 6 63 10 1023 21 2097151
def cc_23_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x88442211088441dae85f2e154a8542a150a8541f8f06a341a0d0452010080400b0402002 0xc7554c713cc6d34c6818c6414c4d5cc213cc0d34bf52cbe818bcc14bf53ac5536c4d5cc493cc4534c412cc3c18c381400d44c0534c255cc2154a7134be418bc814c115cc0d54c054c9413cbe018bc414c053dc0135 9 511 3 7 9 511 20 1048575
def cc_23_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc2f42f40f01ec1ec0e81e80e41e01dc1dc0dc0dc0dc0c85c80c80c80c80c80c80b45b40b402642401c21c0142140005 0x33c34c9989133c23d95c8d73c240998d0339450cdcd400324c00c53333458cc91401a34ccc453330140cb11632b450ca8933292401ac1335545ed5116b52459d451634c456d2d14b49451d1d1433434ebf8d374424ed0c9374224cb6c926a0245cfc90b3e241cf49033b23dce88d73815acd855b3514ec305373513ecd04e723132c844c72f04ecb81372d04c2281246a045ca010b27041c9810315154c905332214cc004d31d154c244f304134bec062f4014 12 4095 6 63 11 2047 22 4194303
def cc_23_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xe81d03a07028ad10220440880e95d03a060ac0180300600c0132a22440614c0142280500528a014028050005 0xd744e35c130dc896b71256dc093b6f24dcd0916fc242da857b6715ad9855b65152d9051b34145d8c4fac413ad804da63132d7c4bafc12d3180775e019d6c0541d011d4d17359248d6091357048d581135335cd1897341250ccc1732c050d291735025cd3c9434e05cd3414339158cdc4d34a35cd1497340250cc81732b050ce44eb48136d19163454509889333104cca810341458d01142a324ccc013329040 11 2047 5 31 11 2047 22 4194303
def cc_23_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xd41a83506a0d4181700600c01802e13165c2b8160aa1540a81502a040a801001c23807008310020040061006 0x37d25cdf09525124cdec0a37a024dd8d6375350e24d7b8835ae14d5b80352d7cd3b0b34ddfc9377e245a9c8f779239de08d6d9231dc052b6f149cd451b0b141cd44db641351c40f777039dd00d488031c4049324134c885136e248db491310148db01236b044da406368014d2916353450a8c932622401ac1301a040d880f361030c4c5731d1549404f29c1340500604b014 11 2047 5 31 11 2047 22 4194303
def cc_23_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc168ad0581b01586724c1981302604638c1182304227c4f05e03c022c40080100200308600c018030012801 0x39e244d4c5139c15ce6857282248ad0910280481f011003154d4d1439504ce501039103ce400c02601815c05003124e7d1679d451e5c9778d25ae6c95b99255e6057b9715de5853b6514ae4c51b0d142e484fac613ae3c4da6e132e384bb8d12d3280778c019e2c0541f011e1c17386050e108e383234cdc4d382038e040d251344 11 2047 5 31 11 2047 22 4194303
def cc_23_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xa209a498198098061c6006006006006005465405215204e24e04e04e04834804804804234014003c23a13a003c020001 0x3c1349efcd07be14de945142601cf39167cc451f2c97bca25de909578d252dc892b38246f2455ba4155f2053b6714af1c51b18142f184fac813af144da77132f104bb8d12d338077c301af08067bd018ef005bbb015ee805025011c74d53b7238ed88d337134ed40e3b4034ec91731d450ec01427c254eb40a3ac0249f1143a9150ea01400335c00c573a501801d153a445ee39177b835de20d674c355eccd47b134debcd17ae25dba4966ab255eac947aa24de9c917a615ee60577a614ee905279b142e645077113acd84dba305d25816475055e881462604981c107a0144 12 4095 5 31 11 2047 22 4194303
def cc_23_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xf43f40f40f40f40e83e80e80e80e80dc3d42d40d01c043a23022c12031c11421401010c10c00c00c0042040040040001 0xa08d73da038f540d3db248f689107c0440a0d33d6138f544d0084508a0160a63408a0d24d0341f48537d1145f1117b9745dfa8d77e8355d54d37e7349f98d1780341f94977e3255ac4937e224af84927df248f7891bdd245f70912e3241f2c56bca159e9855b97151e9851bc914589c166080511ec137d904af60127d7048f5011bd3045f4011092041d28513c1018f00063cd244ec8513bf018e705139a154ef806310138d29163a515415c053c0134 12 4095 6 63 11 2047 22 4194303
def cc_23_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc5b83706e0dc1b8322e02bc3782f0564a83502a05409c738270236402800e11a1340588a08e310610820002 0x40005c7fe0a0ff48f1fe0943fb1247f4050fe40907601c135034006488fd4971fa12a0e802824404800c8d1311183f002c7de040fd8d35f91a540534680668b00897a0092d3fe2567f04a4fdc939fb126bf323e7e447ab404e544098ad912d7e2252fb84952689096702d7da052fb009470810b134547408b8fa4141899ae2734547a40a8298111f01243e40507a2088ad0911ed8243d60447c06a89cc9713f926be0245 11 2047 5 31 11 2047 23 8388607
def cc_23_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xc81903205c4b81702b1d60ac1582b0503a0130a50ca0941282504a07ccf05e005c0800841000100000000000 0x20f8ae41e15083a0b90701420b11a41a038832069058d420a9284140500064990480a00192640e15c81a2a89985114e09a40c0188160284d891210a2f42045a8368ad06114a081a73f334d82e4b504c95a089273f724d82247d0408e60291940323181e29ab10525500a2c0a1416fc27ace84d575896a9b12581209a52412497022c080412b40524600860312640424c 11 2047 5 31 11 2047 23 8388607
def cc_23_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xec0ec0e42e40e40d83d80cc3cc0cc0cc0c03c00c00bc1bc0bc0bc0b03b00b00b00b00a439c29c0981884022000000000 0x21f24a87a919fa2548760a21d0247ea97216828850091faa5c86a0a21a0244a04f21725c85a95091024852572141541d04b076a302b80e0e714084a92a122462b84a4ec12188cd6a22356884d3a20b4d820d15f934288097a1fa5d8789721ca5a87095a1ba5586c95219a5286491a082458628f9f923d5d84f54e9355b64b61812985e495319212b60e48c8312d20b61602a8560a61502884e09a1302584609073821 12 4095 6 63 10 1023 22 4194303
def cc_23_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xac0ac0ac0a447587407407407027007007007007006656416215e25e05645415405401dc1821611031000c20a1062003 0x8be9362f24a8ba91a2e2458d6d7633b5a8ded5a36b558d897a35a5d8d493a19a4a8d2919fc2428d08fa33a3d5c64b6331298ca495371212da0b63202a8c60a6310288c209a300258b6090770218b00e22b83482c8d22a1388a64d2290388a20d12894c5468f20923426a0d221a3a8248d9691295144847623c8b2d7a2b35a8aad5a28352862d39fb34d88492a20a49822919fb2418228da192356fe5359d94554e4f62793989c4d55d1315a24a5449212680f62683a8980e6258388940da248358900d0a28317fa8d21283439c0921ea4c88a1421202480c8d2218388089121ea547fa921fa25485c0a214824 12 4095 5 31 10 1023 22 4194303
def cc_23_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x900c706303102860c3021810817c23e01f00f026060c9060028214008084001820c0060030010208004001820c0060000c000000 0x335c0064b8ad0951d492a27c1542068b84e4171198ae17413c20a0a84ac0d23a09a0f60348ea6931ccd062291d4142367c829aea05156a094a8d12146609a3e0114ba0169f10258fa8bd1a1176429aec563598366ab210d46419a4c7f3418fc4bd1b09763f12747d2498de4851b49062211d4132368f82bab20565558aac7b1517c629ae9c51569894a8c1218f40bd1e41763c02e14d0592700ab1dc14a3b028c7205046409a844114b981692a0258e04b91740923712e45c0240064a917c0900191a45e02424a04917c5722f09e0ef12c 13 8191 6 63 11 2047 23 8388607
def cc_23_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xa60a60a03a00a009a39a098198065a6216015c25c05c05635605225205205204c34a14a017a1411020c20c00a1081004 0xfd51424f02e49d0504e62b926c0624d00a0f105c91a8bd1ad176519acca035184269b27cd264e1a2c503419284b524c9663f12b46b2518fc48d248915f28aebaa15556229b2645264c0a2ac61414680ba8481549d826c9704992c08a52c1063812246e2542720b840c141fe91c4910389200683bc0a0928122822309160592280807801e49435e9266bb1f4d56339a944634a82e68d24895a3e92ac8f24e87249523891a0092148d23e8ce47ab544e547098ae912d9182532244953b89097503d25806a5bc0b644014c87025208042fd11520a9224162347e86b91d41423a0200f62409044712044d239828480034 12 4095 5 31 11 2047 23 8388607
def cc_23_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xa004b165812c09604b0228d0838404202082e487203901c80e40682b401a00d006803401a00bc55a129101cc0c00600300006000 0x97e4712f88d19b89a4b00389520692d89718811e4ba1289722492bc0a25401235335079a2b0e785425a8204b634d96868af34925a4120ca214d90228a8ac12505020cb22389624692c04e25789a19e0343044792ac4a2550924a90289500486d0d411502c22a24934e483284536400a2cc845d98c8b533515a6522acc935e9906bb31cd3a631a6ca025d8fe4ab1408f66291d4c42399864713088da6091acc02347f0462f30565ce8a8b8013d97a2752f04e65d89c4b813696e26b2cc4d186898a290594120a27800f65701d4ad03995807129c0da5301aca5034302062fd4d525109a4a1034 13 8191 6 63 11 2047 23 8388607
def cc_23_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa177a7417027007007006e16c16c06c06826806806042da2c02a12a02812232201e21e01c11250e20a2005000000000 0xd61ac4ed45e9d88bb36d156632294eb3569b66ab3a8d3a631a6ca325d9064ab1588f67391cce6235802462f38565cf8a8b8813d9ca2733804d58c098a2c0594160a27980f66f81ccde03531206200cd70019ae4d105063a2a862117268a2e1b105c9a269332cd05f48a6bb01459b68bd31d1766e1af4c935d9b869d36cd26669a14ca3419b44bb0e49660d92acd92519b02bad9c565a60aacd71517d029aebc5166b02f4d505d9a80b8710164d802acd30529a40a3340142671ae4b51349986b92d04d26582800335496c26800cd120b11a4bf1389742692c80e25581a4823547ea4b90f893641122bfd23c97c2512e4492588144aa024 12 4095 5 31 11 2047 23 8388607
def cc_23_39 : Nat → List (Nat × Nat) := unpackCursorV4 0x2d05a0b4158ab0560a07402805004ac885009c220c400800a3140280500a014028002800 0x4f704c9ec080c4c5727a00c4f30149d48bd321176769ad4ec3599b86ad320d466e1a34eb34584249b3e09267a922c332417d42baec4555aa8a6cf21499e228ad94504db026cf00499de08a700106671a24cc3543620b8620141fe91c416234620270cdc4d0c101c19e0347e84a93a40a27401234a3589c847938c8c27101e4e1030 11 2047 5 31 11 2047 23 8388607
def cur_23 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_23_39 (Nat.sub p 1248)) (cc_23_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_23_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_23_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_23_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_23_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_23_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_23_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_23_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_23_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_23_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_23_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_23_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_23_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_23_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_23_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_23_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_23_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_23_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_23_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_23_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_23_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_23_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_23_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_23_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_23_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_23_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_23_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_23_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_23_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_23_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_23_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_23_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_23_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_23_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_23_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_23_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_23_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_23_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_23_0 p) (Nat.blt p 32)
def f_23 : Nat → Nat × Nat := unpackForestF 0x277a499ec1327b0409de916798189e6052779499de516778499de11400b4f9bd17a6f45d9bcd5a6f34e9d00a2740249bc8e66f2359bc4e670a3c9c28c27083c9c20c26f1359bc0e66f035002d2e6834e9a0d266825d9a09466815d9a05466805e9a01766805c9a014a680519a2d2668050002d1e6735c94b15a65b5c99614252c5594ad7a52b5d94ad3a52b4d94a8ea52a3994a8e252a3694a8d652a3497c8e25f23494a4ea5293994a4e25c9289724925293694a4d65a34d96a1025a34594a4d257a3895e8d25793895e4d25283a94a0e6528389504a2541249500a25402494a0da5283594a0d000b4392cd66509349420d24b35192cd264e85c93a1424b3459340624d01492c5264b14592c1264b04500293e43b5e90ed7643a569200e24803490e93a43a4690e8fa439299140b24502090e4964382990e09400a4b8e4d76393518e4d26402389004d2400348e4d063924e8e49263915d8e45463905e8e41763905c8e414a390518e6d263a1348e6d063905000291e3825c8b6d5a3725c8b6d562da5e8b69762da4e8b691a2da3e8b68f62d9298b64962d82a8b60a62d8288b609a2d8258b89362e24a8b891a2e2458b609000a43890d7a2b8388ae0d22435a890d5a289388a24d2288388a20d2243528904e6241358900ea240398900e2240368900d6240340028fe11b5a88a14211b568860e211b4e846d3611a5e8469761ea4a87a91a11a5c8740a21d02484696a11a5684695611a548680a21a02484694a11a468468fa1192984649616a5c85a9521182a8460a6118288505721415484609a1182584892a1224684609000a3b81117a0445a8385720e1508381720e05081115a0c8388320d20445281096a0a3508289420a05081095a090288108fa042398105360595c8165520581881605204141810136040410028de0324c7d8d1a0224c7d8d15f625e7d8969ff85c7fe141f62567f28f1fc9287f2491fc8287f2091f62527d8939f624d7e8971fa2547d88f9f623d7d84a5f782c7de081f61257d80a5f60250028cde835d7d2141e83557a0d25e83457a0975f20507a0955e824a7a0925f02457a0921e82467a0915e82447b4921ed2447a0129e80497a0121ea9387aa4d1e80467a0115e894d7a2515e804400253ddd45979a911dd451774979dd25d774559dd14e774519dd13e7744d9dd12e774069dd01977cd25e013477cd05df14d774061dd016774055dd01400252dd135d7688e1da2347680e1da034744d45d945c744d35d8050744d15d125d7580a1d6024744945d124d750541d4050744915d114e74a061d1149744175d105100251dd0144717165cf244717145ce15c716959cd15c716955c595e716575c594e728131ca040716519c593e7200f1c80307164d9c592e7164b5c5819716054009436e8d79ba35a70c171c30506e8d59c0a387028d1c08387020d1ba3526e8935ba2456f4971bd2546f40a1bd0246e88e5ba2356e80e5bab586ead41ba0350024fdada5a6b6959ada4e6b6935b5a486d6911b58486d6111ad95e6d0061b40146b6569ad9566b6549ad9466b64f9b083c6c20c1ad9366b64b9ad8196b84e1ae1306b60540093b6ac921ab2446ac121ab04464d1799345a6a6d719345964d161a6a5c69a941a685c69a1419345664d149a535c64d145a413664d141a2c5868b1419324e64c9359324c681161a045064c9099324164c9019e24064c8f5932356731419315a66ed419315664c4f993139661161984506605319814064c1399304d64c13194c5865314194a4c6529019304264c105930400024dd9214c5dc9199114c5dc9157715e5dc5757715c6325518c93c6324d18c8186320517715a5dc5597715562a4d97715461c5718713c61c4d18712c61c061870145dc5497714e5dc5357713e610571841545dc4f57713c5dc4d98195c606551771356004f5801355dc4d17712e5fa5517712d5f05717c1545f04f17c1345dc069770195dc0617885c5e21517883c5e20d1770165dc055770140024cd6bb4a5aed196ba5e5ae9697385c5ce1416ba565c80a1720245ae949708385c20d16ba4e5b89716e2545b80a16e0245ae9296ba465ae9096b8295ae0940092f56cd696a05056cd596903856cd395b34256c8f95b23d5981216604456c579648185920515b15a56c5595b15256c5395b14a581161604505801316004056c5195d95c5765515d8185760515b14256c4d95b12e56c0655b0150024ad5924456412159044520d794835a558d715635055817156050520d59483525500e154034520d394834a54316150c505429315084c54210148346520d094f23c5209294e2405209194812e5204a54803e5200f54803c5200c9480315228e948a365224a54803000249d1c35a51a1411c3565144d145038470d391c34250e4f11c2365084f1420304708d5412484705791c15d4fc9293f2464705713c1544f05313c1444f00613c0144705691c1564705551c1544de5713794c4de511378184de0511c1524705393595c4d65511c14d4705313215c4c8551321444c80613201447052930a404c28c11c1464bc5712f1544705152aa4a4b61012aa464b20a12aa3e4aa8c92b0204aa4951c14449c5712715449c5312713c49c061270144705091c13e4965111c13d4704b91c12d48857122154488531221444700691c0194700611e85c47a1511e84c47a1111c0164700551ca4a4729191c01400248d1734945cd151725d4661411725545c9251724545c5251714500213d0c45945491115144431145141544309750c2554305790c15d43015910a384428d10c04e4301190c03e4300d90c02e4348e10d2304300990c01e00212d06b5d41ad4506a5d41a94506a4d41a9150695d41a5450684e41a124008473d7165052443d7144f5a5d3d69550305c3d65590205c3d6554f585e3d6174f584e3d6118f583e3d60f4f583c3d60d8f58353e2d24fc1343e2d04f894d3e2514f884d3e2118f88453e2088f58343d60b8f58263d6078f60343d607400843398d78f3a383ce8d0e635a398d58f0a383c28d0f09383c24d0e63523988e8eea5c3ba950e62393b0934ec2453b2510ec0263988e0e62363988d4e62343984e4e61353a24a0e605e39a8e0e712839a090e60520020fcdc15a370558e4238370538dc14d370178dc05a370158e083c3820d0dc052370118dc03e3700d8dd95c376550dc02e370098dc01e0020eccac5e32b168da35c32b164cac58362170cac5635c8e0d723432b148d635c32b144d3a3a34e8d8d412434e0d8cac5032a934caa4132a534ca941341140d004c32a168ce35033a490ce34032a158cbc50332490cc34032e4a0ca83e32a0e400837326110bb95e3224d0bb95231d140c704c2ee518c604c2ee514bb85e2ee168c40502ee158c103c3040d0c102c304090c101c2ee148bb84e2ee134bb83e2ee0d8bb82e2f48e0bd2302ee098bb81e2ee074008332bcd68ba0502bcd58af25e2e0930b82442bc968af2562bc948af24e2d4970b52542bc928af2462bc908af1292bc494b22542bc178b10342bc148af04a2bf140af0460020bcae13427ed289fb4627e8e4aba442ae4909fa3127e5689f9562a68e09f94e27e5089f93e27e4f49f85e27e1689f85627e1489f84e27e128a3c5828f1409f84627e1089f836284570a115427e0b89f82627e0780082b2785209e144236d788db5a2721708db56236d489aa3426a0d08db4e236d2897c5825f1409794c25e5008db46236d088da5a2569408da562364f48d93124e0f08d85a2489409214423615890238242510901382361388f03c2361088d82e2360a4008271b2d286cb461b28e48b2441b28c48a0441b2578891341b25486c94a21d1408704c1b25188603c1b24d88503c1b24d46c85e1b21746c85c20a1506c85a204140810401b21586c8551e68e879a361e64a47e1341e64847984e1f2090798421e60e87b3401e60d8798261e60946c8541de1707783c1de0706c8521d88e0760381b21387405c1d01507401c1b21286c8461c4170710541c40b0710241b21086c83e1be1506c83d1b20b86c8261b20786d0541b2074008231ac9206b2441485785215d1a0928682461a24d0680461485705215a14855852155148550521521485386395c18e5505214a1485186095c1825506093c1824d0521421484f85e95c17a5505213a1484d85b95c16e5505b94c16e5105213216a5705205a1664d05904c14815856a3815e4d05712815a1705204e156570520421521705203e14a5705304c14a1505203200207c4015e1420d0401521005284f4501005184013a1004d84d15c1004b84012d1001784005a1001584983c1260d0400521208e0482341001384585c1161504583c1160d04004a100118400421000f84003a1000d84185c106150400321000984001e00206c3e2480f89103e0440749781d25a0ecd703b3500ec9703b2500749581d2520e48e0392340749381d24a0d716035c500d693035a400d61301d2460749081d23e0748e83313c0748e41d2380c60f01d2360c0570301540748c82f13c0748c42c94d0b25142d0440b20581d2300ac5202b12007417828a300a6480288340a20b01d05209c8c02702c0741282445009050025024092d002412007411822a3008a0b01d03a0824c0210440824801d0360788c01f03407a4801e05c0740781d01900205c0115a06e170011560688e01a034004538011420620900113e05e550011320588c01602c0044981502c004494140480041781301c00416801056040130100440400f0100340041480104e0041280d4580351400d0400041180a05c0281500a03c0280d00a01c0041080103e0040e8080300040d80505c0141500504c0141100501c0040c80395c00e5500102e0040b40101e0060500101d00204c0001f 11 11
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 1273 bds_23 (dagTraceF m_23 s_23 7 f_23) (cur_23 0) s_23 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_0 : treeBlockF 0 32 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_1 : treeBlockF 32 64 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_2 : treeBlockF 64 96 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_3 : treeBlockF 96 128 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_4 : treeBlockF 128 160 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_5 : treeBlockF 160 192 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_6 : treeBlockF 192 224 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_7 : treeBlockF 224 256 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_8 : treeBlockF 256 288 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_9 : treeBlockF 288 320 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_10 : treeBlockF 320 352 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_11 : treeBlockF 352 384 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_12 : treeBlockF 384 416 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_13 : treeBlockF 416 448 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_14 : treeBlockF 448 480 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_15 : treeBlockF 480 512 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_16 : treeBlockF 512 544 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_17 : treeBlockF 544 576 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_18 : treeBlockF 576 608 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_19 : treeBlockF 608 640 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_20 : treeBlockF 640 672 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_21 : treeBlockF 672 704 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_22 : treeBlockF 704 736 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_23 : treeBlockF 736 768 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_24 : treeBlockF 768 800 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_25 : treeBlockF 800 832 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_26 : treeBlockF 832 864 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_27 : treeBlockF 864 896 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_28 : treeBlockF 896 928 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_29 : treeBlockF 928 960 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_30 : treeBlockF 960 992 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_39 : treeBlockF 1248 1273 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
theorem nj_23_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_23_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_23_1 h1 h2)
theorem nj_23_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_1 (fun _ h1 h2 => treeBlockF_at nb_23_2 h1 h2)
theorem nj_23_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_2 (fun _ h1 h2 => treeBlockF_at nb_23_3 h1 h2)
theorem nj_23_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_3 (fun _ h1 h2 => treeBlockF_at nb_23_4 h1 h2)
theorem nj_23_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_4 (fun _ h1 h2 => treeBlockF_at nb_23_5 h1 h2)
theorem nj_23_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_5 (fun _ h1 h2 => treeBlockF_at nb_23_6 h1 h2)
theorem nj_23_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_6 (fun _ h1 h2 => treeBlockF_at nb_23_7 h1 h2)
theorem nj_23_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_7 (fun _ h1 h2 => treeBlockF_at nb_23_8 h1 h2)
theorem nj_23_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_8 (fun _ h1 h2 => treeBlockF_at nb_23_9 h1 h2)
theorem nj_23_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_9 (fun _ h1 h2 => treeBlockF_at nb_23_10 h1 h2)
theorem nj_23_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_10 (fun _ h1 h2 => treeBlockF_at nb_23_11 h1 h2)
theorem nj_23_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_11 (fun _ h1 h2 => treeBlockF_at nb_23_12 h1 h2)
theorem nj_23_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_12 (fun _ h1 h2 => treeBlockF_at nb_23_13 h1 h2)
theorem nj_23_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_13 (fun _ h1 h2 => treeBlockF_at nb_23_14 h1 h2)
theorem nj_23_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_14 (fun _ h1 h2 => treeBlockF_at nb_23_15 h1 h2)
theorem nj_23_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_15 (fun _ h1 h2 => treeBlockF_at nb_23_16 h1 h2)
theorem nj_23_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_16 (fun _ h1 h2 => treeBlockF_at nb_23_17 h1 h2)
theorem nj_23_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_17 (fun _ h1 h2 => treeBlockF_at nb_23_18 h1 h2)
theorem nj_23_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_18 (fun _ h1 h2 => treeBlockF_at nb_23_19 h1 h2)
theorem nj_23_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_19 (fun _ h1 h2 => treeBlockF_at nb_23_20 h1 h2)
theorem nj_23_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_20 (fun _ h1 h2 => treeBlockF_at nb_23_21 h1 h2)
theorem nj_23_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_21 (fun _ h1 h2 => treeBlockF_at nb_23_22 h1 h2)
theorem nj_23_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_22 (fun _ h1 h2 => treeBlockF_at nb_23_23 h1 h2)
theorem nj_23_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_23 (fun _ h1 h2 => treeBlockF_at nb_23_24 h1 h2)
theorem nj_23_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_24 (fun _ h1 h2 => treeBlockF_at nb_23_25 h1 h2)
theorem nj_23_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_25 (fun _ h1 h2 => treeBlockF_at nb_23_26 h1 h2)
theorem nj_23_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_26 (fun _ h1 h2 => treeBlockF_at nb_23_27 h1 h2)
theorem nj_23_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_27 (fun _ h1 h2 => treeBlockF_at nb_23_28 h1 h2)
theorem nj_23_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_28 (fun _ h1 h2 => treeBlockF_at nb_23_29 h1 h2)
theorem nj_23_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_29 (fun _ h1 h2 => treeBlockF_at nb_23_30 h1 h2)
theorem nj_23_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_30 (fun _ h1 h2 => treeBlockF_at nb_23_31 h1 h2)
theorem nj_23_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_31 (fun _ h1 h2 => treeBlockF_at nb_23_32 h1 h2)
theorem nj_23_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_32 (fun _ h1 h2 => treeBlockF_at nb_23_33 h1 h2)
theorem nj_23_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_33 (fun _ h1 h2 => treeBlockF_at nb_23_34 h1 h2)
theorem nj_23_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_34 (fun _ h1 h2 => treeBlockF_at nb_23_35 h1 h2)
theorem nj_23_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_35 (fun _ h1 h2 => treeBlockF_at nb_23_36 h1 h2)
theorem nj_23_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_36 (fun _ h1 h2 => treeBlockF_at nb_23_37 h1 h2)
theorem nj_23_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_37 (fun _ h1 h2 => treeBlockF_at nb_23_38 h1 h2)
theorem nj_23_39 : ∀ i, 0 ≤ i → i < 1273 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_38 (fun _ h1 h2 => treeBlockF_at nb_23_39 h1 h2)
theorem nc_23 : ∀ i, 0 ≤ i → i < 1273 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 1273 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := nj_23_39
theorem lb_23 : LowerBin m_23 s_23 g_23 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def g_24 : Nat := 0x111f153f135f5f7f
def ep_24 : Nat := 0x2404a400000042000004c20000e002a004c0020000e040c020a0a0811101030130000201110150010505040
theorem epk_24 : ep_24 = edgePack fullMask g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 7, g_8), (m_6, s_6, 7, g_6), (m_19, s_19, 8, g_19), (m_11, s_11, 7, g_11), (m_14, s_14, 8, g_14), (m_21, s_21, 8, g_21), (m_12, s_12, 7, g_12), (m_23, s_23, 8, g_23), (m_22, s_22, 8, g_22), (m_17, s_17, 8, g_17), (m_20, s_20, 8, g_20), (m_13, s_13, 7, g_13), (m_7, s_7, 6, g_7), (m_9, s_9, 6, g_9), (m_15, s_15, 7, g_15), (m_18, s_18, 7, g_18), (m_16, s_16, 7, g_16), (m_1, s_1, 5, g_1), (m_10, s_10, 6, g_10), (m_2, s_2, 5, g_2), (m_3, s_3, 5, g_3)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_8
  · exact lb_6
  · exact lb_19
  · exact lb_11
  · exact lb_14
  · exact lb_21
  · exact lb_12
  · exact lb_23
  · exact lb_22
  · exact lb_17
  · exact lb_20
  · exact lb_13
  · exact lb_7
  · exact lb_9
  · exact lb_15
  · exact lb_18
  · exact lb_16
  · exact lb_1
  · exact lb_10
  · exact lb_2
  · exact lb_3
theorem sub_24 : ∀ b ∈ bds_24, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_24_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xd18067c233d039317c940e480724019181c8416145ea1d34f82a3c851c066e41368193503c9a5ca34b2e55900ab22d59009f1b34769a004c51662802a8d87bb401780001 0x795f0ed78135d11d7070d11a2641a1f0b8705c9500c5e0b1640c52031440c5002da9c36632d780b5d3ed380b4902d080b41469a962663e9782a590a9482a510a9382a4d4653529455c8d1825460d0194605c950dd6e075b41c6e0b1a41c62071841c60071790c59071481c5142db82b690ad882b610ad382b4d06975a255468f56235465352945075bc1d6e475ac4d6a1359c4d660758c1d62071bccc6b1319c1c630b17c2c5e0b1741b6f02dadd36702d8d1b5f16d740b5b02d645b5716d540b5302d44cb4f46d340b4b46d1db34502d0c1a6f369ad1a6a4699d52660698c2a5f0a9782a5d0a93c2a4e0a92c2a490a90c2a420a9040a3f368ec5a37028cc196f0e5ac99670658d195f46574395b0e56519574a55439530e544a94f0e52d19470e50c093f0e4ec8937024cc792f0e4ad19270e48c186f2e1ac68670618c685f1a174b85b2e16468571a154b8532e144684f2e12c68472e10c083f2e0ec6837020cc682f2e0ac68272e08c381f2e06c68170e04c686c2e1804d7c335c05b7c36dc1327c329e0ea74329c01a6c449900a4c3c910687c2e1c0b8281a0900d60335b81d6d071b42c69071941c61331641c513adb40b693ad940b6106d751355069b42a69069941a61369641a510a9282a46265b439692659439610657499551a1b4b8691a194b86106d801c6e3b1a8ec66071882c5e031680c56031480b6a3cd98cb5e02d48cb4e02d342a5d0a9540a4d0a9240a4502904da39028c4894d0e52489450e504093d224d4684d2e12468452e1041d6f335ac4d670758c1c6f031ad24670318ccc5f0316ccc570314c1b6f36dacdb6706d8c2b5f0ad742b5b0ad682b570ad582b5502d3cdb4b16d1c0b43069bc1a6e329acca6a3299d02660698c1a620a97c2a5e0a9740a4f02938ca4b32928ca47389180a43029082a3f0a8f82a3d065bc396b2659c19632a57c395b3255c39530253c394b2251c09431e4fc393b364dc39331e4bc792d0e4ac39293249c79250e48c3921061bcb86b1a19c18631a17cb85b1a15cb8530213cb84b1a11c08431a0fcb83b1a0dcb8331a0bc682d2e0acc82a2e0a4b8281a09cc8261a09468242e08cb8210e07cb81b1a05c3813375b81d6d131b4cc6913194cc6102db40b6902d940b6102d740b55069b40a69029940a61369641a51265b439692659439611a1b4b8691a194b861075bd1d6b1359c1d63031bc0c6b0319c0c630317c0c5b0315c0c5306dbcdb6b36d9c1b630ad7c2b5b36d5cdb5302d3c0b4e02d340b4716d140b4302d081a6f069b8da6b369a8da67309981a6306988da5f329782a5b0a968da570a958da53329480a47029185a45028fc0a3e028f4196f0e5ac99670658ca95f0e56d19570e54c094f0252c09470250c793f0e4ecd9370e4cc792f1e4b4392b0e4a4d9271e49439230e484186f2e1ac68670618c685f2e16c68572e14c084f0212c08470210c683f2e0ec68372e0cc682f1a0b4b82b2e0a468271a094b8232e084381f2e06c68170e04ca9444b5f0ed78135d0a570135a01d6020d103978225d0687c2e1c00c5e0f1640c52031440c5002da8836632d780b5d3ed380b4902d080b41529352a450e5a899663e57839590e54839512a538394d024e809361e4b83922075bc1d6e4b5ac4d6a1359c4d660758c1d62071bccc6b1319c1c630f17c3c5e0f1741b6f02dac936702d8d2b5f22d740b5b02d648b5722d540b5302d44cb4f4ed340b4b4ed1c734502d0c1a6f469ad4a670698d2a5f529742a5b0a9652a574a9551a530a9442a4f0a92d1a473290c0a3f468ec5a37028cc196f0e5ac396a0e59c99660658c395f2a578395d0e53ca94e0e52c39490e50c39420e504093f0e4ec393a0e4dc8936024cc392f1e4b8392b0e49c39230e488186f2e1ac68670618c685f1a174b85b2e16468571a154b8532e144684f2e12c68472e10c083f2e0ec6837020cc682f2e0ac68272e08c381f0e06c38170e04c79244adf0eb7816dd0537016d200b400c9903978225d0687c2e1c0dd6e075b41b5d0cd541a6e0e9a41a62069841a60069790a59069481a514e9292a46425b839690e58839610656819562a53839420e4e889361e4b8392d075bd1d6b1359c1d63071bc0c6b1119c0c634717c0c5b4f15c0c5306dbc1b6e4adac9b6a26d9c9b6606d8c1b620ad7c2b5e4ad6d3b5a4ad5d2b5646d4c2b5202d3c0b4e4ad2c5b4a16d1c5b4602d0c0b42069bcda6b529a94a67089981a630a97c2a5b4695cda530293cda4b1691c0a430e8fc3a3e0e8f4196f0e5ac396a0e59c99660658c395f2a578395b0e55c39530e548094f0e52c394a0e51c89460250c393f1e4f8393d0e4bc792e0e4ac39290e48c39220e484186f2e1ac68670618c685f2e16c68572e14c084f2e12c68470210c683f1a0f4b83b2e0e468371a0d4b8332e0c4682f2e0ac68272e08c381f0e06c38170e04c1c5fb116c4c570714c1b5f02d6eb35702d4e934f02d2e734702d0c1a5f9496df2570694c2a4f0a92d42473490c0a3f2c8ec5a37028cc195f0e56c99570654ca94f0e52c61470e50c093f0e4ec8937024cc792f0e4ac11270e48c185f2e16c68570614c684f2e12c68472e10c083f2e0ec6837020cc682f2e0ac68272e08c381f2e06c68170e04c003f 17 131071 7 127 11 2047 18 262143
def cc_24_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x60c6aa1cb1871850e34fb58a3a8feb40ce12db4793a3a841cc10e2086b0c006b 0x31b80c6a071980c62071780c5a031580c5202da81b6632d780b5232d380b4d16934da4916914da412253439492251439411a134b8491a114b841075bc1d6e075b41d67135941d63075881c67071984c650717c1c5e071741b6f02dac1b6702d8ccb5f02d6ccb5702d4ccb4f32d340b4b02d24cb47b4d140b4302d041a6f069ac1a670698c2a5f0a96cca573294c2a4f0a934ca4b36924ca470a914ca43329040a3f468ec5a37028cc196f065ac19670658ca95f0e56cc9570e54c994f26534394b0e524c9472651439430e504093f0e4ec8937024cc792f0e4ad19270e48c186f061ac18670618c685f2e16c68572e14c684f1a134b84b2e12468471a114b8432e104083f2e0ec6837020cc682f2e0ac68272e08c381f2e06c68170e04c0d6f035b80d6d3b1bc4c6d3b1accc691319c4c653b18ccc610717c1c5b0715c1c5302dbc1b6e02db40b5f06d780b5b02d640b5302d480b5102d3c0b4b02d280b47a0d180b433a9bc5a6d3a9acda691699c5a653a98cda610697c1a5d0696c1a57909541a530a93c2a4b7491d2243028fc0a3b028dc0a333a5bc896d0e5ac39692259c89650e58c39610657c195b0655c19532a53c394b2451c3943024fc093b024dc09331e4bc392b1049c39231a1bce86e1a1b4686c2e1acb8691a19c68652e18ce8622e184b8600617c185d0616c18571a15418531a13cb84b1a11cb843020fc083d020ec08371a0d408331a0bcb82b1a09cb8230e07cb81b1a05c3813335b81d6d071b40c69031940c61331641c5102db40b6902d940b6102d740b5502d28cb46429b4da6942994da61265b439692659439611a1b4b8691a194b861075bccd6b1359c1d63071bc1c6e331accc6a3319ea4660718c1c620317c0c5e031740b6f02dac0b6702d8c0b5b02d680b5902d5ccb5602d4c0b5102d1ccb4602d141a6f469ad1a670698c2a5f0a9742a5b3295d1a553294c2a4f0a934ca4b36924ca470a914ca43329040a3f028ec0a37028cc196f0e5ac99670658ca95f2a574395b3255d39550e54c894f22534394b0e524c9472251439430e504093f024ec0937024cc792f0e4ad19270e48c186f2e1ac68670618c685f2e16c68572e14c684f1a134b84b32128b8492e12068473211868451a110b8432e104083f020ec0837020cc682f2e0ac68272e08c381f2e06c68170e04c0d6e035b41c6e331a41c62071841c6007178ec59071481c513adb8cb693ad88cb6102d380b4d0697612550a8f5c2352a4f481353a1b8e8620617468551a1346845075bc1d6e3f5ac4d6a1359c4d660758c1d62071bccc6b1319c1c630317c0c5e031740b6f02dac0b6a02d9e836602d8c0b5f32d780b5d02d3ccb4e02d2c0b4902d0c0b4202d041a6f469ae02670698cfa5f169742a5b0a9645a5716954fa530a9442a4f0a9342a4b4691db2453290c0a3f028ec0a37028cc196f0e5ac99670658cf95f22574395b0e56489572255439530e544a94f2a534394b4e51c71450e50c093f024ec0937024cc792f0e4ad39270e48c186f2e1ac68670618c685f1a174b85b2e16468571a154b8532e144684f2e12c68472e10c083f020ec0837020cc682f2e0ac68272e08c381f2e06c68170e04c0c6e031a81c6603188cc5e3f168fc56331480b6a06d98db4e02d341a6d369940a4d069240a4502904da39028c4894d0e52489450e504684d2e12468452e1041d6f075ac1d670758c1c6f031ac1c670318d1c5f0316d1c570314c1b6f06db81b6d06d9cdb6506d8c1b620ad7c2b5b0ad68db5746d58db5302d3cdb4b16d1c0b430699c1a6636994da5f329782a5b0a968da570a958da53329480a4f02938da4b36928da47989180a43029081a3f068f81a3d065bc196b0659c19632a57c395b4655c39530253c394b2251c09431e4fc793d0e4ecd937524d439331e4bc792d0e4ac39293649c79250e48c3921061bc186b0619c18631a17cb85b1a15cb8530213cb84b1a11c08431a0fcb83b1a0dcb8331a0bc682d2e0acd82a2e0a4b8281a09cd8261a09468242e08cb8210e07cb81b1a05c3813035b8dd69035880d61035801b6e02db4eb5e02d640b5202d440b4a84d18ea6e369a4ea62369841a5e069742a4a68918792d0c494e86e3a188685d1a154083d1a0d6236464950b8481a11182441a0d224505c8d0fd7c435e04d748d5c21364589101d6f375b81d6d431bc4c6d0b1ac2c691319c4c654318c2c610717c1c5b0715c1c5342dbc5b6d02dac0b6916d9c5b6502d8c0b6106d7c1b5d02d6c1b5790d540b5346d3c0b4b80d1c0b43069bc1a6e069b41a5f069781a5b369641a53069481a510a93c2a4b0a9291a4754918da43028fcda3b168dc0a33425bc996d0e5ac39692659c99650e58c39610657c195b0655c19532a53c394b5251c3943024fc393b224dc09331e4bc792d0e4ad49270849439231a1bc686d2e1acb8691a19c68652e18cb8610617c185b0615c18531a13cb84b1a11cb843020fcb83b1a0dc08331a0bcb82b1a09cb8230e07cb81b1a05c3813 17 131071 7 127 11 2047 18 262143
def cur_24 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_24_1 (Nat.sub p 32)) (cc_24_0 p) (Nat.blt p 32)
def f_24 : Nat → Nat × Nat := unpackForestF 0x2d68a0c5b05abd5198169f436605a3cc91814b7035586b84514216c90347052bbd5f156cee36655a2ac95578c0c3405d2a2c8d554cc0a474d3e1d19d16aa72663db31c91814866266051d955c076ce43661da28251c56e014670daa84998124e003f 6 11
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 fullMask g_24 ep_24 46 bds_24 (dagTraceF fullMask rootStock 9 f_24) (cur_24 0) rootStock 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_24 ep_24 bds_24 46 (dagTraceF fullMask rootStock 9 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_1 : treeBlockF 32 46 (dagCheckNodeV4 fullMask g_24 ep_24 bds_24 46 (dagTraceF fullMask rootStock 9 f_24) cur_24) = true := by decide +kernel
theorem nj_24_1 : ∀ i, 0 ≤ i → i < 46 → (dagCheckNodeV4 fullMask g_24 ep_24 bds_24 46 (dagTraceF fullMask rootStock 9 f_24) cur_24) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_24_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_24_1 h1 h2)
theorem nc_24 : ∀ i, 0 ≤ i → i < 46 → (dagCheckNodeV4 fullMask g_24 ep_24 bds_24 46 (dagTraceF fullMask rootStock 9 f_24) cur_24) i = true := nj_24_1
theorem lb_24 : LowerBin fullMask rootStock g_24 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def wg : List Gate := [⟨GateOp.or, [5, 0]⟩, ⟨GateOp.and, [3, 5]⟩, ⟨GateOp.and, [6, 2]⟩, ⟨GateOp.or, [7, 8]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [10, 0]⟩, ⟨GateOp.and, [4, 3]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.and, [13, 1]⟩, ⟨GateOp.and, [9, 11]⟩, ⟨GateOp.or, [14, 15]⟩]
theorem wfits : Monotone2 ⟨wg, 16⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 16⟩ (List.ofFn x) = Nat.testBit (4007717568 * 2 ^ 32 + 3969949824) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4007717568 * 2 ^ 32 + 3969949824)) (11 - 1) := by
  rw [show canon fullMask (4007717568 * 2 ^ 32 + 3969949824) = g_24 by decide]
  exact lb_24

end PEqualNP.Outside.L_meta_123278

theorem PEqualNP.Outside.L_meta_123278 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717568 * 2 ^ 32 + 3969949824) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717568 * 2 ^ 32 + 3969949824) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_123278.table2_from_lowerBin (4007717568 * 2 ^ 32 + 3969949824) 11 PEqualNP.Outside.L_meta_123278.root_lb PEqualNP.Outside.L_meta_123278.wg 16 rfl PEqualNP.Outside.L_meta_123278.wfits PEqualNP.Outside.L_meta_123278.weval
