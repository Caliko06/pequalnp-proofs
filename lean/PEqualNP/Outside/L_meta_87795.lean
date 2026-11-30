import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_87795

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

def m_0 : Nat := 0x222200002222
def s_0 : List Nat := [0x20200000202, 0x2200000022, 0x2222]
def g_0 : Nat := 0x200000222
def ep_0 : Nat := 0x22000000000000000000000000200000020000000020000020000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x222200002222 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x222200002222 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xa0a00000a0a
def s_1 : List Nat := [0x20200000202, 0xa0000000a, 0xa0a]
def g_1 : Nat := 0x20000020a
def ep_1 : Nat := 0x20800000000000000000000000200000008000000000000000000000002000002000000000000000000
theorem epk_1 : ep_1 = edgePack 0xa0a00000a0a g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xa0a00000a0a &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xaa000000aa
def s_2 : List Nat := [0x2200000022, 0xa0000000a, 0xaa]
def g_2 : Nat := 0x20000002a
def ep_2 : Nat := 0x2800000000000000000000000000000000000000020000000800000002000000200000000000000000
theorem epk_2 : ep_2 = edgePack 0xaa000000aa g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xaa000000aa &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xaa000000aa0000
def s_3 : List Nat := [0x22000000220000, 0xa0000000a0000, 0xaa0000]
def g_3 : Nat := 0x20000002a0000
def ep_3 : Nat := 0x28000000000000000000000000000000000000000200000008000000020000002000000000000000000000
theorem epk_3 : ep_3 = edgePack 0xaa000000aa0000 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xaa000000aa0000 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_6 : Nat := 0xf0f0
def s_6 : List Nat := [0x5050, 0x3030, 0xf0]
def g_6 : Nat := 0x1070
def ep_6 : Nat := 0x60000000000000000000000000000010200000000000001040
theorem epk_6 : ep_6 = edgePack 0xf0f0 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xf0f0 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0xff00
def s_7 : List Nat := [0x5500, 0x3300, 0xf00]
def g_7 : Nat := 0x1700
def ep_7 : Nat := 0x60000000000000012000000000000001400
theorem epk_7 : ep_7 = edgePack 0xff00 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xff00 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_8 : Nat := 0xff000000000000
def s_8 : List Nat := [0x55000000000000, 0x33000000000000, 0xf000000000000]
def g_8 : Nat := 0x17000000000000
def ep_8 : Nat := 0x600000000000000120000000000000014000000000000
theorem epk_8 : ep_8 = edgePack 0xff000000000000 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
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
def g_9 : Nat := 0x2000200220222
def ep_9 : Nat := 0x20022000000000000002000002000200220020000200020000020000000000000000000000000000000000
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

def m_10 : Nat := 0xa0a0a0a0a0a0a0a
def s_10 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_10 : Nat := 0x20002000a020a
def ep_10 : Nat := 0x80208000000000000020000020002000a0008000000000000000000020002000002000000000000000000
theorem epk_10 : ep_10 = edgePack 0xa0a0a0a0a0a0a0a g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_10 : ∀ b ∈ bds_10, 0xa0a0a0a0a0a0a0a &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xaaaa0000aaaa
def s_11 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_11 : Nat := 0x20000022a
def ep_11 : Nat := 0x22800000000000000000000000200000028000000020000020800000002000002200000000000000000
theorem epk_11 : ep_11 = edgePack 0xaaaa0000aaaa g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_4, s_4, 4, g_4)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_0
  · exact lb_1
  · exact lb_2
  · exact lb_4
theorem sub_11 : ∀ b ∈ bds_11, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_11_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x945282053e2784f01e030c5c4b09602b1560ac150aa03d8708d11a0322640c09803005c4b81702c22b00c801 0x7c0c0705236850a4280a73c509506260210e0eba064382a101150a0074d0b2601d246da0b49043a9a1d3e4c99074b8a2441c4d641f200c9805c282250a0074d092601d2451a0220b16684aa310ea7265083a7a1d2e20912413900841c3d3c1704088b2801d24249807490b4804a30181e06130d48462320ea7145083a7c41320e968e1385084203e0819070b6846721337091870fd70661c2f38118707c1026000f 11 2047 4 15 10 1023 17 131071
def cc_11_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb85c1b4c1603005411080040000 0x4e506326351297890b610560621c2da41487095004312409da0c28ca627cf13268209a084383b28190e0a8a04624811340 9 511 4 15 10 1023 17 131071
def cur_11 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_11_1 (Nat.sub p 32)) (cc_11_0 p) (Nat.blt p 32)
def f_11 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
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

def m_12 : Nat := 0xaaaa0000aaaa0000
def s_12 : List Nat := [0x2222000022220000, 0xa0a00000a0a0000, 0xaa000000aa0000, 0xaaaa0000]
def g_12 : Nat := 0x20000002a0000
def ep_12 : Nat := 0x280000000000000000000000020000002a0000000200000008000000020000002000000000000000000000
theorem epk_12 : ep_12 = edgePack 0xaaaa0000aaaa0000 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_12 : ∀ b ∈ bds_12, 0xaaaa0000aaaa0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0x333300003333
def s_13 : List Nat := [0x111100001111, 0x30300000303, 0x3300000033, 0x3333]
def g_13 : Nat := 0x111300001333
def ep_13 : Nat := 0x22000000000000000000000000200000020000000020000020000000000000000000000111000001000
theorem epk_13 : ep_13 = edgePack 0x333300003333 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_13 : ∀ b ∈ bds_13, 0x333300003333 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xcccc0000cccc
def s_14 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_14 : Nat := 0x4440000044c
def ep_14 : Nat := 0x800000000000000000000004000000048000004000000040800000000000000000000044400000440
theorem epk_14 : ep_14 = edgePack 0xcccc0000cccc g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_14 : ∀ b ∈ bds_14, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xf0f00000f0f
def s_15 : List Nat := [0x50500000505, 0x30300000303, 0xf0000000f, 0xf0f]
def g_15 : Nat := 0x5070000070f
def ep_15 : Nat := 0x20800000000000000000000000200000008000000000000000000000002000002000000050400000400
theorem epk_15 : ep_15 = edgePack 0xf0f00000f0f g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_15 : ∀ b ∈ bds_15, 0xf0f00000f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xf0f00000f0f0
def s_16 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_16 : Nat := 0x105000001070
def ep_16 : Nat := 0x2000000000000000000000004000000060000000000000000000001000000010200000105000001040
theorem epk_16 : ep_16 = edgePack 0xf0f00000f0f0 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_16 : ∀ b ∈ bds_16, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xff000000ff
def s_17 : List Nat := [0x5500000055, 0x3300000033, 0xf0000000f, 0xff]
def g_17 : Nat := 0x570000007f
def ep_17 : Nat := 0x2800000000000000000000000000000000000000020000000800000002000000200000005400000040
theorem epk_17 : ep_17 = edgePack 0xff000000ff g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_17 : ∀ b ∈ bds_17, 0xff000000ff &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xff000000ff00
def s_18 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_18 : Nat := 0x150000001700
def ep_18 : Nat := 0x20000000000000000000000000000000000000004000000060000001000000012000000150000001400
theorem epk_18 : ep_18 = edgePack 0xff000000ff00 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_18 : ∀ b ∈ bds_18, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xff000000ff0000
def s_19 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_19 : Nat := 0x170000003f0000
def ep_19 : Nat := 0x2800000000000000000000000000000000000000060000000c000000120000003000000014000000000000
theorem epk_19 : ep_19 = edgePack 0xff000000ff0000 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_8, s_8, 4, g_8)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
  · exact lb_8
theorem sub_19 : ∀ b ∈ bds_19, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := fun _ => []
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xaaaaaaaa
def s_20 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_20 : Nat := 0x2a022a
def ep_20 : Nat := 0x20000000000002a0028000000000008020800000000002002200000000000000000
theorem epk_20 : ep_20 = edgePack 0xaaaaaaaa g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_20 : ∀ b ∈ bds_20, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xcccccccc
def s_21 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_21 : Nat := 0x40c044c
def ep_21 : Nat := 0x40000000000008004800000000040c040800000000000000000000000004000440
theorem epk_21 : ep_21 = edgePack 0xcccccccc g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_21 : ∀ b ∈ bds_21, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := fun _ => []
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xf0f0f0f0
def s_22 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_22 : Nat := 0x10301070
def ep_22 : Nat := 0x400000000000200060000000000000000000000000103010200000000010001040
theorem epk_22 : ep_22 = edgePack 0xf0f0f0f0 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_22 : ∀ b ∈ bds_22, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xff00ff00
def s_23 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_23 : Nat := 0x15001700
def ep_23 : Nat := 0x2000000000000000000000000000400060000000000100012000000000015001400
theorem epk_23 : ep_23 = edgePack 0xff00ff00 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_23 : ∀ b ∈ bds_23, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := fun _ => []
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xff00ff00000000
def s_24 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_24 : Nat := 0x17005700000000
def ep_24 : Nat := 0x40000000000000000000000000000600020000000000120002000000000014005400000000
theorem epk_24 : ep_24 = edgePack 0xff00ff00000000 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_24 : ∀ b ∈ bds_24, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := fun _ => []
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 4 f_24) (cur_24 0) s_24 4 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 4 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xffff
def s_25 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_25 : Nat := 0x177f
def ep_25 : Nat := 0x68000000000000060800000000000012200000000000001440
theorem epk_25 : ep_25 = edgePack 0xffff g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_5, s_5, 4, g_5), (m_6, s_6, 4, g_6), (m_7, s_7, 4, g_7)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_4
  · exact lb_5
  · exact lb_6
  · exact lb_7
theorem sub_25 : ∀ b ∈ bds_25, 0xffff &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_25_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x943282054007c4f81e130c600c0178ad25a0ac9582a13d8780f01d13a0740e09a2304600b89702c22b00c801 0x3e4d236950b4681233c519d07a1c39201a870c5104a30150e2020090388028140fa736935448ad23564a696515826a1c390e151e0983834201654a60710100681c300c0a204d16694a3464d23078f9227a4135449287128f08c1c290e0d04058c4984b480e200a0d038601824141a06090d4945a46291d108d8728c31360e9707128408c1c3a081b07066846f21377093870ed706e1c2b38138706c102e000f 11 2047 4 15 10 1023 17 131071
def cc_25_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0601d4e068b407430180480200 0xa8a6c2516626b0125a42687125408a1c41681aa6095f2493a4d8522cc8d5e24d284d0e24961143882c0351c0ac41303880f934 9 511 4 15 10 1023 17 131071
def cur_25 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_25_1 (Nat.sub p 32)) (cc_25_0 p) (Nat.blt p 32)
def f_25 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 43 bds_25 (dagTraceF m_25 s_25 6 f_25) (cur_25 0) s_25 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_0 : treeBlockF 0 32 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 43 (dagTraceF m_25 s_25 6 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_1 : treeBlockF 32 43 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 43 (dagTraceF m_25 s_25 6 f_25) cur_25) = true := by decide +kernel
theorem nj_25_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 43 (dagTraceF m_25 s_25 6 f_25) cur_25) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_25_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_25_1 h1 h2)
theorem nc_25 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 43 (dagTraceF m_25 s_25 6 f_25) cur_25) i = true := nj_25_1
theorem lb_25 : LowerBin m_25 s_25 g_25 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xffff00000000
def s_26 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_26 : Nat := 0x155700000000
def ep_26 : Nat := 0x4200000000000004020000000000001002000000000000155400000000
theorem epk_26 : ep_26 = edgePack 0xffff00000000 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_26 : KnownBin bds_26 := by intro b hb; simp [bds_26] at hb
theorem sub_26 : ∀ b ∈ bds_26, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_26] at hb
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_26] at hb
def cc_26_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_26_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_26_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_26 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_26_2 (Nat.sub p 64)) (cc_26_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_26_0 p) (Nat.blt p 32)
def f_26 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 64 bds_26 (dagTraceF m_26 s_26 5 f_26) (cur_26 0) s_26 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_0 : treeBlockF 0 32 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 64 (dagTraceF m_26 s_26 5 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_1 : treeBlockF 32 64 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 64 (dagTraceF m_26 s_26 5 f_26) cur_26) = true := by decide +kernel
theorem nj_26_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 64 (dagTraceF m_26 s_26 5 f_26) cur_26) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_26_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_26_1 h1 h2)
theorem nc_26 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 64 (dagTraceF m_26 s_26 5 f_26) cur_26) i = true := nj_26_1
theorem lb_26 : LowerBin m_26 s_26 g_26 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xffff000000000000
def s_27 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_27 : Nat := 0x1517000000000000
def ep_27 : Nat := 0x2000000000000040600000000000010120000000000001514000000000000
theorem epk_27 : ep_27 = edgePack 0xffff000000000000 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_27 : ∀ b ∈ bds_27, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := fun _ => []
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 4 f_27) (cur_27 0) s_27 4 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 4 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xaaaaaaaaaaaaaaaa
def s_28 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_28 : Nat := 0x20002002a022a
def ep_28 : Nat := 0x280228000000000000020000020002002a0028000200020008020800020002002002200000000000000000
theorem epk_28 : ep_28 = edgePack 0xaaaaaaaaaaaaaaaa g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 7, g_11), (m_10, s_10, 5, g_10), (m_9, s_9, 5, g_9)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_11
  · exact lb_10
  · exact lb_9
theorem sub_28 : ∀ b ∈ bds_28, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := fun _ => []
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 7 f_28) (cur_28 0) s_28 7 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 7 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0x3333333333333333
def s_29 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_29 : Nat := 0x1113111311331333
def ep_29 : Nat := 0x20022000000000000002000002000200220020000200020000020000000000000000001110111011001000
theorem epk_29 : ep_29 = edgePack 0x3333333333333333 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_13, s_13, 5, g_13), (m_0, s_0, 4, g_0)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_9
  · exact lb_13
  · exact lb_0
theorem sub_29 : ∀ b ∈ bds_29, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := fun _ => []
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 5 f_29) (cur_29 0) s_29 5 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 5 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xcccccccccccccccc
def s_30 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_30 : Nat := 0x4040444040c044c
def ep_30 : Nat := 0x800080000004000000040000000400008004804040400040c040800000000000000000404044404000440
theorem epk_30 : ep_30 = edgePack 0xcccccccccccccccc g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 5, g_14), (m_21, s_21, 5, g_21), (m_5, s_5, 4, g_5)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_14
  · exact lb_21
  · exact lb_5
theorem sub_30 : ∀ b ∈ bds_30, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := fun _ => []
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 5 f_30) (cur_30 0) s_30 5 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 5 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xf0f0f0f0f0f0f0f
def s_31 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_31 : Nat := 0x5070507050f070f
def ep_31 : Nat := 0x80208000000000000020000020002000a0008000000000000000000020002000002000504050405000400
theorem epk_31 : ep_31 = edgePack 0xf0f0f0f0f0f0f0f g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_15, s_15, 5, g_15), (m_1, s_1, 4, g_1)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_10
  · exact lb_15
  · exact lb_1
theorem sub_31 : ∀ b ∈ bds_31, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := fun _ => []
def f_31 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 0 bds_31 (dagTraceF m_31 s_31 5 f_31) (cur_31 0) s_31 5 = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_31 g_31 ep_31 bds_31 0 (dagTraceF m_31 s_31 5 f_31) cur_31 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_31 : LowerBin m_31 s_31 g_31 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xf0f0f0f0f0f0f0f0
def s_32 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_32 : Nat := 0x1010105010301070
def ep_32 : Nat := 0x20002000000040000000400000004000200060000000000000000010101000103010201010105010001040
theorem epk_32 : ep_32 = edgePack 0xf0f0f0f0f0f0f0f0 g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 5, g_16), (m_22, s_22, 5, g_22), (m_6, s_6, 4, g_6)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_16
  · exact lb_22
  · exact lb_6
theorem sub_32 : ∀ b ∈ bds_32, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := fun _ => []
def f_32 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 0 bds_32 (dagTraceF m_32 s_32 5 f_32) (cur_32 0) s_32 5 = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_32 g_32 ep_32 bds_32 0 (dagTraceF m_32 s_32 5 f_32) cur_32 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_32 : LowerBin m_32 s_32 g_32 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xff00ff00ff00ff
def s_33 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_33 : Nat := 0x170057003f007f
def ep_33 : Nat := 0x2800280000004000000040000000000000000000060002000c000800120002003000200014005400000040
theorem epk_33 : ep_33 = edgePack 0xff00ff00ff00ff g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 5, g_17), (m_24, s_24, 5, g_24), (m_2, s_2, 4, g_2), (m_19, s_19, 5, g_19)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_17
  · exact lb_24
  · exact lb_2
  · exact lb_19
theorem sub_33 : ∀ b ∈ bds_33, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x9991907b6a686160593c0e01 0x3a7074a19181d488098a910c122a343468cd1112a1d28204948fe51dba37146674e8e95001f 8 255 3 7 10 1023 15 32767
def f_33 : Nat → Nat × Nat := unpackForestF 0x63f18ee04c18dcb4458d0a5438d082418cc01f 4 10
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 11 bds_33 (dagTraceF m_33 s_33 6 f_33) (cur_33 0) s_33 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33 : treeBlockF 0 11 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 11 (dagTraceF m_33 s_33 6 f_33) cur_33) = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 11 (dagTraceF m_33 s_33 6 f_33) cur_33) i = true := fun _ h1 h2 => treeBlockF_at nb_33 h1 h2
theorem lb_33 : LowerBin m_33 s_33 g_33 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0xff00ff00ff00ff00
def s_34 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_34 : Nat := 0x1500150015001700
def ep_34 : Nat := 0x20000000000000002000000000000000000040004000400060010001000100012001500150015001400
theorem epk_34 : ep_34 = edgePack 0xff00ff00ff00ff00 g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 5, g_18), (m_23, s_23, 5, g_23), (m_7, s_7, 4, g_7)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_18
  · exact lb_23
  · exact lb_7
theorem sub_34 : ∀ b ∈ bds_34, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_34 : Nat → List (Nat × Nat) := fun _ => []
def f_34 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 0 bds_34 (dagTraceF m_34 s_34 5 f_34) (cur_34 0) s_34 5 = true := by decide +kernel
theorem nc_34 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_34 g_34 ep_34 bds_34 0 (dagTraceF m_34 s_34 5 f_34) cur_34 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_34 : LowerBin m_34 s_34 g_34 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0xffff0000ffff
def s_35 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_35 : Nat := 0x15570000177f
def ep_35 : Nat := 0x22800000000000000000000004200000068000004020000060800001002000012200000155400001440
theorem epk_35 : ep_35 = edgePack 0xffff0000ffff g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 7, g_11), (m_25, s_25, 7, g_25), (m_15, s_15, 5, g_15), (m_17, s_17, 5, g_17), (m_16, s_16, 5, g_16), (m_18, s_18, 5, g_18), (m_13, s_13, 5, g_13), (m_14, s_14, 5, g_14), (m_26, s_26, 6, g_26)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_11
  · exact lb_25
  · exact lb_15
  · exact lb_17
  · exact lb_16
  · exact lb_18
  · exact lb_13
  · exact lb_14
  · exact lb_26
theorem sub_35 : ∀ b ∈ bds_35, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x202876d1c6a6f15935576d27b3af8d2c26f073418a04ea11141b500b0001 0x274e6c94f53daa5b5477a86b4e4e9ab74e4e869d0931fa63e4c7ad53daa5b5476a8694fd299a52f3a5a94ad694a5273a4a948d290a74d6c6588c0ea6ad416a7ed4eda9bb533888098f5297a52b4a4e948d3a5a74a6e8d8d1131fa63e4c7af53daa5b5477a8694fd299a52f3a5a94ad694a5273a4a948d2909f4f5e9c7d35f27b64b6c8ef90cf1f9e3b4c7278dcf199e313a96d528ea49d473a8c750cea09d373a6c74d4e979d2b3a4e748dba7b74b6e8edd0cf27b64e3c9a791cf22ae435c8478fd71d9e375c66751cea31d455a7e94f969dad375a6694c9697ad2e5a5a7d3cfa72f4d3c9e792cf249e473c869905b1fb63b6c6ed8ccea79d4e3a9a74fce9f1d3b3a7274cda991d31726074bce959d273a46710a2201e3f3c7678dcf199d3f3a7cb4f5697ad2b5a4eb48ce193f4f6e96dd1dfa19e4f3c9ab92d7251e476c8c7915d221e3f5c7678dd7199d4f3a9c753569fa53e5a76b4dd699a5325a5eb4b9696a74b4e86793df271e4b3c94791db231e433c8478fd31f1e3d3a9e752cea39d433a7274cce989e4f5c96791d7219e3d7a9cd519297374a7e84753cea59d473a8674f4e909120886094fd29da5374a6694b53a5a7433c9eb92cf23ae433c7e78f4f1a92344a9ef5392a5a54a4a8ed5192a1a5423a7e74f8e9efa3fe477a8ded19d13f927704dd899a92f4256649c491801f 14 16383 5 31 10 1023 15 32767
def f_35 : Nat → Nat × Nat := unpackForestF 0x18fc63b18df34418cc53f14ec537791053314bc52b149ca34148c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 16 bds_35 (dagTraceF m_35 s_35 8 f_35) (cur_35 0) s_35 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35 : treeBlockF 0 16 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 16 (dagTraceF m_35 s_35 8 f_35) cur_35) = true := by decide +kernel
theorem nc_35 : ∀ i, 0 ≤ i → i < 16 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 16 (dagTraceF m_35 s_35 8 f_35) cur_35) i = true := fun _ h1 h2 => treeBlockF_at nb_35 h1 h2
theorem lb_35 : LowerBin m_35 s_35 g_35 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def m_36 : Nat := 0xffff0000ffff0000
def s_36 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_36 : Nat := 0x15170000153f0000
def ep_36 : Nat := 0x280000000000000000000000020000002a000004060000040c000010120000103000001514000015000000
theorem epk_36 : ep_36 = edgePack 0xffff0000ffff0000 g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_19, s_19, 5, g_19), (m_27, s_27, 5, g_27)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_12
  · exact lb_19
  · exact lb_27
theorem sub_36 : ∀ b ∈ bds_36, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_36 : Nat → List (Nat × Nat) := fun _ => []
def f_36 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 m_36 g_36 ep_36 0 bds_36 (dagTraceF m_36 s_36 5 f_36) (cur_36 0) s_36 5 = true := by decide +kernel
theorem nc_36 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_36 g_36 ep_36 bds_36 0 (dagTraceF m_36 s_36 5 f_36) cur_36 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_36 : LowerBin m_36 s_36 g_36 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def m_37 : Nat := 0xffffffff
def s_37 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_37 : Nat := 0x153f177f
def ep_37 : Nat := 0x24000000000002a006800000000040c060800000000103012200000000015001440
theorem epk_37 : ep_37 = edgePack 0xffffffff g_37 := by decide +kernel
def bds_37 : List (Nat × List Nat × Nat × Nat) := [(m_25, s_25, 7, g_25), (m_21, s_21, 5, g_21), (m_22, s_22, 5, g_22)]
theorem kn_37 : KnownBin bds_37 := by
  intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_25
  · exact lb_21
  · exact lb_22
theorem sub_37 : ∀ b ∈ bds_37, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_37 : ∀ b ∈ bds_37, canon b.1 g_37 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_37 : Nat → List (Nat × Nat) := fun _ => []
def f_37 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_37 : dagCheckRootsV4 m_37 g_37 ep_37 0 bds_37 (dagTraceF m_37 s_37 7 f_37) (cur_37 0) s_37 7 = true := by decide +kernel
theorem nc_37 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_37 g_37 ep_37 bds_37 0 (dagTraceF m_37 s_37 7 f_37) cur_37 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_37 : LowerBin m_37 s_37 g_37 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_37 kn_37 sub_37 gl_37 rc_37 nc_37

def m_38 : Nat := 0xffffffff00000000
def s_38 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_38 : Nat := 0x1517155700000000
def ep_38 : Nat := 0x40000000000002004200000000040604020000000010121002000000001514155400000000
theorem epk_38 : ep_38 = edgePack 0xffffffff00000000 g_38 := by decide +kernel
def bds_38 : List (Nat × List Nat × Nat × Nat) := [(m_26, s_26, 6, g_26), (m_24, s_24, 5, g_24), (m_27, s_27, 5, g_27)]
theorem kn_38 : KnownBin bds_38 := by
  intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_26
  · exact lb_24
  · exact lb_27
theorem sub_38 : ∀ b ∈ bds_38, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_38 : ∀ b ∈ bds_38, canon b.1 g_38 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_38 : Nat → List (Nat × Nat) := fun _ => []
def f_38 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_38 : dagCheckRootsV4 m_38 g_38 ep_38 0 bds_38 (dagTraceF m_38 s_38 6 f_38) (cur_38 0) s_38 6 = true := by decide +kernel
theorem nc_38 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_38 g_38 ep_38 bds_38 0 (dagTraceF m_38 s_38 6 f_38) cur_38 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_38 : LowerBin m_38 s_38 g_38 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_38 kn_38 sub_38 gl_38 rc_38 nc_38

def g_39 : Nat := 0x15171557153f177f
def ep_39 : Nat := 0x280228000000400000024000020042002a006804060402040c060810121002103012201514155415001440
theorem epk_39 : ep_39 = edgePack fullMask g_39 := by decide +kernel
def bds_39 : List (Nat × List Nat × Nat × Nat) := [(m_35, s_35, 9, g_35), (m_28, s_28, 8, g_28), (m_37, s_37, 8, g_37), (m_33, s_33, 7, g_33), (m_29, s_29, 6, g_29), (m_38, s_38, 7, g_38), (m_34, s_34, 6, g_34), (m_30, s_30, 6, g_30), (m_31, s_31, 6, g_31), (m_32, s_32, 6, g_32), (m_10, s_10, 5, g_10), (m_9, s_9, 5, g_9), (m_36, s_36, 6, g_36), (m_23, s_23, 5, g_23), (m_24, s_24, 5, g_24), (m_21, s_21, 5, g_21), (m_27, s_27, 5, g_27), (m_22, s_22, 5, g_22), (m_3, s_3, 4, g_3), (m_12, s_12, 5, g_12), (m_19, s_19, 5, g_19), (m_20, s_20, 5, g_20), (m_13, s_13, 5, g_13), (m_14, s_14, 5, g_14), (m_15, s_15, 5, g_15), (m_8, s_8, 4, g_8), (m_16, s_16, 5, g_16), (m_18, s_18, 5, g_18), (m_11, s_11, 7, g_11), (m_25, s_25, 7, g_25), (m_17, s_17, 5, g_17), (m_7, s_7, 4, g_7), (m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1)]
theorem kn_39 : KnownBin bds_39 := by
  intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_35
  · exact lb_28
  · exact lb_37
  · exact lb_33
  · exact lb_29
  · exact lb_38
  · exact lb_34
  · exact lb_30
  · exact lb_31
  · exact lb_32
  · exact lb_10
  · exact lb_9
  · exact lb_36
  · exact lb_23
  · exact lb_24
  · exact lb_21
  · exact lb_27
  · exact lb_22
  · exact lb_3
  · exact lb_12
  · exact lb_19
  · exact lb_20
  · exact lb_13
  · exact lb_14
  · exact lb_15
  · exact lb_8
  · exact lb_16
  · exact lb_18
  · exact lb_11
  · exact lb_25
  · exact lb_17
  · exact lb_7
  · exact lb_0
  · exact lb_1
theorem sub_39 : ∀ b ∈ bds_39, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_39 : ∀ b ∈ bds_39, canon b.1 g_39 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_39_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xbfcb7f02de85b81b2156402b25d601ab835606aa0d0938d510d35c7538816c14d8019a5b3016582ca056e9ad815b00a640fd41c4d23d41cac02d8001 0xbadc19d1bc0263686446b00f8d218119c0263285946300f8c2141154279b7808b6d0986d6026da4241b3808b650826c6026d841c1aa83334f05c6960a0d1c0f9a1806a5900749e01a92c01d23806a4300747e01a8ec01d1b806a330070d401616002c2100583200705401f5b802e34807c590116da026da4045b2809b6100f69a05cd1401d36806a690074ca01a9840e8b100c96000b0640161400aa32009c580118a801edb00d9b2007b5c0136b002ad5003da80058300328f801f1e00463a007c700286a8026d20045a2003a7c00d4e00425c002c38009b6000f69801ed0003db0007c6a02e8cc05917803e2e81536a0286cc01ed7803dae807b4e01369201ed0803da0807b4000d4b201a94402c3500585200b0a00160c803eb5807d6700f8d601f1a803e3381c46600b8be01717802e2e81a36b0306ce01ed7c03dae807b5b00f6ae04cd5403da9807b4f00f69a01ed2c04da4807b4701168a01ed0c03da0806a6b0074ce01a96c0352c803a5700d4a601a94401d23803a4500747e01a8ec01d1b806a3300b0d40160c805eb5004d660098bc03f174025ac809b5100968c012d1403524806a4101f2940161a802429004d6b017ad401359c026b3004c6b0098ce01317c0262f004c5d0176d602ed9c025af808b5d0096b6012d64025ab804b550096a6026d44025a781134d009696012d1c025a2804b4300d4d600e99c01d2f803a5d00749e01292c02524804a4300d48200e8fc0351d803a3700d4660161a80242900385000908401610005a32009c5801e8a801edb0025b2007b5c0136b002ed5003da80058500148a8034df0025bc004b740136e001ed70025aa003a7c00d4e00425c002c38007b400136c001ed3005a3500a4660138bc02717404db50073660126bc026d7403da7009b4900f684026d0403da0006a5900d4a20161a802c2900585000b08401ed8004eb7004c6d00f8d201319403e30805b690136b2026d28039a3003a6d00d4d200e994035308061620192c0016108072b580c5670138d602719c04e2f809c5b0138b402715c0422b009c530136d6026da804db38053660136be01ed7804dad804b5a0136ae012d5804da9807b5200b69e016d3802da6806a6b0074ce00e97c0352d803a5700d4a601a92c03524803a4700d48601a90401d1b803a3500b0d401614805635008c6600f8bc01f148045ab008b5501169c046d340351c806a310232740161a802c2100ad6b015ace0231ac05635008c670118cc02317c03e2f008c5b0098b402315c0262b008c5300f8a4022dac045b3808b5f0116b600cd68045ab808b560116a6016d3c02da7005b4d00d4d600e99c01d2f806a5b0074ae01a94c01d27803a4d00747e01a8ec0351c806a3300d4620161a802c2100384000b0642a15ac4f2b389b46b1228ce22d17c41a2d8764570d08a601adac01db3803b5f00d6b600ed5c035a9803b4f00d69600ed1c035a180596a00b2a401650801c9d00586b00b0d401619c0f03300585f0240bc01616c02c2d0058570200ac01614c02c2900584f00809c01612c02c2500584700408c01610c02c2100381dd268b79bd15f351ade46357c4c69f7dcd2ee79a3d053439b64b72a495e48127c6a24b88448eed090dcd91fb7223b69446ead08cd4702da0b05a38e0ac6b412cad02194003b1da0662ac0ac0081180003f 15 32767 6 63 11 2047 23 8388607
def cc_39_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xf60f41f02ec2ec0e44b39b20b01ae1aa28cf8c08a188184266f6605c55635605603ae3812c62c02c02a120520018400c 0xf8d1036b612960742c0161802eb012a6c744c0161804eb705d690bac4175842eb04046d568cafcd784dacbd352136a2c8d2949a33c26e0d4d2ec988353086a60722c4425802c310385a0b084160c81c1507c58096d8175802c3407d7809ae8dd591b23e07c786a8e81f1c1a23208b7c136e01a9201d22109480b0d0161203dac04c6c09ac0161a026be07d70138f0231d192323137c096f0c0dd025b82f3640d4700e8d0849c058680b07017190262a273500f688325202eb006a60212c0135f16abc04d7458ae0ad5903e3c04c74548c826de045ba293644c680161a02c2824344098d89d1803db423364426a81616121a807c60096c08cd1064b0038600bac084d1035301096009af81f5c0463e09c704c8a894df03dbc223740f6e080d902c3405830 12 4095 5 31 11 2047 19 524287
def cc_39_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xd81d23d01ce1c64b0bb00b00ae1ac1a82a42a409c46b95c75a15624a64814614032ca2a12a024322120118402b001000 0x24344be8d978d82d9a205858486a01f1a2da32574540b0b01f5e2eaba56564098f817192e1a45a3440d490425202c3405848ae688161a036b612960a42c0161802eb012a6ca44c0161803eb705d690bac4175842eb05845e0f8b3591483e28d536d566cadcd3551a2d426e0d4d34c988353086a60a22c4425802c310385a0b084160c81c1509d7c0bad138de045ba3f3640b0d01616231aa06a60212c1391f04e3808b749a6c8161a01c18058300b0b022db239b00585813cf92d5f2523e49470116d914d801d3e10970070e01616121a2474608c6d90cd102c2c24350136d10cd91f1aa05858138f1151d1ea3208b7c0b6c910d7211aa06a3821270161a02c1c05858 12 4095 5 31 11 2047 19 524287
def cc_39_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xf807c86ed17b01e61b7c7dd0b35095e2540930a403795dd837601d416b29ac063218c061092d61fb060717045420f183810d042830028000 0x9b6011c707e07c048742a0640a04c088440fc501505c048540984c0a84407b600fc707b07c08874290641404c0484405d6c04c5c05c5007b5c05b50733400586003a6c0c9602d56a7856604c5d05c5904c5505c5107b5d05b5905b5505b5103a550586a0385205842058320382a8267a806767f57a7d57611d6e11d6d7c47a7a4760fc6e0fc6d0fc5e11c590fc5211c517245003b6d06b6903b6506b610597a059620596005952059420393a0587a280767906e0586d7706c0486a05869048680486605865048640586205861058600785e0585d1305c0485a048560585504854058520984e0584d0804c0584a088460584508844058420381d6d04c750446d34c05b40058500fc6a714667445e0fc5d0596a05952059420393a0586a260667305e0485a04856058520784e0584d0784c0584a0f846058456c044058420381d7006c2306421054703447145403b7c06b7010a70059706f07c058782207405870200646b35a233566d34e05b420585a05842058320382a6b454058300fc5d0fc5a0fc5611c556c4546a36a2236607b5e04b5a04b5605b5204b4e05b4a05b4604b4203a3d0586a058520584205832038300382a0fd6d0fd6a0fd6611d65725640fc7a6e4760fc6e0fc6d11c5e0fc5d03b4d06b4903b4506b410597a059620595205942059400393a0587a1f0760786e0486a04866058620985e0585a08856058520784e0584d0784c0584a05849058480f84605845690440584205841058400381d07d7c05d686647804c745846405868058585f45406a60109606657c07d7004c74654640586803840058400584804c6c5e4600585807e7c6357c04c6c5d4606237c6137003a7c109700387005858 14 16383 6 63 11 2047 20 1048575
def cc_39_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xa1dd4302783c5a68a830c260c340067f82f721ee03d037592bdb97a02e835a0cb3054879b7736806a0cc8319002d14590494784f7070a0e000a48005 0xfe7e0fd69a647d11c798047511c718f45d7d455a537e03b7d03b7c06b7903b75a437206b7106b70a227210a70059720597005952059420393aa007e0587d9f07c0487a058790487804876058750487405872058710587005865500640785e0485a04856058520c04e0584a0a846058420381d059609d06c0486804864058601b05c0485411d7511d6a7c56611c750fc6e11c6a9c4660fc6203b4d06b4903b4506b41059620595205942059400393a1a06e0586a0b866058620985e0585a08856058520984e0584d0984c0584a05849058480a846058450a8440584205841058400381d04c5c0596805950400740486c058689a06404860048580585006e7c12a700597005878088743c05403b7c962700597005878088743b0643a06412b7c96370059709407c0587808874058703906405e7c09d6c9417004c6d07c6904c6507c6105b698a34a7b34603a650584211e7e9957d0fd79805750fd7111c698945a7a4569837e03b7d03b7c06b7903b759737206b7106b709527210a70059720597005952059420393a9307e0587d9207c0587a058790587808876058750887405872058710587005865380641805e0585a0b856058520984e0584a08846058420381d9007c0487437064059780a87c058783507405870340640c9488d46a3546607c5e04c5a04c5605c520fb5a0fb5604b4d05b4904b4505b4103a4d0586a058520fe7a8f6760fd7a8e5760fd6e0fd6d0fc6a11c690fc660fc610fc568645503b5d0fb5a06b5906b580fb5603b5503b5406b510fa5a10a580597a059620595a05958059420393a0587a330760786e0586d0786c0486a048660586511064058620785e0585d0785c0585a05859058580f856058558c0540585205851058500984e0584a08846058420381d8a07c0887432064059780b87c0587830074058702f0640fc50059608706c0486804864058600785c048540984c088440c93811c5d11c558536a3036605b5e04b5a04b5605b5207b4e05b4a05b4605b4203a3d0586a0584211d7a895760fd6e11d6d11d650fd6211c7a884768646611c650fc5e0fc5d03b4d11b4a06b4906b4811b4603b4503b4406b4111a4a10a480597a05962059520594a059480393a0587a2e0760786e0486a04866058620985e0585d0985c0585a088560585503054058520484e0584d0484c0584a05849058481184605845840440484205841048400381d059502d05c058580a8540585003b7c06b7010a70059708107c0487804874058702b0640fc500785c0b8540b04c08844 15 32767 6 63 11 2047 20 1048575
def cc_39_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xe885ba5f2f1e2ccc20f8403060ddccacbd31a2192c14782810405f063b0c673ca6a103296292c00511c5730a8110921b182a3050106100c001218009 0xbf45405838c334fc234bc0347be34303a4f03a4b03a4703a4303a3f03a3b03a3703a330c94f0c94b0c9470c9430c93f0c93b0c9370c93303927038220581a03d6e0dc6f04c6d0dc6b07c690dc6704c650dc6307c610db6f08b6d0db6b09b690db6708b650db6309b61c934fc834bc6347c434303a5503a4f03a4b03a4703a4303a3f03a3b03a3703a330d962bd1600586a058580382207d6e03c6907c5908b6d09b6908b6509b6103a6d03a6903a6503a610382209c5808c5407b5c09b580ab5407b50129580c950b957c07d70b847c07c7808c7407c7009b4808b4403a7c0da70109701294807c5b07c5712b5b12b5707b4f07b4b07b4707b4303a5b03a5703a4f03a4b03a4703a3f03a3b03a3703a330c95b0c957039430c93f0c93b0c9370c9330392f0392b03927039230585a0382207d6b07d6707c6b07c6a07c67bb46603c5f03c5e03c5dba36bb736707b5f07b5b07b5707b5307b4f07b4d07b4b09b4907b4708b4507b4307b4103a6b03a6703a5f03a5d03a5b03a5703a5503a4b03a4903a3f03a3b03a3703a330794ab61480586a0382204d6b0bd6a04d6704d6604c6b04c6703c5f03c5e03c5d0bb6b0bb6704b5f08b5d04b5b04b5904b5704b5504b5309b5104b4f04b4b04b4704b4303a6b03a6703a5303a5103a4f03a4d03a4703a4503a4303a3f03a3b03a3703a330586a07b6c04b6407b5c09b580bb5407b50129380c960b247c09c70b137c04b7804b7409b7007b5c04b5403a7c0da70109701293809d6e04c6d07c6904c6507c6103b6909b5903a6d03a6903a6503a610382212c5b12c5709b5b09b5709b4f09b4b09b4709b4303a5b03a5703a4f03a4b03a4703a4303a3f03a3b03a370c95b0c9570c94f0c94b0c9470c943039330392f0392b03927039230585a03822b356bb056709c6b09c6709c5f09c5b09c5709c5309b6b09b6a09b67af36609b5f07b5e09b5b04b5a09b5704b5609b5307b5203b4f03b4e03b4d03a6b03a6703a5f03a5b03a5703a5303a4f03a4d03a4b03a4703a4503a3b03a390993aae1380586a038220ad6b0ad6708c6b0ac6a08c6708c6608c5f07c5e08c5b04c5a08c5704c5608c5307c5208b6b08b6708b5f08b5b08b5708b5303b4f03b4e03b4d03a6b03a6703a5f03a5b03a5703a5303a4303a4103a3f03a3d03a3703a3503a330586aeb56be7567e546be1467de45fda45bd1457ca45303b6b03b6703b5f03b5b03b5703b5303b4f03b4b03b4703b430596a039320386b0386a03867bc0660385fb505e0385b0385a03857b405603853038520384fad04e0384b0384a03847ac04603843038420381d05950aa05c0585808854058500f04c088440fe750fd750fc6d7f4650fc5d11c59a94550fc5103b5d06b5903b5506b51059620595205950059420393a0786e0486a04866058620785e0585d0785c0585a05859058580b856058550b8540585205851058500e04e0584a0a846058420381d04b6c05978059400887c05878a70740587055064058480584006e7c12a700597004878048745405403b7ca3270059700487804874530645206412b7ca337005970a107c0487804874058705106405e7c07d6ca117005c6908b6d09b6908b6509b619034d7e34503a6505832 15 32767 6 63 11 2047 20 1048575
def cc_39_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xf6bfd80f213b06bdbedc6af22b81ad06b01ab06a42a511dee7701dc0750989362016492fa89891d2468311243c2072014203080c0000c000 0xfe7ae06760fd7adf5760fd6e0fd6d0fc6a11c690fc660fc610fc56db45503b5d0fb5a03b590db5803b5603b5503b5403b510fa5a10a580597a039320387ac90760786e0386a04866038620785e0385d0785c0385a03859038580f856038550d8540385203851038500984e0384a08846038420381d0b87c038780d874038700fc50059600d86c03868048640386011d7add5760fd6e11d6d11d650fd6211c7adc476db46611c650fc5e0fc5d03b4d11b4a03b490db4803b4603b4503b4403b4111a4a10a480597a039320387ac80760786e0386a04866038620985e0385a08856038520484e0384d0484c0384a038490384811846038450d8440384203841038400381d05950c70740d85c038580a8540385003b7c06b7010a70059700d87c0387804874038700fc5011c700fc500fc70cf3400585003d6cce340d315805860d967ad8676d757ad657611d6e11d6dd547ad44760fc6e0fc6d0fc5e11c590fc5211c51cd45003b6d03b6903b6503b610597a0596205960039320387ac6076d206e0386d0d86c0386a03869038680486603865048640386203861038600785e0385a04856038520984e0384a08846038420381dcf148058500fc6acc466d045e0fc5d0596a059520594a039320386ac5066ce05e0385a04856038520784e0384a0f846038420381dcc45403b7c06b7010a70059780d87c038780d874038700fd6d0fd6a0fd6611d65cd5640fc7acb4760fc6e0fc6d11c5e0fc5d03b4d03b4903b4503b410597a0594a05948039320387ac40760786e0386a04866038620985e0385a08856038520784e0384d0784c0384a03849038480f846038450d8440384203841038400381d12c7c07c780dc7407c700da4803a44c3170109480586812b7c04b780db7404b700da3803a34c2170109380586803c6cc11600584004d7c0dd7804d7412d70c7568c5340c01700586805850bf16005858c545412b7c07b780db7407b70be17005868058380c9481f9440c9381f934c1568bf34005850 14 16383 6 63 11 2047 20 1048575
def cc_39_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xe313c5077266e01dc01b11f26f59ecae9530b6562cac091911c1e2a3c34872d0baad6a2a4e2468c89110e117e82d0a38886430b84160404a00800004 0x3fd5f00fae015c7c03e3c0131d00f8e004b44084b804a5200b0a00eb64035ac00ed500f4d8fd26403d2e01a960254a806a50094ac0424a00b0401095003d363ec9900f4b804a587d12a01a940252b007c5b03e2b826d6c256ae07b4b03da381ed0c254b60ea5703d2781e92c0f48e07a4304d1f84a8ec1d46e09a33064ad83255c0b2860993f0649d8324dc132660c92f0649583249c192460585a02c1101f5ac0fad407d6780ab301f1ac0f8d407c678023301717c0b8bc05c5d04db5bf8d9c0f6b609b5903dab81ed4c0f6a207b47025a2bf09ac1d4ce07a5f03d2e81e96c0f4ae0ea5503d2981e93c0749a07a4b0352481e91c0748a07a43035208268fdf24760ea3704d1981e529f02900586a02c1100edb00d6c00fa6c025340129900d4c00fa5c0252a0161800b0a004d6b05eb501359c09acc04c6b05e3501319c098cc04c5f0262f013174136d60bb67025af81ed740969e04b4b025a4812d0c136820ba6b05d3381297c074ba04a5b0252c81295c074aa04a530352881293c1d49a04a4b025238129140948609a3f7b11d83a8dc134660586a02429016140090840584003d2e01a960174a806a5002c283cd1f0138e00ea7c0253c0129d00d4e01097002c3800edf00d6e00ea7c0353c00e9d00d4e010970035ac00ed50074b806a580752a01a940212b009c5001db601ad801d4d804a6801d3201a9800b0c0f456b792b38271ade28cef045f04e2dbbd15c138a606b6b035b500ed9c1d6cc03b5f035ad80ed5c0d6a603b4f04da700ed1c0d68606b420353581a9a80d4ce0ea660352f81e9780d4b604a5a0352b8129580d4a606a5201d2380e9180b47e05a3e02d1e8161a80b0a53f56b9aab38271ae668cf3145f04e2dcc115c138a72d36b075b383ad7e526b60eb57921a9826d3e426960eb4704da18165a80b2a40594a02c990161ac0b0d4058678203301617dee0bc0585b02c2d01615dea0ac0585302c290160fddc07c0583b01c1d0160dc0706c0583302c190160740b2a00d85c01c2c022150070a00fe7507eba83f1b5ae8ca0fc5d08e2cbb11541f8a203b5d01dac80ed54076a20393203c3700e1a8090cc0386203c2f00e1740f0b80385a01c2c80e160170ac0385505c2a00e148070a2038505982700e1281508c0384201c0e8221f0070f00d87401c382c81301108803b7c0953800e1e0090e803e7c094b803f9f81fad2ea47d08e3cb611d4238e2e045d6b22a80edf8076fa03b7c01dbc80edd5d26e403b7106db804a9c8214e0039327403f00e1f41b0f80387a01c3c80e1e0090ec038750243a00e1c8070e20387003c2f00e168090ac038525802700e1281508c0384201c0e8165801b0d8038680243200e18023aea11d6a6aab30471d41f8dc11c6a7323303f1880769a03b4901da280ed0407264ba06e01c3502e198070c40985e01c2d022158070a40984e01c26826130070940384901c2402a1180708a0a84401c2100e104070800381d0243600e1a01b0c8038605c82e012150076f812a7001c3c0221d007cf81297008f3f3915f41faf2d857507eb88471a5ba8b4d445601dbf00edf4076f803b7901dbab8cdc8076e20db70095390429c007264e207e01c3e8361f0070f40387901c3c0221d8070ea0887401c3900e1c4070e0b705e01c2d02e158070a40984e01c25022118070840381d0543e00e1e01b0e803870 15 32767 6 63 11 2047 21 2097151
def cc_39_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xc002e08b706cc4a82ea00a8029829f1e5c88f223c08d0a2c2802dfc17b11e816d35b406c05b0068119825544f971898600180030c0030000 0x8fabe01f5c0098e91e464850b80425200b0d00584002c200131b2308c10916002c2c01f9f238af804c6c8ba3002adf01d4f91b270084b84205800b0e0058588ca364609800faf1175740263e026d220e2e00586802c2403adf00d6e003a74075320665c0212500586802c1001ade01d6e80eb6401d3e016990332e00586802c1400f1b0192c004d6002c340135f00fae00eb648993e0129e2244e804a708893204a5c00b0d005828064a800f180094c00c96002c3001758009af807d7001dbe01adc21e4f806a788713a01a9c21a4c812970084940161a00b04016944075364249802f2d80586004da40161200badd0b46d85234c211960e8c209b59075368669a41d4ca19a610752a8161a80b0b00584202c1d0160880b0340ab4f04da582ad1c136860ea4f0952583a91c2548609a3f0551d82a8dc134660c94f064a583251c192860993f064978324ac1924e0c92302c110160680badd2046f02636c751ac0f8d31a46702632c5918c0f8c209b59055a7826d2c1568e09b430753780e9b62a4d606a690753380e996284c606a610752a83a93e204960ea47861218268fc154760aa3704d19c1858a0a2c00586a02c2c0161080b0740582203eb740d1b80f8da09b6904db0812d14074da03a65810b10425800f2940582203eb70171a40f8b204b6d04db4812d94136c203a6d0353480e9940d4c205822 14 16383 6 63 11 2047 21 2097151
def cc_39_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xf38ddd2bae37581ea83cc279807282e18f93c31645b1fada336961d44341830ed8b9a4334805fa692b524022884482764c9369048162a07940230001 0x9e7c9d9380165c0090f004874024220165880b284059320443301619409094048467981f0160c80b03a08c7c9d1380165c0090f0048740242a012110090a93b47c9d2380165c2700f8048780243a0161c2040b80485402f3e4e05c00b8d204b6501d3681a9a4074ca06a6102c1103f9f81fad33e47e0463ecf51f0138f208c759e2390271c4138e00ac5d0562a80edf41b6f203b7506db8ce49c8214e00597202cb80165480b294059329b83f0161f66c0f80487a02c3c8121e0090ec058750243a0161c80b0e20587003c2f016176020b80485a0242b016154090a8058527901f00e0e80706c0583202c0e8165a00b2a00486c02c34056190090c0ff05c0242a0239fa68afa08d79046ba83f5c4118d209c5a0462b00edf4116f203b7506db88229c8214e00597a02cbc0165480b294059320443f0161f42b0f8fe05e02c2d02e1580b0a4f103e01c1d00e0d80b0640581d056b502b598158d40ac660262d022d64116a203a4d0352480e9140d4820586a02c29016108090800583a02c1102b9e815cec08d7a056bb0275b811ada09c6a04634823198118c208c560462a80ed741b6b203b55045a8822968214b00597a02cb10165480b2a00594a02c990161e8150ec0486a02433016188110ac058559902a3c00f8070740383602c1901607415cf408e76056bd02b5d811adc09d6d04e3d0231d8118dc08c6d0462f023164138a408c5104e2800edb4116d203b6506db0822d24136820597a02cb10165800b2a40594a02c990161e8150ec0886e02c3683e1b00f0bc0485a02c293bc0f8070740383602c19016074192b005960978360121a0090c8058607e82e012150078ea0dc6a0763302b168158ac03b7507db7036daa5c6cc0db6204daf022d68116ac09b5206d1d0428e00b2c40595a02ca10164c80b260fc06e02c3502e1980b0c40684e02c2681a130070940384602c2280e1100b0840683e02c1e81a0f00b0740583902c1c0360d80b06a1283402c190160c40b0600581d02cbc02e1f00b0f11207402c384441901b6d40eb6601dae80ed56564d51226602d2f00e968074ac05a520252501a8f80747403a3602d19066488192400586a02c190371e81d8ec0ec6e01e3680f1941b8c40db7a961bb00ed98076ca09b5e045ad022d58136a40db4e06da68165e80b2c40595a02ca10164e80b2700587a8803b01e1b8090d40486602c3101a138070940384602c210120f80b07a0483c02c1d0160e40b0700d83602c1aca80d0090640583102418016074118f809c7002cb84a01f00b0f10e07402c384341900b04003b5d01daac989aa1c4cc03a5e0252d012958074a406a4a0251f00e8e80746c04a3202c350161480b0940583202c11016080078da0dc6a0763300f1941b6f52737601db700edb4136bc08b5a045ab026d481b69c0db4d06d1d0428e00b2f40596202cad0165080b2640593002c3d4301d80f0dc0486a024330161880d09c0384a01c230161080d07c0583d0341e0160e80b0720583806c1b0160d64a0680583202c188160c00b03a10a6002cb03e81b0090d00486402c303ec170090a809c5a0462b02ada8156cc08b4e045a102a9a8154cc07a5e0252d0129580f4a403a3a0cc910324800b0d40585202c250160c80b0440382004eb5023598158f40ac760462f00f174078aa08c52045bd02add81f6dc08b6a919b3022d88076ac03b5504da7022d340b2f40596202cad0165080b2640593002c3d02a1d9f20dc0586a7b033016188070940384602c210220d80b06b2203402c0e81f5f23e8f004c74858b80161a00b0b119454 15 32767 6 63 11 2047 21 2097151
def cc_39_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x96c89507930889287e6b75e274c474c07346734072c268e867855e265d0452e950c8462b44c5444242483a213a00361034472ae621a520841e4914e60aa9002a 0x57d5f00fae00ea7c0353c0229d00d4e01097002c3801ad200768803a4c0352403a910094801094803e2800edb00d6c00ea6c0253400e9900d4c00586003eb5d8559ec08d75e46703e2fd7516eb88ae07c53035b581ada8076ce0eb6601daf81ed78076ae06b53035a900ed3c0d69603b47035a181a9ac0d4d406a670753300e95c074ac06a4f04d2701a92c0d49406a470452301a90c0d48405a3f02d1f0168f40b0d40584203eb5ead59f548d7a046703e2fe7916f3a8ae07c53cd1b583ad9c0f6bf9735b075ab81ed4c1d69f9334b075a3e38d0c0b2d40595a02ca10164c80b0d60586a02c33dc41980b09f6404e02c258161280b08f6204602c218161080b07f5b03e02c1d80e0e80b06e0383602c198160c80b03a0fe7507eba8231b4118ca08c5d04e2c823154138a203b5d06dac80ed541b6a20594203c370121a8090cc0586203c2f0161740f0b80585a02c2c816160170ac0585505c2a0161480b0a205850a181f00e0e80706c0583202c0e8231f2ae4e0048780243a02b1f2ae8e15507c0243c0121d00b0e005e7caa8b803f9f81fad20ac7e0463e8231f0138f208c75ac2390271c4238e008c5d0462a80edf41b6f203b7506db8d589c8214e005942aa03f0161f4230f80487a02c3c8121e0090ec058750243a0161c80b0e20587003c2f012168090ac05852a101f00e0e80706c0583202c0e816580230d80486802432016180078ea0dc6a07633023168118ac03b7507db7036daaa46cc0db6204daf022d68116ac09b5206d1d0428e00b2a54606e02c3502e1980b0c40684e01c2500e1180b0840683e02c1e81a0f00b0740583902c1c0360d80b06a1183402c190160c40b0600581d05c3e0161e0230e80587006e3d03b1d81d8dc03c6d01e328371881b6f55037601db300ed94136bc08b5a045ab026d481b69c0db4d02cbd0165480b0f54c07603c370121a8090cc058620342700e1280708c058420241f0160f4090780583a02c1c8160e01b06c0583508c1a0120c80b0620483002c0e8231f0138e00597808c3e0161e0230e805870a583200f1b41b8d40ec6601e32836dea9c6ec03b6e01db6826d78116b408b5604da9036d381b69a0da3a0851c0165e80b2a40593a02c9c0161ea940ec0786e024350121980b0c40684e01c2500e1180b0840683e02c1e81a0f00b0740583902c1c0360d80b06a1183402c190160c40b0600581d0553e0129e0234e804a7002c340175800b0d00aa7c0353c0469d00d4e14b264084940161a00b05005d6e056378131b4158d607c6905633813194158c607c61045aa822d3c1569608b47055a182a9bc074da0aa6b0353482a99c074ca0aa630353083a93e984960ea47a512182a8fc1147608a37055198161a80b0b00583203eb70171a40f8b208b6d025b4822d94096c207b4d045a280e9b40d4d203a6503530d20588192c005832035ac00ed500f4b806a580952a01a9402125007d6b03eb381f1ac0f8d407c67a3a3301717c0b8bc05c5d055b5822d9c0f6be07b5d03dad81ed5c116aa07b4b025a4d189ac1d4ce07a5f03d2d81e95c0f4a607a4f01d2681e92c0d49207a4701d2281e90c0d4820ea3f0451d8228dc234660586a02c190135ac17ad404d67026b30131ac098ce04c5f0262f013174156d608b67025a981ed440969e08b4d025a3812d14096860ba6b05d3381297c074ba04a5b0252c81295c074aa04a530352881293c0949604a470252183a8fc1147608a3708d198161a80f4b806a5805d2a01a940118f811c7001dbe01adc01d4f804a780253a01a9c0212e14356ba12b382b1ac118ce08c5f08e2d82315c238a606b6b01db380ed7c0d6b603b57035a980ed3c0d69606b4a01da3822d180d4d606a6a0353383a9980d4be07a5e0352d8129680d4ae04a560352981a9480749e03a4e02d1f8168f80b47a0586a02c215655aea6ace0ac6b0463382317c238b608c5708e29d44dac1d6ce0eb5fa79ad83ad5e9a6a60eb4f045a5822d1c236860596a02ca10161ac0b0d405867a483301617e8a0bc0585b02c2d01615e880ac0585302c290160fe8207c0583b01c1d0160dc0706c0583302c190160741fcea0fd750563682b194118ba09c590462a827144076ba0db5901daa836d440b2c40595202ca80165280b2640786e02c3681e1b0090d40486602c3282e1900b0c40785e02c2e81e1700b0b40585902c2c02e1580b0aa0b85402c290161440b0a0f403e01c1d00e0d80b0640581d 16 65535 6 63 11 2047 21 2097151
def cc_39_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x9b052b2e540c9849283183630045c18b811312221401174aec3998602e895d00ba015c6288c50829531280a500468e6f788760e4a065a051c0028000 0x2eb00161a0118f809c70075b26009f00d4f17f274035385f8990252e00586802c14032540076c006a60064b00121800bac008c7c04e3800edf00d6e17c27c0353c5ec9d00d4e17a264094b80424a00b0d0058200c49a03a9b2ec4c01a96c02c3001ed700b07005d6e03e2cde0db6ee6d375365ba1b083a9b4334d20ea650cd3083a9540b0d40585802c250160c80b0440581a03da782ed2c1768e07b4303d2782e92c1748e07a430751f84a8ec1d46e12a3303ca78324fc192760c937064998324bc192560c927064918160880b03405d6e03e2ce34dbc116db8a36b04db4e1cd9c116cb8336304db081ed3c176960bb4703da183a9bc074db8226b0353483a99c074cb812630353083a9540f49e0ba4b05d2381e90c1d47f7d23b0751bde48cee62c57216002c350161600b0940583202c115c11f0138e015b7c025bc012dd0136e004b54084b804a4e013adc07c6903e30db8db8136da04b4601d3680e996da2c41096004c9d01608813adc04c6d03e348131940f8c205b6904dac80e9b40d4d203a65035308160880b0800eb54035a400ed10134b96a25404d2601a9202548806a40094a40424a00b0401094004d2e5a09501349804a48b39220129002529007c5b0962b826d6c136ae07b4f04da381ed0c254b60ea5703d2784a92c1d48e07a4304d1f8268ec1346e09a33064ad83255c0f29e0c94b064a381e50c0b2660c92f0649583249c192460585a02c1101f5aedeace09c6b04e3502719ed88cc07c5f03e2f02715c0f8a607c5204db5826da8136cf6b36604dab812d580b69e05b4e02da6da49ac1d4ce07a5fb312d83a95c0f4a609a4f04d2682692c1348e0ea4504d218268fc0747a09a3b0351c8268dc0746a09a33035188264eaca2700586a02c1100ed700d6a011a5c0252c022950094a011a4c045220121400b08007d6b056b38231ac158d408c670463302316c098b408b6b055b5022d9c116cc07b5f03daf022d6c0f6a607b5202da7816d380b69a0aa6b0553381e97ec64b60ea5703d2982293c0749a08a4b0352482291c0748a08a43035208228fc1d47a08a3b0451b8228d4114660586a02c210161000b0640583001dbe01adc01d4f804a7801d3a01a9c0212e009a4c0352402a9100d48005840 15 32767 6 63 11 2047 21 2097151
def cc_39_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xb4cb41a2800ce4785dd0321dcab265618cc301609a0ed41807b20f4099d31d5a34186608cc015902a044c206cb0d801b003210487051002200400002 0x17af40bd76026b701f5b409aca04d620263d02f1d8098cc04c6503e2f0131740769a0db4901da2812d040949410a4802cbd0125a80b2a404942024a00164c80b0f40b87602c2d0221580b0a40484602c22e7c112ba07c0383a01c1b0160c80903a0be7a0273b01f5e809aec04d6e026b682f1e8178ec04c6e03e36813178098b204c5203e2881f140076da04b6901db2836d84096b207b5102cbd0125880b2c00495a02ca10164c80b0f40b876024370161b4230d80984e02c2501610ab807c0383a01c1b0160c80903a0c94802ca86701700b0b00885402c285a81301108803c7505e3502f1981b8b40ec5601dba81edb8096d404b6603db1046d781b6b59b35606da90368e8214700596a02ca90165080b26405930b482f016168150ac05852034270161340d0980384a01c2301611407088058420341f0160f40d0780583a02c1c8160e01b06c058350941a0160c80b0620583002c0e8429400b2a16705c02c2c0221500b0a16804c0442201f174098aa0bb6a05db3012d78096a40ba6a05d330269381149408a4604d2100e8e8332440c92002c350121680b084058320241100e0800fada04d6505e3d02f1d8098dc03c6d01e32813188096f40bb7601db300ed94236bc04b5acc9ab012d480f69c04b4d02cbd0125a80b2a405942024990124c00b0f40b876b302f01616ac60ac0585201c2500e1180b0840483602c1ae600d00903a059780543e0161e2fe0e805870bf032036da81d6cc03b4d01da2e549aafe4cc04a5a02d2700e9280748c05a420351f00e8e80746c05a320cc910324800b0d40583206e3d03b1d81d8bc03c5d01e2a8371481b6f59637603db7012da8096cc07b6201dab00ed541b69c0db4d02cbd0165a80b2a40594202c9d0164e00b0f57d07604c2f016168110ac058520342700e1280708c058420341f0160f40d0780583a02c1c8160e01b06c05835ca01a0160c80b0620583002c0e8135f00fae005970c903e0161e2f60e805870bd0320160800769a03b45c81355ec998094b403a4e02d250169180748406a3e01d1d00e8d80b4640586a02c2d0161080b064058220241000f1741b8b40ec5601e2a836deb226ec07b6e025b5012d980f6c403b5e01dae836d381b69a0da3a0851c0165e80b2d40595202ca10164c80b2600587abc83b0261780b0b40885602c2901a138070940384602c2101a0f80b07a0683c02c1d0160e40b0700d83602c1ae3c0d00b0640583102c1801607413af98c378045ba5e05c00b0d005858c31aa6311f0138e008b74c59b25dc5c02127005868024180160c0116d985360bb0b001616013cf98957c05e3e022db3086c00ea7cc41380425c2ea2c00587002c2c618db30a4c009c78c223a022df00f6b97417002c340160e01d6f806b7001d3a03a990332e01092802c340120800d6f00eb74075b200e9f00b4c81997002c340160a0076d80c960 15 32767 6 63 11 2047 21 2097151
def cc_39_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x82a68184776975486aab694568c266c85ea15e805a9058c74f664625450442c939662f292d08255f1aea194616ca1546150114c1128912801202104704700011 0x1e3a8131a8098cc0dc5a0762b00edd40f6dc04b6a025b301ed88236bc0db5adf9ab036d481b47410a3802cb16cc1780b0b40a85602c2901a138070940384602c2101a0f80b07a0683c02c1d0120e4090700d83602c1a83e0d00b0640483102418016074150f80487807c3a0121c01b8f40ec760762f00f174078aa0dc5206dbd6f4dd80f6dc04b6a025b301ed88076ac03b5506da7036d340b2f40596202c3d6e41d8130bc0585a0442b0161480d09c0384a01c230161080d07c0583d0341e0160e8090720483806c1b0160d41f06805832024188120c00b03a04d7c03eb80165e01f0f80487807c3a0121c3700c803c5d06e2d03b158078aa0db7add9bb01edb8096d404b6603db100ed78076ba0db4e06da68368e8214700597a02cb10164e80b2700587adb83b0261780b0b40885602c2901a138070940384602c2101a0f80b07a0683c02c1d0120e4090700d83602c1a83e0d00b0640483102418016074174f806a7807d3a01a9c00b0d004d6002c3402e9f00d4f00fa74035386e0990212500586802c140135b8098aa0bb6f045b682edac136d20bb67045b282ed8c136c20bb4f025a5812d1c176860ba6f01d3682e9ac0d4d20ba6701d3282e98c0d4c20ba4f0252581291c174860ea3fdc91d83a8df6e4660586a02c2c01610813adc04c6d03e348131940f8c204b6904dac812d280968c03a6d0353480e9940d4c3b5162064b00161080d69003b4404d2601a9202548806a400849402f5ac09ace09c6b04e3382717c098b604c5a0262b813158136d609b6a04db3ed0d98136be07b5e025a7812d380969bb326b0753383a97c094b604a5707d2982693c1349609a4704d218268fc0747a09a3b0351c8268dc0746a09a33035188161a80b0a40ad6b026b38231ac158d408c670463302314c0f8a408b6b045b3812d6c096b404b57025ab022d4c0969e04b4e025a682a9ac154ce0ea5f0252d81295c1f4a608a4f01d2682292c0d49208a4701d2282290c0d48208a3f0451d8228dc114660586a04d2601a9201548806a40026be03f5c0076f806b700753e01a9e0114e806a70084b802f5ac09acfb046bd7a3383f17c098b604c5707e2981adac076ce03b5f025ad812d68076ae04b5601da781ad2c0768e06b430353581a9a80d4ce0ea6601d2f80e9780d49e09a4e0352581a9280d48e08a460352181a9080947e04a3e0251e8161a80b0a40bd6b026b3f191af808ce0fc5f0262d81315c1f8a7be36b075b383ad7c096b604b5707da983ad3f786960eb47dd1a18165a80b2a40486b02c3501619f6c0cc0584fd902701212c0b09405847d882301210c0b0840583fd701f0120ec070740583701c1b0120cc0b0640581d02cbc016500110f8058780ac3a0161c2e0098088440273f0135a7588fa04c790263a8471c40f8ba04c5501dbe812de4076ea0db71025390429c0092f404978024ad0165080b2640487e02c3e8561f2de09c0584a0542301610ac207c0383a01c1b0160c80903a11d7505eb502f598238ea07c6e026350131980f8c403b4d06da480ed141b6820596a02ca90165080b2800593204c2f016174130b80585a0442b016154150a80585204c27016134130980584a02c248161201508c05845054220161080b08205840b001f00e0e80706c0583202c0e81f5f34c4e00597002c3c0221d0110880495202ca10164c8090ac0585502c2502211abe07c058320240e8135f34a4e00597002c3c0221d01108808844044226995f34aae005970d183e0161e0110e805870b68260221100bcf9a317002632816da4074da06a6901d3281a9840b04411e7ed4abf0135f750af807d79026bae9d5c80fae207d7008e3482f168178ac03b7d06dbc80edd41b6e3a4272085380165c80b2e00595a02ca10164cb440fc0587dd083e0161e80b0f2058780443b0161d4110e80587202c388161c01309c0584db60260161281108c058450442201610abc07c0383a01c1b0160c80b03a0bc6a05e33013178098a40bb6a05db3016d280747a06a3901d1a81a8c40b0d40485a02c210120c80906005822 16 65535 6 63 11 2047 21 2097151
def cc_39_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xb9a76246830c91d83bb06060c04180808b0101fc1ba166ba2b6856c02d805b00b0196002b044ca68844cf096cc1cc435106a00bc617802d080b40005 0xed6de425f78c96de125777c94c07a3f02e8ec0ba3701e8cc0695b00e4fc0693b02e4e80393702e4d80392f01a4ac0392701a48c07a3f02e8ec0ba3701e8cc0393f01a4ec0393700e4bc0692b00e49c0692300e0cc1282f0320ac1282703208c0681301ed3c0bb4b02ed1c07b4300e93c03a4d01a92c0ba4a00e91c0ba4600e91403a3f01a8ec03a3701a8cc0d9557785500394f00e5380394d0364fc1193e01a4ec0a93a0364dc0a93601a4cc0d93201a4bc0b92e02e4b40d81a7740600ab4f026d2c0ab47026d0c03a4f03e93803a4b00e92803a4702e91803a4300e90803a3f0368f803a3d00e53c0394b00e51c0394300e4ec0a93a00e4e40393700e4d80393300e4c40392700e49803925022d3c0ab4b022d1c0ab4300e93c06a4b00e91c06a4300e8fc0aa3e00e8f403a3700e8d406a3302a8c80a94f03e5380694b02a5280a94702e5180694302a5080393700e4d80393501a4bc0d92e02a4b41284875d5a008b5c7549000395c04a141d535404693008a44022d3c0ab4b022d1c0ab4376493dd824b75891dd42430228ec0394f00e52c0394700e50c0393f00e4f80393b00e4e40393302a4c80393100e4bc128220228fc0aa3b0228dc0aa3300e4fc0393b00e4dc0393300e4bc0392b00e48c1283f0320ec128370320cc0882b00e06c03b6174cd8003b4f00ed3803b4b02ed2803b4700ed1803b4303ed0808a4f02a92c08a4702a90c03a3f00e8f80aa3d00e53c0394b00e51c0394300e4fc0393e00e4f40392f00e4b80392b00e4a40392302a4880392100e0c9d20307391800aa6c00e9800396c01a58012860730d7009a3801a4e012838740d7dcf35b734d5dcb35300e96c0aa3f0268ec0aa370268cc0695b00e4fc0693b00e4dc0693300e4bc0692b02a4a80392702a4980aa3f0268ec0aa370268cc0393f01a4ec0393701a4cc0392f01a4ac0392704a0fc0c83b04a0dc0c83300e08c0681302ad3c09b4b02ad1c09b4300e93c06a4b00e91c06a4300e8fc03a3d01a8ec0aa3a00e8dc0aa3600e8d40d9557285500d94f03e5380694b02e5280d94702e518069430365080393f00e4f80393d01a4bc0a92e02a4b40d81a7240620923f81c8edfd2377c08cdef13f7b84ede51377704cddb12f7684add112772048c11d750135a804d660471d407c6e0131a804c6601f18803b4d036d2403b45036d04059620261780585a022158058520261380584d0261300584a0121240484802a1180584502a11005842012104048406c00f80383a00e0d80583201607404d7c7109c0058780221d00bd7c7115c1c207c0161e0088740161c004e7c7085c011e7e02f5f804d7d0135f007d790135d5c557201f5c40fd700471a404c5a01315803b7d036de403b75036dc5c32720429c0059527041f80587d03e1f00587a0121e4048780221d8058750221d0058720121c4048700261380584a022118058426bc0f80383a00e0d8058320160740595003e1700485802215004850 15 32767 6 63 11 2047 22 4194303
def cc_39_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xf05b420d003400d003400d003343cd03340cd03244c026ccd9579e1d5b756c05a056805515540520cf162b442a10a002800a001060400004 0x12d2c08a4f02a93804a4b02a9240aa4302e9080aa417c890008a3f02e53c0494b01251c0b9438184fe0513b8084ddff13302a4bc0892b02249c0a92302b185fe460012d3c0ab4e02ed3408a4f02a9380aa4d0228fc0aa3e0128ec0aa3902a8cc0ba3202a8c5f123002a53c0394d01252c0a94901251c0394502a50c0d94102e4fc0493b0124dc0b93302a4bc0892b02249c0a9237e9161f924c7e0101f615401e4f1f51347d00600fa3f7f04fdfb13b7dc4ddf313301e4bc0f92b03e49c0792302ad45f235002a8fc0aa3e03e8f40a93f0124ec0493702a4cc0792f03e4ac0f92701e48c07b4f02ad3409b4b02ed280ab4702ed180ab457c4d1007a4f02a9380aa4d0268fc0ba3e02e8f40794f02e52c0b94701e50c0993f02a4ec0a9370264cc0792f00e4b40f92b0364a40f92700e4940792303648403b4f036d3803b4d01e93c0ba4b02e91c07a4300e8fc03a3d00e8ec11a3900e8dc0aa3500e8cc03a3100e52c0b94a00e5240394700e5180394300e5040393700e4d80393500e4bc0392b00e49c0392302ed3c04b4b012d1c0bb4300e93c0ba4e00e93403a4700e91406a4302e90803a3f01a8ec03a3701a8cc0394700e5180394502e4fc1193e0124ec0a93a02e4dc0a9360124cc0b93201a4bc0d92e02e4b4128287ad1a004c587a48c00394c04a101e934403e97004a54012d2c0ba4f01292c04a4702e90ded23f7b08edea2377a08cc0394f00e5380394b00e5240394302e5080394100e4fc0392f00e4ac0392700e48c1283202e8fc04a3b0128dc0ba3300e4fc0393b00e4cc0392f00e4ac0392700e48c0483b04a0bc0c82b04a09c0c82300e06c03c6179d18003b4f00ed380bb4d00e93c0aa4d00e92c03a4900e91c03a4500e90c11a4102e8fc04a3b0128dc0ba3300e53c0394e00e5340393f00e4f80393b00e4e40393302e4c80393100e4bc0392b00e49c0392300e109e60407891800bb6c00ed800396c01a5801286078097007a4c01a4a012828 14 16383 6 63 11 2047 22 4194303
def cc_39_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x9b8336065074943928124063844682822d0209d8b3a827404e801c62b8c07006bd8d1599c9830a2427c628849f088210041e08381048a08040e08007 0x160821113086d14003b6c012da003b64878d8004b5885cd4008b48854d0003a6c874982101300561b005860868d2007b4083c4c21a45486d59003b4c864d2003b4401ed020e1300161201584401e9001585c01f1761745500ed7403b5500e97803a5d02693807a4a02291807a4200e8f803a3a00e8d803a320161740585500e0f8038320160b4048290160940582101e9001585c02716a1545600ed3403b4501e97804a5a01295807a5200e93803a4d00e8f803a3a00e8d803a320161340584500e0f8038320160b405829016094058210325201e9440324e01e93483cd0003a5c8449401585c0161420f4540160e01583484cd3e1234b840d1e0e34300e93c03a4b00e91c03a4300e8fc03a3b00e8dc03a3304253c0c94b04251c0c9430424fc0c93b0424dc0c93300e4ac0584f01612c0584701610c0583f0160ec058370160cc0382f00e0b80382b00e08c0382201607e2145f87d16e1c45786114c03b5f00ed7803b5b02ed6803b5700ed5803b53858d4803b4f00ed3803b4b02ad2803b4700ed1803b43850d0803a5f00e96c03a5700e94c03a4f00e92c03a4700e90c03a3f00e8f803a3d00e4ca0d13001617c0585b01615c0585301613c0584b01611c0584300e0fc0383e0160f40382f00e0b80382b00e0a40382300e08805821a2cd3e8734ba10d1e753439cc93e7024b9b091e6124397c8fe5c23b9608de4b23390813c0584b8e811c058438c40fc0583b8a40dc0583388c0bc0582b83009c0582302a8ec08a3701e8cc0793f02e4ec0b93701e4cc0a92f0224ac0892702a48c078330220ac1281f03206c1281703204c07b4f03ed380ab4d02a92c0ba4a02a92408a4702a91807a4302a90408a3702a8d80aa3501e53c0b94b02e51c0794301e4fc0393d02a4ec0d93902a4dc0393501e4cc0a93102a4bc0892b02249c0a92302a0ea0a03802a8fc04a370268cc0b93f0124ec0493702e4cc0992f02a4ac0a92702648c0483b02608c1281f03206c1281703204c0ab4f02ed380ab4d012d1c0ab45026d0c0bb4201291c0aa4602a91409a3f03e8f80ba3d02e53c0494b01251c0b9430264fc0a93b02a4dc099330124bc0392d02e4ac0d92902e49c0392501248c0b92102e0aa080287f0941fb3507e8d41f82408111a004c587dc94008a4c80c101f62407d0901f33508045900f95c0125501193c0224d200018 15 32767 6 63 11 2047 22 4194303
def cc_39_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xd88fb103600e98aba655e5abc05780aa93530a8a74bd68646d5dd82a30405d0eba01720abca4bb065c8bc395c727124e008e384b5088209201008008 0xedb006b608fc9b004a6801299006a60016140058408f49b004a6801299006a608f097004a540424a0058500160a01582401317c05c5e0171740bb5f02ad7404b5b02ed6404b5702ad540bb53904d440bb4f012d2c04b4702ed0c0ba5f00e97404a5b02e96404a5700e9540ba539009440ba4f01292c04a4702e90c0ea3f8f88ec0ea378ec8cc0585f02e1780585d01613c0b84e01212c0584901610c05842016104058400160fc0583b0160dc058330160bc0582b01609c0582301f17807c5d026d6407b51016d3405b49012d1405b418e096407a5100e93406a4900e91406a410161740585501613404849016114058410560b8058228e11b004c6402693004a488dc91004a4004a520058280560900c94802a13007c6c02f19006b4800ed1009a5c02a95009a4c01a9223524401a900129480424a01582c0160800eb5e01ad4809b4e01ad0807a5e01296804a5601a94805a4e00e92803a4601690806a3e01a8f41585e0161480583d0160d40582d00e0a4058250160840ab4f026d2c0ab47026d0c0ea4f04a92c0ea4704a90c09a3f02a8ec0aa370268cc1094f03252c1094703250c059330424bc0c92b03a49c0c92301613c0584b01611c058430160ec058370160cc0582f04a0b80582b01609c058230160880581f02b17c09c5b02b15c09c53056d7e3935e026d6c0bb5a056d5c0bb56026d4c15b52016d3c05b4e016d340ea5f8d896c0ea578d094c09a4f02a92c0aa4702690c09a3f00e8f415a3b8cc8e40ea3700e8d409a330568c41593a8c84e00585f0561780585b01615c058530161480584b0161280584901611c0a84601610c058410160dc0a8360160d40582f0560b80582b01609c0582301608807c5d02315407b5e01ed7404b4e016d2805b46016d0803a3d01a8e403a3501a8c40585d0161540a84e0161080583d0120e4058350160c403b5c01ad422f25c01296008a54012940058400160c22d25c01a96008a5401a9422c24c022910109280161000582805609006b5a03ad5806b4a022d1807a5e01296804a5601a94803a4e01692805a4600e90806a3e01a8f40692a0424a00a84e0161080583d0160d40582d00e0a40582501608408c5f02b1780ac5b02f16808c5702b1580ac538c114808b5f02ad6c08b5702ad4c05b4f016d3805b4d03a97e2e25b03a95e2b25302a93c03a4d02292c0aa4902291c03a4502a90e2a24102a8fc08a3b0228dc0aa3301617c0585b01615c0585301613c0a84e0161340583f02a0f80583b0160e4058330160c8058310160c00582f0160ac0582701608c07a5c01a9600ea5401a940109580161601585401293006a4803a91004a40042520058480561122545000edb006b6003a9b004a6801299006a600561b00586089559007a4c01a9200ea4401a9001584c0161022845f89d16e2645789114c03b5f01ad6c03b5701ad4c03b4f01ad2c03b4701ad0c0ea5f03a97806a5b02e9680ea5702e95806a530569480ea4f03a93806a4b02a9280ea4702a91806a4305690805a3f0168f805a3d01617c1585e01616c0585701614c0585201613c1584e01612c0584701610c0584200e0ec0383a0160e40383700e0d8058330160c40382700e098038250324800bb6801ed8003b5c888d6003b5401ed401095884c4c00c92002ad6009b5000ed322034800ed1004b4004252212130 15 32767 6 63 11 2047 22 4194303
def cc_39_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a9286cf7ab175946d61679759f758c453d45381520651c14d524d404d404cc248d040a13f8432f32d5627d627c027c025892502218e18e30b37061400180000 0x1b17806c5d01ed7408b5500ed3404b4900ed1407b4101a96406a5100e93406a4900e91406a4101e134058490561140584100ed3403b4600ed1407a5e01296804a5601a94803a4e00e9340692a0424a00682d0160a40e82501608408c5f02b16c08c5702b14c03b5f01ad6c03b5701ad4c03b4f02ad3803b4d00ed1c03b4501ad0c0ab4202a97e5e25e01a96c0aa5a02a95c0ba5601a94c0aa5200e91c03a4600e91406a3f9748f80aa3d91817c0585b8f815c0585302a13c0584b02211c0584301a0fc0383b00e0dc0583301a0bc0a82d0160ac0582902a09c1582501608c0582101f17408c5500ed7803b5d012d3806b4a022d1807b4200e97403a5500e8f403a3900e8d403a3101e1740e85501e0f40583903a0d405831022d3c0ab4b022d1c0ab4300e93c03a4b00e91c03a4300e8fc03a3b00e8cc1094f03252c1094703250c0893b00e4ac0e84f01612c0e84701610c0a83f0160ec088370160cc0382f00e0ac0382700e08c0c81f01606c0e81701604c0eb4f03ad2c0eb4703ad0c08a4f02a92c08a4702a90c08a3f0168ec08a3702a8cc0394f00e52c0394700e50c0393f00e4ec0393700e4cc0392f00e4ac0392300f17c03c5e00f16c0bc5a00f15c03c5600f14e5b452022d7c0ab5b022d5c0ab5300ed3c03b4e02ad3403a5f00e96c03a5700e94c03a4f00e93803a4d00e8fc03a3e00e8ec03a3900e8cc0aa3200e8c4039429685000e85f01616c0e85701614c0384f00e1380e84d9641300384b00e1240384700e1140384300e108058410161000a83f0160ec088370160cc0382f00e0ac0382700e08c06a6801a98004a549444a006c5e01b17409b5901ed4407b4d00ed2404b4500ed0406a5901a94403a4d01a92403a4501a9040785d8f01540784d016124158450161065001801e9b004a5801a9424f1289541b00586001a16806a6594c99007a5e01a97409a4e01a93406a3e01a8f40692a0424a00682d01a0a8058290160a006826056094158240160865005c01614003b4d01ad2809b4600ed165125e01a96a4f25601a94803a4e00e93406a3e01a8f40682d0160a4198250160840ab4f026d2c0ab47026d0c03a4f01a92c03a4701a90c03a3f01a8ec03a3704253c0c94b04251c0c94300e4cc0692304213c0584b04211c058430260fc0583b02a0dc0583301a0bc0382b00e09c0582303207c0581b04205c058130168f01992801a0b00582002b17c09c5b02b15c09c5300ed7c06b5b00ed5c06b5300ed3c03b4d01ad2c0ab4a00ed1c0ab4600ed165725f95897806a5b02e96a5425702e95806a5394894803a4f00e93803a4d01a8fc0aa3e02a8f64e12a9344a24405f01616e3b05701614c0984f01612c0a84701610c0683f00e0ec038370160cc0682f0560b40582b0160a64c0270560940582301608407c5e01f14805b5e012d6804b56016d4807b4e01ed364824902690403a3d01a8e403a3501a8c40584d0161140483d0160e4058350160c41582e01608807b5e01ad480eb4e01ad0805a5e00e96803a5601694809a4e01a92808a4601a90806a3e01a8f41584e0161080583d0160d40482d00e0a4058250160864845802315007a5c01a9624725401a940129580160a0158240325600b85c0271600ac5401ad6003b5401e9b00ba6401e97006a5891495006a5004a560109280560b00582001ed3c0bb4b02ed1c07b4301e93c0ba4b02e91c07a4303a8fc12a3b03a8dc12a3301650c1093f0324ec109370324cc1092f0324ac0e92703248c0584b01611c058430160fc0583b0160dc058330160bc1282e0160ac0582701608c0582201607c05c5f01717805c5d01ed7c0bb5b02ed5c07b5301ed3c0ab4d056d2e4a349056d1c0ab4501ed0c15b4101e97c0ba5b02e95c07a5301e93c03a4d05692e4924903a91c03a4501e90c15a4103a8fe4623b03a8de4423305652a4314801616c0585a0161640585702e158058530161440584702e118058450160fc1583e0160ec058370160cc058320160bc1582e0160ac0582701608c0582201316804c5601ed7804b5a012d5805b52012d3804b4d00e8f406a3900e8d406a3102e17805852016134058450160f4058390160d405831012d6804b5601ad280eb4600e97804a5a01295803a5202693806a4a02291806a420128f804a3d01a4a81092802e178058520160f4058350160b40382901609405821 16 65535 6 63 11 2047 22 4194303
def cc_39_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x8bd28b038b008ac18ac08a8188c7888187847b327596697164d2610f54f14fd447a141d7343733042e142dc12c462c402c402bc227d01fa11e8411f30c560031 0x7b5e01ad4809b4e01ad0807a5e00e96803a5601a94809a4e00e92803a4601290806a3e01a8f40682d0160a4158250160867c1409e8130058409f11527a4549f559006b4c00e8f007a309ec5027904c016100058309dd59005b4c01e0f00583001f17c0ac5d02716c0bc5a02b15c0bc5602b1568145401ed7c0ab5e02ad7409b4f02ed380bb4d01e97c0ba5b02e95c07a5302693c0aa4b02a91c09a4301e8fc03a3d9fc8ee7e2399e08dc03a3501e8ce5223101e17c0585b02e15c0585302613c0584b02a11c0584301e0fc1583d0160ec058399d80dc158350160cc058318900bc0582b86009c0582301f17807c5201ed7804b5a012d5806b5200ed3803b4d00e93403a4500e8f403a3900e8d403a310264e810938016124058410260f40583903a0d40583100f17e7145e00f17407b5f02ed6c0bb5701ed4c03b4f00ed3403b4b9d0d2403b4702ad1403b4300ed0403a5b02e96803a5900e95c03a5600e94c03a5100e91c03a4600e91403a3f00e8ec03a3700e8cc0785f01616c0b85701614c0384f00e1340384b0161240384703a1140384300e1040e83f0160ec0e8370160cc0382f00e0ac0382700e08c04c5a01315807b5e00ed6803b5601ed4804b4e012d3406a4901a90403a3d01a8e403a3501a8c40983d0160e4158350160c403b5d00ed5803b5500e97803a5d02693806a4a02291806a4201a4a81092801a0b40582903a0940582102f17c04c5b01315c0bc5300ed7c0bb5e00ed7403b5700ed5406b5302ed4803b4f01ad2c03b4701ad0c03a5700e95803a5502e93e7224e01292c0aa4a02e91c0aa4601290c0ba4201a8fe7123e02e8f40b85f01216c0485701614e3604f01612e2e04701610c0683f00e0ec038370160cc0482f02e0b40582b0160a40b8270560940482301608404c5a01315807b5e012d6804b5601ed4803b4e00ed3403a4d00e91403a3d00e8e403a3500e8c40984d03a1140983d0160e40e8350160c40bb4f012d2c04b4702ed0c03a4f00e92c03a4300e8fc03a3b00e8dc03a3301252c1093f0324ec109370324cc0392b02e13c0484b01211c0584303a0fc0583b03a0dc0583300e0bc0382b00e09c0382303207c0581b03a05c05813012d3c05b4b012d1c0bb4303a93c0ea4b03a91c0ea4302e8fc04a3b0128dc0ba3300e53c0394b00e51c0394300e4fc0393b00e4cc0392f00e4ac0392700e48c03c5f00f1780bc5d00ed7c0ab5d00ed6c03b5900ed5c03b5500ed4e6f35102ed3c04b4b012d1c0bb4300e97c03a5e00e97403a4f00e93803a4b00e92403a4302e90803a4100e8fc03a3b00e8dc03a3300e54a6e15000e17c0385e03a1766d05c00e16c0385900e15c0385500e14c038520161440585002e13c0484b01211c0584303a0fc0583b03a0dc0583300e0bc0382b00e09c0382301a96006a500229126712801f17807c5200ed7804b5a012d5803b5201ad3806b4d01a92406a4100e8f406a3900e8d404a310261362c0450260f4058390560d40583199806009a5c01a92006a409944a26905c0161426604c01610003b5d01ad6807b5600ed5403a5e00e9766724e01a92a6524601a90806a3e01a8f40682d0160a41982501608407b4f02ed2c0bb4701ed0c03a4f01a92c03a4700e8fc06a3b00e8dc06a3300e50c1093f0324ec109370324cc0692301e13c0584b02e11c058430420fc0583b0420dc0583301a0bc0382b00e09c0582303207c0581b04205c058130168f01992801a0b00582001f17c0bc5b02f15c07c5300ed7c03b5d01ad6c0bb5a00ed5c0bb5600ed5403b4f01ad2c03b4701ad0c03a5f00e97803a5d9ac93e6a24e01a92c0aa4a9a091c0aa4601a90e5224201a8fc0ba3e02e8f66412a98c4a00785f01616c0b85701614e3404f01612e2b04701610c0683f00e0ec038370160cc0682f0560b40582b0160a6620270560940582301608403c5e00f17409b5901ed4407b4d026d2404b4501ad0403a5d00e95403a4d00e92403a4500e9040794a042520058590161440784d0161240e8450161040ac5f02716c0ac5702714c03b5f980d7803b5b00ed6803b5702ed5803b5300ed4803b4f974d3803b4d00e97c03a5b00e95c03a5300e92c0aa4a00e92403a4700e91803a4300e90403a3700e8d803a3503a17c0585b03a15c0585302613c0584b02a11c0584300e0fc0383d00e0ec0583900e0dc0e83500e0cc0383100e0bc0382b00e09c03823 16 65535 6 63 11 2047 22 4194303
def cc_39_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x8fc88f818c4d86d67de47dc07c077c0079c971a170066e866c886c806b0662a2582a53144ae13e333a8e35942d6120b31b16151807b607800741011901000004 0x7c6c01319009a4c0129229f244012900129480160a00c94801f1b004c6401ad2003b440269700aa5402693006a48a7491006a4004a5201092801608009b4f026d2c09b47026d0c0ea4f04a92c0ea4704a90c09a3f0268ec09a370268cc0c94f03252c0c94703250c059330324bc0c92b03249c0c92301608809c5f02716c09c5702714c09b5f01ed7809b5b012d6809b57012d5809b5301ed4805b4f016d3805b4d03a97e9e25b03a95e9c25302693c09a4b02691c09a430268fc03a3d0268ec06a390268dc03a350268cc06a310264ea9b1380161480584a01608803b5c01ad429925c01296008a5401294005840a5c97006a5802295006a5004693008a440424a0058400160a008c5f01f17808c5b01316808c5701315808c5301f14808b5f022d6c08b57022d4c05b4f016d3805b4d03a97e9825b03a95e9625302293c03a4d02292c06a4902291c03a4502290c06a410228fc08a3b0228dc08a330160c80583001e97006a5803a95006a500425600585801293006a4803a91004a4004252005848a4514003b6c01ad800ea6c0129a004a6401a98005860a4559007a4c01a9200ea4401a90005840a5117e9345ba4915e9045300ed7c06b5b00ed5c06b5300ed3c06b4b00ed1c06b4301a97c07a5e01a96c04a5a01a95c04a5601a94c06a5201a93c09a4e01a92c06a4a01a91c08a4601a90c06a420168fc05a3e0168f4058520161080383aacd17eb245bac515eaf45303ad7eae35b03ad5ead35303ad3eac34b03ad1eab34301656805952016528059420164e80593201617ea505e01616c0585a01615ea005601614c0585201613e9a04e01612c0584a01611e9504601610c058420160fe8f03e0160ec0383a0160dc038360160cc0583201ed7806b5201ad2808b4601e97803a5a00e95806a5200e93804a4a02291803a4201a8f806a3d0160e40583101a0b4058290560940582102ad2c08b4701ed0c07a4f02e92c0ba4701e90c0aa3f0228ec08a3702a8cc079430224ec1092f0324ac1092703248c0784f01612c0b84701610c0a83f0160ec088370160cc1082f0160ac1082701608c0c81f01606c1081701604c07c5fa291780ac5d02ad6c0bb5a02ad6408b5702ad5807b5302ad4408b4702ad180ab4501e97c0ba5b02e95c07a5301e93c03a4d02a92e8d24902a91c03a4501e90c0aa4102a8fc08a3b0228dc0aa3302a52a8c14801e17c0585b02e15c0585301e13c0a84d01612c0584902a11c1584501610c0584102a0fc0583b0220dc058338a00bc0582b88409c0582301f17404c560231540ac5401ed7807b5d00e8f406a3900e8d406a3101e0f4058390560d405831012d6804b56026d3806b4200e97804a5a01295803a5202693803a4a00e91806a420128f804a3d0160e40583101a0b4058290560940582102ad3c04b47026d0c0ba4f01292c04a4702e90c09a3f02a8ec0aa370268cc0494b0264cc1092f0324ac1092703248c0b84f01212c0484701610c0983f0160ec0a8370160cc1082f0160ac1082701608c0c81f01606c1081701604c0ac5f02f1780ac5d01315c0ac5502714c0bc52012d5c0ab5602ad5409b4fa28d380bb4d02e97c04a5b01295c0ba5302693c0aa4b02a91c09a430128fc03a3d02e8ee8923902e8dc03a350128cc0ba3102e4ea8813802e17c0485b01215c0585302613c0584b02a11c058430120fc0b83d0160ec0583902e0dc158350120cc0583189c0bc0582b87c09c05823012d6804b5601ad2808b4600e97804a5a01295803a5200e93806a4a02291803a420128f804a3d01a4a81092801a0f61d03501a0b40582905609405821012d3c05b4b012d1c0bb4302293c05a4b02291c0aa430228fc04a3b02a8cc1594f05652c1594705650c0b93f0124ec0493702e4cc0a92f0224ac0892702a48c1584a01317c0ac5e02f17408b5f02ad780ab5d022d3c0ab4e012d2c0ab4902ad0c0bb4202ad068134002a97c03a5d01296c0aa5901295c03a5502a94e8625102e93c04a4b01291c0ba4302a8fc08a3b0228dc0aa3302a17c0a85e0561768505c01216c0585901215c0a85501614c0a8520161440585002e13c0484b01211c0584302a0fc0583b0220dc058338980bc0582b87009c05823a0c5280ab4f02ad3a8234d02a93c04a4b01291c0aa4301e8fe8023b9f48dc07a3302a13c0a84e01212c0484701610c0a84201e0fc0583b9dc0dc058338940bc0582b86c09c05823a0159007b4c01ad0003a44 16 65535 6 63 11 2047 22 4194303
def cc_39_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0d2b0c0b081ab16ab00aac1a6d0a1179a5b916483f677f06bf0602f5b144f6f43ee37f02c6e207020401e481e011acd15560c640c400a870a80084900210000 0x2bd565af51940ab5d02ad5408b4d026d2408b45026d0403a4d01a92403a4501a9041294d03252412945032504058490161040cd6caf55babd459022db409b69022d9409b6102ad340ab4500e9b406a6900e99406a61af05b81296d06a5b00c96904a594129620325840c9600161a405861022d5008d6eae91b408c69023196b9461022d6409b4a022d1803a6d01a9a403a650225880c961032580058690161840ad6a02b59808c6a02b19809c5e02317409b5a022d6408b56022d4408b46022d1403a4d01a92403a4501a9040894a0325240c94802a1a80a8660161240584102b5a808d6602b1a80ac6602317809c5d026da808b66022d7808b5d022d3808b49026d0808b41026d0003a5d01a96403a5501a9440c95102a1a80a8660221780585902214805851042142be45baed15c09b5bae0d5eb734f026d2eb6347026d0c06a5b00e95c03a4f01a92c03a4701a90c03a3f01a8ec03a3703256c1295706a53c0c94b06a51c0c94300e4cc0692304216e4d05a7241581084b04210c1083b0260cc0382b01a08c1081b03204f4856bcbd59c09c6bcad19f2745f02716f2445702714c06b6b00ed9c03b5f01ad6c03b5701ad4c03b4f00ed3406b4bb50d2803b47c74d1803b4501a9af1b26ac5c99f02266be497ef025e01a96eee25ab7495edc25601a94ed625200e93c03a4e00e93406a3fb548fad423dafc4aab5128aac1ae4b06a720199ba05b63814c1184b02610c0383b01a0cc0d82b0160a4068230160840fd6e02b5b40bc6a02b1a40ac6602b1840ac5602b15403b5d036d6403b5502ad440aa5a0429600596a0165880595a016560059520165400594a0165080593a0164c80786e0121a8048660161880785e0161740785c016168058590161600a85601615415854016148058510161400984e0161280884601610a9403e00e0e8038360160c80bd6e02b5b40ad6502f5880ac6602b1940fc5e02f17403b4d036d2403b4502ed040ba4a0429200496a0165880595a0165480594a016520049420165000593a0164c80786e0121a8048660161880985e016168088560161480484e0161340484c016128058490161200b84601611415844012108058410121029303e00e0e8038360160c80ad6e02f5b40ac6e02b1b40ac5e02b1640bc5202b146b045000edb40ab6900ed940db610125a8059680165880596001256805952016528059420164e80593202a1b80586d0561b00486a0161a40486801219805865012190058620161840586001e1780485a012158058520261380584a02211805842a480f80383a00e0d80583202b1780fc5d01256805952016528059420164e80593202a1780485a0121580585201e1380584a03e11805842a440f80383a00e0d80583202b5b40bd6a02f5980ad65ac15900ac6e02b1b40bc5e02f17403b4d036d2403b45036d040596a0165880595a0165480594a016520059420165000593a0164c80786e0121a8048660161880985e016168088560161480784e0161340784c016128058490161200f84601611415844016108058410161029003e00e0e8038360160c80bc6e00f1b403c6502f18803b6600ed9411b5e02ad680ab5602ed480db4e02ed340496a0165880595a0165480394a0165080593a0164e0049320164c00786e0121a80486601618a9e05e01616a980560161480684e00e128038460161080483e0160f40483c0160e8058390160e00b8360160d4158340120c8058310120c003c6d02f1a80bc6600f19403b6e00edb411b5e02ad680ab56036d480bb4e02ed340da3a0428e00596a0165880595a0165480394a0165080593a0164e0059320164c00786e0121a80486601618a9c05e01616a960560161480684e00e128038460161080683e0160f40683c0160e8058390160e00d8360160d4158340160c8058310160c00ac5e00f17403c5502b1480fb6e02ada80bb6602ad8803b5600ed540db4e02ad340596a0165880595a0165480394a0165080593a0164e0059320164c2a906e0161aaa30660161880985e016168088560161480684e00e128038460161080683e0160f40683c0160e8058390160e00a8360160d4158340160c8058310160c003c5d02b1680ac5600f1540fb6e02eda80bb66036d8803b5e00ed740ab4e02ad340da3a0428e00596a0165880595a0165480394a0165080593a0164e0059320164c2a706e0161aaa10660161880985e016168088560161480684e00e128038460161080683e0160f40683c0160e8058390160e00d8360160d4158340160c8058310160c009c5802315007a5c01a962aa25401a940129580160a00c95802716008c5401ad6003b5401e9b00ba6401e97006a58aa095006a5004a5601092801608007b4f01ed2c07b4701ed0c07a4f01e92c07a4701e90c0ea3f04a8ec0ea3704a8cc059430324fc0c93b0324dc0c9330324bc0c92b03249c0c92301608805c5f01717805c5d01ed7c07b5b01ed5c07b5301ed3c07b4d01ed2c09b4901ed1c08b4501ed0c07b4101e97c07a5b01e95c07a5301e93c03a4d01e92c06a4901e91c03a4501e90c06a4103a8fea923b03a8dea723301e52aa61480161680583201608803b6c01ad82a426c0129a004a6401a98005850a889b004a6801299006a6003e97004a540424a0058500160a004c5f01317804c5d012d7c08b5d012d6c04b59012d5c04b55012d4c09b51012d3c04b4b012d1c04b4301297c03a5d01296c04a5901295c03a5501294c06a5101293c04a4b01291c04a4303a8fea323b03a8dea123301210805840 16 65535 6 63 11 2047 22 4194303
def cc_39_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xf9abc2c709f60c1b8a57102a6f4ca17fe6cec54d429414f8c9f013e0248d49008f0d1a11f503e807c04f801e8230b26004b8217002d045a007ce003e 0xed3406b4a026d1803b4501a9aae1266b8097804a5a01a94803a4e00e93406a3e01a8f40692a0424a00586ab7c198058550160a405825016086ed67abad9daea57aba55d806d6e01b5b408c6d00f1a408c6500f18409c5902714403b6d01ada403b6501ad8406b5901ad4403b4d01ad2809b4600ed1406a7ab949dae426e01a9b407a6cb9097804a5a01a96404a5801a94806a5101a94003a4e00e93406a3e01a8f40692ab004a25407a0361d80d86e0161a6e3062016186de0600360a4068210135ac0bd6a01359c04d660131ac0bc6a01319c04c6601317c04c5e01317409b6b02ed9c04b5f01ed7403b5b00ed6404b57012d5404b5300ed4404b4f012d2c04b49012d1c04b43026d0406a6b00e99c03a5f00e97404a5b01296403a5700e95404a5301a94403a4f01292c04a4900e91c04a4301a90403a3f01a8ec03a3702e1ac0b86a02e1980485e01216c0485901214c048520161440585001212c048430460ec0983300e0ac0682303615006d6e01f1a407c5901f15409b69026d6409b5501a9a406a5900e956db06a0161a405868036198058610361665305803615007c5b01f15c07c53026d6c09b57026d4c07b4f01ed2c07b4701ed0c06a5b00e95c06a5300e93c06a4b00e91c06a4300e8fc06a3b00e8dc0d85bb641680d85603614c0784b01e10c0983b0260cc0382b01a08c07c5b01f15c09b5b026d5c07b4f01ed2c07b4701ed0c06a5b00e95c03a4f01a92c03a4701a90c03a3f01a8ec03a3703256c0c95701e50c0993301a48c0d85b0421680d85601e12c078430260ec0983300e0ac0682303206c0c81301f5ac07d670271ac09c6701f17c07c5b01f15c07c5301adac03b6700ed7c06b5b00ed5c06b5300ed3c06b4b00ed1c06a6d01a9ac06a6a01a99eda26601a996d826401a97c07a5e01a97406a4f02693806a4d01a8fc06a3e01a8f40692ab5c4a00d86b9481a80d86601e16c0785302612c0984300e0ec0683301a0ac0682a0160a40582801a098068230160840ad6b02b59c08c6b02319c08c5f02316c08c5702314c03b6b01ada803b6700ed9803b5f00ed6c03b5700ed4c03b4f00ed3803b4d00ed1c03b4501a9ac06a6a01a99c0aa6601a97c07a5e01a96c04a5a01a95c04a5601a94c06a5200e91c03a4600e9140a86b02a1a80a86603616c0d85302212c0884300e0ec0383301a0ac0582901a08c0582102b5ac0ad670231ac08c6702317c08c5b02315c08c5301adac06b6701ad7c06b5b01ad5c06b5300ed1c03b4600ed1406a6b01a9a806a6702a99806a5f01a96c06a5701a94c03a4f00e93803a4d01a4a80a86b02a1a80a86603616c0d85302212c0884301a0ec0683301a0ac06823016102ca26cb0c992c825c01a962d325401a942d147c0271c003b7c01adc2d027c01a9e2c427401a9c2cc264b24972c225406a5f01297001b1901694401612006d6006a5b006d6eb391b6c8469b11196cd461b3115403b69026d6406a6901a96406a3a0268d8129550161a4058610361501a96c06a5b00c960b295aac9566b211aac746601b17806c5d026d6409b51022d3403b49022d1403b4101a96406a5100e93406a4900e91406a4106a5741a9550325265106a036198058490161040584000ed8006a6003258005860026d801a96cb155aac4566b0d1aac246601b17806c5d022d7403b59022d5403b51026d2409b4100e97406a5900e95406a5101a92406a410325441a94d06a5164f06a0361980d85e016166c105201614410850b495aecf5670271ac09c6702717c09c5b02715c09c5301adac03b6700ed7c06b5b00ed5c06b5300ed3c03b4d01ad2c06b4a00ed1c09b4600ed1406a6b01a9a806a67b2c99806a5fb1897806a5b01a96806a57b0095806a5301a94803a4f00e93803a4d01a8fc06a3e01a8f41296b04a59c1a95f04a56c1a95704a54c0394301a4cc0d86b9381a80d86603616c0d85302612c0984300e0ec0683301a0ac0d82901a08c0682103606c0d813 15 32767 6 63 11 2047 22 4194303
def cc_39_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x88911102200c400850cdcb9b8037006896d101847b0806082b824fbd972117da2b1054088880f08171c2e005420a020d1c14181840282020c0400002 0x8c7c0271c003b7c01adc004a74bec99012970b1c4a006d60bf55f007d70bf159004c74bed1900d864c059eb00676bfd5eafe57601b5b806d6d0271a409c6102317403c5902315403c5101ada406b6100ed7406b5900ed5406b5100ed3406b4a026d1803b4501a9eafa27601a9a806a6901a9a2e426601a98806a6101a982e425601a95404a5400e93803a4d01a8f806a3d01a4aac612895c1e80d876016164058510360a40682101f5baf846e01f1b407c59026da409b61012d3404b4501a9a406a61bdc58807d6e01b1a407c59012db409b69012d9409b6100e9b406a6900e99406a61bd45880c9600161a40586100ed22f357c01f5c012c7c01f1e004c7401f1c003b48012d12f217001f5ac07d6a01f59ef656601f1ac07c6a01f19ef446601b17c06c5e01b17409b6bbc4d9c07b5f01ed6c09b5901ed5c07b5301ed4407b4f01ed3407b4b00ed2407b47012d1403b4300ed0406a6b00e99c03a5f01a96c06a5900e95c06a5301a94403a4f00e93406a4b01a92403a4700e91406a4301a90403a3f01a8ec03a3703e1ae5606a03e1980785b01e14c0784b016124078430161040f83b0260cc0382b01a08c04c5b01315c09b5b026d5c04b4f012d2c04b47012d0c06a5b00e95c03a4f01292c03a4701290c03a3f01a8ec03a3702e56c0b95701252c0993301a48c0b85b02e1680b85601212c048430260ec0983300e0ac0682303206c0c8130135ac04d670271ac09c6701317c04c5b01315c04c5301adac03b6700ed7c04b5b00ed5c04b5300ed3c06b4b00ed1c04a6b0129a804a6702e99804a5701295804a5501293c09a4e01293404a3f01a8f804a3d0124aaef12802e1ac0b86a02e1980485b01214c0984b02610c0383b01a0cc0482b0160a404823012086e827401e972c51280161400c9600231f003c7000edf006b70bb09f012970b104a00587001e9b006a5801a942c31280271c006b700129e006a70b9899007a5cb084a006c64b8814006d6001f5e2e85680131f2e7470b991900d864b8414006d6c01b172e0060b809b004a5801a942c112803611004c6cb89181ce05473855010818 15 32767 6 63 11 2047 22 4194303
def cc_39_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e34edbda8cab2854089f252c49da0380c6f04d4299c32e165c00b8016822c824f289e013c027804f009e013c0270238586c10d4106d009100438002 0x2b16c0ac5702ad6c0ab57c8cd3f2234bc84d1f2034302296c08a5702293c08a4b02291c08a4300e8fc03a33c7c4c80a85b02a1680a85603a12c0e84303a0ec0e8330220ac0882302b5ac0ad6700f1ac03c6700f17c03c5b00f15c03c53022dac08b67022d7c08b5b022d5c08b5300ed3c03b4e01ad3406a6b0269a809a6702a99809a5f01a96c09a5701a94c03a4f00e93809a4dc7893003a3f00e8f803a3d00e5080992a02a1ac0a86a02a1980e85b03a14c0384e00e12c0384300e1080883b0220cc0982b01a08c09b4f026d2c09b47026d0c03a4f01a92c03a4701a90c03a3f01a8ec03a3703253c0c94b03251c0c9430264cc0692303612c0d8430260ec0983300e0ac0682303206c0c81302717c09c5b02715c09c5300ed7c06b5b00ed5c06b5300ed3c06b4b01ad2803b47026d1806a6501a97c07a5e01a96c04a5a01a95c04a5601a94c06a5201a93c09a4e01a93406a3f01a8f806a3d01a4ab1c12803616c0d85302612c0984300e0ec0683301a0ac0582901a08c0582101a9a2fd25c012952ce12801b5d009c5801ad6007a6cb9c99004a5804a562cd12801616006e700271c006b7001a9e006a70bf0972e625402a8f2cc12801b9fb1a57dbfd5e6eb575c655c71856500f1e409c6901ade406b6900ed3406b4a026d1803b4501a9a406a68be897806a5ab9495806a5200e93803a4d01a8f806a3d02a8f00692ab2c4a0058790161c40d8640360a40682101f5f006d68c551e004c74c31191d0064c451531557c01f5c004c74bed191cf0640131b31046073815007e7cba15f004c6cc3d1800ab7c00edc003a7c01a9c012970c4c1c1cd054c451b31006003615007d78c3d5d30b5640131f006c64026d2006a4804a521cb064c3812007d6001f5b806d6901f58806d6101b5830c45e01f1670b45201f1470a36e026da709362026d840ab4d02ad170826e01a9a70726201a9840aa3a02a8db061620165c00d8640165e006d6ec591bc04c6dc511ac07c69c4919c04c65c3518c07c61c1515403b6b00eda409b5902ad3c09b4b02ad1c09b4301a9ac06a6901a96403a4f01a92c03a4701a90c03a3f01a8ec0aa3a00e8dc0aa36c101ac05869c0c18c05861728151bb04b64410c0a83b0260cc0382b01a08c04a6401a96006a50b284a009c7001adc006a7801a9c2fc264012952c912802e952c8128 15 32767 6 63 11 2047 22 4194303
def cc_39_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xc90589270a25f87bf017136d635a81b387650aca05883aa9b54067cb413a7e8ef329c09afa25f00a6611eb992b272c39541188182028204040800004 0xe91004a34cfd1f33e47000edf004a780129d30726401295004a34cd45c006e7c01f5b33417004a58008c7c00f1c003b7c01adc004a7404a5c2d012801b1a404b6d00eda404b6500ed8403a6d01a9a403a6501a9873a16203258005869016186ec27c01e99007a5cccc5c0129280160a01692401295003a4405a49004a3405a49007a640324a005828cdd1f33647004adf335370cd09f004a780129d333270c18992f725c0129501292805a4900c92c00ed340ab4a02ad1803b4501e97804a5a01295807a5200e93803a4d02a8f80aa3d04a4b41292a0324a40c928cc44981292505a4900c9210160a405821d1d9fb47569d191f808c7dd111f009c790231d7434720271c409c7002b1740ac55d00df803b7d00edf006b7900edd73d37201adc406b7000ed340ab4a02ad1803b45cf09fb3b27dce49f004a7a01a9e404a780129daeb2750129d33827201a9c406a70c609970526401e97b0025dbd897004a5a01295ae925501295007a5200e93803a4d02a8f80aa3dcc85cb30170b3c4aabb1280161e4058710160a4058210129b006a6804a99004a60bcc97004a54ae84a008c6401ad6003b5401e9b00ba6401e97004a5802e95006a50ae44a009c5a02315803b4d022d2808b4600ed16f225e0269680ba5602694803a4e00e93408a3e0228f40992a0324a40c9280160a4058210239fb2e57d0235e408d75cb55c408c6902716808c5600edf406b7900edd403b4d022d2808b4600ed1408a7e0269f412a7cbc497809a5a02e95809a5200e93803a4d0228f808a3d0225cb2c1700264aab81280161e4058710160a40582102b5a80ad6602b1a80ac6600f17804c5a01315803c52022d6408b5100ed2404b4500e93404a4900e91404a410228e808a36ca85280c94802a1a80a8660161240584102716808c5600ed3408b4a022d1803b450269a80aa6601e97804a5a01295807a5200e93803a4d0228f808a3d0264a80c9290324a00a86a02a198058290160840ae7a02b9d808d7a02b5d809d6e0235b409c6a0231a408c6602318408c5602315403b5d01ad6403b5501ad4403b4d022d2808b4600ed1409a7a02a9d807a6e0129a804a6601e98808a560269572925400e93803a4d0228f808a3d02256b281580264aab712802a1e80a876016164058510160a40582102b5a80ad6602b1a80ac6600f17406c5900f15406c51012d7403b51022d2408b4100e97406a5900e95406a510228e808a3602a1a80a8660161640585100ed3408b4a022d1803b450269a80aa6601e97804a5a01295807a5200e93803a4d0228f808a3d0264a8109280161a80a8660160a4058250160840ae7a0239d80ad7a02b5d808d6e0275b409c7a0231d808c6e0231b408c5e02316409c5202314409c5000edb406b6900ed9406b6100ed3408b4a022d1803b450269e80aa760229b809a6dc989b007a5e01296804a5601e94803a4e00e93408a3e0228f40992aad84a00a87a02a1d80886e0161a40886201618725060022124098410160a40582104a5200e84803a0a01295002ad680ab5602a1680a856 15 32767 6 63 11 2047 22 4194303
def cc_39_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xce31816ed6b541b954d1a4234042127734da51b4036806c04d801a62b4c06980d00d72ba69f2ff65c0c5d70a451090210028682c9058009080240001 0xd7d5bb5f459022db409b69022d9409b61022d3408b4500e9b403a6900e99403a610865b81296d0625b00c96904a594129620325840c96004a534129450161a4058610271a808c6602317808c5d02315409c52026da80ab66022d5808b55022d3809b4d02a9a803a6600e92403a4100e8f403a3900e8d403a310264e80c9390324e00a86a02a198058390160c408c5d02716808c5602315408c54026da80ab66022d7808b5d022d3809b4d02a9a803a6600e8f403a3900e8d403a310324e40a86a02a198058390160c408b4f02ad2c08b4702ad0c03a5504a93c06a4b04a91c06a4302a8fc06a3b01a8cc1294f03252c1294703250c0693b0324ac1292a03a12c0e8430220ec0a8330360ac0682303a06c0c813d8116f5e45702ad6c08b57022d3f5d34b022d1f5c34300e96f5b25a00e95c03a5600e93c03a4b00e91c03a4300e8fc03a3b00e8cc0c95b04a55c1894f03252c1894703250c0893b00e4ac0e85b968169d205603a12c0e8430220ec0e83300e0ac0382303a06c0c813d6159758465022d7408b55022d3409b49022d1409b4100e93403a4900e91403a410161340584901611405841d615bb58459022db409b69022d9409b61022d3408b4500e9b403a6900e99403a6104a588109600161b405869016194058610271a808c6602317808c5d02315409c52026da80ab66022d5808b55022d3809b4d00e92403a4100e8f403a3900e8d403a310264e8109380161a80a866016114058390160d40583102317409c5a02315808c5502315009b6a02ad9808b5e022d7408b4e026d3403a3d00e8e403a3500e8c40586a02a198058390160d405831d4cd5010838d451b34f3500229b00396c0421834f464d388e008a3401717b5435fd48d6f50357d34d4c08a5f02295c0aa530228fc0aa3b0228dc0aa3300e57c0395700e54c0393f00e4ec0393700e4cc0392f00e4ac0392304a14b5945bd5d15c0ab5b022d5c08b4fd58d2c08b47d54d0c03a5b00e95c03a4f00e92c03a4700e90c03a3f00e8ec03a3301616c0585a01615f4c05601613c0584b01611c058430160ec058370160cc0382b00e09c03823dc55af6c56700f1af6a46a00f19c03c6600f17c03c5e00f16f6945a00f15c03c5600f14f6745202adac08b67022d7f6435b022d5f6235300ed3c03b4eb54d3403a6bd849a803a6700e99803a5f00e96c03a5700e94c03a4f00e93803a4d00e8fc03a3e00e8ec03a3900e8cf1d23200e8c403942d685000e86b9601a9d106603a16c0e85300e1380384b00e1240384300e10805841d2c1000883b03a0cc0382b00e08c07a5cb4c4a005850d1d9d74757502b1b40ac6502317409c5902315409c5100ed7406b5900ed5406b5100ed340ab4a02ad1803b4501e9bb0126d01e9b004a6a01299aea26502e99007a6201e97aff25d01e9700ba5a01a96406a5802e95b4925502e95007a5201a94406a5000e93803a4d02a8f80aa3db484aabe128016164058510160a40582101e9b004a6401e9700ba54af44a009e7cd08df33f3700129e004a74c2895004a44cdc5c008b6e00edb403b65022d8808a66d1499404a4a01291808a3e0228f6d112a0160a4058210231f34137ccf8dc004a780129d30926401295003a44cd85c004a4400e8d006e7cd08df3413700129e004a74c2095004a4404a5c004a34 15 32767 6 63 11 2047 22 4194303
def cc_39_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xe2d4d76ecd29bdfdb5a1aa6da887a54da501a1cd99628d317fb673ef72c471c471c06cd4612f5cd152e8443b3fd131b931802b981fb01a160eed052700140000 0x6b6a02ad9808b4e00ed3403b4501ad0806a6a02a99b7f25e01296806a5200e91803a4501a8f806a3d0324a40a86a02a1980d82901a0840ae7a02b9d806d6e01b5b403c6d0231a403c6502318408c5d02315406b7a02add803b6d01ada403b6501ad8406b5901ad4408b4e00ed3403b4501ad0806a7a02a9db8126e01a9b407a6ce0497804a5a01a96404a5801a94806a5101a94003a4600e91406a3e01a8f780162df85800a87a02a1d8058690161840d82901a08404c5b01315c0ab5b022d5c04b4f012d2c04b47012d0c06a5b02e96803a5702e95803a4f01292c03a4701290c03a3f00e8dc06a3302e56c0b95701252c0c93f0224ec089370324cc0692f00e4ac0392701a48c0b85b02e1680b85601212c048430220ec1083300e0ac0682303206c0c8130135ac0bd6a01359c04d660131ac04c6701317c04c5e0131740ab6b022d9c04b5f00ed7404b5b012d6403b5700ed5404b5301ed4404b4f022d3404b4b012d1c04b45012d0c06a6b02e9a803a6702e99803a5f00e97404a5b01296403a5700e95404a5301a94403a4f01292c04a4900e91c04a4301a90403a3f00e8dc06a3301254b7c15002e1ac0b86a02e1980485b012164048530161440484b01210c0883b48c0cc0382b01a08c07c5b01f15c08b5b022d5c07b4f01ed2c07b4701ed0c06a5b00e95c03a4f01a92c03a4701a90c03a3f00e8dc06a3302a56c0a95701e50c0893b01a48c0a85b02a1680a85601e12c078430220ec0883300e0ac0682303206c0c81301f5ac07d670231ac08c6701f17c07c5b01f15c07c5301adac03b6700ed7c06b5b00ed5c06b5300ed3c03b4701ad0c06a6b01a9a806a6702a99806a5f01e97806a5d01a91c08a4601a91406a3f01a8f806a3d01a4ab7a12802a1ac0a86a02a1980785b01e14c0884b02210c0383b01a0cc0682b0160a40682301608407a6c01299007a5c01a9600ba5401a940129280231f009c7000edf006b70bb09f004a780129d006a70dd899007a5c0129501297004a4a006d6001b5b804c6d01f1a404c6501f1877645500eda409b5900e96403a360161a40586103615012c5b04b15c09b5b022d5c08b4f026d2c08b47026d0c03a5b00e95c03a4f00e92c03a4700e90c03a3f00e8dc0c95b03255c0c94f03252c0c94703250c0393303616c1085a0361580d84b03610c0883b0260cc0382b00e08c0c81b03204f7856bddd59c09c6b02319c08c5f02716c08c5702714c03b6b00ed9c03b5f00ed6c03b5700ed4c03b4f00ed3403b4700ed1803b4501a9ac06a6a01a99f7526601a97c07a5e01a96c04a5a01a95c04a5601a94c06a5200e93c03a4e00e9340692add04a00d86b9741a80d86603616c0d85302212c0984300e0ec0383301a0ac0582901a08c05821e695af9056702b1ac08c6702317f8e45b02315f8d45301adaf8c36a00ed9f8b36600ed7c06b5b00ed5c06b5300ed3f8a34e00ed3403b4700ed1406b43b50d0806a6be209a80aa67e1c99b8625fe0c97806a5be0896b7d257dec95806a53de494803a4700e91803a4501a8ff7323eb508f6ac06b9701a9da0666f016d9305302212d2104300e0ec068330360ac0582901a08c05821dc19d77057500f1e76b47800f1b804c6a00f19807c6200f17803c5d00f1700bc5a00f1640bc5800f15803c5500f15007c5200f14407c50022db408b65022d7409b59022d5409b5100ed380ab4d00e97403a5900e95403a5100e93803a4d00e8f803a3902a8c803a3100e50b601400161640585100e1380384900e10805841d6410004c78db91c35f140d601036e67c00edf01297004a4c36e56902317408c5500ed7804b4e01ad2806b46012d0803a4e00e9240aa4200e90403a3d00e8e403a3500e8c4129320324c0058390160c77067edc15a403c7e00f1f403c7c0131e803c790131e003c7600f1d403c74dbd1c803c71db51c003c5e01316803c5601f14808b7d026de408b75026dc408b5d022d5403b4e02ad3403a7d00e9e403a7500e9c403a4e00e93403a3e00e8e40aa3200e8c41297204a5c003942d78500058790161c40384e00e12403842016107570400231b408c6502317408c5502adb404b6a012d980ab6500ed7404b5a00ed5803b5500ed5003a5d00e9540a83e02a0cb6b56902319408c5f02b16c08c5702b14c03b6502ad7c07b5e02ad6c04b5a02ad5c04b5602ad4c07b52022d2c06b4a00e99403a5f00e96c03a5700e94c03a4f00e92c03a4300e8fc03a3d03a16c0e85302212c0a84302a0f80a83b0160e40a83302a0c8058310160c00382b00e08c04d6b01359c0ac6b02319c04c5f02317404c5b01315c04c5501314c04b6b012da804b6702ed9803b5700ed5803b55012d3c07b4e012d2c04b4a012d1c08b46012d0c04b4200e9ac0ba6a00e99c03a6600e97c03a5d00e96c03a5700e95403a5300e93c03a4b00e90c03a3f00e8f403a3b00e8e403a3700e8d403a3300e8c40b86b02e1a80b86601216c0485302212c0e8430120ec058390120cc0483100e0ac0382301f5b803c6901f16408b6d012da408b65012d8407b4d022d1403a6d00e9a403a6500e984129620325800586901618407d6b01f59c0ac6b02319c07c5f01f17407c5b01f15c08c5501f14c07b6b01eda807b67da0d9803b5f00ed7803b5d01ed3c04b4e01ed2c06b4a01ed1c08b4601ed0c07b4200e9ac03a6700e97c03a5d00e96c03a5700e95403a5300e93c03a4b00e90c03a3f00e8f403a3b00e8e403a3700e8d403a3300e8c40e86b96c1a80f86601e16c0785302212c0e84301e0ec0583901e0cc0583100e0ac0382302317408c5502ada80ab6600ed7804b5a00ed5803b5200ed2804b4202a9a803a6600e93808a4200e8f403a3900e8d403a31d984c80c93002a1a80a8660160e40583102b5e803d7600f5b804d6a00f59807d620271e808c760231b808c6d02319409c6200f17808c5d026de80ab76022d9808b6500ed7809b5dd94d7008b4e026d340aa7a00e9d803a5e00e97403a4e00e92408a4200e90403a3d00e8e403a3500e8c403952d745400993a04a4e00a87a02a1d80385e00e16403852016147560500160e40583102317408c5502ada80ab6600ed7803b5a00ed5806b5200ed2804b4202a9a803a6600e93808a4200e8f403a3900e8d403a3102a1a80a8660160e40583102b5e803d7600f5b804d6a00f59807d620231b409c6a02319808c6502319003c5e02317409b7a02add808b6e022db403b5e026d776335c022d3809b4d02a9e803a7600e97803a5d00e93803a4902290803a4100e8f403a3900e8d403a3100e54b5c15002a1e80a87600e1780385900e14805851d54140058390160c403c5f00f16c0bc5a00f15c03c5600f14c08b5f02ad6c08b5702ad4c03b4f00ed3806b4d00e99412a5f01a96c12a5701a94c03a4f00e93812a4d02a8fc09a3e01a8ec06a330268c803942d6c5001292a03a16c0e85300e1380384b00e10c038420220ec0a8330360ac06823d7d5975f465022d7408b55022d3409b49022d1409b4100e93403a4900e91403a4104a5741295504a5340c94904a5140c94101612405841 16 65535 6 63 11 2047 22 4194303
def cc_39_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xcaa7baffabbd9eb494a89480938490cb90428c8f8c808c808b0686927b2e75d56aad60a857654ee2442b3dd934662b64206c20401bd20db901b000c300030000 0x7c5b01f15c09b5b04ad5c07b4f01ed2c07b4701ed0c03a5b00e95c03a4f00e92c03a4700e90c03a3b00e8dc03a3303256c0c95700e50c0993f0324ec0c9370264cc0392f00e4ac0392700e48c0e85b0421680f85601e12c0784303a0ec0983300e0ac0382303206c0c81301f5ac07d6a01f59fa456601f1ac07c6a01f19fa346600f17c03c5e00f17409b6be7cd9c07b5f01ed6c09b5901ed5c07b5301ed4407b4f01ed3407b4b026d2407b47012d1407b4301ad0403a6b00e99c03a5f00e97403a5b00e95c03a5500e94c03a4f00e93403a4b00e92403a4700e91403a4300e90403a3b00e8dc03a3301e52b9e14803a1ae6006a03e1980785b03a1640785301e1440784b016124078430161040e83b0260cc0382b00e08c04d6b02f5a804d6701359804c6b02f1a804c6701319803c5f00f17803c5d026dac0bb67012d7c07b5d012d6c04b59012d5c04b55012d4c09b51012d3c04b4b012d2404b47012d0c09b4100e9ac03a6700e97c03a5d00e96c03a5900e95c03a5500e94c03a5100e93c03a4d00e92c03a4700e91403a4300e8ec03a3700e8cc0b86b02e1a80b86601216c0485901214c0585101212c0484901210c0e84103a0ec0983300e0ac03823ecd5afad5670271afa9467ea117c09c5be9d15c09c5300edac03b6a00ed9fa536600ed7f9d35e00ed6c03b5a00ed5f9c35600ed4c03b5200ed3f7334e00ed3403a6b00e99c03a5f00e96c03a5700e94c03a4be2892803a4900e91c03a4600e90c03a4100e8dc03a3600e8d40e86b97c1a9db06603a16c0e85303a12c0984300e0ec0583900e0cc0383100e0ac03823e659d7995750231b408c6502317409c5902315409c5100ed7406b5900ed5406b5102ad3803b4d00ed140ab4201e9b804a6a01299807a6201e9780aa5d01e9700aa5a01a96406a5802e9580aa5502e95007a5201a94406a5000e91803a45de08f80aa3d016164058510160a4058210231f004a780129d39417002317403b4d00ed1404a5a01295809a4602a91409a3e0268f40582901608406e7ce4c5c006c6900edb404b6900ed9404b61022d3408b4500e9b406a6900e99406a6102a8f80aa320161a40586102b1f394470e4c9f004a780129d00aa7002ad3803b4d00ed140ab4201e97804a5a01295807a5200e91803a4504a8f80aa3d02a4b40c92904a4940a9210160a405821e659fb9956902b1f808c7d0231f009c790231d7984720271c79747002317408c5500edf406b7900edd406b7102ad3803b4d00ed140ab42e589f80aa7de549f004a7a01a9e404a780129d80aa750129d00aa7201a9c406a7001e97804a5a01295807a5200e91803a45ddc8f80aa3de485cb911700161e4058710160a40582102ada80ab66022d3803b4d00ed1408b420229a80aa6601e97804a5a01295807a5200e91803a450268f808a3d0324a40a86a02a1980582901608409d7a0235d808d6e0235b408d6502758809c7a02b1d808c6602319408c5e0271740ab7a02add808b5e00ed7403b55022d4803b4d01ad2403b4501ad0408a7a02a9d807a6e0129a804a6601e98803a5600e95409a46022917632440268f808a3d02652b8f14802a1e80a87602216409851016124058410160a4058210235b409d6a02359808d6502359009c7a02b1d808c6e0231b408c5e0271740ab7a02add808b5e00ed7403b55022d4803b4d01ad2403b4501ad0408a7a02a9d807a6e0129a804a6601e98803a5600e95409a46022917652440268f808a3d02a1e80a876016124058410160a40582102317c0ac5b02315c0ac5301ad9406b5f01ad6c06b5a01ad5c0bb5601ad4c03b4700ed1803b4500e99406a5f01a96c06a5701a94c06a4f02693806a4d01a91c06a4501a90c06a4201a8ec06a3a01a4a80d85b03614c0884b02a10c0683b01a0cc0682b01a08c03d6e00f1bc03c6b00f19c03c6300edac03b6900ed9c03b63026d8408b4f02ad2c08b4702ad0c03a6f00e9b80aa6d02a93c06a4b02a9280aa4702e91806a4300e8dc03a3600e8d40386b00e18c0e84b03a10c0883b02a0cc0a82b01a08c0ad6b02b59c08c6b02319c08c5f02316c08c5702314c03b6b00eda803b6702ad9803b5f00ed6c03b5700ed4c03b4f01ad3803b4d01a9ac08a6702297c06a5b02295c06a5300e91c03a4600e91403a3700e8d808a35c788d00a86b02a1a80a86603a16c0e85302212c0884300e0ec038330220ac06823022d3c08b4b022d1c08b4300e93c06a4b00e91c06a4300e8fc03a3701a8cc0c94f03252c0c94703250c0893b01a48c0d84b03610c0883b0220cc0382b01a08c0c81b03204c08c5f02316c08c5702314c03b5f01ad6c03b5701ad4c03b4f00ed1c06b4301a99406a5f01e97806a5b01296806a5701295806a5301a94806a4702291806a4501a8fc06a3e01a8f40692ae244a00d85b03614c0884b02210c0383b01a0cc0682b0160a40682301608406d6e02b1bc04c6d02b1ac07c6902b19c04c6502b18c07c6100ed9c03b65022d5408b4f02ad2c08b4702ad0c06a6b01a9a406a5900e93c06a4b00e91c06a4300e8fc03a3701a8cc0a86b0161a40a863016185bd04b65810c0883b02a0cc0382b01a08c0ad7a02b5d806d6e01b5b408c6d02319403c5d02316403c5502314406b7a02add806b6901ad8403b5d01ad6403b5501ad4408b4e00ed3403b4501ad0806a7a02a9d806a6a01a9a406a68e0499806a6201a98406a60e0495806a5501295003a4600e91406a3e01a8f40a87a02a1d8058590161440d82901a08407d6e01b1a407c59022db404b69022d9404b6101ed3408b4500e9b406a6900e99406a6100e957851620325800586901618407d6b01f59c07c6b01f1a807c67e1119806c5f01b17806c5d02adac08b6701ed7c07b5d01ed6c07b57022d5407b5300ed3c03b4d01ed2c04b4901ed1c03b4501ed0c07b4101a9ac03a6700e97c06a5b01a96403a5701a94c06a5100e93c03a4d01a92c06a4900e91c03a4501a90c06a4100e8fc03a3701a8cc0f86b9781a80f86601e16c0785301e12c0584901e10c058410220ec0f83300e0ac068230135ac04d670231ac08c6701317c04c5b01315c04c5301adac06b6a00ed9c0ab6600ed7c04b5b00ed5c04b5300ed3c03b4701ad0c04a6b0129a804a6702a99804a5701295804a5501291c08a4601291404a3f01a8f804a3d02a1ac0a86a02a1980485b01214c0884b02210c0383b01a0cc0482b0120a8058290160a00482601208c0482101b5b006c5cdfc5837f26c01296006a50 16 65535 6 63 11 2047 22 4194303
def cc_39_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f408f018b1086928680864180d67b17745b6b645df652ec524251c24e8d4d454aca3e723cc63a89380a302025e91aad14590a6806ce034e0340030102c1000b 0x4c54009adc013165df1b6804b690096caef4d8403da6804b450074da0129a401d328049620192c2032580024348058617748ca02f16805e2b3ba36500f6bc012d68025ab007b5200747a01a8e401d1a806a3102527a0324e40949a80c93100b0720160c4066b63ba56e0098da01f1a402632807c617746b202ed2805da3003a6d00d4d200e99403530bb916e0252da05e5b0064b48129650252c4032584064b000586900b0c202f1a805e33004c5e00f8ba01315402629004b6a0176cc012d58025aa807b4e00969a00e8f40351c803a350094620124e80649c80c9380170d402e19802c1c804831017ad401359803e35004c660098bc01317405db500bb660096bc01ed74025a7004b4900968401ed0403da0003a5d0094b200e9540352880c9510170d402e1980242f0048590090a401614408428007c5b7788aeeecd6ddc1ab807b4f76e696ed8d1c03da1806a5b0074ae00e93c03525803a4700747e01a8ec01d1b806a330192b604a55c01ca181793f01927605e4dc064998069230210b698c168ee82b00f84b00f0860420ec0841980382b00d04604206c06409807d6b87cacf0f11ae11a33807c5f83e8b707115c03e29806b6b0076ce00ed7c01dae806b5b7a86b400ed5e0a9ab003b5500769e01ad2c01da3806b4300d4d704c9aa07933bfa2660074be00e97801d2ebf124f7d049c01a92dbc9253d72477ac48c01a90d6b121006a3f7aa47cf508f5df8953b512855a0d69841a8ee03300f85b00f0a653412c9202180383b00d0660360ac02c1480682300b042ec99d5d92ba80ac6d0158ca02317404e2c808c550138a201edb801db6807b6c0076d4012d9801db280bb640076c401ed7801dae807b5c0076b400ed6401dac00bb560076aa02ed5001da9003b510076a0de0d3801da6803a5d0074b200e95401d2880aa4a00749200e91801d20803a3600746a01616402c2880583900706201edb0025b2003e7c0252e000f1a4025b6806b690096ca01ad8401d36803a690074ca00e98401d1c803a3100b0d201618401dbc004b740096a800e9f0094b8003b5a0096ac01ad3801da6806a4a01148c00e8d80351a805839007062ec99f9d92b4808c7d0138f20231d404e3880ac5d0158aaec4df801dbebb037c0076f400ede401dbc004b760076ea012dd001db9003b710076e001ed7801daeba435c0076b4012d5801daa804b540076a4ddcd3801da6803a7e0074fa00e9f001d3c803a7575e4e400e9c5d713800aa4a00749200e91801d20803a3600746a04a5c8094b800587900b0e20160e401c18804b6c0076d0e84d9001db03a235c0096a802319003db600bb6400f6b800ed6005daa003b5000d4b000e9500262e807c590098aa01f144045b4803a5901147400e8d802c2c805851011cfceb15f4046bc808d75756ae20231a404e2d008c560116fc00edf5d51be39f35e0076b402ed5801da9008b4e00769a00e9e401d3a803a7101149400e92401d23003a4100746c00e8d4044b901297000b0f20161c402c1c803831015cf402b9d8046bd00ad76013adc0235b404e35008c690118cc0231840462b008c550076f402add803db7003b6a0096cc00ed88045ab003b5564c6a8022d3801da6803a5d0074b200e95401d28808a4a00749200e91801d20803a3600746a022568094ac00a87a0150ec01616402c2880583900706202b9e80473b00ad7a015aec0235b804eb6809c7a0118ec0231b804636808c5e0118b202714804628809c500076f402add8045b7003b6d6526d801ed7801dad004b560076a4022d3801da6803a6d0074d200e99401d30808a4a00749200e91801d20803a3600746a02a1e80543b00886e00b0d202218802c3080e86000b07200e0c4055a7809b4b01568e026d0c01d27803a4b00748e00e90c01d1d803a3700746603253c064a580c9470192860264fc01c9380e84b01d08602a0ec04c1980382b00704603206c06409803d6e0258de0131b409635807c690258ce01319409631807c610136d601ada404dac80ab4f01369602ad1c04da1803a670074ca00e95401d27803a4b00748e00e90c01d1d80aa3a00746e00e8d801d1981296274c2c003a1ac02c3480e86300b0c203a12c0742180a83b01306600e0ac01c11807d6e0258dc01f1b404db4809b6100969a012d1401d36803a650252c404a58003ca500586900b0c201f5b801e34807c590096da026da4025b2809b617406aa00e9b401d34803a650074c20161a402c3080c95000dac0e895f003eb83a147c00f8f00131d003e383a0464013690012d10094b8012948 16 65535 6 63 11 2047 23 8388607
def cc_39_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xc6878913100e143c281830adcacf717ffccec54d429414f8c9f013e0248d49008f0d1a11f503e807c04f801e8230b26004b8217002d045a007ce003e 0x1b17006b4cf68143da25c01a92006a40f044a00d834022db3dc360788151e215404206003b5d01ad6807b5600ed5406a6af6c99803a5e00e977da24e01a92806a4201a8f806a3d01a4a8109280161abd90660161140582901609405821f9d5ebe557600f5b804d6a01359803d62f911ebe347601f1b807c6201b17806c5d00edb406b6a01ed9803b6500ed7404b5900ed5406b5101ad2406b4101a9ebdf27600e9b803a6df7897806a5d026973de24e01a92806a4901a92006a4201a90406a4001a8f806a3d01a4abc01289a01e80d87603617805859f7414805851f601400d82901a08407d6b02b59c08c6b02b1a808c6702319803c5f00f17808c5b01316808c5701315807c5300f14808b6b02ada808b67022d9807b5f01ed7808b5b022d5c07b5301ed4806b4f01ad3806b4d01a9ac03a6700e97c06a5b00e95c03a4f00e93406a4b01292403a4700e91406a4301a90403a3f01a8ec06a3900e8dc06a3301a8c40a86b02a1a80a86603e16c078530221380884b01612408843022108058410161000883b0220cc0382b01a08c04d6b01359c0bc6b02f19c04c5f01316c04c5701314c03b6b01ada803b6700ed9803b5f00ed7803b5d00ed5c03b5500ed3c03b4b00ed1c03b430129ac04a6a01299c0ba6600e95c03a5600e95404a4f02693804a4b01292804a4702291804a430129080b86b02e1a80b86601216c0485303612c0d84300e0ec038330120ac0582901208c048210135ac04d6702f1ac0bc6701317c04c5b01315c04c53012dac04b6700ed5c03b5600ed5404b4f012d2c04b47012d0c06a6b01a9a806a6702e99803a5f00e97803a5d01a93c06a4b01a91c06a4301a4a80b86b02e1a80b86601216c0485303612c0d8430120ec0483301a0ac068230160c3ca25cf0c953c824c01a923d324401a903d157c01f5c003b7c01adc3d027c01a9e3c427401a9c3cc264f24933c224405e5f01297001ad90179340160e006d6005e5b006d6e00f1a407c59f38db7c8369f10d97cd361f30d5404a6901a96406a4a01e918129550161a4058610361501796c05e5b00c960f291abc946601f17807c52f20dabc736600ed7804b5a012d5803b5201ad3806b4d01a92406a4100e8f406a3900e8d404a3105e534179450324e66706a036198058390160c40583000f18004a600325800586001f1801796cf151abc446600f17804c5a01315803c52f0cdabc236601ed7807b5201ad3806b4d00e93404a4900e91406a4101a8e406a310325041793d05e4d66506a0361980d84e016127c10420161041084001f5ac07d67f491afcf46701f17c07c5b01f15c07c5301adac03b6700ed7c03b5d01ad6c06b5a00ed5c07b5600ed5403b4f01ad2c03b4701ad0c06a6b01a9a806a67f2c99803a5f00e97803a5d01a93fc624e01a92c06a4a01a91fc024601a90c06a4201a8fc06a3e01a8f41296b04a59c0395305e53c1294b05e51c1294301a4cc0d86b9901a80d86601e16c0785303612c0d84300e0ec0683301a0ac0d82901a08c0682103606c0d813 15 32767 6 63 11 2047 22 4194303
def cc_39_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x8602f659e813cc165d0c711803af825b10b6016a0ad40578c81b902020013b927700ee01b0b36005d3c45d87840e8215202220287050008080e08007 0x9d60013adc01b5a404eb1006d6100dac10111b803e34c0346200f8c3008d7804dacc013520136a202ed2805da340026e00d4d2ffc9880353080ba4a01748cff858802cb800d86400b2f001b5b801e35803c6900f8b3038dbc045b6c0c36b0136d3028d9c045b2c053630136c2ff4d5403da780bb4b01768e01ed0c03535804a6900d4b200e93c0352580ba4a00748e02e91801d1f806a3b00746e01a8cdfe0358058697f60c6016184ef02a00b84b00f0865380ec9381980382b00d04602295003524006a4079425001f5c0035b8006a7800d4e0fd0990045223c9128015488f204a0026be007d700076f801adc00453a3f32640252e0f1c4a0036b03f547c0138e0fd1190045ba3f336401b0c8fe55e9fc2bb007d6e00fac4fdd1e9fb23b003c6e0098d401319801e31006c5e00d8ba00edb4035b5007b660076ca01ad64035a8803b4d00d69200ed14025a0806a7a7e44ec00e9b801d36806a5a00d4b201a961ef12b006a5200d4a201a941ef123006a4501148801a8f80351e80692a78c2509ac1e806c3b00584900b0820360a403410803b5c7e08f80271c0095be004b780096e8026dc001dae004b547de2e00275b803e34807c617da6dc026db404dac804b4a00968c01a9a403530bec162013adc0131b403e34804c6500f8c201ada404dac803a6d00d4d200e99403530bea1620192c00161a402c30807d6b7dcace0271ac04e35009c677d68cc01f17c03e2f009c5b0138ae01f14c03e29009b6b0136d4026d9df49b3007b5f0076bc026d6c025ad009b570096ac00ed4c01da9006b4f00d69c01ad3403535803a670074be01a96c01d2b803a4f00d49601a92401d23806a4300d48200e8fc01d1e806a3b00d47200e8dc01d1a806a330094620461ad3503501186601f0b601e14c04c258098430130760160e404c1980583100705601a08df113a009a4c78a250016100064b0004d7c007ae000edf0025b83e627c0252e0f104a002c38009a5c00d49001a901e1894007d7000d6e001a9e0035383e0264013498f084a0035b23dc04000dac00271e1f1234008b7c7c26e0f80d9006c323db040 15 32767 6 63 11 2047 23 8388607
def cc_39_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x9aad2055df8bb817604eb05d6039c466b49ebd0ac97682c8850248e489e0108c2004362860306960d001a002c2050200280000000000000000000000 0x2f5a805eb3004c5d0078a202eda805db3003b5d00d6b200ed54035a8804b4e00968400e9740252c803a550094a20129280252300b86a0170cc01616402c28803b5d0096b4012d5801daa807a6a0174cc00e97801d2e809a4e00f49402291803d21004a3e00947a01e4a80849400586a0170cc0160a402c12805821017cf40139d803ebd004d76009adc0135b405e3d00bc760098dc01f1b40262f004c590098a401f14403e28003b6d0096d200ed94035b0803b5d0096b4012d5801daa807a7a0174ec0129b803d36c1e26c0074bc00e97404d27007a4a01148c01e9080251f004a3d00f254ed84a005c3d00b8760090dc0121a40243100586183a0c001216403c2880582900b04203a0e00949400e8280252a002f16805e2b00b85a0170ac02f16c05e2b804b5b0096ae00ed3c01da180ba5b0174af06c93e0d125c192478304860128fc0251d804a3700946705c50805c2d80b85a0170ac03a12c0742180483b00906603a0ac07411803d6b007ace0131ac02633803c5f0078bc01317405db580bb670076be00ed6c01dab803b5300969e012d2c025a3804b4300d4d601e9a803d3380ba660074be00e97803d2ec1625c00749e00e93801d26807a3f00d47601e8dc0351980395200f25402e1ac05c3500b8660070bc00e16c01c2980385200909601210c0741d80e83300f05601a08c03da7807b4b00f68e01ed0c01d27806a4b00748e00e8fc0351d803a3700d46601e50c0649f80c93b01926e0324cc0349180784b00f0860360ec06c1980382b00d04603206c06409807c5f00f8b601f15c03e29803b5f00d6b601ad6801dab807b5600769e01ad2c01da3806b4300d4ca01a97c03d2f006a5d00d49e02693803525806a4a00d48e02291803521806a4200d47e01a8f80351e80692a82825001e16c03c2980d84b01b08600e0ec0341980682b00b05201a08c02c10806a687ea498022911e7094006c7400f8d801ad2004d2e3e125400d49004a521e689400584800dce001f5c0035b8006a7800d4e0fd0931f012200ba3c79825001b9f801ebc807d698248fafdd1e5f2a3ac114718208ca012de4035b4803b5d00d6b401ed5801daa806a6900d4d000e97801d2ebf224e00d494f7c91803521006a3e00d47a02e8f0034953cb12800b0f20161c406c3200d82900d0420275f0036b440d3780116e9008d90f203240935481a8f80271c0045ba3f33643c60c8022db2041b01e2054013cf8f895f005e3e003c700116d901cd8001d3e006a700252e102c1c0f082a40936c8100c003615004e3c4074748028c8022df0035b2007b5c00d47004a4e0ef832406038 15 32767 6 63 11 2047 23 8388607
def cc_39_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4c5460e317440888010335f44bd457a80f309d643a817404df25b6235076a00c73582330015e86bb097602e03559aaa0528b16ba2d00426056b802b 0x139f8026b4c4147d0098f20131d620238807c5d0098aa00edf4025bc803b750076ba012d68025ab003b550094fc01e9f40953e003a5e0074bafb893803d2500aa4600f4840128f80251e80497287e2e001e4a9de09400487900b0e20160a402c10809a4c7a62500161021baba80bd6a017acd0dd1d403e37004c6a0098cc01f18801db680bb6a0176cc00ed9401da6806b4900768a01ad0401d37003a6d0134bcfe497404d2e008a5a0114acf909540552a009a5201349cfdc93404d2600aa4a00d49201a9200552343d24501548802690803520806a4001747c02e8f5e90953bb12800b09201610402c1480582100faf90d8df2199b8008a780114e90109900452242b1700096bc00ed7401daa804b520094ad0e895404525008a4600947c0128f5e889500582900b0420135f21a9be43237000f4f00229d201932003a540114890a85c004d2e008a5401349802a911dd094003a4401146801b9f21b23e4354700114f00229d20012a008a340252e00128d001d2a008a34866af90c95c001dbe006a780114e8ffc99004522008a348522e001b9f004eb64281700252c00135f001eb8003b7c0096e00229d0094b83d01280098da00f1a402632803c6100d6d200e9b402534803a650094c30b8588064b000586900b0c2f989f004d32009a4c84e2e004a4a002c140189240074a80229100c492008a3403124802699006494005828856af90a95c0095be4293708504f80229e00453a4272707fc4c8fb0930045220129280312480324b001dae80bb5a0176ac00ed5401d2f003a5d01349c02292804523009a4201747c02e8f40949681292a0192520324a21289301292503124803248402c1480582186ecfd0ed5f8026bec3957c00faf20135d61c2b9007d7100fae10dd1a405e2d00bc568686fc00edf401dbe006b790076eb0c4dc8035b8806b700076ba02ed6805dab003b558604fd0bc9f61693e008a7a00d4f201a9e00453b3e52750114e90b09c803538806a708204caff499001d2f003a5d01349cfe0935f5926008a4a01148cf8c91404522009a4201747c02e8f6130b942417079e254ee04a002c3c80587100b05201608405e3500bc660098bc01314805db500bb660076bc012d5801da7006b4a00d68c00ed080252d004a5600747a0128e401d1a804a318442740324e005c3500b86600b0720160c403e2e804c550076ba012d68025ab003b5500f4d402e99801d2f003a5d01349c01e92804523007a4200947c0128f403c9500c92901925002e1a805c3300582900b04202f5e805ebb004d6e00fada013594026b1004c7a0178ec01319802632807c5e0098ba00edb4025b5004b660076ca00ed34035a4803b4500968201e9e805d3b003a6e0074da02697803d2d008a5600f4a401291803d22c2124400947c0128f4024a542014800f254edc4a005c3d00b87600b09201210402c14805821 15 32767 6 63 11 2047 23 8388607
def cc_39_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x8fc089d87df078566d2d63675e545e405858519b4c16455b3be637d037c033522cda27d427c027c02742274026052600260025431f9717df093b074704ca0013 0x131680262b00bb6a0176cc00ed68025a9003b4e00969400ed1801da100ba6a0074cc00e97802529003a3d00747200e8d401d18c5e13201926002e1a805c3300583900b06202f9e801f3b007d7a009aec00f5b8026b6807c7a0178ec00f1b803e36c5d46c0098bc01f174045b6803b690076ca026d84025ad004b590096ac01ed44025a3004b450174f400e9d801d37003a6d0074bc00e96402529003a5100749a00e92401d22803a410072c515458003ca50129480170f402e1d801c370038690070c40161862703000584900b08202f1a805e33003c5a0098a4012d68025ab003b4d00769200ed14025a080ba6a0074cc00e97802529003a4d00749200e91401d2080b86a0170cc01612402c2080be7a007cec00f5b8026b6808c6d0078d200f19404e30807c5d0098b40131580262a804c5400f6f402edd801db7007b6d8b66d8012d7803dae804b4e00969a02e9e801d3b003a6e0074da00e97801d2c804a520074a200e8f401d1c803a3500746200e58a2a0b000b87a0170ec00e1b801c3480386200b0c313418002c1c8058310078be00f1780362e803b5f0156ba00ed6c01dab803b550076a602ed3c025a5804b4701768600e99401d2f803a5e0254ba02e93c03d27004a4b00d48601e9080951f806a3b02546e01a8cc01ca945315002525400e17801c2d8038530070a401212c05c2180e83b01d0660360ac03411c574650098b401315a2b9b2807b5e0096b4012d5803da9003a3d00747200e8d401d1881294d02528a04a4f40649c8129350192620160e402c18c5756e0098da01f1a402632807c618ae6b2012d28025a3003a6d0074d200e99401d3082096e0252da05a5b0064b48129650252c4032584064b001293d02526a0161a402c30807d6a009acc01f1a805e33004c5e00f8ba012d68025ac804b5600f6a2012d18025a280ba6a0074cc00e96401d28803a4d00749200e91401d2080794a01929203252005c3500b86600b09201610403e2e804c5a0098ac0131540262a007b6a0176cc012d7803dae804b4e00969a02e9a801d33003a3d00747200e8d401d1880c9390170d402e19802c1c80583101769e012d2c025a380bb430074aa02e93c02525806a4302547e01a8ec0951b806a3300929604a4fc0649d8129370192660324ac0949500484b01708603a0ec0741980d82b00d04603a06c0640980bc5b0098af160d6e2b1abc5534f009696012d1e2a1a1803a5b8a64b400e95c01d2b003a4f00749600e90c01d1f803a3b00746e00e8cc064ad81295700929605a4fc0649d81693701926600e4ac0742da6e05a3cc0ac01212c0742180e83b01d06600e0ac01c1180e81b0190271411940262d004c568a06ca01ed78025ad004b5600f6a400e8f401d1c803a350074620160f402c1c80583500b0631415b802636807c690098ca01f186281ac804b4a00968c00e9b401d34803a650074c204a588084b000586d00b0d201619402c30807d6a009acc01f1a805e33004c5e00f8ba012d68025ac804b5600f6a2012d18025a2803a590074a200e93401d24803a4500748201e528084a400586a0170cc01215402c2480584500b08201f1740262d004c560098aa01315003db500bb660096bc01ed74025a7004b4d00747a00e8e401d1a803a3100b0d402e19802c1c80583500b06312c9500841444946c0096d911c94001cb601086088e6c911893002522005c5e0096be012d5c05da9c4c25f8944b712095e2292980ba3f0094760128dc05d1980395f0072ae00e54c01c9f80393b00726600e4bc01c9580392700724604a14805e2d804c578a26b713cd5e271a7804b4b00968f134d0c01d2d803a5700749e00e92c01d21803a3f00747600e8dc01d1980585b00b0b401615e2202b00484b00908e01610c02c1f80583b00b06e0160cc01c1580382700704600f5ae34ab5003d67007acc02f1ac02633803c5f0078bcf55176339b5c623670076bf184d7401dad803b590076ae00ed5401da9c5f3518b869e012d2c025a3c5a3430074d71649a801d33803a660074be00e97801d2e803a4f00749c00e92c01d24803a4382a48400e90401d1f803a3b00746e00e8cc01ca945215001d0d69b01a8f283300385e0070b600e16401c2980385200b0a310c1400242580e84301d07603a0cc01c158038230114f801a9e00953a006a707e0498022911df094004d6400d69000ed1004d2e00aa5401349801a92005522006a4077a25001f1740262a803b5d0096b4012d5801daa803a5e0074bafbc93803d2500aa4600f4840128f80251e80792a0192520324a002c14805821 16 65535 6 63 11 2047 23 8388607
def cc_39_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xd499cb26c224b72cb700b292a479a383a2c3a2c09dd4926e882978fd770773cd7381704d67e25bb14e3644283fd1342f33042e142e002d04216f12bb0e510039 0x12d3c025a5804b4700968600e93c01d23804a4300747e01a8ec01d1b806a330092960324fc0649d80c93701926601a48c0242580484301b0760360cc01c1580682301903603204c0262f804c5b0098ae01314c01daf803b570096a600ed3c035a5803b4700d6860129940252b804a560094aa01293c04d27004a4b00949401291c04523004a430094840128fc0351f004a3d0092551f84a00242d80485301b09603610c01c1d8068330090560160a402411804821009adc00f19c01e32804c550176de022db405db5809b690176ce022d9405db1809b6101769e012d2c025a380bb4300d4d601a9a40352c803a4f00748e01a90c01d1f806a3b00746e01a8cc05c358058690170c60161840242580b8432a00764b00cc01c15806823009ad401359805e3d00bc760098dc00f1a801e33004c620098bc013174035bd00bb760096dc00edb401db2804b6200d6b201ad4401da6806b4900768a01ad040253d00ba760074cc00e9940252d004a590094b11dc95802529004a510094a11dc91802522808a4400d47c0128f405c3d00b87600b09201610406c14804821013adc0131b403e34804c6500f8c2012da404dac804b4a00968c00e9b403534803a6500d4c200e9563d0b100c96000b0d201618405eb5804d670138d602719c04e2f804c5b0098b401315c0262b009c530136d6026da804db3c793660136be01ed7801dad803b5a0096ae00ed5804da9807b5200969e012d38025a6806a6b0074ce00e97c01d2b806a5300749e01a92c03524803a4700d48601a90401d1f803a3d00d47601a8e401d1b803a3500d46601a8c408c35a7206a0230cc01216c08c2980984b0130860260ec02c1c80983300b06200e0ac03411804c5c0096991d45423a92e004a4800948001ada805db3004b5e0076ba00ed54025a9004a6a0174cc00e95801d2ac7524e0094940129080351f004a3d01925202e1a805c3300d82900904202f5e805ebb004d6e007ad400f598026b1004c6a0098cc0131780262e806b7a0176ec012db801db6803b650096c400ed74035ac803b5500d6a201ad24035a0804a7a0174ec00e99801d32c7725e0094ba0269723b927004a4a00949201292002521004a4100948001a8f80251ec761528e82a002e1e805c3b00585900b0a20360a40241080ac5b0098ae022d6c045ab808b4f009696012d1c045a1806a5b0154b400e95c0552b003a4f00748e01a90c01d1f806a3b00746e01a8cc054ad80a95701929e01252c024a380c94300927601a4bc01c9580392700d24602a16c0542d00a85600909604210c0441d80883300705601a08c0640d80c813015ad601359c0463580ac6a0118ce0231980462f807c5e0098b600f16801e2b803c560118a601f148045b5808b670116be012d6c025ad004b570096ac022d4c025a7804b4e00969a01a9ac05535003a670154cc00e97c01d2b806a5300749e00e93403525806a4900748e00e91403521806a4100747e01a8ec0351c803a3700d46601a8c4044a14721400150d602a1a80543300485b3320a602212c02c2480884300b0820220ec0441980382b00d0460269700452a009a4c00d49002a91003520012928009af801f5c001dbe006b707cc4f801a9e00453a006a708dc4c80269300452201297002525001b580036b7003c6900f8b2022db404db4808b650136c31b8d5401d2c803a4600b0d201618406c2a007c5b0098ae04ad6c095ab807b4f009696012d1c03da1803a5b0074ae00e93c01d23803a3f00747600e8dc01d1980c95b0192ae00e50c0649f80c93b01926e0324cc06c2d81085a01b0ac01212c03c2180d83b01b06600e0ac01c1180c81b01902601f5ac026b3c7046b8de8ce01f17c0262d804c5700f8a600edac01db3803b5f0076ba00ed5c01dab003b5500769e00ed2c01da3803b4300d4d601a9a803533c6d2660074be00e97801d2e806a4f01349c01a92c03525006a4701148c01a90c0352100692a8d82500361ad3883500d8660090b601e14c06c2580d84300707600e0cc0341580582900d04601608405eb5804d6791e8d721519e41a2f804c5b0098af20914c035b5c8136a0076cf200d9801dafc7f35e0076ba00ed5c01daa806b537a86a400ed3c035a5803b4700d6860129ae3e93500ba678f84cc00e95c01d2b003a558f649f1e093802525b8224a8e648f1c491802521aee24200d47f1ac8f9ea11eaae06b4e00d47b81980242d99705329e0964a410c01c1d80683301b0560160a402411805821009aca00f1940262d804c5a8d06d202ed7c025ad804b570176a602ed3c045a680bb4b01369202ed1c045a280bb4301368200e99401d2f803a5b0074a600e93c01d26803a3f00747600e8dc01d1980485b0170a602e13805c2580584901708602e10802c2080584001d07603a0cc01c158038230098d40131980462e80bc5a0178ac023154025b5004b660116ba00ed6801dab003b550076a800e8f401d1a80b85e0170a400f9e63433c003d6e017adb18d1d404636803c690078ca0271840262d004c568c66ea00edb8055b680ab6c0076d400eda401db4003b660076ca00ed9001db1009b610136c001ed78025ad004b5600f6a400e9b801d36803a5e0074b202e94801d28803a3d00747200e8d401d188039628b02c000e1b801c3480386200b0c314418002c1c8058318c8cf800f1f0094b801294000f8bc0131680262b007c528c86d2012d68025ab003b490074bc00e96405d29003a5100749a00e92401d22803a4102528403250002c24805841011cf11919c22b8b04500608c6cfc00f5f801ebe803d7c011af400f5e4046bc003d76007aea00f5d2332b9003d718caae00131f403e3c804c7500f8e200f17805e2ec633690116ba00ed6401daa809b51009694012d1801d3e803a790074ea00e9c401d2f003a5d00749c00e92405d21003a410252e404a5c001ca945615000b0f20161c401c2f0038590070a40161462782800ad6b009ace0231ac04635008c670158cc02317c03e2f004c5b0098b401315c0262b008c5300f8a4022dac045b3808b5f0096b6012d68025ab804b560116a600ed1c01da3003b450074d602a9a801d33803a660074be00e96c01d29803a4f00749a00e92c01d24803a4700748a00e90c01d20803a3f00747a00e8ec01d1b803a3500746602a1ac0543500a8660090b603a14c044258058490110860161040441d80883300705600e08c04eb7004c6d00f8d201319403e30803b690136b2012d28025a3003a6d0074d200e99401d308129620192c00161a402c3080bd6b009ace0271ac04e33809c5f0098b60131680262b804c560138a6026dac04db5009b678c06cc026d7c03daf004b5b0096b4012d5c025ab009b5300f6a400ed3c01da7003b4d0074d600e99c01d2f803a5b0074a600e93c01d26803a4b00748e00e91401d21803a3f00747a00e8ec01d1c803a3700746a00e8cc01d1880e86b4de0d40461980242d80e85301309602610c04c1d8058390130660160c401c15803823 16 65535 6 63 11 2047 23 8388607
def cc_39_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xbf05bc8ab032a5e99aad9a809a41978b940e93c1904e86a776ff67bd5ab450a84f844ccb4cc04c42488f4880488047064292372e31d526ad1ca813650ae2002b 0x3c780118e8022d1001d3e01297000d8bc00f17401da6808b450094b401295801d23006a4500b09200e1064fb3f004d7d00faf20135d403eb8ca147e0078fb2811f001e3d003c790078f00231d801e3a808c740078e400f1c401e3846f45e0078bb27cda405dad00bb5600769a00ed2804da4c9634800768c022d14045a2003b410074fc00e9f401d3e003a790074eb2789c801d38c9d2700174b400e96401d2b003a5100748c00e914094b901297000b0f20161c402c24803841007af402f5d8026b7003d6d0178f402f1d802637007c6d0098ca01318801e2e809c590118aa00f144025bd00bb760096cc012d9401dab004b5583c6a801ed38025a6804a6a0074d200e99801d30803a560074aa00e8f401d1c803a350074620124e80949c00b87a0170ec01616401c2880583900906202f9e80273b007d7a009aec0135b8026b6803c7a0178ec0131b801e36c2146c0098bc00f17405dbd00bb760096dc01edb4025af004b590096a401ed4403da8003b4d013692022d1401da0803a6d0074d200e99401d30804a5a0074b200e95801d28803a4600748a02e1e805c3b00486e0090d201218802c3080e86000b09200e104064b049947c0138e1260df0025bc004b740136e1254d9003dae004b540252e004a4e004eb7007c6900f8c204adb804db6804b4a00968c00e9b401d328129620252c00264e802c3480586100dac00275b802636807c690098ca01f1864aa2a803b690136b200e9b401d34803a650074c20161a402c30807c5b0258ae026d6c04dab807b4f013696026d1c03da1803a5b0074ae00e92c01d23803a4300747e00e8ec01d1b803a330192b603255c03ca780c94b01928e01e50c01c9980392f00725600e49c01c9180e85b0210b4046158074258078430130760260cc01c1580382301903603204c03eb5c975670138d60271a804e33c9646600f8be01f17804e2d809c5700f8a601f14804db5809b6a0136cf250d9803daf807b5e0136b6012d6804dab804b5600f6a601ad4801da7803b4e00769a00e9ac01d33803a5b0074ae00e94c01d27803a4d00749600e91c01d22803a4300747e00e8f401d1d803a3900746e00e8d401d19803a3101327524c4e007435a7406a0230cc03a16c03c2980984b01d09202610c04c2080983b00b0720260cc02c1880382b0070460235ac056b5008d67011acc01f1ac05633808c5f0098ba01f16c0362c808c570098aa01f14c03e28808b6b0156d4022d9c045b3003b5f0076bc00ed7403da7807b4e011696022d1c03da1807b420074d600e99c01d2f803a5d0074b600e96401d2b803a550074a600e94401d25803a4700748600e8fc01d1e803a3b00746e00e8d401d1980a86b0150d402a1980442d8058590110a6016144074258078430110760220e40441980e83100705600e08c03eb5ca55670078d600f1a801e33ca34660078bf1ad17801e2eca236b9386ce01ed7e4d9adc9a35700f6a600ed3c01da6803b4b92469200ed1e489a2803b4300768200e9ac01d33803a5b8fe4b400e96401d2b803a560074a600e94401d23803a4600748a00e8fc01d1d803a3700746603a1ad398351ef06601d0b601e14c01c2580584900708600e1040741d80e83300705600e08e462ba804d6a009acd2311d403e37004c6a0098cc01f18805db7003b6d0076ca02ed8801da6806b4900768a01ad0401d33003a650134bc0229680452b009a5201349c02e93404d2600aa4a0094920129200552300ba4501548802690802520804a408e047c02e8f402c2480584100b052016084026be008a780114e92245c00262d003b5d0076aa01e95805d2a808a4a01148c01e8f803d1e80582900b0420139f2440b8003c6d00f8d200f19403e30804b69009694012d1801d36806a690074ca01a98405d2700ba4200b0d201618405ebe4895709104f80229e00453a00ba700176bc00ed7401daa80bb520074ac00e95404d27008a4a01148c0269080951f00ba3d01725a0324a40949280b92100b0520160864633f00bd7e009afa0135f003ebc804d7591cae401f5c646ab848c4690098b401315801dbe806b790076ea01adc405daf003b5d0076aa02ed4a4593f00ba7d9144f80229e80253c804a780114ec02e9d40453a00ba720094e20129c001d2b003a5501349c02292804523009a428de47c02e8f6438b948617000b0f20161c402c148058210176d402ed98025af003b5d0076aa012d480253500ba660074ac00e95404d27004a4a01148c01290803d1f004a3d01925202e1a805c3300582900904201f9e80273b007d7a017aec0135b803eb6804c6a0098d201319803e30804c560098aa02ede805dbb004b6e0076da00ed94025b1003b5d00d6b200ed54035a8804a7a0174ec00e99801d32807a560094ab16c95004d27004a4a01148c01290803d1f004a3d00f2b521056005c3d00b8760090d201e18402c2c80585100b05201208403eb6804d6a009acc013594026b2007c7a0178ec0131b803e36804c5e0098ba02ede805dbb004b6e0076da00ed94025b1003b4d00d69200ed14035a0804a7a0174ec00e99801d32809a5e0094b402295802529007a4600948b17491003d1f004a3d0170f402e1d802c2480584100b05201208405e2f804c5b0098ae02f14c035b2803b570076ac00ed54035a7804b4b00d69401ad1c055a3004b430074ca01a97c03d2f006a5d0094ae01a95403529806a5200d49e01a92c03523806a4300d47601a8e80349500485b0170a603612c06c2180683b00906601a0ac03411803d6e0078d600f1a401e33803c6300f8c200edbc01db5803b670076c602ed3c025a5804b4701768600e9bc01d3700ba6d00748e00e91801d2280ba3f00947602a8e805d1b80aa3600946600e1ac01c3180484b01708603a0ec0741980b82b0090460135ac026b3803c6b0078d400f19c05e33003c5f0098bc00f17405db580bb670096be012d6c025ab804b5300769e00ed2c01da3803b430094d601299c01d2b803a560074aa00e91c01d23004a4582c4880128fc0251d804a3700946602e1ac05c3500b8660090b601214c01c2580384301d07603a0cc02415804823 16 65535 6 63 11 2047 23 8388607
def cc_39_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0b58102fe15e46b7176e02d22d7caa91b5202a20d401a705336e6604c4298812f0a503c70c71f2b7b15a529c64f127e80cac8f6808d80f080468002 0xf5b801e37004c6d0098d800f1a401e32803c620158c33051825e1b6803b690076ca01ed865c1aacb635401569d2fcd3401d2c804a4a00748d2bc8e801d1b00386900b0c202a13805421003c5c97a8a000f5b003eb0003c6c0098c12f115001db2003c5d0078b200f15403e28803b5d0076b200ed54025a8803a5900b0b201614403eb04b94500076b12b88e001d1a007e7000fac00271825c22a003b6800f6c002ad7005da64ad23800746800f17803e29003b4e00769200ed08055a0803a5e96a4a40128e801d1b4b315201507c02a0ca5a9a2007c5000fac12ccd1001eb7003d6900fac400f584036b0003c5e0078b200f14803e28803b5e0076b200ed4804da880ab4d01769402ed18055a2cb63440074dc00e9a65a131003a6101749400e9180551d003a369642c52c1182571aa006d6095c68801f5c004e384af4540076f001edc2569b2003a34007adc00f1a403e30803b690136c200e9b803536806a5900749400e91801d1d003a36007cfc00f5f8026becc557c007af200f5d401eb9007d7100fae000f1f80463ecc347c0078f200f1d401e39009c710138e002b17405e2d00bc560158ab2f915001dbf4bb37d9746f800ede801dbc803b780076ec00edd401dba003b7200f6e201edc25b9b2cb13640156bc02ad7405da700bb4d0074d202e96801d2b00aa4a00748c00e8f65611d003a3995647000e8d801d1a803a3400746200e1e402c3880583900b06200f5b801e37cda46d0078d600f1a401e33803c650078c736118401db7cd736d0076d600eda401db3803b650076c7354d86689a7cca34b98e68f2a8d0c01d2c803a4f00749720092801d23803a4600748600e8fc01d1db8b23a00746e00e8d801d1980386b0070d200e18c02c3080e84b01d08603a0ec0741980382b0070460131a4045ae809b590116aa026d4401d2c804a4a00748c01616402c28808c7c0078f12611d001e3849934801168801319004e2c00ac540076b8026d60055aa003b5000d47000e8d00273f004d690098fc00f1f65423e004c5e0078bb29cdf4025bc804b7594c6e201ed74025aa803b4d92e69202ad1401da0803a790074ea00e9c40252d003a590074ac00e94401d23003a450092e404a5c00243c80587100b09200e10403da780bb4b01768e01ed0c01d25803a4700748600e8fc01d1d803a3700746601e53c0649f80c93b01926e0324cc01c9380b84b00f08603a0ec0741980382b00704603206c06409803d6e00f8d601b1a403e2c812b6f0116da04adac04db4812b670116ca04ad8c04db0807b4f01769602ed1c03da1803a670074ca00e95401d2580ba4a00748e00e91801d21803a3f00747600e8dc01d198129629482c003a1ac02c3480e86300b0c202e12c03c2180e83b01d06600e0ac01c11c7056e007adb27d1d405e3500bc660078ba00f16804e2c809c580078ac0231540562a003c5193e6ea01edb8025b5004b6600f6c400ed7801dae803b5c0076b4026d6404dac003b560156aa02ad5001da9003b510076a002e9a801d34803a660074c200e95801d2a803a3d00747200e8d401d188058590070a20160e402c18803d7c0252e00131740362c804c5500d8a200ed6401d2e803a590074aa00e94401d24803a4100b0b201614404e2c008c54 15 32767 6 63 11 2047 23 8388607
def cc_39_38 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e8599d392dc876e7d68765c6b2d61285a1c4eed4b0f478e444d377433ce300f30002f822c8c294d1c741c01161809b20941060d05c1028d0280008800800002 0x2b164055a74df34d01509c02a1080562e80bc5a0178ac02b1566f22a00ab5e0156ba02ed3805da6803a3d00d47200e8d40351881b93d01927206e4d40649880583900b063390d3e711a5ce03479ba68600e93c03525803a4700d48600e8fc0351d803a3700d46606e53c064a581b94701928606e4fc0649d81b93701926604212c0842181083b02106600e0ac0341181081b01902741117e8122dcff4579e08a600ed9401daf806b5b9026b400ed5e2c9ab006b5300769e01ad2dc61a5003b476c268c01ad0c01d32812a5f9de4bc01a96e3e92d012a579dc4ac01a94e09929012a4f9da49c01a92dc4125012a479d848c01a90d8d9214e512a9b82506f816ccd02995104b25a08600e0ec0341980d82b00b05201a08c02c10803c570078ac00f154025af804b5d0096b6026d64025ab808b550096a6012d44025a7804b4b009692012d1c025a1cc53410074b600e96401d27803a4d00748e00e91401d21803a3f00747600e8dc01d1980485b00b0b201214c0242880484b00909201210c0742080e83b01d06600e0ac01c11807b4f00f69601ed1c03da1803a4f00749600e91c01d1f803a3b00746e00e8cc01ca180c93f0192760324dc0649980392f00725600e49c01c9180784b00f08603a0ec0741980382b00704603206c06409803c5f0078bc00f17403daf807b5b9a06b201ed5c03da9807b5100f69e01ed3403da5809b4900f68e022d1403da1807b410074be00e97401d2d807a5a0074ae00e95801d2a803a4b00f49400e92401d1f803a3b00746e00e8cc03ca54d914800f0b603a16403c2980785100f09601612403c2180584101d07603a0cc01c158038230118be0131740462d807c590118ae01315404629807c510076ae00ed5801daa808b4f01169c022d2c045a3808b4398668400e96c01d2c803a4f00749600e91c01d21803a3f00747a00e8dc01d1a803a330110b60161640442980585101d09603a10c0441d80883901106603a0c401c1580382301369e026d2c04da3809b4300749e00e92c01d23803a4300747e00e8ec01d1b80c94f01929603251c064a180393300725e00e4ac01c9380392301d09603a10c04c1d80983300705600e08c0640d80c8130138bf34d17804e2d809c570138a602714804daf807b5e0136b6012d6804dab804b560136a601ed4801da7803b4e00769a00e97c01d2d803a570074a600e93c01d26803a4b01349400e91c01d23003a450074760268e801d1c80993a9ac27003a16c0742980984b01d09202610c04c2080983b00b0720260cc02c1880382b00704600f17401e2c803c5500f8a2012d7401dac803b550076a202ad24055a0803a5901147400e8d802c2c8058510138bc027174025ad004b5601568c026d1401d26803a4501147402a528094a400993a00b09201610401eb7003c6900f8c2022db401db2803a6e00d4da00e92801d23004a3a00746c00e1a402c30803e7e009afa00f5e401eba807d710078fc02b1f66a23e003c7a0078f200f1e001e3b003c750078e800f1c803e38807c709988bc02b17401dbf008b7d0116f800ede401dba803b720136e334cdc005dad00ab590156ac02ad44055a300ab450074d202e96801d2b003a4d01549400e92669124003a4600748a00e91001d20808a3a00746c02a528094a400387900b0e201612402c20807c5d0118aa01ed5805daa807b4e00f69a01296801d1e803a3500f2b402e4e80949c00583900b06201317401e2c803c550078a200ed7401dac803b5500f6a202ed3805da1003a5900949400e91802c2c80585100dac002ad10026be007d700118f80271c00562a4ce37c0076f000edd003db84cd36400d47000e8d001eb7004c6d0078ca00eda404db0803a6e00d4da01292801d23003a3a00746c00e1a402c30803e7e007afc0135f4026be003d79007aea00f5c803eb8cd05700118fa00f1e401e3a809c710178bc02b1740562a80bc520076fc02edf6679be003b7a0076f200ede001dbb003b750076e800edc8025b8804b700156ac02ad56661a700bb4d0074d201296801d2b00aa4a00748c00e8f405d1d003a3999647000e8d801d1a803a3400746202e4e80949c00387900b0e20160e402c18cc23500078bc01316801e2b003c520156bc02ad6405da900ab519826a001ed3401da4803b4500768200e9a40252d003a5600949400e9240451d003a3699229403252002c24805841007cfc00f5f8026be804d7c007af400f5e401ebc003d76007aea00f5d001eb900ad71990ae00131f401e3c803c7500f8e202b17805e2e808b7d0076f200edd404db880ab5e0156ba02ad38055a480bb420156832f8d0001d34803a5d0094b400e9640552c003a560074aa00e95001d28804a4a00748c0228e801d1b00387900b0e202a17802c2c80a85200b0a203a1400262e004c5e0098ba0131700462a804c520096ad318d54025a7004b4d00747a00e8d402c1c8058310098b80231780262e804c5c0098aa023148045ab4c435501169c022d3401d1e803a3500b0720160c65c9aacbd34d00768a00e964025254b023a00746d30852a602364bd460 16 65535 6 63 11 2047 23 8388607
def cc_39_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xcb037f5efe05ec4bd037a02f20dd05b9837302e40dbc3b7036b0e758c4e7764ec59d3d3a58847108d05084a1003e8e47d862b0c010d2c180800c0000 0x137c4a0056b480ac5e9fc8ba00ed94025ad004b569f86953e8d1801d3280aa5e0094b401295805529007a4e9ec4953c891803d214e712a9bc25002a1780542900582900b0433f159001da2007a4c00d4813e45027ca2a4fa56400d69801e8f003d184f81409ea2513d51527b2b2012a449e8250016102792b2006b4c00b08002b5b405eb500bd66015acb3f55900563700ac6d0178bc02f17401dba80bb6a0176cc02ad68055ab003b4d9f669401ad24035a44f734600768a00ed10035a0803a7500f4dc0129a802533007a620134bc0229680452b009a5200f49c04a93403d264f324a00d49201a92278923012a4502548801e90803520806a409cc2553744a002c2480584100b0520160840362f806c5e00d8ba01ed7c03dad807b5700f6a601ed3c03da6807b4b01369201ed1c045a2807b4300f68201a96c03d2d006a590074ae01e95803529806a5100748e01e91801d22803a3f00d47600e8dc0351980785b00f0a601e12c02c2480784300b08203e0ec07c1980382b00d04601317c0262f004c5d0096be022d74025ad804b590096ae012d54025a9809b5100969e012d2c025a3804b430074be00e97401d27804a4b00949201290c03520803a3f00d47600e8dc0351980485e0090b60121640242980485200b0a2016140024258048432a40764b80cc01c158068230138be02716c04e2b809c530136be01ed7804dad804b5a0136ae012d5804da9807b5200d69e01ad38035a6803a5f00d4b600e95c03529806a4b01349401a92401d23809a4600d48601a90401d1b809a3600746a04616c08c2980984b0130860260ec02c1c80983300b06200e0ac03411808c5f00f8bc02316c0262d008c570098ac02314c03e29008b5f0116b6022d5c045a9806b4f00d69c01ad3401d2f806a5b0074ae01a94c01d27803a4d00747e01a8ec0351c806a3300d4626fc16ccd82980884e0110960161240442180884200b0820161000441d80883300705601a08c035ac003b540154b801a9600952a006a500252b006e550035a4003b4401749801a92009522006a4002529006e51001d2a4e96789ce8a001ada001db2012a6c00d4d002a990035300198609ceac801ad2001da2012a4c00d49004a910035204eb45f9d48b73a115e73229803b650076be01ad6c035ad003b570256ac01ad4c01da7806b4b00d69400ed1c095a3006b430074ca01a97c0952f006a5b00d4b401a95c0952b006a5300d4a401a93c09527006a4b00d49401a91c09523006a4300d48404a57c094ad8129570252a604a53c094a581294702528603616c06c2980d84b01b08600e0ec0341980682b01b05201a08c0341080d81b01b02738d1780562e80bb5a0156b202ad58055a880ab4601568a00e93403524803a4500d48202a534054a500c94901929002a5180dca281b94401528201612402c2080ac540178bc02b1740562a80bc520156ac02ad56719a700bb4d00747a01a8e401d1a806a3101727a02e4e80649c80c93801726c06e4d40dc9a00b93100b0720160c40542700a842015ad33855a00562f00bc5d0156bc02ad74055a700ab4901768402ad066f1a0003a5d00d4b200e9540352881b95d0152b202a554064a880a85e00b0b202a14802c28810850 15 32767 6 63 11 2047 23 8388607
def cc_39_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xca0590131826300c583890b004e000c0018002e475c41b6895856b005600a6974d029a05244a48148068e0cd138164cdd537924c830e44c546cb0036 0x28da32005830a3cac94691d0035a4005830a366b000e9528989850d030a368a800e9928601851c45400d6f1468da001d3e5192700074c804a5c28909850b03000f6b544cd5a8b9a7007b4d9f24b400e95801d2751624200747200e8c53e02d00f85601f09d45410801d225133440074a80725b0064b0007c5d00f8b401f15804e2ad1445400f6d5448d9803daf007b5d01369c01ed367c135003a6600747a00e8e401d1880c9394f60d403e1980741c80783100f6b5434d5a881a7007b4d00747200e8c402c2d509056a1e09c01610802c1ad0d3440074d9430980084b050a350a1268801f17403e2d007c560138ab43915003db550b36600f6bc01ed7404da7007b4d00747a00e8e401d1880586aa100cc0160e402c1a80583100fada01f5a803eb3009d65a3eac94751e801e3b003c6e0098d400f19803e31003c5e0118b400f15804e29007b7aa306ec01edb803db6809b5e00f6ba00ed3803da6806b4c9ee4f400e9d801d37007a620074bc02694801d27003a4d00747c00e8f401d1e003a3900f46400e8c403d18003942a222809e01e807c3b00384e00709200e10802c20d0704001d07201e0c403eb5dcc5670138d772519c03e2fd4745d0138b750d16ae122bdb7456b588ab5e115003db5d7636aadc6cf528d9803dafd4835ea8e6ba026d3ea29a754334d9e04d72a899c03d2fc8225b8b44ae01e94c04d27b8d24b6c448e02690c03d1f803a3da5e4774988e68311b803a3500f466b588c557835a7506a3e00cc03e16c03c2981184b01308603e0ec02c1c80783300b0623280ac34011d0356e015ada02f1a80563480ac660158c202b1580562a803b750176d402ed9801dae80ab5a00d6b201ad60055ab003b550076a801ad44045a5008b460074ea01e9b802535004a6600f4c401e9780552e807a5c0154b401a9640352c00aa560254aa04a95003d29006a5100d4a002693804525008a4601348402a568094ac4eb12a9c825001616402c2880582900b04202b590035a4003b4400f49801a92009522006a409c625002f5b8056b680ad65017ac402b19805632d0345e0178ba00edd4025b5004b660156b402ad5801da680bb4a00d69201ad2005da3003b4500768801ad0401d3a807a6e0094d401299803d31009a5e0114b402295804d29004a4e01749a01293005d25006a4900d49002e91809522812a4400948401a9040252000b94a0252913a84aa7109400584900b0820160a402c10804b6a0096cc00ed74055ad00ab560076aa022d28045a3004a6a0094cc00e9740252d004a560074aa00e95004525008a469d22553844a00542f00a8520076ca012d68025ab008b4a01168c00e99403d2f004a5a0094ac01e94804d27008a4a01148c0269080cc9501092800b07a0160d402c1680582900b04a0160840573cd01678015adc02f5b40563700ac6d0158bc02b16405e2900ac519fa8a000edd401db6804b6a00d6d201ada0025b3003b650076c801ad84025ad004b56011694022d1801d3a80aa6e0254da04a9b002535006a690094d001299805532804a640154c401a98403530007a5e0094b401295803d29009a4e01149402291804d214e812a9c025002a1b802c3480a86200b0c340018002c14805821 15 32767 6 63 11 2047 23 8388607
def cc_39_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xed03b01ec03ac1eb0335eca0f280c907087c202fc3bf02f81b71e2ad8a020c78301f077c01f00732598d2beca4229009442404900210c021 0x53e35ca7825001f1aa9c23354145e00f8bb3f0daa579b354035ea7e6a401ed3801da6803b4500f6853d89aa9993353d25e0094b400e95a9d929003a4600748a01e8f803d1ea8006a01f0cc03e17a9d02900f84900f0820160a402c10cae354a644a94dc5829ba2a5384540076f801adc2569b2003a74a624c94d85c002636534460a646a94c8d1001ebe007d700078f80271c299a2a003b74a626c801f5b403eb5007d66013acb4e559003e3d53547600f8dc01f1b404e2f007c5d9f66f52b0dd803db7007b620136bc026d4803da7003b4d00f69800ed1403da1006b4100d6813cc9ea9813b007a6e0094d400e99803d31009a5e0114b400e95802529003a4600748a00e91003d1f007a3d4fe0f403e1d807c2480784100b05201608401dbe006b700154f80129e001d3a006a70a5c2e000edf0035b800ba7c00d4f000e9d00353852c1700076d801ad8295136004a680074c801a98003d2e004a4ca520c001b5b801e36807c690078ca01f18401db6809b690076ca026d8403534806a5900b0d201618403eb5d2d5670138d74ad19c03e2f809c5ba508ae01adac035b5003b679566cc00ed7c03daf006b5b0076ae01ad4c035a9003b4f01369c01ad2c01da3806b4300d68401a9ac03535006a67a4e4cc01a97c03d2f006a5b0074b400e95c01d2b006a5300d4a401a93c04d27006a4b00749400e91c01d23006a4300948401a8fc0351f006a3d01b0d69f81a806c3300d85b00f0a603612c04c2180383b00d06601a0ac02c1480682300b043490d7002c2052435000969145c4c288018516140a2a28148413002c2051e46a0078cc00f1780262d003c56a4a8a401edaa8e1b352335e00f6ba00ed3803da6cfa26a0074cc00e97a91129003a4e00749a00e8f801d1c807a3200746200e50a8a0a027d06a01f0cc03e17a9002900384e00709200e10802c20d0e040 14 16383 6 63 11 2047 23 8388607
def cc_39_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc0998033006582cb01940b1846108c201820b020df83b6a35466a415480a8834c1698052438ed8fb89919a7e93ec44acc58f00e90180000c0000000 0x96a6a801e952aa0b055a028aba4d9570182ad1a2010960abc8a801ade2ad9ba4b43640074f801e992a98b855902800f8bc02ad64055a4d56259aa84a32cc9140541f00a832aac8a807a49003d2a55445400f4c80420a003eb7007c6900f8b2026da404dac80ab4d01769402ed18055a2d573440254db5549a409532d532619644aa0421a408430807b4f01369602ad1c03d2780ba4b01748e01e90c04d1f80aa3b01546e0268cc03ca780993f01925e0324ac0649380c92301709601e10c0541d80983302105604208c0640d80c81301f0a953c0b2a79a25504540214e00165c007c3254e02ca988a80429c002cbc007d6e00f8d601f1a403e2c809b6b0096d2026d6403da780ab4d01369602ed28055a380bb4601568b5b4d12b5937803a6dacc4d601a9a6af933803a65ab04c601a9865892a807a4f01749602e91c03d21809a3f01547602a8dc04d19d52162aa22c15341ac02c34d4b06300b0c202e12c03c2180a83b01306632c0ac37011807c5b0098ae022d6c045ab804b4b00968e02a96c0552b807a4f00949601291c03d21808a3f0114760228dc0451980a95b0152ae0124ec0649780c92b01924e03248c0542d80a85a0150ac01212c03c2180883b01106603e0ac07c1180c81b01902601f5ac03eb5004d67015acc01f1ac03e35007c670158cc022dac045b3804b5b0096b4022d64025ab804b5600968e012d18025a280aa6b0154ce01e97c0252d804a5700f4a601e93c01d26807a4b00d49201e91c01d22807a4300d4820228fc0451d808a3701146601e52aa48a400a86b0150d402a1980242d80785300f09601612403c218058410110760220cc07c1580f82300fad601f59c04635808c6700f8ae01f1580462ad4445400f6d601eda803db380ab6600f69e022d3803da680aa6b0154ce01e97c03d2d807a5700f4a602293c04525808a4701148601e8fc03d1d807a3700f46601e5680543580a86a0150cc01e16c03c2980884b01108601e0ec03c1980f82b01f04601316c0262b809b5b0116ae012d3c025a380ba5b0174ae01293c02525804a470094860268fc0451d808a3701346602e56c05cab80494b01925e0324ac0649380c9230170b602e16805c2b00484b0090860220ec04c1981082b02104603206c06409804d6b009ace0271ac04e35008c670178cc01317c0262f008c5d0098ae013154025b5804b6a0096ce02ed98025ab804b560096aa02e9ac05d33804a5f0094b601295c02529809a4f01149602291c04d21804a3f00747a0128ec0351c804a3700746a0128cc0251880493aa8c27002e1ac05c3500b8660090b601214c044258098430090760160e40241980483102305604608c0262d804c5700f6b601ed6803dab80ab5600969e012d3803da680aa5b0154ae01293c02525804a4700948601e8fc03d1d807a3700f46602a16c0542d00a85600909c01212c0242180484200f07601e0cc07c1580f823009ad601359c02635804c670098ae0131580262ad4445400f6d601eda803db380bb660096be012d7803dae80ba6b0174ce01297c0252d804a570094a601293c02525804a4700948601e8fc03d1d807a3700f46601252805c3580b86a0170cc01216c0242980484b00908601e0ec03c1980f82b01f0474f897002522542148 15 32767 6 63 11 2047 23 8388607
def cc_39_43 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c83190232046408b06f879b4f31944ed285610611f463e027810e23988f20c22b5852108870f861e043c007410b0e1600222844008021000182000c 0x2bf9ae57c34800f6815ec4c00262d804c5700f6b602ad68055ab80ab5600969e012d3ac01a680aa5b0154ae01293c02525804a4700948601e8fe9d11dd2023700f46601616c0542d00a8570150ac0160eebf01b805833afa05e0160aebd0138058230158b601315c03dadd7735aaea6af5b4d5ad41a7d9934eb1869b3f496e5f12bd8a24f00949601291ec2921807a3fa7247747c8dc03d19ab005b5020b47c415ac202700484bb040875e410807c1d80783319a0561c808c03daa807b4f01569c01ed3405527804a4b00948e02a90c03d1f807a3b00f46e01e8cc0542700484b01508602a10803c1d80783301f05603e08c03e2f807c5d00f8b601f16803e2b807c560138ab5dd15003db2807b5f00f6bc01ed7403da7809b4e00f69a01e97c03d2d807a5700f4a602693c04d25809a4701348601e8fc01d1e807a3b00d47201e8dc01d1a807a3300d46201e16c03c2980984b01308601e0ec02c1c80783300b06203e0ac07c11807d6e0158d202b16403dac807b5801569c01ed3401d36cf62690074cb5d09865c12a807a3da704734708d403d18d72162ae02c00161a402c3080a84e01508403e0e403c18807a6400b0515d1590035a451934400f4e800e93002c14007b58ae48a801eda0055ae00bb4c0158b202ad3803da6d3723900f46202a13805421007c5d00f8b401f15804e2ad7045400f6bc01ed7404da7007b4d00f47b4d88e40951a807a3101f07201e0c403f3f007d7900fad20131e404e34807c5d00f8b401f15804e2ad7545400f6d201eda003daf007b5d0156b8026d3803da680bb4c0074fb3cc9e401d3ad7327196e4ca01e8f69a91cd1823500f4635c45cab78b800587900b0e203e0e403c18807c5e0156b602ad64055a4d6c25fad44b759095eaf129cb624501547e0128ec0251b80aa33aae2a554016ea602980a83e00907602a0cc054190cc02b0e204600f17001d22006e7c007ad95b0d12b493c003a740074a804a5c29912a556160ad0251574992b41a256a454ad26f801adc001d3a531264aaa2e159c4a28da36004b6caca6c158c582b0830563344ac268800e9b2ae13001096000dcf94695f005e3e007c700156f8026dc2b21a2003a6cab64c15885c0094b0560070 15 32767 6 63 11 2047 23 8388607
def cc_39_44 : Nat → List (Nat × Nat) := unpackCursorV4 0xb605722b815c0ad0c8f244120190048024011a38d046063011808a14409c30dc254d288d440a2049416f062a2e1059028000a000 0x55ad00ab56b3e4736788c40542d00a85600909c01210acd816004c5b0098ae02ad6c055ad00ab570156ac02a96c0552b804a4f00949601291c02521da523fb464776888ded0119d9d13a0150b602a1680542b00484e00909601210c0242159c03bb340663400ac3a011d98148a7c689654522ca024592028a4848963c4a14182d00f856b2e8b765915c03dad807b579fc4b72fc95ec9927d9124bb2048f63890c03d1f807a3b00f46e01e8cec68a500f85b5040b403e15807c2580f84300f07601e0cc07c1580f82300f8a94f8d5001e3500ac660098bc00f174055b500ab660096bd62cd7401da6807b49a7a68a00ed040252d003a590074ac00e94401d23003a45a8047400e8d80543500a8660090bc01214802c2480384100f4a9490912c389400ab5a0156ac012d3ac39a680a85a0150ac0121380242100ac6a0158cc01317ac4a2e803b5d0096b4012d5801daad3f34aa4468c02a9a805533003a5e0074ba00e93a9d92552524600f4840128f80251ed8812ab0c25002a1a80543300485e0090a40160a402c10804c5b0098ae02ad58025a7007a5b0154b402a95c0552b004a4f00949c03e934054ad80a95700929e01252c024a380494300f25e03e4ac07c9380792300905002b1a805633004c5e01f8ba0165a8024ad00594a00b2840164e802c9900586a0150cc01612ac181f00383a00706c0160c80240ed8114a0150b402a15803c22d7f035 13 8191 5 31 11 2047 23 8388607
def cc_39_45 : Nat → List (Nat × Nat) := unpackCursorV4 0xe303881e203880df0f742c36a3b58e023808a12280890624089021838409a9a35d4c833008a080880200080014305000c203000c0000c000 0x16f80a003d26004a44b7625002e16805c2b00bc5b0178ae012d6c025ab804b4f00968602e96c05d2bdbf24fb7a4976f091edd121804a3f0094760128dc02519db914a0170b602e16805c2b00f84b01f0860120ec0241980f82b01f0460135ac026b3804c6b00f8d401319c02633004c5f0098bc01317403db5807b6a00f6ce02ed98025af804b5e00f6bb6e0d70025a7804b4e00f69a02e9ac05d33804a5f0094b601295c02529804a4f00f49a01292c02524804a4700948a01290c03d20807a3f00f47601e8dc03d1980b86b0170d402e1980242f00485b0090a60121480242580484900908601e10403c1d80783301f05603e08c025a4007b44b6c2916d4122d9814004a4c00f4896c04a00542d00a8560158b602b15c045ad808b5700f69e012d0c0552d80aa57b6849f6c892ed8923daf24301147e0228ec0451b808a33b5c29402a16c0542d00a85602309604610c0441d80883302305604608c046b5804d670118d60271a804633808c6600f8be01f17803e2e807b6b0136d4026d9c055b3008b5f0116bc026d76d69ae004b4f00969c012d340553580aa670114be01296c0252b808a5301149e02693404525808a4901148e02291404521809a4100f47e0268ec04d1b807a330150d602a1a80543300885e0090b602214c0442900884b01109202210c04c2080983b00f0660460ac08c11807a5c0094880160a007c2e58105000f6b402ad5aa111c807a310150b402a15802427004842015ad40135980563500ac6600f6d402ad9ac592e804a590094ab62494401d26dab24900748b4ec90403d1ed41239a4646a01e8c6d50a55a91480150d402a1980242f00f85c0090b201214807c28d8005000b09201610407c1c807831a486b969c4e2d301c59f148b480514f8972cf0a45a1128 14 16383 6 63 11 2047 23 8388607
def cc_39_46 : Nat → List (Nat × Nat) := unpackCursorV4 0xe801b7676e06c46d881b0076006b43d2136aeace1d903b009486252fbb7c730ed6416d02bc74fa07f80fe015e82b0256009a48e93026c04000800004 0x96b4012d58045a5008b460154d402a99801d2f004a5a0094ac01294801d27007a4a01148c0229080251f004a3dbbc2540424a00543500a866bb807b7640d401c14dda02500b0435f5140075b65dc36001d4d80129a001d325d8130af668000e972ec12857a4500096d000ed92ed1b0004b5801169000e9b2ec9305d7130009ad602b5a8026b3804d660098d602b1a802633804c660098be0131780262e808b6b0156d4022d9c045b3004b5f0096bc022d74025a7804b4e009696012d24025a1804b420116835e4d000553580aa670094be03a9740252d804a590094ae01295402529ddd25100949e01292c02523804a4301147e0228ec0451b808a3300b0d602a1a80543380a86600909601211c0242180583b01106e0160ceed81780582bbac04e01608c074aa01986002103003a95002caa01986000b8bc0665640cca880e94500b8bc012d7c025ab80bb530114be02295c05529808a3f00947602a8cc074afdd415b01d2af74c54c074a280b93f0092760124dc05c9980a92f01125602249c05491dd20520178b601315c055ad808b5701169e012d2ee19a1d0025b01d4ae03a93c02525804a4783a48603a8fc0451d808a3764a46601616c02c2d005857ba20ac01212c0242380584300b0760160dc02c1980582f00b05601609c02c1180ad6bbecad401359ef9ab300bc6bbe48d401319ef8233004c5fbd68bd515174055b5def36a0116cf7b4d98045afdec35ea906ba022d3ef61a7004b4bbd6693708d0edb9a15ac341af06813fc9ae63933dea25f0074ba01296dc112c804a570074ab79c94ef2128c9a24f00949601291e0e121ba723f0114760228dd92119ab106b5080d47f419af102f00485b00b0b377c14eea829005851ba00a001212cce82180883b2600663440ac3b011804d6400d69000ed1001d26006a4801548801a90003e2e804c5a0098ac0131540262a004b5e00f6ba012d38025a6803a3da5c47200e8d403d1880a93900b0720160c40273f004d690118fa0131e40263a807c5d0098b40131580262a804c540096fc01edf4055be004b5e00f6ba02ad70025a7004b4d0074fa0129e401d3adce27100747b4b48e401d1a807a310092e57345c00243c80587100b0720160c4046b2006b4800768800e9300352400ba4400d48002317404e2d008c560118aa023150045af008b5d01169c026d3401d1ed2c23900746a0268c405c9c80583900b0620239f8026be807d79009aea0231a40462e809c5a0118ac0231540462a008b7e0136fa02edf0045af008b5d01169c026d3405da6003a7d0114f200e9d6e5938803a3da5647200e8d404d18808972b942e00161e402c3880583900b06202b5a8056b3007c6a0098cc0131780262e807c520098a2026da8045b3004b5e0096ba012d48025a8804b4e00f69a012d28025a4803a5d00d4b200e95403528807a4d00949201291403d20809a3d0114720228d404d18dc815a0192b002a1a80543300585900b0a201212403c208088390130620160c0035a4003b440094c801e95001d26006a48b8c48801a902e2894007c5d0098b401eda8055b3004b5e00f6ba012d38025a6803a3da5247200e8d403d1880586a0150cc01215402c2280583900b06a0160c40573d004e7600faf40135d8026b7004d6d0138f40231d802637007c6d0098bc01f17403e2e004c5a0098b201316003dbd00ab760096dc01edb6e39b6004b5e00f6ba012d38025a6803a6d0094d200e996e2130807a5d0094b201295403d28809a4d01149202291404d20803a3da5047200e8d403d1880a87a0150ec0121b80243480486200b0c370c1800242c80785101109202610402c1c80583100f690012d12e08a45c0048 15 32767 6 63 11 2047 23 8388607
def cc_39_47 : Nat → List (Nat × Nat) := unpackCursorV4 0xf859788778481ba8fdd406bc5f3a498138b69459246b03341ad9792c964e254d00257b49b8e999a5ab6ad4e99a68191936723534891569c70762f910c1785418250a0025 0x275e805ebb004d6e013ada013594026b100bc7a0078ec00f1b802635003c660098c400f1780462d003c560138a4012de805dbb004b660096ca026d78025ae803b4e00969a01ad3005d3d003a760094d400e99801d2f009a5200749c00e93401d1f003a3d00747800e8e402519003a310094600124e80949c00b87a0170ec00e12402c2080e83900906200e0a408c10809c5d0098aa02eda805db3004b5a0096ac026d3804da100ba6a0174cc00e9780252d004a560094a402693804525003a4600f4840128f80251e81693d02d26a00e4a405c3500b8660230720460c402c14805821009ad601359c04e35809c6a0138ce02f1980262f804c5e0138ba01315c0262a804c530098a4012dac025b5004b670176cc012d5c025ab004b5500969e026d38025a680ba6b0174ce01297c0252d804a570094a602693c04d25809a470134860128fc0251e804a3bbfa4720128dc0951a804a3300946202e5ac05cb380495b01328605a4bc0b49581692702d24602e1ac05c3500b8660090b601214c04c258098430090760420e40241980483102305604608c08c0d811813011adc01f1a402632807c610116b2012d1801d36808a690074ca04a984044b100c9610192c00161a402c30807d6a009acc01f1a805633004c5e00f8ba012d5803da8804b4600968a01296403d28803a4dbf449200e91403d2080794a0192920325200543500a86600b09201610405e2d804c570136b77ecd5efc9a7804b4701368604a96c0952b812a4f00949601291e10121809a3f71e47604a8dc04d1980c95b0252ae01252c04c9981292f01925604a49c0649181085b5100b4820158024258108430210760260cc0841581082302103603204c05eb5804d670138d78951ab10233e16466c248bf84517b0822e804c57bd68aa02714ea1a29004b6bc1c6d402ed9f069b3004b57c186ad7acd5404da7e0934ea8669b4089ae65133c9b25f0094b601295e0f929809a4f71c496d9091c04d21804a3f00747b8208eeff91cdfe23700746a0128cd77118dfc13abf0270ac81ad438352070660090b667814c08c258098430230760160e4024198058311b405620c08c026b2804c650098b6013168045b2808b5f0096b602ad4c045a7807b4da024d202e97c0252d804a570174a602a93c01d2680aa4b00d49202a91c01d2280aa4300d48202a8fc0451d808a3701546601216c05c2980a84e0150960161240542180a84200b0820161000441d80a8331b205620808c025a7804b4b00968601293c02525804a4700948601a8fc0351d806a3700d46601212c0242180883b01106601a0ac03411804b4f009696012d0c02527804a4b00948e01290c0451f808a3b01146e0228cc024a580893b01925e0324ac0649380c92300909601210c0441d80883302105604208c0640d80c813009adc0131bc02637004c6d0096de012db8045b6804b4f009696012d0c02537804a6e0074da00e9b002535804a690094ce00e99402531804a6200d4c37d498002527804a4b00948e01290c0451f808a3b01146e0228cc024b15f41600090dc0121ac024348048630090c401618402c3000484b0090860220ec044198d802b1000460131940562f80ac5e0178ba01ed7c03daf007b5d00f69e01ed38055a5809b4900f68601ed0804da0d773400154be01296c0252b80aa5300f49e02e92c05d23807a4301547e0228ec0451b80aa330150bc01216c0542980a85201709601e10c0441d80a8331ae0561fc08c025a7804b4e01369a01293c02525804a470094860268fc04d1d809a37013466012138024258048430090840260ec04c1981182b0230460135b802635804c690098b2012dbc025b7004b6b0096d2012d8c025b1009b61be26c0012d3c025a700ab4d0094de0129ac02533804a6300949e01292c02523804a4301547e0228ec0451b80aa330092c40121ac0243180484e00909601210c0242100883b0150663580ac3e811804c5f0138bc027174045b280ab5f0156bc02ad74055a7807b4e009696026d2404da1807b420136835dcd000552f804a5b0094ae02a94c05d27804a4b00948e02e90c04d1f80aa3b01546e0268cc0542f00485b0150a602a1480242580b8430150760260cc6a81587c02300f69e022d3803da6808a4f00949601291c04521807a3f00f47601e8dc03d1980884e00909602210c0442100783b00f06603e0ac07c11808d6e0118d601f1a40462c804b6f0116dc022dac03db4808b630116c401ed86f71b0004b4f01169c02ed3404537808a6b0114ce02298c04527804a4b00948e02290c05d1f804a3b00946e02e8cc044b100886b0110c6022138024258088430110840120ec05c198d402b0f40460135ac026b3804c6b00f8d401319c02633004c5f0098bc01317403db5807b6a00f6ce02ad98025a7804b4e00f69b510d300553580aa670094be01296c0252b804a5300949e01292c02523804a4300f47e01e8ec03d1b807a3300f27402a1ac0543500a8660090bc01216c0242980485200909601210c03c1d80783301f05603e08c026b5804d670118d60271a804633808c660098be0131780462e804b6b0096d4012d9c055b3004b4f01169c012d36a21a600aa6b0154ce01297c0252d804a570094a602293c04525808a470114860128fc0251d804a370094660124e80543580a86a0150cc0121780242d8048530090a402212c0442180483b0090660460ac08c1180ae7a009cec00f5e8056bb004d6e007ada01b5b00563d004c760098dc0131b401e2e804c590098aa00f144055bd008b760096dc022db401dae808b590116aa00ed44025a7004b49009684022d06c51a0004a6a0074d20129a001d33003a650074c800e98401d2b003a5500949400e9180451d003a360150f402a1d8024375e306c0090d20121880743080e86000b0b200e146c4228004b680096c800e9b006c365de060015ad401359805635004c660098bc013174055b5008b660096bc022d74025a7004b49009684022d06c31a0003a5d0094b200e95401ca880a86a0150cc01217806c2e0048590090a40421440842800ae7a009cec02b5e8026bb004d6e009ada02b1e80463b004c6e0118da0131780262c804c520118a361514001db6804b6a0096d2012da0025b3003b650096c8012d68025ab008b4a01168c02a9e80553b003a6e0074da00e9b001d2f004a5a0094ac01294801d27007a4a01148c0229080251f004a3dbd22557a04a00543d00a8760090dc0361b002434804862bc20c377418002c1480582100dadc0131b401e34804c650078c2022db401db4808b650076c20129a40352c804a4a00948c01a8e80451b00586900b0c203615005e2d804c570156b6022d5c045a7804b4bb8a68601a96c01d2b803a4f00949600e91c03521803a3f00d47600e8dc0351980c95b0192ae03253c024a58049470072860324fc0449d80893700726601248c06c2d81085a01b0ac01212c06c2180883b01b06600e0ac0341180c81b01902602f5ac026b380ac6b0118ce02317c0262ddc445300d6d600ed9c01daf804b5b0096b400ed5c025ab006b5300769e01ad2c035a5003b4701168c01ad0c03535806a6a00d4cf79899801d2f803a5e0094b60129680252b804a5600d4a600e94801d27803a4e00d49601a92803523808a4600d48600e9080251f804a3e00947a01a4aaf289400d86b50c0d40361980242d80d85301109603610c01c1d80683300d0560160a403411805821015acc00f1a805633003b4d009692012d1401da0803a4d01149202291401d2080394600728a0124e801c9b00892a00724c0135ac056b5004d67009acc02b1980262f005c5c0096d602ada8025b3804b660096be012d78025ae808a6b0154d402299c04533004a5f0094bc0229740251f804a3e0094760128e402519804a320114636108c0054b580a9670092bf78c574024ad8049590092ae012554024a980d95100927e0124ec0249b80493301125e0224ac044938089230214700164e002c9800684c00708800e0e2c1a2800eb6c00d6c000e9900241400ae7a009cec02b5e8026bb004d6e009ada02b1e80463b004c6e0118da0131780262c804c520118a3609140075b6804b690096cb784d8402cbd00496a0092d0012568024a900594a00b2840164e802c9900587a0150ec01216802c255e003e00707400e0d802c1900481d 17 131071 7 127 11 2047 23 8388607
def cc_39_48 : Nat → List (Nat × Nat) := unpackCursorV4 0x94889480948094029400918a9180914188e288c0868980d7733767ed5cad56594c6842e6353734c1309124b018321800180015c915c015c0138913410f50003d 0x46b7004b650114d3870984044b161f1420110d38601870e23e61a170011adc0231a405e30808b6e0176da022d18045a2808a69c344c202e4eb0c23e009d6e0118d601f1a40263380bc6300f8c202edbf0f1b700bb6d00968e022d18045a2e1d26f0114d602299f0d93180ba4f00949601291c05d21804a3f01747602e8dc02519e191620172740221af0b83180484b01708602e0ec024198dd02b11204601ad2001da2007a6c0094a800e930035246152440094817e852004e35008c660098aa013148025b500ab660096ac012d5403da7004b4d01149202690401d1ee0323900746a0128c40249d00c93901927002a1a80543300583900906201f9e80273b007d7a015aec0135b803eb6809c7a0118ec01319802632804c640098c401f18403e30004c560098aa012de8055bb004b660096ca01ed58025aadc735400f69c012d3403d36804a690094ca01e98401d2ee142590074aa01e94404d26808a4901148a02690401d1ee0223900746a0128c403cad6131580092757e44e00543d00a8760090d201e18402c2c80585101109202610402c1c804831009ad601359c03e35807c6a00f8ce02f1980262f804c5e00f8ba012dac025b3804b570096ac012d54025a3807b4600968b6e0d1005d3580ba670094be01296c0252b804a5300f49e01e92c03d23807a4300947e0128ec0251b804a3300f2940124e805c3580b86a0170cc01216c0242980784b00f0860120ec0241980f82b01f04601f5ac046b3808c6b0118ce01315c0262b004c550096d6026da804db380ab660116ae022d5804daadad35400f69e01ed3803da680aa6b0154ce01e97c0452d808a5700f4a602293c04525808a470114860128fc04d1d809a3700946602256804c9d00a86b0150d402a1980442d80785301109602210c04c1d80483302305604608c025a7804b4700968601293c02525804a470094860268fc04d1d809a3701346601252c04c9980c92f01925603249c0649180484b0090860260ec04c1981082b02104603206c06409804c5f0138ba01315c0262a804c530096ca012d5c025ab004b5500969e026d38025a6804a5f0094b601295c02529809a4f01349602691c04d21804a3f00747a0128ec0351c804a3700746a0128cc0251880493ac1e27001216c0242980984b0130860120ec02c1c8048330090620460ac08c11804d6e0098ce0131940262a809b6b00f6d2026d64055a780ab4d00968e02ad1404da180ba6f0074da02e9ac0353480ba670074ca02e98c0353080ba4f00949601291c05d21809a3f01547602a8dc04d1980b86b00b0d202e18c02c3080484b01708602a0ec04c198dc02b1100460135ac056b5004d67009acc0131ac05635004c670098cc022dac055b5008b670116cc012d7c025af007b5d00969e012d38025a1804b42011683510d000553580aa670094be00e9740252d804a590094ae00e95402529806a5100949e01292c02523804a4301147e0228ec0451b808a330150d602a1a80543300485e0090b60121640242980485200b0a2016140024258048430110760220cc6d81588602301568801f5b803e34807c590136b201ed34025a3008b4501568800e9b403534803a6500d4c3334957058b100c96000b0d201618403eb5804d670138d602319c03e2f807c5d0098ae0131580462ad4445400f6d601eda803db3e0a36600f6be01ed7803daed0326b9984ce01e97c0252d804a5700f4a602693c04525808a4701348601e8fc01d1e807a3b00d47201e8dc01d1a807a3300d46203e1ad4503500f8660090b601e14c0442580984300f0760160e403c1980583101f05603e08c04ebd00bd76009adc0275b4026b2804d620098f402f1d802633004c650138bc01317405dbd00bb760096d4012d9804daf009b5200969c00ed34025a6003b45009684012d04025a000ba7a0174ec00e9b802535004a660094c40269780452d003a5600f4a400e91801d22803a4400947c0128f4024a55fd1480170f402e1d808c248048410230720460c402c148058210076f801adc30393e006a780074e801a9c300932009a4cc0c2e001ad6001daa004a640074b801a9630212a006a5000f49980c560036b0006d6e0098da00f1a402632803c610076da026da401db2809b61c026aa0129a40352c804a4a00948c0161a402c3080bd6b009ace0271af02a33e0245f0098ae02714c035b5806b6a0076cf32cd9801daf804b5b0096b400ed5c025ab006b5300769e026d38035a5803b4700d68601ad0803535806a6a00d4cf80099801d2f803a5e0094b60129680252b804a5600d4a600e94803527809a4e00d49600e92801d23803a4600d48601a9080251f804a3e00947a0361ad4483500d8660090b603614c06c258098430070760360e40341980683100d0560160a403411805821 16 65535 6 63 11 2047 23 8388607
def cc_39_49 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4845240292014802a40050c2a8601428198d1494662250fe26729939401ca00e0897000b6041737aa0b2490e9c900d51e58a41e5c0ac8c550221920f038524c00520000 0x26b7004b650094d38f0984024b163f1420090d38e01871e2be63a170009adc0131b805636804b690156c2012d18025a2804a69c744c202a52b1c2be007d6e0158df8f91b805636804b6b0136d2012d9c055b1809b6100968e012d18025a2e3d26f0094d601299f1d931807a4f01549602a91c03d2180aa3f0114760228dc05519e391620152940121af1b83180a84b00f0860220ec054198e002b11e04601ed2c03da3807b4300f49e01e92c03d23807a4301147e0228ec0451b808a3300f2860224ec0649780c92b01924e03248c03c258078430110760220cc07c1580f82301903603204c03e32807c5f00f8bc01f17403dad807b5a00f6ae01ed5803da9807b4700f68c022d1403d2f807a5b00f4ae01e94c03d27803a4d00f49601a92403d23803a4500f48601a9040451f808a3b01146e0228cc03ca563514800f0b601e14c03c2580584900f0860161040441d80883301f05603e08c03eb7007c6b00f8d201f164045b3804b650116aa02ad2c05da5008b4701568c01ed0c05537803a6d0154d601a9a405533803a650154c601a98403d2780ba4b01748e01e90c0551f808a3b01146e02a8cc054358058690150c601618405c2580784301107602a0cc6f81588e02300fcf402b9d803ebd00ad7600fadc01f5b403e35008c6900f8cc01f18403e2b008c550156f402add803db7007b6200f6bc00ed7403dae003b5500f6a401ad44035a8008b4a01168c02a9e80553b007a6e0094d400e99803d31003a560074aa00e95001d27004a4a01148c02290803d1f007a3d00f2b58a85600543d00a87601f0b201e14407c1c80f83100b05201608401dbe006b70c624f80129e001d3a006a70c5c4c801e973180b8006d6000dadc00f1b403e34803c6500f8c38b9154045b6803b690116ca00ed8403534806a5900d4740228d802c3480586100fad78bd59c05635808c67c288b602315c03e29806b6b00d6d400ed9e691b3003b5f00f6bc01ad6c01dab806b5300d6a400ed3c035a5806b4a00768e022d18035a1806a6b00d4d401a99f16933006a5f00f4bc01a96c01d2d003a570074ac01a94c03529003a4f00749c01a92c02525006a4701148c01a90c01d21006a3f00d47c01a8f406c35a8d06a01b0cc03616c03c2980884b01b08600e0ec06c1c80683300d06201a0ac02c1480682300b04201f9e80573b00ad7a007aec00f5b8026b5003d6600fac401f1e80563b007c6e00f8da00f17803e2e806c5c00f6d4022da403db3007b610116ba00ed6401daa808b5100f68c022d140553d003a760074dc01e98801d2f003a5d00749c00e93401d26003a4900f48400e90403d20008a3a00746c01e528094a400a87a0150ec00e16402c2880e84900f08200e0a407c10807c5a00f8ac02ada8055b3007b5e00f6a4022d28045a300aa6a0154cc01e9780252d003a5600f4a400e93802525008a4601148401e8f803d1e81793d02f26a00e4a40543500a86601f07203e0c402c1480582100fad601f5a803eb380ad6600f8d601f1a803e3380ac6600f8be01f17803e2e808b6b0116ce01ed6c03dad008b5900f6ae01ed5803da9807b5100f68e01ed18045a280aa6b0154ce01e97c03d2d807a5700f4a601e93c03d26807a4bc5449201e91c09522807a4300f4820228fc0451d808a3701146602a5ac054b380795301127605e4bc0bc9581792702f24602a1ac0543500a86600f0b601e14c03c2580f84900f08601e1040441d80883301f05603e08c07c0d80f813009adc013164025b4804b650136c2012d1401d36804a690074ca04a984024b100c9610192c00121a402c30807c5bc508ae02ad6c045abe1334b01168e01ed0c0952d812a5700f49f21092c09523807a4302547e0228ec0451bb282330192b604a55c03ca180893b02525e0324ac0949380c9230210b6a301690502b00f84b00f0860220ec0841981082b02104604206c06409807d6bc8aad590159f1b2b3007c6bc688d402b19f19a33007c5fc128bd51d174055b5808b67c246b7844d6b081ac808b57bd86ac01ed4ea39a8808b47bd868d830d1682135cd126700f4bf20c96e2e12b807a5300f49e00e93719125e2c249c5648e00e91403d21b7924175047e0228ec0451bb27233c5229589c52159835a8b06a4120cc03e16c03c2980f84b00b09201e10c02c2080883b2620663780ac45811809c650098ae02b15804e2a809b650136be01ed7804dae804b570136aa026d4c03da9009b4b00f69402e97c0252d804a570174a601293c04d25809a470094860268fc04d1d809a370134660265280242d80b85301309601210c04c1d80983302305604608c045a2007c590116d2022d34025a3008b4501168800e9740352c803a5500d4a20228e404d18e241520192a001616402c2880883901306201ad2001da2003a4c00d49004a910025200129480118bc0231740462a809c520116ac022d54045a7009b4d01149202690401d1ee0623900746a0268c404c9d00c9390192700160e402c18808e7e00faf20135d403eb8808c690138d00231780462e804c560118aa02315004e29008b7e0136fb88cdf0045ab008b5501169c026d3401d3e808a790074eb8889c404d26808a4901148a02690401d1ee0523900746a0268c4044b96211700132757ec4e002c3c80587101109202610402c1c805831 17 131071 7 127 11 2047 23 8388607
def cc_39_50 : Nat → List (Nat × Nat) := unpackCursorV4 0x81007e4b752572c9704a70406e0964e55ae85a4255d255c050174fc14ad43df436dc3585340632c532c031463044295c1e6c15a3154110d20f070a5300290000 0xcbcaf801f5c1f323e007c780098e801b1c1d0232009b4801168804a5c0094a4008e7e007cfa01b9f0046bf66147d0118f20231d72fa38803c6dcba8d202f19401e30808b690116b3874d28045a3008a7a0074f20229e001d3b003a750074e800e9c401d33003a6500749d0d09080451d003a360112e404a5c00443c80e87100b0d200e18401c1489802100d6d000ed92199a8003a6c00d4d004a9900253065925c0094a8023192191b0006b580076a801e9b005d32003a5c0094b002e9500352865957c00fae004b1f003e3c004c740078e000ed20045a2651170011cfd96d5f4046bc808d75cb4ae20231a70da2d008c560076fa022de8035bc806b780116ec00edd4045ba49e35e8626a4022d28045a3003a7e0074fa00e9f32c12f00ba5a0174ad0b094801d27008a3e01147a0225cb280b8008879c960e238c0e44b81880582900b04202317f1122d808c57b968a600ed7e4e9af006b5b0076ae01ad4c035a9003b4f00d69601ad2801da3808b4600d4be01e9780352d804a5a00d4ae01295803529806a5200749e00e9380351f806a3e00d47a03616c06c2980884b01b08600e0ec06c1c80683300d06201a0ac02c1480682300b0420324a00c492008c560118aa022d64045a6808b450074bb95496401d2a80ba510174930ac904064ac81894d01728a01616402c2880b84934c0820231780462e808b690116ba02ed68045ab008b550116a802ed28045a4c892598544a200e93729924803a4584e4820625740c4aa80b9493880b269414402c248058410076918691680462b012b5e8526a4022d28045a365125e0174b402e95a13929003a4e01147c0228f40949e81293500725204a0e44b01880582900b0420235b804637e5446d0118d60231a404633808c650118c7949184045ac808b4f011697864d28045a3808b460116860229bc09536808a6b0114d202299c04532808a63ca04c204a93e43925812a4784c4860228fc0451d808a3701146606253c094a581894702528604a4bc094958129270252460221ac044348088630210c270c12cd202180883b01106604a0ac4a81181881b025026022d3f109a5808b47b9468604a93e43125812a4784848604a8fc0451d808a3765846606253c064a581894701928604a4bc0649581292701924604212c0842180883b0210660420ac0841181081b0190260165a002ca8005868c940b80121500463200596000b2b001e1b005c3200485800b2800164e0034260038440070719295f003eb8004c740116880425c0094a400eb7c00d6e000e9d0084b8008e7ec9aafa0235e4046bae4c5710118d385d1680462b00eb7d0116f2022dd7259b8808a720214e00165e802cbc00595200b2940164cb2482f00585a0170ac01614b2401f00383a00706c0160c802c0ee6356ecd08df99d1b404635e344690118cf7cd19732a31e64461cc66b2022d3f101a5e1634a01168f7b4d1ae49a1e5c26f0074da0229adc4134808a670074cb95c98f2b130c9c24f90a49718891e11921ba923f0114760228dd95919e4f162c9c2c00221ac02c34e4706300b0c270012cd002180883b2660663840ac48811807d6500f8ca01f16c03e2d007b5700f6ac02ad5403da5807b4a01369201ed1c03da3007b4300f68201e97c03d2d807a5700f4a601e93c03d25807a4700f48602a8fc0451d808a3701546601e56803c2d80785300f09601e10c0441d80a83301f05603e08c025a2004c690096b2012d28025a3004b4500968800e9740352c803a5500d4a201292403d20e441520192a001616402c2880484900f08201ad6001daa003a5c00d4b004a950035280129580098bc01f174025ad004b590096ac01ed44025a3004b450094b201e94401d26e3024900748a01e90403ca500c94901929001612402c20804e7e009ad201f5a00263f007c7dc868f801317803e2e804b790096ea026dc4025ad004b590096ac012d54025aa007b5100968c012d1401d3e804a790074eb9089c403d2e804a590094aa01e94401d26e2f24900748a01e904024b964117000f2958a05200243c8058710090b201e14402c24805841 16 65535 6 63 11 2047 23 8388607
def cc_39_51 : Nat → List (Nat × Nat) := unpackCursorV4 0xa642a1d2a1c09c179bc196d489f482dc818580067ec57ec07d467c44755c6a6c635c59294f6746643bea390b2fe525e824071a280f2c04e904c002890280000a 0x324a00b492004c690096cc012d94025a5004b460074db9f89a401d3280aa61015472cdc8c4064b481693d01526a0161a402c3080a8392760620135a40562e804c5a0098ac0131540262a004b5e0156ba012d38025a6b9424966c48200e8f73e11c803a3566646205a5340b4a280a9392ae0924e810402c1c8058310076b98e91740262a804b5a0096ac04ad399a9a1003a5ecf449c02a9280552333324200947c0128f40949e81293500725204a0e45181880582900b0420135b80262c804b6fcfa6da012dac025b4804b670096ca012d8f3d9b0804b4fc7269a012d2c025a3804b450096860129bc09536804a6b0094d201299c02532804a63cf24c201293c02525804a4700948604a8fdc911d812a3766446605a4fc0949d81693702526604a4bc094958129270252460121ac024348048630210c201212c0242195603b27206604a0ac5101181681b025027904d3c025a5804b47b9a68604a93c02525804a4787e48604a8fdc891d812a3766046605a4fc0649d81693701926604a4bc0649581292701924601212c0842181083b0210660420ac0841181081b0190260165e002ca0005878ce6098022110026b200595000b2900261700542a00584800b2800164e0034260038440070719cd1f004e38004b740096a80425c00949c00eb7c00d6e000e9d0084b8004e7e009ad39d91f40263c804c75cea8e38dd1740262a80eb7d0096f2012dd73a1b8804a720214e00125e8024bc00495a00b2840164cb3902700584a01508c01610b3881f00383a00706c0160c80240ee9256ed248b3a40dbf479b6804b6bc1c6d2012d9ef99b2e8d363d186c3900d3f1b1a6804b4b00968f7c0d16e61a1e8526f0074da0129ae3e934804a670074cba0098f3f930ca524f00949601291e1f121bad23f720476db08dd97919e78162cee2c00121ac02c34e7006300b0c201212cd582195303b26a06639c0ac4f011807b4b00f68e01ed0c03d27807a4b00f48e01e90c04d1f80aa3b01546e0268cc03ca180993f01527602a4dc04c9980c92f01925603249c0649180784b00f08602a0ec04c1980f82b01f04603206c06409807c5f00f8bc01f17403dad807b5a0136b201ed5c03dab007b5300f6a201ed1c03da3004b4500f4be01e96c03d2b807a5300f49e00e93403d25806a4900f48e00e91403d21806a4101347e02a8ec0551b809a3300f2959b852003c2d80785300f09601612403c218058410150760260cc07c1580f8230098be0131780262e804b5f00f6ba012d3c025a5804b49009686026d040252f803a5d0094b60129640252b803a550094a601a94402527804a4b00948e01290c04d1f80aa3b01546e0268cc0242f00485b0090b201214c0242900585100b0a001212c0242180a83b0130663980ac4e01180ac5f0138b602b15c04e29803b5f00d6b600ed5c035a9803b4f01369c00ed1c035a1806b4200d4be01e9780352d804a5a00d4ae01295803529806a5200748e00e9180351f806a3e00d47a03616c06c2980a84b01308600e0ec0341980682b00b05201a08c02c10e634650158be02716f12a2d00ac57bde8ac02714f319b280ab5fcda6bc026d6f071ad00ab57cd86ac026d4ebb1a94a225f91e4b719c95e1e129809a4f01549602a91c04d21809a3f00747a02a8ef3591c80aa3700746a0268cd8d9189c605b3540a602a12c04c2180a83b00b0720260cc02c188e502b136047988df0035b83e627c00d4f000e9d0035386012640134980229132a8b8012928011cfc0235f805ebe807d7c0118f40231e40463c008c760098ea0131d005e38808c560118aa022da4045ac808b4d00968c022d14045a266127d0114f20229d72d938803a5dcd24b200e95405d2880ba498764820225cb2a0b8008879c9a0e201616402c2880b84935208201315c0262b004c550096b601ed64025a7808b4d00968e012d14025a1804a5f0074ba01296c0352c804a570074aa01294c02528804a4f00949601292402523804a43872482eb08fc0451d808a3765c46601216c02c2c8048530090a201212c024248048433500820220ec9a0198e402b132047980df0035b800ba7c00d4f000e9d002538653170011cfc02f5f4046bd007d7900faf00235d8046ba808d740118fc02f1f40263e008c5e0118ba022da4045ae80bb5a0116ac022d54045aa00bb4a01169202ed232f93e808a790114eb9689c64712cc3825100749b99892401d22c2c2410112e59485c00443ce4c07138a0b269c14402c2480584100f8be01f17803e2e807b5f00f6ba01ed6c03dad007b5700f6ac022d56f71aa007b4b00f694012d2403d2f807a5b91a4b201e95c03d29807a5100f49e00e93403d25806a4900f48e00e91403d21806a4175647e0228ec0451bb2d23300f0b603e16403c2980785100f09601612403c2180584101107603e0cc07c1580f823011ade0235ac046b3808d630118be02316c04e2d008c570118ac02314c04daf809b5b0136ae026d4c04537808a6b0114ce02298e4f92fc8c25b8c64af0dc94c04527808a4b01148e02290c04d1f809a3b01346e0268cc044b100886b0110c604616c08c2980884b0110860260ec04c1981182b02304600f5f0026bc3e6574007ae19791e00263a6622580074a90d890003ebc00bd740078f801b1e005e3a003c700116a90d494330124003a44 16 65535 6 63 11 2047 23 8388607
def cc_39_52 : Nat → List (Nat × Nat) := unpackCursorV4 0x899c7f6975a76ca4622a57e9550b4be541e8400736282b2c2b0028c928c0264a2640238b1a651809158a158013490a250028 0x3da7809b4700f68601e93c05d2580ba4700f4860268fc04d1d809a3701346601e53c054a580b94700f28601e4cc0649780c92b01924e03248c05c258078430130760260cc0841581082301903603204c03e2f807c5e0138ba02715c04e2a807c5300f8a4026d5c025ab009b5500f69e01ed3803da6807a5f0174b602e95c03d29809a4f01349602691c04d21809a3f00747a0268ec0351c809a3700746a0268cc0351880993ad2e27002e16c03c2980984b0130860260ec02c1c80983300b0620460ac08c11808c5b0098b401ed7c03daf008b5b00f6a601ed4803da7807b4e00f69a01e97c05d2d80ba5700f4a602293c01d26808a4b00d49202291c01d22808a4300d4820228fc0451d808a3701146602e16c03c2980884e0110960161240442180884200b0820161000441d8088331d80562a408c03e2f80bc5b0178ae01f14c01daf807b5e0076ae01ad4c035a9003b4f00d69600ed1c035a1803a570074ac01a93c04d27006a4b00d49401a91c04523006a4300d48401a8fc0351f006a3d0170b601e14c06c2580d84300707601a0cc0341580582900d046016087492b2e9246500f6bf914d7405dad80bb57be46aa01ed4c03da7e3434d017697a58d2405da3e9534500f6875d8d0403d2f80ba5b0174ae01e94c03d27803a4d017497a5092405d23803a4500f48704c905d991fb9a23b6e246ed208cc05c2d80785301709601612403c218058412b20764fc0cc758158a80230096de012dac025b3804b630096be01ed74025ad804b570096aa012d4c03da7807b4b00f68e01ed0c02537804a6b0094ce01298c0252f804a5b0094ae01294c03d27807a4b00f48e01e90dd911fb9923b6e046ed1c8cc024b100486b0090c601216c0242980784b00f08603e0ec07c1980f82b01f047a2cdf0035b82ec27c0094f000e9d00353862e26400f4b80129533f0b8012928009cfc02b9f404f3e004d7e0098d2013164025bd004b790096f0012dd8025ba804b740156e2012d98025b2804b4a00968c012d14025a268a27d0094f20129d742138803a6dd224d200e9940553080aa3968c4620125cb3e8b8004879cec0e20161a402c3080a83927c0620231ac03e34804b670096cc012d94025a5804b4a00968e012d18045a1808a6f0074da0229ac03534808a670074ca02298c03530ca724f00949601291e20921808a3f0114760228e40451b808a336884620221ac02c3480886300b0c201212cd602180883b0110720220cc9e8188ea02b14c047a24df0035b800aa7c0094f000e9d00353867c170009cfc0135a40563e804c7a0098f20131e00263b004c750098e802b1740262d004c560098aa013150025bf00ab7d0116f8012d78055ae80ab5c00969c012d374413e804a790094eba0c9c5cc124b4324100747ba388e401d1ab382310092e59ec5c00243ce750712b00924f010402c1c8058310138be0271740262d804c5a0098ae01315804e2adf14540136be01ed7804dae804b4f00969c012d365312f804a5b0094af10094c04d27809a4b72e49202691c04d21809a4101347e00e8f404d1d806a3901346e00e8d404d19806a310090b604614c04c2581184901308602610404c1d8058390130660160c408c15811823007cf801b9e17633a003e70d0e6f0022dd345934003a646844600271e00563a004c540076f801ade0055ba003b70682481a248e001d1a68747c0138e0bb0df0025bc004b7400d6e1254d9003dae004b540252e004a4e00273f003e7d00dcf80135f802634804c59d146fa012de4025bae883710076dba18da4055b2803b61c7a69a012d140253d003a790094f000e9d801d3a803a740074e200e99801d32804a4a00748c00e8f9a01190049720252e00121e4074388058690070c200e0a452810806b780076e8cfcd0001d3e006a780254e801a9c341126008a44009ac8cf8d40035a4003b440134b802a95001d26006a4801548801a9034123e009c700256f8012de0025ba003b700076b8012d533d0b8004e7e009ad3a111f40263c804c75d068e38ed1740262a803b7d0096f4012de4025bc004b760076ea012dd0025ad004b5675e69ccf4d0801d3f003a7d0074f800e97b4092700aa4a01548cce09080251f004a3d0092e59e45c00243ce740711d20722900c402c14805821c848be01316c0262bdce4530076be012d6c025ad003b570096ac00ed3dd71a7006b4b00768e01ad0c035a1003a5f0074bc01a93c04d27006a4b00d49401a91c04523006a4300d4840128fc0251f004a3d0090b603614c06c2580d8430070760360e40341980683100d0560160a403411805821 16 65535 6 63 11 2047 23 8388607
def cur_39 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_39_52 (Nat.sub p 1664)) (cc_39_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_39_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_39_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_39_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_39_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_39_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_39_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_39_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_39_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_39_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_39_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_39_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_39_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_39_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_39_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_39_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_39_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_39_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_39_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_39_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_39_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_39_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_39_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_39_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_39_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_39_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_39_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_39_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_39_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_39_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_39_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_39_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_39_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_39_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_39_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_39_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_39_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_39_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_39_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_39_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_39_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_39_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_39_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_39_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_39_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_39_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_39_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_39_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_39_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_39_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_39_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_39_0 p) (Nat.blt p 32)
def f_39 : Nat → Nat × Nat := unpackForestF 0xd2e4e34a349d28d174a24900316f38459d229a73836fce0db747239ce0d8f38361d169a34337dd128e343371d0f1f343369ce09bf40c7dd031c74147cd0293b38263ce09873f269cf2db73e239cf2d873d24ecf298738162ce058338c7dce31c738b71ce71f33884ece20fb3806300315f37148cd6d7b35b56cd68e400b5bcd296723c6fc8f1b733249c8f18f23c61c8ed6731258cbb1f730248cbb1c72f57ccbb1a723a6fcb15f72c571cb35f32c25ec8e98f23a61caa9672846dca692728461ca297b28261c8e58b23960c915f724571c90dc72557cc9017b2403ec8e18c00b57c4f5ab22152c831f320a71c825c313d67c7e50b1bc6ec6e9bf1e57cc6e98f1d261c6e58b1c57cc6e18f13d66c6a52313c6ac4f19b13a4bc609f318170c5b59f17455c5a99b13a49c4e91f15249c4e52b14457c4e52000b4fbf11ab12152c42df310a71c425c2fc467c3e50b0bb6ec2e9bf0e47cc2e98f0d261c2e58b0c47cc2e18efc466c2a91309a59c26562fc45fbf117afc45dc1e4e2fc36abf0d9afc356c1658b05366bf0d3afc23bc0c9f303170c0119f01a54c065630045fc02d5700266bf08e6fc237bfa8e6fc13abf2d5efd249bf2d3efc138002d2ee856abe8982fa160ba159ae846abe2d82e8466ba0daaf7360ba0d9ae834eba0d26e825fbd04aaf4128ba094ef2a66bca4a2e8251bc6576e805ebc0d86f003eba014eef12abac946ee360bac0beebb60bae982ec250bae4c2eb027ba014ae915bba454ee9052ba215ae8050002d1ee6a71b9a5c283567b949c6e5170a0d19ee415ab86db2e2a44b8a4a2e1a61b8618283457b80522e0048b7293edf028b7292edca47b764a2dca43b7252adc35ca0d15ada948b6a122d724fb660a2d724bb5c91ed8128b5c90ed714ab5ad7283455b52926d494ab52522bcb4fb4c4e2d3038b348fed2028b348eecd237b424a2cd233b3c8e6cf231b344eacd03bb360b2cd033af2d3acc148b1b16ec6c57b28522ca048b1a93ec9028b1a92ec6a47b1e4a2c6a43b1a52abcb4db16d76bca4fb0d176c312ab0ed36c3128af290ebc84eb060fabc843b0252abd34dafed72bd037af40bebdb48af64c2bd027af210a83454aef1528336aadf152ba564ade9c6b9454ade5cab8454ade5c283367a96d12b6344a969beb3c54acedf2b4344ace4a2a5a6bacad82b0344ac6d12b0170ac2d12b0070a9699eacc54ab89b2ae060ab2dd2ad344ab20a2a5a63aa6d12ab454aa69a6aa454aa6986a5962a96582a7454a9ed12a702ca961aea6454a9618e83366a925228335ea0cd76a3138a0cd3aa2454a0cd36a1148a7517a9d35ea74d4a9f35ca7497a9e128a7494a9d052a615929b454a6f1529b170a611da9a460a6315299344a62d9298276a0c8ee97170a4f59e96170a4f19e94a6ca5218293c57a4e99a83239a4114a92350a40d7a90252a4213290052a0f5928f564a0f1ea8cc54a371528cb68a329c283b76a2ad3a8aa42a2a10a89454a26d1289366a0e50287b4ea1e13a84454a18d1286260a10d9a85350a12d1284066a0e10283237002d0e6e45fa0717a6e45ba019e2800609b915e7f45d9e35927e5649e2d2a7c5649f31527c1409e2d1a7a5649eb1527a1289e292a795649e291a6e4539b897a6e2569b893a6e2469cd17e7345b9d39e2734579cf592734539b84aa6eb4f9c6d3a6eb4b9c35a26eb479bed366f4549bad0e6e12800296e5546d9b252255461954db66b138954d866947c9a4dc269248954d3e65d70996df266b7c99ad9265b4e9968e25534b99252a64570954d1e633559575f2623559571f26114a97f1826046c97ed3655c5497b1425e454956df655b7c9731425c454956d965934496ad1259262966d1259162956d925846095b1525734495ad9255a3a9568e25534300295e5347c94cdf65337192359e5216092319a48b6b93b1fa4ec7c93ada64ea7293a9c248b67922d6e48b579311f24c37c92759e49c6692b15649b669264e248b49922d1400a4f8d71ae4357290d5c24346990c9fa4327c9115c24427c90c5ca431708d719e421588d717e35c538d6daa35b668d6d7a3f1288d69aa35a668d693e3d1628f2d9a35a4e8e893a3a1528ea93a3a1508d691e391408d691a3646b8d919e373558d899a361288d68f800a4b8875aa34678886dae31d728c75c2326708c6da621b67886d7630366886d462f1328bb1b221b4f8b6db221b438869aa29b5b8aed6629b578a6d3e29b438a696a21950888d6e28359888d5e2234f888d0e22a5f89695222a5b8931b222a5788cd922324c88a94e2205688614000a4787f1f61fc7187e5c1dad6787a915dac6b8495fa1d2558495f2125728491a61ac7c86b1c21237e8655f219570848dca1227e8489f6171628489f21227284f5f213d7084edc213a7c84e9c21217284a49a1217076b19e1113a8409121014876b16e0ea6c83a181dac5782e93e0ba4b82e91e0ba4382e50a0b25c76ad5a0a12876a9aa0847d8211c60846576a99dfdb6f81b1f1fdb6b8161c1fdb67810db20406080d1d2030387f6d8dff46e7fd189ff35e7fcd49ff26e7fc989ff1627f6d55fd86b7f618ddaa667e55e9f95767e51e9f94767e71f1f9c647e6d91f927676a93df7c7c7de5c1f4d677d8db9f61627d3199f51627d2d99daa4e7b15e9f327c7b15d9ec47a7b11d9f04687c0dc1f03647b09d9ec24e7b0149ee3607b2999eca4e7b2199ec05076a91ddaa4676a8f9daa3d7a6911e046b7a15f1e827c78119de636d798d85e6355780999e3c6a78f199e3b6a78ed99e024e7831a9e0c66782da9e0b66782109e024676a4a9deb6d77ad85db45776cd6ddcb597725b9db35776cd2ddb34776a4a000a437395add756975cdf9d737c75c9c9d727073959dd557d7555c5d537c73919dce45f73915dd3160738d99cf56673d199d057c7411f1d046473cd9dcf148738d79ce3560028fdb9d6b7235a5c8c727231c1c8a7e7229f1c9c707269f1c89727225c1b9d6771e521b9c5b6e714db9b6a6e6d99b9b4e7124a1b9a6a6e6999b9a5f70a589c24666e6979b9a5a6fc979bf1626fe979bf1606e695dbe1506e6959bd1286e6949ba56b6e959dbb4556e8999ba1286e68f800a3b6975adb6d696db1c9b75696db1c1a5d676d75a5a5c6a697169b4366697149b31326cad71a5b5b6c6d71a5b536969a9adc5b6bf165adc576b6d2dadb436b6969a594069916dac45969915da634b698d0da6b5f6a6d51a6b5b6a31b1a6b5769d191a723869ad4da605669610000a376929555ad6b6615a59847e68a9959847c6611c9a0b7c682dc19837e67d1f19f470660dc99827e6609f59d1626609f1982726671f199c70666dc199a7c6669c1981726624999817056b59d9657d6595c59617056b19d9514a6509519415856b17d92a6c64a1815ac5763ed3d8fb4b63ed1d8fb4363e4c98f24c56ad198e12856a9a98c57d6315c58c56556a99d81c6f62b5f181c6b6261c181c676211b18806061d5d18704860718d8345e60d1498336e60cd898326e60c989831626071558186b60618d5aa665f59e97d6765f55e97d5765f75f17dd645f71917d27656a97d7bc6e5ee58978d665ea58978c665e55f1791705e2d9d5aa5e5de4a15aa5a5bd9e97627c5bd9d96f57a5bd5d9735685cd1c1734645bc9d96f25e5bc189714605be9996fa5e5be1996f06056a95d5aa565b61a96ba665b21696ba645ae4a15aa5256a8f95aa3d5a69516056b5a11f16827c58159d6646d5991856645558099963d6a58f59963c6a58f1996025e5835a960d665831a960c665821496025656a4a95b45b5791655e16e56d15d5cc6d5731855b35756cd3d5b34756a4a000a3351f17d47c5b51f15d5856451f14d47b5b51ed4d47b4b51ed0d5525454c8ed5425454c8cd5314851e1795226c5428ed5126c5428cd4785653e9114da5b53a9114da535364e14784e5329714b25b52e9714b25351e1194845f52116d484575235914845351e0f80085b51892546148418d3d4434e5108e544138418d2d42a5150a171063475065294134d4ed151405644ec8ed3b2394f35913e4544f25013d4544f21313b2374ef5913b037418d0d3a34941893d38a4e4e28f90624b4dad45369504da171062474c493d3124e4d2171312474ca9393304c4ca9193112a4c44a13102741890d3035e4188fd2ea5e4ba8f90623b4b31492c9404b21310623749897d2625e4aa1b1262574a69912625249e9792805c49e9592612a4984a1260274188cd21b4948692523c5848e95121a3b48a95121a334865210604f476d451da5147e9b11da3b4789b11e25c4768cd06047464d791bc6c46e9111925b46a911192534648e5191384180fd1545245e9711525b4589711624c45494d152414180dd1245f44916d1245744b591124534180bd1135841b17d1034841b16d0eb6043a98106c574335910d454432d2106c5342f15506b5242b15906b4241cd3d0734b4229410734741f1510734341a4c106027002169050383908fd040283908ecff93f3fe4ed01c68406100ff937400591000183fe4ccff4603908dcf993f3e64ecfc4583f0930fc0403e64dcfa1543e84d0fa0183e64ccf93503e2d10e42333904fce413b3d08fcf423b3d71a0f42373d2d10f42333cd180f30403904dcefa5f3be96cf14603be95cf025c3be94cee9543ba060e41333904bce412b3a893cea24b3af5a0ea2473aad50ea2433a4d80e903039049ce5b5f396d6ce7460396d5ce635c396d4ce4954392060e4123002158d746b3835c8e25703829c8e11703821f8d746737ed58d736b37add8d734b376dd8d734336e8ecdc26436e8ccd706636a588d9b663669acd704e35c118d7c6b35f19cd703e00212cd647d2b759cadc6b3435f8d0d7c3435c8d2d7c34b5c0d0a723465c0d087e3421f0adc6733e110adc5b2b715cce05c336d58adb6b330d58cc0342b6d6cca37632a9a8ca0342b6d2cc907c31edd8c826a31e0d0adb432e4dbcc5c7c316d90b936b3115f0c42702e4d9cc2b6c30a980c24742e4d8cb926b2e498cbf27c2fc9d0bf2642e48ecbd27c2f49d0bd2642e48ccba36d2e8da4bb2602e8d94ba3612e4588b91602b6198b847c2cb59cb6b6e2da588b2c662cad98b52542ca9acb3a542ce910b2a5b2ca4e0ad84e2c696cad8462b959cae46b2bf5f0ae4672b916cae4572b60f8008432835acaa4722af1c0aa2722aa5c0aa07e28359ca9366282daca8376282d6ca7376282d4ca524b296990a5243282198a416228d198a326b282178a08562855aca15672820f80083b1dd5ac9b47e26d1f09b4722751f09d47026c9c89c17026c1f89b07c1dd59c9a57d1dd19c990541dd17c7745725e1b0973661dcdac953762569a8950341dcd6c9407c24add89326a24a0d077353244d98910341dcd2c82c6f23d5f08f46420b1ac8dd7c2369c082c672311b08c26022f5d082c6320a9ac82a632229f088a7422299082a4b21a9f086a7421a99082a4320f1b483c6921298083c6520f1848296220a580770662051b8811621f15987c4661ff5f07c3671fa9907c26b1f49907d2541f08ec7c1481dc1787b23b1dc15877d6b1e71f077d671df19c77c5f1df15c7703e0020cc764551595ac7447d1d0dc87407e15959c734661591ac7157d1c4dc87107e15919c6fe761bf5d85645f1b75d86dc761b71985645b1a59e8696761a55e8695761a51e8694761a65606906e15915c6745e19e5206705e197590664541971d85645317ad3c5eb4b18f5a05eb4718b1505eb4317cd3c5f34b1835a05f34717f1505f34317a5805606616d1985b36b1715f05c47c16cd9c5b1481581785605615d5ac58c7c162df05756715cd9857138158138560460020ac5505c1531540156b14e1d04fc7d13edf84fb72146dc04fa721425c04f87e13e1f00156713a1b04e4660051ac4d0641255f44937e124dc84b3701249c84a1701241f84907c00519c4807c1199d84657611b1a84605400517c4507c1095d84247610e1b04246610ada84204400516c3be7a1021f03be760ef5e83f07c0ef5d83bc7a0f61f03bc760ee1b83c5660ee1b0014570ea11039c5e0e617834d640df150383440de1f034c760dad38354540d71503536a0d21100145303f1bc32d7c0cb1900fc6b0c35f030b7c0c2dc00fc670bd1b02f3600b55d02d3480b71902d34403f18c28c5e0aed1028c520a2db428a6e0a2988292600a25880fc5503edbc26c7c09ad900fb6b0935f024c7c0931c00fb6708d1802336c0851d02135c086d902135403ed8c1cc6d072d781f344072d481ca6e0729881d2600725880fb550695901a47c0691d01a46403ed3c17c6405edf017b7405ed900fb4b0535e014d7005359014c64052d900fb4704f18010454040df012350046d1010374042d101036403ed0c0106603a58809c66036d9009b6b0331f009b670291980a45e028da80a366026d540105e022d340105601f15002d6b01adf002d670131a804c66012d7802c5600cd180316200ad980104e006d680104600208c0003f 11 11
set_option maxHeartbeats 0 in
theorem rc_39 : dagCheckRootsV4 fullMask g_39 ep_39 1688 bds_39 (dagTraceF fullMask rootStock 10 f_39) (cur_39 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_22 : treeBlockF 704 736 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_23 : treeBlockF 736 768 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_24 : treeBlockF 768 800 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_25 : treeBlockF 800 832 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_26 : treeBlockF 832 864 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_27 : treeBlockF 864 896 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_28 : treeBlockF 896 928 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_29 : treeBlockF 928 960 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_30 : treeBlockF 960 992 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_31 : treeBlockF 992 1024 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_32 : treeBlockF 1024 1056 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_33 : treeBlockF 1056 1088 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_34 : treeBlockF 1088 1120 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_35 : treeBlockF 1120 1152 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_36 : treeBlockF 1152 1184 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_37 : treeBlockF 1184 1216 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_38 : treeBlockF 1216 1248 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_39 : treeBlockF 1248 1280 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_40 : treeBlockF 1280 1312 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_41 : treeBlockF 1312 1344 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_42 : treeBlockF 1344 1376 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_43 : treeBlockF 1376 1408 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_44 : treeBlockF 1408 1440 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_45 : treeBlockF 1440 1472 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_46 : treeBlockF 1472 1504 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_47 : treeBlockF 1504 1536 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_48 : treeBlockF 1536 1568 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_49 : treeBlockF 1568 1600 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_50 : treeBlockF 1600 1632 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_51 : treeBlockF 1632 1664 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_52 : treeBlockF 1664 1688 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
theorem nj_39_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_39_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_39_1 h1 h2)
theorem nj_39_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_1 (fun _ h1 h2 => treeBlockF_at nb_39_2 h1 h2)
theorem nj_39_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_2 (fun _ h1 h2 => treeBlockF_at nb_39_3 h1 h2)
theorem nj_39_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_3 (fun _ h1 h2 => treeBlockF_at nb_39_4 h1 h2)
theorem nj_39_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_4 (fun _ h1 h2 => treeBlockF_at nb_39_5 h1 h2)
theorem nj_39_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_5 (fun _ h1 h2 => treeBlockF_at nb_39_6 h1 h2)
theorem nj_39_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_6 (fun _ h1 h2 => treeBlockF_at nb_39_7 h1 h2)
theorem nj_39_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_7 (fun _ h1 h2 => treeBlockF_at nb_39_8 h1 h2)
theorem nj_39_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_8 (fun _ h1 h2 => treeBlockF_at nb_39_9 h1 h2)
theorem nj_39_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_9 (fun _ h1 h2 => treeBlockF_at nb_39_10 h1 h2)
theorem nj_39_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_10 (fun _ h1 h2 => treeBlockF_at nb_39_11 h1 h2)
theorem nj_39_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_11 (fun _ h1 h2 => treeBlockF_at nb_39_12 h1 h2)
theorem nj_39_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_12 (fun _ h1 h2 => treeBlockF_at nb_39_13 h1 h2)
theorem nj_39_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_13 (fun _ h1 h2 => treeBlockF_at nb_39_14 h1 h2)
theorem nj_39_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_14 (fun _ h1 h2 => treeBlockF_at nb_39_15 h1 h2)
theorem nj_39_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_15 (fun _ h1 h2 => treeBlockF_at nb_39_16 h1 h2)
theorem nj_39_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_16 (fun _ h1 h2 => treeBlockF_at nb_39_17 h1 h2)
theorem nj_39_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_17 (fun _ h1 h2 => treeBlockF_at nb_39_18 h1 h2)
theorem nj_39_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_18 (fun _ h1 h2 => treeBlockF_at nb_39_19 h1 h2)
theorem nj_39_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_19 (fun _ h1 h2 => treeBlockF_at nb_39_20 h1 h2)
theorem nj_39_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_20 (fun _ h1 h2 => treeBlockF_at nb_39_21 h1 h2)
theorem nj_39_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_21 (fun _ h1 h2 => treeBlockF_at nb_39_22 h1 h2)
theorem nj_39_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_22 (fun _ h1 h2 => treeBlockF_at nb_39_23 h1 h2)
theorem nj_39_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_23 (fun _ h1 h2 => treeBlockF_at nb_39_24 h1 h2)
theorem nj_39_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_24 (fun _ h1 h2 => treeBlockF_at nb_39_25 h1 h2)
theorem nj_39_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_25 (fun _ h1 h2 => treeBlockF_at nb_39_26 h1 h2)
theorem nj_39_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_26 (fun _ h1 h2 => treeBlockF_at nb_39_27 h1 h2)
theorem nj_39_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_27 (fun _ h1 h2 => treeBlockF_at nb_39_28 h1 h2)
theorem nj_39_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_28 (fun _ h1 h2 => treeBlockF_at nb_39_29 h1 h2)
theorem nj_39_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_29 (fun _ h1 h2 => treeBlockF_at nb_39_30 h1 h2)
theorem nj_39_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_30 (fun _ h1 h2 => treeBlockF_at nb_39_31 h1 h2)
theorem nj_39_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_31 (fun _ h1 h2 => treeBlockF_at nb_39_32 h1 h2)
theorem nj_39_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_32 (fun _ h1 h2 => treeBlockF_at nb_39_33 h1 h2)
theorem nj_39_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_33 (fun _ h1 h2 => treeBlockF_at nb_39_34 h1 h2)
theorem nj_39_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_34 (fun _ h1 h2 => treeBlockF_at nb_39_35 h1 h2)
theorem nj_39_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_35 (fun _ h1 h2 => treeBlockF_at nb_39_36 h1 h2)
theorem nj_39_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_36 (fun _ h1 h2 => treeBlockF_at nb_39_37 h1 h2)
theorem nj_39_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_37 (fun _ h1 h2 => treeBlockF_at nb_39_38 h1 h2)
theorem nj_39_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_38 (fun _ h1 h2 => treeBlockF_at nb_39_39 h1 h2)
theorem nj_39_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_39 (fun _ h1 h2 => treeBlockF_at nb_39_40 h1 h2)
theorem nj_39_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_40 (fun _ h1 h2 => treeBlockF_at nb_39_41 h1 h2)
theorem nj_39_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_41 (fun _ h1 h2 => treeBlockF_at nb_39_42 h1 h2)
theorem nj_39_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_42 (fun _ h1 h2 => treeBlockF_at nb_39_43 h1 h2)
theorem nj_39_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_43 (fun _ h1 h2 => treeBlockF_at nb_39_44 h1 h2)
theorem nj_39_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_44 (fun _ h1 h2 => treeBlockF_at nb_39_45 h1 h2)
theorem nj_39_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_45 (fun _ h1 h2 => treeBlockF_at nb_39_46 h1 h2)
theorem nj_39_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_46 (fun _ h1 h2 => treeBlockF_at nb_39_47 h1 h2)
theorem nj_39_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_47 (fun _ h1 h2 => treeBlockF_at nb_39_48 h1 h2)
theorem nj_39_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_48 (fun _ h1 h2 => treeBlockF_at nb_39_49 h1 h2)
theorem nj_39_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_49 (fun _ h1 h2 => treeBlockF_at nb_39_50 h1 h2)
theorem nj_39_51 : ∀ i, 0 ≤ i → i < 1664 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_50 (fun _ h1 h2 => treeBlockF_at nb_39_51 h1 h2)
theorem nj_39_52 : ∀ i, 0 ≤ i → i < 1688 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_51 (fun _ h1 h2 => treeBlockF_at nb_39_52 h1 h2)
theorem nc_39 : ∀ i, 0 ≤ i → i < 1688 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1688 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := nj_39_52
theorem lb_39 : LowerBin fullMask rootStock g_39 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_39 kn_39 sub_39 gl_39 rc_39 nc_39

def wg : List Gate := [⟨GateOp.or, [1, 2]⟩, ⟨GateOp.and, [6, 0]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.or, [2, 5]⟩, ⟨GateOp.and, [2, 1]⟩, ⟨GateOp.and, [9, 3]⟩, ⟨GateOp.and, [7, 5]⟩, ⟨GateOp.or, [12, 10]⟩, ⟨GateOp.and, [0, 3]⟩, ⟨GateOp.or, [14, 13]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.and, [16, 15]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (3941132968 * 2 ^ 32 + 3938510976) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (3941132968 * 2 ^ 32 + 3938510976)) (12 - 1) := by
  rw [show canon fullMask (3941132968 * 2 ^ 32 + 3938510976) = g_39 by decide]
  exact lb_39

end PEqualNP.Outside.L_meta_87795

theorem PEqualNP.Outside.L_meta_87795 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132968 * 2 ^ 32 + 3938510976) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132968 * 2 ^ 32 + 3938510976) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_87795.table2_from_lowerBin (3941132968 * 2 ^ 32 + 3938510976) 12 PEqualNP.Outside.L_meta_87795.root_lb PEqualNP.Outside.L_meta_87795.wg 17 rfl PEqualNP.Outside.L_meta_87795.wfits PEqualNP.Outside.L_meta_87795.weval
