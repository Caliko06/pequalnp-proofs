import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88113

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

def m_2 : Nat := 0x2222222222222222
def s_2 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_2 : Nat := 0x2002200020222
def ep_2 : Nat := 0x20000000020000002200002002200020020000200000002020000000000000000000000000000000000
theorem epk_2 : ep_2 = edgePack 0x2222222222222222 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_2 : KnownBin bds_2 := by
  intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_2 : ∀ b ∈ bds_2, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_2 : ∀ b ∈ bds_2, canon b.1 g_2 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_2 : Nat → List (Nat × Nat) := fun _ => []
def f_2 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_2 : dagCheckRootsV4 m_2 g_2 ep_2 0 bds_2 (dagTraceF m_2 s_2 4 f_2) (cur_2 0) s_2 4 = true := by decide +kernel
theorem nc_2 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_2 g_2 ep_2 bds_2 0 (dagTraceF m_2 s_2 4 f_2) cur_2 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_2 : LowerBin m_2 s_2 g_2 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_2 kn_2 sub_2 gl_2 rc_2 nc_2

def m_3 : Nat := 0x4444444444444444
def s_3 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_3 : Nat := 0x4040404044444
def ep_3 : Nat := 0x400404000000400000040400004000000000000000404040404000000000000000000000000000000000000
theorem epk_3 : ep_3 = edgePack 0x4444444444444444 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_3 : KnownBin bds_3 := by
  intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_3 : ∀ b ∈ bds_3, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_3 : ∀ b ∈ bds_3, canon b.1 g_3 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_3 : Nat → List (Nat × Nat) := fun _ => []
def f_3 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_3 : dagCheckRootsV4 m_3 g_3 ep_3 0 bds_3 (dagTraceF m_3 s_3 4 f_3) (cur_3 0) s_3 4 = true := by decide +kernel
theorem nc_3 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_3 g_3 ep_3 bds_3 0 (dagTraceF m_3 s_3 4 f_3) cur_3 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_3 : LowerBin m_3 s_3 g_3 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_3 kn_3 sub_3 gl_3 rc_3 nc_3

def m_4 : Nat := 0x5500550055005500
def s_4 : List Nat := [0x1100110011001100, 0x500050005000500, 0x550000005500, 0x55005500]
def g_4 : Nat := 0x1100150015005500
def ep_4 : Nat := 0x400400000000400000040000000000000000000000004000400000011001000100000000000000000000000
theorem epk_4 : ep_4 = edgePack 0x5500550055005500 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_4 : KnownBin bds_4 := by
  intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_4 : ∀ b ∈ bds_4, 0x5500550055005500 &&& b.1 = b.1 := by intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_4 : ∀ b ∈ bds_4, canon b.1 g_4 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_4, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_4 : Nat → List (Nat × Nat) := fun _ => []
def f_4 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_4 : dagCheckRootsV4 m_4 g_4 ep_4 0 bds_4 (dagTraceF m_4 s_4 4 f_4) (cur_4 0) s_4 4 = true := by decide +kernel
theorem nc_4 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_4 g_4 ep_4 bds_4 0 (dagTraceF m_4 s_4 4 f_4) cur_4 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_4 : LowerBin m_4 s_4 g_4 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_4 kn_4 sub_4 gl_4 rc_4 nc_4

def m_5 : Nat := 0xcc00cc00cc00cc00
def s_5 : List Nat := [0x4400440044004400, 0xc000c000c000c00, 0xcc000000cc00, 0xcc00cc00]
def g_5 : Nat := 0x40004004400
def ep_5 : Nat := 0x400400000000400000040000000000000000000000004000400000000000000000000000000040004004400
theorem epk_5 : ep_5 = edgePack 0xcc00cc00cc00cc00 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_5 : KnownBin bds_5 := by
  intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_5 : ∀ b ∈ bds_5, 0xcc00cc00cc00cc00 &&& b.1 = b.1 := by intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_5 : ∀ b ∈ bds_5, canon b.1 g_5 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_5 : Nat → List (Nat × Nat) := fun _ => []
def f_5 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_5 : dagCheckRootsV4 m_5 g_5 ep_5 0 bds_5 (dagTraceF m_5 s_5 4 f_5) (cur_5 0) s_5 4 = true := by decide +kernel
theorem nc_5 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_5 g_5 ep_5 bds_5 0 (dagTraceF m_5 s_5 4 f_5) cur_5 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_5 : LowerBin m_5 s_5 g_5 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_5 kn_5 sub_5 gl_5 rc_5 nc_5

def m_6 : Nat := 0xf000f000f000f00
def s_6 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_6 : Nat := 0x100050005000700
def ep_6 : Nat := 0x400020000000400000002000000000000000000000000000000000001000000000002000100050005000400
theorem epk_6 : ep_6 = edgePack 0xf000f000f000f00 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0xaaaa0000aaaa
def s_7 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_7 : Nat := 0x2a000002aa
def ep_7 : Nat := 0x28000000000000000000000002a000000a8000000080000020000000020000002000000000000000000
theorem epk_7 : ep_7 = edgePack 0xaaaa0000aaaa g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_7] at hb
def cc_7_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682b1560ac148a80d009c3382704a2941282314418810861042084108210420748e81d03a0740c901c001 0xf238751a360f1a068b8305ca22a9314488904c44221c080e26852482520108e07460284c1022060f02069ea3fe91df28df7467b13fd49de04deb267512fa495c849df246e03f641db00dd6066982f40159e09cd046601f2c0d8c05c1026000f 11 2047 5 31 10 1023 17 131071
def cc_7_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0a2a0a092898881808080808080646060606044404040404040242020202004 0x3f071f034f014760938461c344d1266690320998840bc9e5c4d2d0316014a1a44ed02607928308ca64451210310014 8 255 3 7 10 1023 17 131071
def cc_7_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_7 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_7_2 (Nat.sub p 64)) (cc_7_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_7_0 p) (Nat.blt p 32)
def f_7 : Nat → Nat × Nat := unpackForestF 0xf838f834063fec28ec24063b0637e3440633053f053bc64cc640c44cc4400537b13cb134b018b0140533052f052b97489740943c94300527814c814480188014052376387634043f683c6834043b04375d440433524c5244042f444c4444042b042739340423041f041b1e481e401e381e300417084c0844083c08340413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 64 bds_7 (dagTraceF m_7 s_7 5 f_7) (cur_7 0) s_7 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_7_0 : treeBlockF 0 32 (dagCheckNodeV4 m_7 g_7 ep_7 bds_7 64 (dagTraceF m_7 s_7 5 f_7) cur_7) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_7_1 : treeBlockF 32 64 (dagCheckNodeV4 m_7 g_7 ep_7 bds_7 64 (dagTraceF m_7 s_7 5 f_7) cur_7) = true := by decide +kernel
theorem nj_7_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_7 g_7 ep_7 bds_7 64 (dagTraceF m_7 s_7 5 f_7) cur_7) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_7_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_7_1 h1 h2)
theorem nc_7 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_7 g_7 ep_7 bds_7 64 (dagTraceF m_7 s_7 5 f_7) cur_7) i = true := nj_7_1
theorem lb_7 : LowerBin m_7 s_7 g_7 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xff000000ff00
def s_8 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_8 : Nat := 0x150000005700
def ep_8 : Nat := 0x420000000000000000000000000000000000000004000000020000001000000002000000150000005400
theorem epk_8 : ep_8 = edgePack 0xff000000ff00 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_8] at hb
def cc_8_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_8_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_8_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_8 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_8_2 (Nat.sub p 64)) (cc_8_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_8_0 p) (Nat.blt p 32)
def f_8 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 64 bds_8 (dagTraceF m_8 s_8 5 f_8) (cur_8 0) s_8 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_0 : treeBlockF 0 32 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 64 (dagTraceF m_8 s_8 5 f_8) cur_8) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_8_1 : treeBlockF 32 64 (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 64 (dagTraceF m_8 s_8 5 f_8) cur_8) = true := by decide +kernel
theorem nj_8_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 64 (dagTraceF m_8 s_8 5 f_8) cur_8) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_8_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_8_1 h1 h2)
theorem nc_8 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_8 g_8 ep_8 bds_8 64 (dagTraceF m_8 s_8 5 f_8) cur_8) i = true := nj_8_1
theorem lb_8 : LowerBin m_8 s_8 g_8 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xaaaaaaaa
def s_9 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_9 : Nat := 0xa02aa
def ep_9 : Nat := 0x2a000000000000a00a800000000000a020000000000000002000000000000000000
theorem epk_9 : ep_9 = edgePack 0xaaaaaaaa g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_9 : ∀ b ∈ bds_9, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := fun _ => []
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0x33333333
def s_10 : List Nat := [0x11111111, 0x3030303, 0x330033, 0x3333]
def g_10 : Nat := 0x11131333
def ep_10 : Nat := 0x2200000000000020020000000000002020000000000000000000000000011101000
theorem epk_10 : ep_10 = edgePack 0x33333333 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_10 : ∀ b ∈ bds_10, 0x33333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xff00ff00
def s_11 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_11 : Nat := 0x15005700
def ep_11 : Nat := 0x42000000000000000000000000000400020000000000100002000000000015005400
theorem epk_11 : ep_11 = edgePack 0xff00ff00 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_11 : KnownBin bds_11 := by intro b hb; simp [bds_11] at hb
theorem sub_11 : ∀ b ∈ bds_11, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp [bds_11] at hb
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_11] at hb
def cc_11_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_11_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_11_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_11 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_11_2 (Nat.sub p 64)) (cc_11_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_11_0 p) (Nat.blt p 32)
def f_11 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 64 bds_11 (dagTraceF m_11 s_11 5 f_11) (cur_11 0) s_11 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_0 : treeBlockF 0 32 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 64 (dagTraceF m_11 s_11 5 f_11) cur_11) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11_1 : treeBlockF 32 64 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 64 (dagTraceF m_11 s_11 5 f_11) cur_11) = true := by decide +kernel
theorem nj_11_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 64 (dagTraceF m_11 s_11 5 f_11) cur_11) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_11_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_11_1 h1 h2)
theorem nc_11 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 64 (dagTraceF m_11 s_11 5 f_11) cur_11) i = true := nj_11_1
theorem lb_11 : LowerBin m_11 s_11 g_11 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0x5555555555555555
def s_12 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_12 : Nat := 0x1115151515155555
def ep_12 : Nat := 0x400404000000400000040400004000000000000000404040404000011101010101000000000000000000000
theorem epk_12 : ep_12 = edgePack 0x5555555555555555 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 5, g_3), (m_4, s_4, 5, g_4), (m_0, s_0, 4, g_0)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_3
  · exact lb_4
  · exact lb_0
theorem sub_12 : ∀ b ∈ bds_12, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 5 f_12) (cur_12 0) s_12 5 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 5 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xaaaaaaaaaaaaaaaa
def s_13 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_13 : Nat := 0xa002a000a02aa
def ep_13 : Nat := 0x28000000020000002a0000a002a000a00a8000a0008000a020000000020000002000000000000000000
theorem epk_13 : ep_13 = edgePack 0xaaaaaaaaaaaaaaaa g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 6, g_7), (m_2, s_2, 5, g_2), (m_9, s_9, 5, g_9), (m_1, s_1, 4, g_1)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_7
  · exact lb_2
  · exact lb_9
  · exact lb_1
theorem sub_13 : ∀ b ∈ bds_13, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_13_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x801002003d37a0cad88b10620b8d702e0566ac15822942284108210420805001f13e07c0f81c33623b40e801 0x1d6a0384c02018103491f68234528389901c5e038a43c0f8401d0d8360306434074100a0bb5c16270080e0502e0982c0803830528089901c5e038a42a1384825088461008404074200a0505c080800c17014160201c038a80754838a10113a038bc1a174302e01c55038a416138242503846030840407671a7cb3439049f1290e0d1fbaa3b5446e548cc0e219083b190661e0ac04118001f 11 2047 4 15 10 1023 19 524287
def cc_13_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xf41e83d07a0e49c8380f00e01b8732660cc198301e00c018030058453098520a40480901011e13c003c00000 0x3c25c764a8c40a16012360206c280e4525c0a0b701e6a024cc971912a311285a2b80e55020962c018a48bd45149f9a6bd34a9c68d24d16412f4725d8c4b91495609294024e7e49af88f9e91eba12a68250a0124f820b002a5e052b80a15813030214c0b894171311ca523108050a4d2541a08395234284604e81c2f2705d480b80e1541c292303e24074880d848191a01d 11 2047 5 31 11 2047 19 524287
def cc_13_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc1782b2560ac1582724e09c12891a22040280100200384700e01c0380510a00e31c0190300600c000c00000 0xf162f2280834cba0816d162d2285634cb2281588e65118f245ee08b3bd14b7228ed450d469cf8d3761274024dd847da88e6711949231ce2857c502e02712049b00855c106a82053048a04993c5026a284c24c9628128101e094330285a04910971d894320280704910972189442028 11 2047 5 31 11 2047 19 524287
def cc_13_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xe03c03806e1dc1a0f40623c410c210420786f01a2340588a0930a6040680100146280500a012124048080808 0x4c2447c028714507a140080404425c78128040288145e804527f34e7e34d6a3453d3427d25e7b252792466a2457723e3d23d290492004176029090217145c74148730487135c691500385c5b0506b45c681505e05c5a0506b2494d241661406b450651405604069458684506534c6624c5d04c5904061020611406623e652394f2324b23164149631416201e60012 11 2047 5 31 11 2047 20 1048575
def cc_13_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x981289dfbb0760ec1d83835b6b05602c0526a41049f13c2780e89d03a0434800f11e03c07082c04004408001 0x82239532319b45d9b3519525d7224da02499f2457b2418123952231038519e04a038499d04803846038417135099130980309b45d9b35d8f25180249512418623d9a23997235412310383903831444544435c94138930388e45d9535d7234d9234991345863418e25103849038417124403824714508f4518e35d8e25d8d24e7b24a8c24641242038518b02a038298a0280382603821880488505c8735e863527734e3f34d7f24a7e2496c2463f2416c2367923584039100318204850234 11 2047 4 15 11 2047 20 1048575
def cc_13_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x2 0x2225c 1 1 1 1 10 1023 18 262143
def cur_13 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_13_5 (Nat.sub p 160)) (cc_13_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_13_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_13_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_13_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_13_0 p) (Nat.blt p 32)
def f_13 : Nat → Nat × Nat := unpackForestF 0x4ea499d48b3a12a742400b4f976bb2e8e660984c0309746a02d0e45aec99389307122d2645a280a4f8a8a3149762927452468a055140a00521c4048846bd08d4a142e420390147f04121da2f3b4527669cecd35d92f3e028764a4f4501d9233c1287647cec0a4051db994873090ab179c5ae2ac59558a4ab14556282aa3e6b8a0aa8e5a22c3445055284c08f9811cb014960282c007984a03001255280bb14174202a84e598b0b314164a02a84255082ac8e5542000a375309057178ae2927a4c4f28056d192a282524c4a28094100ada295a5e2b4ba56970ad2aa125c42250840a0ad2915a4e2b49a568f8ad1e9da5c3b4a8564a8d4a49a9413503c6c500d40915928314b862950c4941582a2b052560a0b0ae160182b04c028cc89a491341220ba4a8e495189105c2207c440d8041d8d3491a682340f871a80e1301a06c3407404198814a166b82c4e040270985c13058201284023080420105604508082e8105c0209c141700825040400208c0817010160201c020840407404118001f 8 11
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 161 bds_13 (dagTraceF m_13 s_13 7 f_13) (cur_13 0) s_13 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_0 : treeBlockF 0 32 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 161 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_1 : treeBlockF 32 64 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 161 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_2 : treeBlockF 64 96 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 161 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_3 : treeBlockF 96 128 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 161 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_4 : treeBlockF 128 160 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 161 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_5 : treeBlockF 160 161 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 161 (dagTraceF m_13 s_13 7 f_13) cur_13) = true := by decide +kernel
theorem nj_13_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 161 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_13_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_13_1 h1 h2)
theorem nj_13_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 161 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_1 (fun _ h1 h2 => treeBlockF_at nb_13_2 h1 h2)
theorem nj_13_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 161 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_2 (fun _ h1 h2 => treeBlockF_at nb_13_3 h1 h2)
theorem nj_13_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 161 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_3 (fun _ h1 h2 => treeBlockF_at nb_13_4 h1 h2)
theorem nj_13_5 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 161 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := block_join nj_13_4 (fun _ h1 h2 => treeBlockF_at nb_13_5 h1 h2)
theorem nc_13 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 161 (dagTraceF m_13 s_13 7 f_13) cur_13) i = true := nj_13_5
theorem lb_13 : LowerBin m_13 s_13 g_13 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0x3333333333333333
def s_14 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_14 : Nat := 0x1113113311131333
def ep_14 : Nat := 0x20000000020000002200002002200020020000200000002020000000000000000001110110011101000
theorem epk_14 : ep_14 = edgePack 0x3333333333333333 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 5, g_2), (m_10, s_10, 5, g_10), (m_1, s_1, 4, g_1)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_2
  · exact lb_10
  · exact lb_1
theorem sub_14 : ∀ b ∈ bds_14, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 5 f_14) (cur_14 0) s_14 5 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 5 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xcccccccccccccccc
def s_15 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_15 : Nat := 0xc040c040c44cc
def ep_15 : Nat := 0x40040c000000400000040c0000c000800080088000c040c040c000000000000000000000000040004004400
theorem epk_15 : ep_15 = edgePack 0xcccccccccccccccc g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 5, g_3), (m_5, s_5, 5, g_5), (m_0, s_0, 4, g_0)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_3
  · exact lb_5
  · exact lb_0
theorem sub_15 : ∀ b ∈ bds_15, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 5 f_15) (cur_15 0) s_15 5 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 5 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xf0f0f0f0f0f0f0f
def s_16 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_16 : Nat := 0x10f050f050f070f
def ep_16 : Nat := 0x40002000000040000000200000e000a000a0008000000000000000001000000000002000100050005000400
theorem epk_16 : ep_16 = edgePack 0xf0f0f0f0f0f0f0f g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 6, g_6)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_16 : ∀ b ∈ bds_16, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 6 f_16) (cur_16 0) s_16 6 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 6 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xff00ff00ff00ff00
def s_17 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_17 : Nat := 0x1100150015005700
def ep_17 : Nat := 0x400420000000400000042000000000000000000000004000400020011001000100002001100150015005400
theorem epk_17 : ep_17 = edgePack 0xff00ff00ff00ff00 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 6, g_6), (m_8, s_8, 6, g_8), (m_11, s_11, 6, g_11), (m_5, s_5, 5, g_5), (m_4, s_4, 5, g_4), (m_0, s_0, 4, g_0)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_6
  · exact lb_8
  · exact lb_11
  · exact lb_5
  · exact lb_4
  · exact lb_0
theorem sub_17 : ∀ b ∈ bds_17, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_17_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xce067033819c0b07d802c01543a80d306903441a00cf067813c09e04f027812859404a025011c38e047023811c06c894880a6001 0x2435a08cd082225e01296804a5608494803a4e0809281f24600e9080523d0785481d14a0701481b04a0145301903c0600b00483400e0d00482400e0900481400e0500384c03c1100e03c0340b00c01c0280f00902c02007016352054d281425204c928121520445281005e0121680485602c1480384e01c1280604600e1080503d0100b40301d42917d0445b3f915cf84533c8d6cef3533b0d2ce734338c948db24a3408c8c71522e45289e13226c17c9405e23c16c0485a22415c0485620414c6605218813c0384e17012c4804a11411c2e0460a010c038420940fc1a03e05c0cc02032f44d3fc734bea0d1f8f343e2892f73243d448ef4c233d1c52f27143bf04eef713395c48e4b04b87810de503b7640cd0b02300404c0001f 13 8191 6 63 11 2047 22 4194303
def cc_17_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4290a425494250942238820280200789e0781c23b8e0344d0340c11d4701c0430c4210441004001 0x3f3507c4a0f4541e0283a03c72058e007198983103066470c0081891c30120888bc13168262b42452806b4ecd59b9a72934d40492d8905a91cb423164244bc08968260a03c072b8b0551581e2a02c520389c90130a0050401c468288d071240a240 10 1023 4 15 11 2047 19 524287
def cc_17_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc83886b35229c5306604a1941282314608c110620440804e8dd03626c0c88889002001943006004408000800 0xe4111c0226115c6e2a97c132f01e5d02c0703812112801e410449e079604c2c1183f044aa078e811281a74f34214079300b2500e3904498068e0112501a5b45eb48a5648cab8995605e090b41215aa029530466e08b480fa881ece03c9a06a1c0ca5816c901d8e491185201c2e3704858080fcd12191c4134c 11 2047 5 31 11 2047 19 524287
def cc_17_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xd05a0340623c41616b0d60a8340a80500a0130a604c0981096104207c4f81f03a22a6500a014010c10820002 0x1fd183b0443f088e60f1bc1a01c4c72078dc0d1b0163481c77040ee481e0913b02273098e4111bc26370440e078d60b1a00e360446b068d2111a01a402327e264fa179f02e81c4e7b09a0713150253d0467908aea1100e213a03e7107ae00f1b41a858326a05ace07595a432258632b0c21600e28298442d088c00f180261d044 11 2047 5 31 10 1023 19 524287
def cc_17_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xbfef0bc2a5a8291a4281a0271769c1701c064d455014050140500c8300b12c0b02c0b02c03804801 0xb7352b534ab3252b124aab230a915ea5152a314aa01469f12d9505e7e0525704a2f0462603d9d2609c160930687c060048549a25096020961209045e7c45d4434d03b499934503b4198249212419712295022880540384c3f0440e03c9316c049649203c9102c9001c8e46c8d4608c3608b2508a1507d06c04858870508805c7c16c871648605c850548404c8303c8202c0481c7f1307804477034 10 1023 4 15 11 2047 20 1048575
def cc_17_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8790320640c80fcdf03a2740d0da0302600a8d502a0502a014010c200384608c01421883004108010001000 0xc0244a4130bf124c645ec4452c2252c124abe232bd15ebc152bb13ea3132ba12d0485a048560384e6304d46045038421b03e110320381aae230b8034ad23031044b6034ae230b4124ad230a2144b2124af234b024eae242ad23aac236aa14ea8142a413aa11369604e7f0425803a30036aa120a7134a7120a8230a6144a4230a2138a1120 11 2047 5 31 11 2047 20 1048575
def cc_17_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a08a08a06536406026005a35815615225014c24c02ef2e02e02c12c0282261260260051040040021020001000000000 0xe245ee0452df25ede252dd23ed3232cd152c114ab1132dc12a0485a048560384e6404d47045038421d03e130320382aa8130da034a413033044d8034b0120af120d5244ae130ad130c0138ac120d9352d734ad625ed4252d324ad2246cb152be14aab130d112a9705e800525904a320462703dce124a8130cc1240383ccf252cd24acb232bc14aca146c913ea5132c812d9c05d0485a048568a0550384e038421c03e120320481ac5044c3124 12 4095 5 31 11 2047 20 1048575
def cc_17_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e99e09e09e09e098382b8208208207c37c06e76e06835695605033ab3a03a0381380269241240240031020020001000 0x81b6081260809608006c02468024647f86001c4c1d84401f4070948628487eb48702587e248621587d9482d05801c5001c4c7d0487c84401c4001c4c7a8440703c7ba387b1381204c0243c7a0387983402430026306d1305c0306ca406a2305b940529300b0401083c78838780340583001e306c1305b0306ba4069a305a9405193001c5c1a8540a8401003c7703876834038300503c75a387513801c5c1a0541184c01c3c748387403401c3001c3c6f24a7324672a3e6a232679526114a599327212a4e85d0245a024564585501c4e01c420f03e0a0320242a70844 12 4095 5 31 10 1023 20 1048575
def cc_17_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xb805b06b0b580a61d302981481a20d0068014009e0cf0278100f8004001e866e222511008804401e10f003901420610108080001 0x481600e572402a91f04c8f016474072366809f13002018034490122480d148048a0464d4a306951725a8b121454578092b4049568a0a900e53a262951214601ca10104b6220a51004a0209e4381321a059d845fe922df3115f8c8a7c2352dd1a56d096f624a7ae24bd4921e788c72a2a58714a4f09161017efe0bd7a05b0242d5d015c090ad6c053aa82954413c0709d4b04b9c8254d811e4408d1c04301c214680be1e05d0c02301011378941c4490bc150630a41101700b0b0058542a02816c120070800384c8381e424922102900385c2002a00e1320c0910504401c2000e1307c0880384c1e82200e130780883f044 13 8191 6 63 11 2047 21 2097151
def cc_17_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xe05c0351ea0cc51462044074ae81d03626c0d05a0340680d01622c0580b0131a60444881101e205c08000800 0x28069d3f3429e81e0240b276039290449d81252917a928a5482315189151c178090b404856a282951011a5008b4303da10175040b67c0593c025038114e8076706913714801c2e4a012240081303449a09c4c8d32606a12f250970a84b4142560792a02c9480e4908c14404124238508104d5178098b404c5699a294c4d6a586ad2834e8e9a6c4c5264e2832613992898c8c485400252104c 11 2047 5 31 11 2047 21 2097151
def cc_17_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xd85b03606c0d8189710620bc4e4dc0380700b19412614c088900946204308508a01401883002204000400000 0xb004caf844ae04cad844ad03c0682cab81cac044ab824b5a3152922b505eb485d01c4eb404d01c4ca284ab3846b3045b204401c42b103db082eaf02dae82cac82505822ab01daa358a9a48a9158a805801c50a204490844a702c95844a704c9504494844a815c94154a784ca683ca602c01c1c02444a002c990449f82c5213098044a302c958449e82495044 11 2047 5 31 10 1023 20 1048575
def cc_17_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0680a0253816008020080200621805c5705c1705c1703e0d2340d028ca015441088200080000000 0x17305401c264c01101a0597e16c024b25f4132f80597b01cbca365e1182ee6a176260ba8a85a81b0090b172050b982e5a45b2e42c97105cb802a5bc132dc0796d02c0240e2a04c2ca08930044b0016570090070996303caf81656c092b0038a7020b2890a9804ac60895a024 10 1023 4 15 11 2047 21 2097151
def cc_17_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xf9ff03e07a1f41d8ba0f40e814c690520a0340270ce09c138241c8090120240233440880c29802c2580a080a 0x1a7352d29a569097b444a5a124ad012366454b18294ab130cf89560017ad60a54804a9182346c0f7382687f130cd09200e0f33a6a59b34acc918e2852b3028d9713dcb0971f848b0a0ba0485a0242b5d41540709c03842888170480880903593044c889a638910b02618d124ca22f64914b206a58f34ac6118e2c57b142a58913dc409715c488090b40485601c275481366e08a03842880170440880703586360c28b05f81a2d20c004854c18a82a8082f68bd6945d9a9a680ed270468a03b41c08a4c5050700242a9012 11 2047 5 31 11 2047 21 2097151
def cc_17_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a09a09a09a07537407407406e36e06076005a34894804232cb2c02c02a12a01891801421400e30c10a1062041002000 0x1c145edfa296f8d7b7a6a5bc239d0918e6c54b1e295bb13a5a891012168090ac0384eaa026ce0114070840383a8c01705408807099b7044068166e4933702511703c024166d80a36a04804820d411801248168041a7340d11202cc4c0fc240140308a0166cc0a3640480b020d311800e48164041a5340d09202c44c0ae2400385c9302a04c0c226059b0028d781201c08012059ad24cd609400e1724a0a91603c01c166ac0a354048038203f8986a00d0b026124044d301a2c04815e241a3244570982b44c31c270ac120 12 4095 5 31 11 2047 21 2097151
def cc_17_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xec77603b01d41ce74589d94ec07603b01c84e406242f09684ac25602a05092840420210108078326592049004800288100080001 0x2e2f00f1480b6b403b4202d2f012968094ac05a5201d1ef804c7be253db12102c2900e1281003005c5e01e2901696807485dd23202caf012568092ac05952ee09f76c4c80725a0585201c2500f17c0b8bc03c5b01e2b80f14c078a405b5b02da980ed2c0768605a5b02d2980e92c07487e123302ca900e528070be0585e01c2d80e168070ae0485601c2980e1480707fde03e01c1980e0c80705fda02e01c1180e0880703bbd350e09a4628543282913505c02c2c0161528a0a14a04801c2000e133aa059d7348eb0a400e172620a80384cea02474c110070800384c9782200e1325c0880384c968224c0113a26c1d0260e78b07381b0090d004864e683000e1325808803b40e012464c1237e6b1cb348e5124648563922914905801c2800e13390091c704401c2000e0f37a695c5346e211ce888c73a2a59014ae189d2dc48b0c0ba0485a0242b5dc1540709c038420241d4640b82c045c0044 13 8191 6 63 11 2047 21 2097151
def cc_17_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xae05606b01580aa0d502499201900480220904382041020030008003f05f80fc06663205900c805c20a905002411200024000000 0x4a3400e0a1ff45e7f9149fd3527f0d29fb25e01296804a567e89494323d7e44a5eb1212ec0492b03c50c531f70547d80f1f502c2e84c00392012c0c00492400e061f245e7c5149f02527bc929ee15e012568049567b4549ec13e7ac4c84b12d6200c83902c12c4f1e90547a0131e702c01717e1d45e00f16c05c5700f14e1b452016d6e17353858d2c03b4301696e1225384492c03a438348cc0595a00e509871322e448a0b05f8201780585b0121680585701215a0605380414a0003f7e00f9f40334e40c9f302f7a80b9e60231200880381d02005003a5c790951e3128780131dd03c76c0b00382878809003820 13 8191 6 63 11 2047 22 4194303
def cc_17_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xf516a435015d3ac0d506a03347941c9064031c1803bd0dd84ec0701ad2d6029474a02500b1e58020310008004002000334006000 0x1717c04c5b01315c05c53012d6e4a353918d2c05b4301296e4525390492c05a438f88cc0495a0165099513231c4880584f00e13a3c04b80412a3b0478e01180584300e10a3703f8c40fa2c0335540ca2b02f8900ba1f0231980880481d00f17803c5d0125680594a6504c8c61228301740485a01215805855012129ff03e5280c9f202e16c0880381d01717803c5d00ed2803b4600e92803a460125680394a6484c8c41220121680485600e11a1c0457f80f9490327c40b85a02200e074038140120f1910306405021a1387f4131fa03c8640e2180345140c18f1407d44e1fc04c00e0500482c30c080c21308544a1f003c7b40b21402884c090540203044c1e71287bc0f18e1303004818d0302fc0800381000e97210254630500be130044481480401640c1eb02c83c0a20e02401c0800381c8311b00596800e560058688141800485400e07005c5e81517405b5d016d5403b49828925fa241824525ed1410121680584a00e1200383262c088bd0128145b00596400e4b2070540160b00481c012568039426284c8bc12201617a0505d01611a0404580c0f9450328080b8540220160758914000e4c143040 13 8191 6 63 11 2047 22 4194303
def cc_17_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f31c20b3b6760ec167a93520a0538a704e0768e81c1380700b3133260484889102204403d0700c218030006 0x664500cb1300484816b0402000c22502c9000a23f02402c0800595c8105500492c8f41b00582c00e070049500165000385c8101200584001207003c5a016d7805b52810d3805b4d8d09263a2418a0526391410121680584201210003832660088ca01265c5000493058810003a340120a2363528d4d2803a4e8d092a3324600e9096223d8c84a6251213240496303c5885323006c0161722f0548b80f22d02c3204c0049201a80c0039240120622a2528a49280394e8a052a2714600e50a2613e8944c86a12d6580c86c02c1a84f22306c016172220548841322002c 11 2047 4 15 11 2047 22 4194303
def cc_17_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x9602541940614f8502140820d8225f057c0581d600580130c4c013004c012433d307601a0c64118045c1101c3430c042c10a040c70300003 0x3012008040984d4a6034a97c94a5e24a958569e31429741780485a01215a4005200e13a0f04a9701180384200c074031289681325903cbd917ef045bba915ee4453b80d4ad834ab4494ac624ab0c57ebf15eae856c0495aad055c04956ab054e97152a4c53c0394ea3452e7c14a9e451e6914698c50c0394295016e3e05383412de10436780c4d002198806e5b01996004c020110300525612894c1325003c9340b00482895409004820012d6805b4200e93805a4a01691803a420128f6531319484a64d1210121480584a00e5324e14403006004a5a01690a5023200e5380594a0165180394293c4fa4d1320124b40485201612804c5f01316c04c5701314c04b5b012d4c05b4b016d0c04a5b01294c05a4b01690e542330125480594a01213c0384e01212c0484a01211c0584601210c038420120fe5103e0120cc048320120be4c02e01208c048220120759d1408b44e23604c0120500383c6700c19b1409244e23504c8d00f24803891c0d14503033c4c2201288a80f00481400e0b0ce0203344c2441288a40f22802c90c0a2420241500819a03033008004810 14 16383 6 63 11 2047 22 4194303
def cc_17_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xec1c0e78ce09c111620440805001f0be07c0f81f03646c0d81b0303600538a01212404808086500600000000 0x27f03c9f80b00801ca3117a8b452a285780495a01255a88152a1c51a6b145a184f68512d6840c4d3021a1006a83019a000627d01601c0467b3489e89200395c9ac522671409ccd12770389d4d32733509c8942711509c01426e13c9b44b26c0189e117804c5a01315a764529d0d6a6f3569acd3a6434d83c1266a0418400e5e4031680084d20119a05300801800e972672549985326513c9904b19f1403444c003120 11 2047 5 31 11 2047 22 4194303
def cc_17_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1b83706e0dc1b8322bf37c0f81f03265c4b0550aa04c4698b1122240480710e01441882084008010001000 0x5381329b0894d03ca6416018072ab2bd5515d00ea755253403a994414aaa0a354e516a628801d42a909ed444b5a20626a021a7c0d53c0669d0314c01602c08d2cd62954b14915800ea850e5129409134144a3c0c4dc5126d2894794c9b0a25249726b4a94894ca409e0074b28e03002544a080c4ea5128103139944a240c4dc5127f029369449f80a4d85128269d40b42 11 2047 5 31 10 1023 21 2097151
def cc_17_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4690a42638561084210842106619060580601806018042100400d33408518860108400882008002 0xacc5500394c9cc5100c018af89b004a64af4532bc13caec4b2b946cae1182b7350ad8942ab16c012562b2150ad4182b315caa89b2b2264ac4572b0154abc532ae13c0124b2ad0189cc512a1018a700500394ca944f2a312ca800629b01468c084d5011a945129a014a8c51299014a84532a0144 10 1023 4 15 11 2047 22 4194303
def cc_17_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x9809619609609609607137007006e16c16c06c04b14a04a048148046146046046046046021320020016516014114000a 0xb78512df45eb7514adc35eb6cd4ad5252b2c92ada23a0125680495600e53a9614d9ec5140394200e4ead90395200c4d702198006415011b588d00393cb5cd4ad534ab2492ad4246b4c8f6c415d01256804956ad85540394e00e5080492a69c0c6d20292000865f019050046cf144b348d2d045eb3914acc352b2cd2aca25eb2494ac823d0125680495600e53a9514d9e85140394200e4a9a5031b1c0a45902197806413011b14d82c4260af85a2aa160012552c2050aed17aaa45d9e0d3403b49b04d1403b41b0012640041690084d6011 12 4095 5 31 11 2047 22 4194303
def cc_17_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa0298482920807439d0066391223a28e803a00e803808e003020b822c08b002b04a42202480020008001d0c740122c44111004400044000 0x1244a2ff054bf8131ef03c01717f2645e00f16c05c5700f14f24452016d6f20353c7cd2c03b4301696803a42b188cb1d15fc685780595b0125680595701255b18153c4c54b1213fc284fb061339f04c80392d01616e4105384412c038436b80ccdb021c1406f00019bf404c4801101717803c52016d6803b4201697804a5a01295805a5200e8f40595200e529ad031bec0a5ab02101717803c5201694803a4a016568039426b04c80585e0121680485601614af903e6ac0c80381d00f17c05c5e00f16c03c5700f14c03c52016d6c05b5300ed2c03b4301694803a4a00e57c0595e00e56c0395a00e55c0495600e54c0395200e4fefa13e00e4cc0393200e4b40585b01614c0384b00e10da903300e06ef801900e04c03811b6cd42df348b24942d02489e05700595801655288150a305200394000e532f3018bd4d22f424800e5727415400e532f2148bc45100394000e5327214400e532711449cc5100394c9c0512ef360bb8982ed16c0125a004964bb05800394c9bc512eb06000ed02de248b3c522dd358ba4d22ce258ba09228b15800e5400394cb9c522e614400e502e504800e4f2db34ab8cd1ad7252b3092ae223ab145740495a01255ab715500e538039420124eae10395ac0c4d902198406416011 14 16383 6 63 11 2047 22 4194303
def cc_17_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e321e4048073ee419b330660cc19826d4668c11822144088108a102b8504a014020834c680d01a03400e001 0xe4b31e46c0169a003a580165a3171600125500392c01717b1745d016d7405b5500ed271c249c309040495a0165280394800e4caca122c6c1264304137c0471726c01699003a3cc645500593c0124b004a5a00e90ac923201657b1715d01651b16145c544fa881320164b4de021c5006454011b2090003a30a1850004a3400e4a31145ec4114b0f352c38d2b0d25e01296804a56c3094a8623dc2c0a5b00213740466e13ca1893309154c204f3070183704c04912000e0c30445ec0d14ac7232910549e714ac081780485a01215a43052c040f9b003212407438018 11 2047 4 15 11 2047 22 4194303
def cc_17_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b022c07c3de437901e017705dc07701b4a6d01b016c01b0066198c363018c0592964058056005218c2220408000d4c3010b04281031c003 0x3c5a016d7805b52c58d3805b4dce09273e2410125680594201250003932b5048a14049cf4104e6011b4c90004a30a9050003a340124a33a352ce4d2803a4ece092b3724600e90aa423dcd80a5b3021394046a513ca909333416c01657333154cc84f3310183904c0671200120c2d223288054a1514a00e13a1404acb811803842cb40f9b303219c0746901819c4a32b06c0161732a054ca41322a03c01717c04c5b01315c05c53012d6f46353d08d2c05b4301296805a42b448c80594f00e53b4014bc4c52b3f147cf05180594300e50b3b13fcd44fb30133a5c4c80492d01216e4505384812c058436c40cce3021cbc06f2c019ca004c6601100f17803c5d01296805a4ab408cb1e15d012568049560165540494ac444fa8c13200e4b4e2021c100645b01101717803c5d00ed2803b4601296803a4ab388c80495a01255803946c945171013ea2c4c80392d00e1280384638008703019168044039240124f2cd130b3090323238c3c5330c13cc884e321134a204c2cb240c208e30e14c 14 16383 6 63 11 2047 22 4194303
def cc_17_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc332c1cb031c4c40f100c403100c402e0cb706dc0b3123e48f0204e8101cce518944045311403930660160c54114044c10c1c3000618006 0xd8917b61452d1494b0824ad805780495a01255b44152a144b5bc031d7c064ee0119b44a285238d745530e14cd70061bb1404e84c003840d6517b58452b648c6491527d452b5705e0121680485692014b5602e3b80893a01d4a40a13a138d50151fc04cd4c0b005c5fdc917803c5b01715c03c53dc114805b5a00ed0b6e25fdac97805a5b01296805a5701295b69253d9094803a3d01656f42153c7c52c03943b604c76312bd784a75b1239f04840585b91814e1604b00e10dba031d680af55029d4808d390213b004c05c5e00f14805b5200ed2805a5a00e9080595e012568049560165480392d3ac087500193a404405c5e00f14805b5200ed280595a00e508ea1220161780485a01215805852d380b8e902200e07403c5f01717803c5b00f15c03c5300f14805b5200ed2803a5f01697803a5b00e96803a5701295803a5300e94803a3d01656c0595300e52c0394300e4af4f12900e48c0392101616c0585300e12c0384300e0af4d02900e08c0382139c04c04b5a016d0803a4e01692805a4600e90804a3d0125480594a6e40c74b0296d808404a520169280495a016509b813200e1380584a01611803842d240f9b603201207404c5f01316c04c5701314c04b5b012d4c05b4b016d0c04a520169280494f00e5380494b012528049470165180494300e5080493fd284f8049330124c80492d01216c0485301612c058436d00cc0481bd2006404813012046d7240cc88e33a14c0124900393cb584c2d5240d148e33914cce04f344138d0c4d288130016973162540128f34116c0164f00392c01294005a4000e573161480165000492c 14 16383 6 63 11 2047 22 4194303
def cc_17_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c06300861a0c383020c07929e407805e00721942240410002d4cb01251c940250058f160040610004001000400033400300000000000000 0x2a3128a888e37f16c0165737e154ce85337d01870c50156130012102e12318b454a1a14a00e13a1904ade811803842de40b8f1022558075580285584e37706c016173760548d81337502c01717c04c5b01315c05c53012d6805b4201693c03a4ee2092f6424ae1c91f8424601690c03a420128f40495bd1854f2014b01650ee0131e0c4af80129df048e9712101216e4a05385c12c058437080c77b02bde00a774023554084ef01300f17803c5d012d6805b4adbc97404a5a01295805a5501292803a3db7c4c762129a30485c1031d640a54a02101717803c5d012d6803b4a01296804a5600e91b7124500e8f40394a00e51add131d844a68b12100e128038466fc0c75802952408403a3cdbd1b005b6800ed6005a68da098004a5400e8f005c5eda117405b5d016d5403b4901296805a4a00e92003a32db452744141b704876c049920105be021da0db005b6400ed336a25401693004a3c012d6803b4201697b6825d01691b672450168f6db131d984a6881216f40c765029514086da240a148c003940 14 16383 6 63 11 2047 22 4194303
def cc_17_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xdf0348dd203480d203480bb5eec0bb02b8dae02b80ae02b80975d837600150c540120c2880a0022187061c007000d3c2830a002800028000 0x4a5a01694803a4a00e90ae823201654803942e7c4fae713200e4b4fc021e78064fa01100ed3c03b4b00ed1c03b4301292c05a4300e8ec03a3301653c0494b01650c0393f00e4ec03933e704bf9b12301212c0584300e0ec0383372808f9a01be6404c0495a0165480394a00e509c91323ec4880585200e10b9703e7200cb9602e3e80880381d00ed3c03b4b00ed1c03b4301292c05a4300e8ec03a3301252c0594300e4ec03933b9448c0584f01212c0584300e0fc0383b00e0cf9402fe4c08f9201fe4404c03c5f00f17403c5b00f16803c5701315803c5500ed7c05b5e00ed7403b4f00ed3803b4d01296c05a5300e92f7024900e90c03a4100e8ec03a3ae948e7a023800e8d803a3300e8c40495b01654c0394bc905240394300e5040393b00e4eb9d139e604e00393600e4cc03931b9048c0485b01614c0384b86c1240384300e1040383b00e0eb95039e400e00383600e0cc0383171808cf8013012d4805b4a01296805a4200e5380594a016518039420124b4f7021e38064f4011012d4805b4a012568059423d84880384e0161280584600e10b8c02e3d00880481d01317c04c5b01315c04c53012d4805b4a01293c03a4e01292c04a4a01291c05a4601290c03a420128f40495b01254c0594b01650c0492be344a4049230124840485b01214c0584b01610c0482be2c0a404823012084f2013016d7367354012d338926c01693003a3c012d4005b4000e9736724801690004a3c00f16805b5e016d4b6734e016d3404a5a01690804a4000e8cb22149e18506e312186412785041714086e2240a888c004940cc894b2324a00e53b2214ae0851803942a884b5c4031e04064f1011 14 16383 6 63 11 2047 22 4194303
def cc_17_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xc60ab59ad02b409e3e7809e027029c027009a0a0598102040723dc807201c027001c006e0955924c490024005cd17005c017005c0005c000 0xe133bf044012d3c04b4e00ed2c04b4700ed0c04b4200e92c04a4701290c05a3b0168dc03a3301252c049430164ec03933f0c4afc112301212c048430160ec03833f000afbe02340c04c04c5e01314804a5a01294805a4a00e90aee23200e5680594aef04faec1320124b502021eec064ff01100e533b814400e133b5044012d3c04b4e00ed2c04b4700ed0c04b4201292c04a430168ec03a3300e52c0494701250c0593b0164dc03933ee44bfb712301212c048430160ec0383374008fb601bed004c04c5e0131480495a0125480594a00e509cf1324044880385a01612bb203e7340cbb102e3fc0880481d00e133ae04400e133ab044012d3c04b4e00ed2c04b4700ed0c04b4201292c04a430168ec03a3301252c049430164ec03933bac48c0384b01211c048430160ec0583700e0cfaf02feb408fac01fea804c03c5f00f17803c5d012d7c04b5e016d7404b4f012d3803b4b00ed2403b43012d0803b4101297804a5b01296404a5301294bc4251ef494004a4b01290c05a3b00e8cc0495e01256c0495901254c04952ee8547b315001252c049430164ec03933ba848c0485e01216c0485901214c04852ec0147a905001212c048430160ec0383373008cfe013012d6805b5200ed2803b4201694803a4200e8f6e9131e9c4a6e712172c0c7a602972008403b4f00ed2c03b4700ed0c05a4f01292c05a4300e8fc03a3b00e8cc0494b01650c0393b00e4cfa412be8c48c0484b01610c0383b00e0cfa202be8408cfd013 14 16383 6 63 11 2047 22 4194303
def cc_17_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x60bb001800a66d30298118d8c04601c9a468220110011e0800400008000000 0xf17c03c5e00f17403b5b012d6803b59012d5c04b5600ed4c03b51012d1c04b46012d1404a5b01694c05a4b01692405a43d9090405a3bdc88e403a330168c40495b01654c0594b01652405943c4c5040593bc984e4039330164c6f612301216c0585301612c0584901610e010410160ee1d03900e0cc0583176008d0a01301317803c52012d6803b4201296803a4200e8f6f5131f404a6f212175c0c7cf02975008404c5e00f14804a5a00e90af423201256803942f344faf213200e4b509021f300650601101317803c52012568039427584c90812201216803842f280f9d4032f240b90602200e07403c5f01317803c5d00f15c03c5500f14c03c5200ed5c04b5600ed5403b4f00ed3803b4d01296c04a5300e92c03a4300e8efce23900e8cc03a3101256c0495300e52c0394300e4efcb13900e4cc03931bc048c0485b01214c0384b00e10c0383bf200e40383300e0c5d202341004c04c5e01314804b5a012d4805b4a00ed0803a5a01692804a3dbbc4c7c6129bb0485d1031f140a5cd02100e533c2144 13 8191 6 63 11 2047 22 4194303
def cur_17 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_17_30 (Nat.sub p 960)) (cc_17_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_17_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_17_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_17_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_17_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_17_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_17_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_17_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_17_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_17_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_17_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_17_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_17_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_17_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_17_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_17_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_17_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_17_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_17_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_17_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_17_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_17_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_17_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_17_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_17_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_17_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_17_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_17_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_17_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_17_0 p) (Nat.blt p 32)
def f_17 : Nat → Nat × Nat := unpackForestF 0x169fe7929f3c14f908e7cc27de6019f209cf920fbc905de4039005a5f8a4a7c5053d4a51ef895f84513be247df02befc2277c08fa94a1dd93eeec0cf52547b425fdc144ed091f6806fb5089da013ea4a87620fbb105dd4851ea817f5c113aa047d501feac2275404fa90a000b47e9894f4c0a790473d092be8491f420afa1047c8238e789f73c06790273cc92fe6491f3206f99027c8138e581f72c0bb90073c882fe4411f2207f91027c8038005a1f1c0678b253c602ee2c1480292f894d9ba24bdd123f0a50785083ba246dd095f0251b81033ba129df4b66fa5537d031ba123dd015ef211b7905dba029dd4366ea15375059ba02300521ea517b7148ba9452dbe366a497f6c293b6049d492f6d4953524a7b2a5dd9522eca4a765053a9252d4895ebf17b5f8a5af95ed7c0cea44a75c2a9ae018d4891ea40af568bdab452d582f6ac0bb52053a9854d4c166a408c01477a8019d3494e9c0bb4d05200a33d2c14e904fb4907da4019004a5e50d4f43471a1938d0c9a650d2f412d99414bca0a3e7a9073d08394146ca09fe6cd4b366959b24acd92366c0a72827d9896ccc4aa6624f33103194133ca00de5a11b2d07d94019ca4366521532909994013004a1dfb17b2528b7ec52c851c6424e3212697eb53bf5a5e3d1b2fd2bf8da49c6c24dfa57b192a97e953c50aee285171427d8a019bf4a95fa4ff0b8bd85c52c2da9616d2b0b4bd85a52c2c14dfa4fb072a98393cc1c0c5fa4cefd03780c5ec062960217b0107d7e819bf82a5fc132fd0260093bbec14df04faf907d7c01900499cb117ef169178a48bcc0c5e2522f12892c45bbadb05d6982eb2d975960bac304b115ee569172a48b94a45ca512e50912c453b85a35c28eae10732c352b662f5bc512d98a56cb5eb65a95b28ead90732c34ab49a95ac8d2d269569246b491eda40a6584a563c5eb3ca258f14acd46963b52b1da558e97ac74a563a3db1c14cb092ac46c162260960afd84142c068b60049960af5769b2bb2995d93caec964b056eb58d95ac60ad5a856a942b50c12c157accae55a992ad2b956954ab4a655a4f2ad0312c153a60af5305769829b4c146a60a2d30512a52894c13da8ca25304b6a029950144a600d530066980314c84ca64225320f2990594c016960a9528d62944b14a048960a7d1c9728e2994713ca3ca651c062582973ec5e9f6294fa57a890313e9529f4a34fa4f67d25b3e81a9f40cd02d3a816853e8189f81e4fc0b27d02d2c14a9e9a44f49225828f3545e9dc1c4d514a756993535a9c1a84e0942702a1380509a9ab4d84f26c259360189a9a74d41065828d3414c9912a4c8532642793212c960a1cb006e5c6a52e34a971294b892a5c0bd2e0469600ccb2132590792c01300491caa4a2550492623394898ca44a64c07d26a329349f49c5124d2652602e00425c3ed4e472712383891c1a43ed2e1f4a721128908144840921f4971f8288fc1243e8ce3d0d90f84b87c23c72906392830f84687c1fc64d4a326951924a8c9234644a61f07d1686c8b42a45a0f22d0590f83387c17c4a94a254951294a894a344a4fa252650f82e88036440152200991002c87c1180210de68bd0e04579a294304e2180710c034799a9bccd2e132510982884c123cc94de6497072548381441c091e64670646c7982fc1292609292f305e81c2a3cc14e020bb010458081f4040b9e60a4f303f7e62f3f3149f96a4fcb4a7e52f3f2949f9252f303e7d42a3ea0f1f5058f303379817bd7179eb8a4f5a527ad253d6579eb2a4f593e7ac993cc0b9e70a8f384c79c163cc08c01076f1254788943c4091da466ef93177c94bb40f9db464ed93e76c993b40b8010668645f74da43a6521d5058e984874c2221916dcd6c0e6a60734b039a1b1cd0c08645771da438e921c7290e384871c2221914dc368ce1a3970c9d218d49bb8bce00446ee29376d79bb6a4dda396ec9d218d29b5498da9286dc2236a0a1b50488625b6c8143640910c4a6d78286bc1221892daa498d51286a8143540910c486d403467da934c0d19f694cfa5e68d2233e9499f494cfa4667c952188c5966a4ce134659a533449196462cb1466589eb2c4b90c2a4c445e64c2231114991268c4352621a531a9118d248c4231620af3105498827ac412e430a530ad81852c08605f60ca8300d1580292c01214302f2f65b17b098bd82c5ec0e21816d758d8bac605d5a82ea981752a0860575cc2e2da5916d0b8b68545b4262da0f16d0588605355918aac179560baab04d558232ac11565242ab04458c222ac0f55605caf84c57c222ac0b556058ad04c568222b40f15604aab84455c122ac0750c0a4a9358549242a45610c09ea615c5302629c1314c078a602c43025a751793a8a49d2314e82f28c0b13a0a49d0464e81ea740b93a05a9fb4e4fda12740b13d0789d0254ec122740750c0949bb484dca421811d238bc9a13848e29264d31236b496b504b52825a5412d0a091b564a41e2520b12903891b4e48ca0a464e5232629223848c90a18119210988e9544742623a0b11d0388604346da02180bd106a48834a4412d220909102bc88152440a5220519100a48804a4301721a1310d058860230041180517d054908294841c1e20a121050880145b3fdb01fe980ff2c07f86c3fc3000515cf96907ca483e4a41f2120f9088014533cd1c1e64e0f5088798383cc1a004d6cf007078034009a99da0e0ed0680134b3a11c1d04e0e807074034009a19c8918e447c7212a009291b9178e10886e4523712f1b8948dc47c6e12a009251b40d0d16a46c034345a51a2978d548868a52345251a2918d1254012323212919c490c84946612432119190518c827c6412d008a9175178c50885d45230c92174948ba4945fa442fc921748c8ba2bc5d1522e89f1744b4022945c03427da916c0d09f6945a12427d291644909f4945624e2bd1a158908ac4745623627d181544809f2bc5323029c9014c5109f2a45223027ca51424e0a12404f94627c968044c89c4c04e1600082f9349409568a4aa492549112c480950440105e240b61200f0900584801c0082d9151b08a8c04536022928114540020ae4405c208b2104170820a84104c2081e1040b0020a633a321fd180ce4c8670bc3385d19c268ce1186708a3b1221dc900ec088670883383e1c8260e41106707a3383c1b8260dc1106706a358441ac1a0ce0b4680883403419c0e8041486369031a5818cac00413c5d2b83004c174260ba0f05d0580104b1262f093148494642c230124990921785507824852124230920f84907a27b4e13da10920f04906a26034124168940d04903a0104a1192408c5200208e17c5e10d1c05f1484169817b5a0f1a80789403c2a01e0500bdab0700f0380581c01c0bda705e9042f47217a310cd1c05e48830470181200bc110041182d098149540a41e0520b029038010430992004c5000207e0db5a06da10369781b4a40da4a06d230365481b2940d85206c250040f8180780c02c00819806d480369401a5200d25006548032940185e030220180f00c0580601c00c290100f0080580401c00c250061180307a0182d00c0e8040c8010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 978 bds_17 (dagTraceF m_17 s_17 8 f_17) (cur_17 0) s_17 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_0 : treeBlockF 0 32 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_1 : treeBlockF 32 64 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_2 : treeBlockF 64 96 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_3 : treeBlockF 96 128 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_4 : treeBlockF 128 160 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_5 : treeBlockF 160 192 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_6 : treeBlockF 192 224 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_7 : treeBlockF 224 256 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_8 : treeBlockF 256 288 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_9 : treeBlockF 288 320 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_10 : treeBlockF 320 352 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_11 : treeBlockF 352 384 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_12 : treeBlockF 384 416 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_13 : treeBlockF 416 448 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_14 : treeBlockF 448 480 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_15 : treeBlockF 480 512 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_16 : treeBlockF 512 544 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_17 : treeBlockF 544 576 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_18 : treeBlockF 576 608 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_19 : treeBlockF 608 640 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_20 : treeBlockF 640 672 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_21 : treeBlockF 672 704 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_22 : treeBlockF 704 736 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_23 : treeBlockF 736 768 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_24 : treeBlockF 768 800 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_25 : treeBlockF 800 832 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_26 : treeBlockF 832 864 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_27 : treeBlockF 864 896 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_28 : treeBlockF 896 928 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_29 : treeBlockF 928 960 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_30 : treeBlockF 960 978 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) = true := by decide +kernel
theorem nj_17_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_17_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_17_1 h1 h2)
theorem nj_17_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) i = true := block_join nj_17_1 (fun _ h1 h2 => treeBlockF_at nb_17_2 h1 h2)
theorem nj_17_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) i = true := block_join nj_17_2 (fun _ h1 h2 => treeBlockF_at nb_17_3 h1 h2)
theorem nj_17_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) i = true := block_join nj_17_3 (fun _ h1 h2 => treeBlockF_at nb_17_4 h1 h2)
theorem nj_17_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) i = true := block_join nj_17_4 (fun _ h1 h2 => treeBlockF_at nb_17_5 h1 h2)
theorem nj_17_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) i = true := block_join nj_17_5 (fun _ h1 h2 => treeBlockF_at nb_17_6 h1 h2)
theorem nj_17_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) i = true := block_join nj_17_6 (fun _ h1 h2 => treeBlockF_at nb_17_7 h1 h2)
theorem nj_17_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) i = true := block_join nj_17_7 (fun _ h1 h2 => treeBlockF_at nb_17_8 h1 h2)
theorem nj_17_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) i = true := block_join nj_17_8 (fun _ h1 h2 => treeBlockF_at nb_17_9 h1 h2)
theorem nj_17_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) i = true := block_join nj_17_9 (fun _ h1 h2 => treeBlockF_at nb_17_10 h1 h2)
theorem nj_17_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) i = true := block_join nj_17_10 (fun _ h1 h2 => treeBlockF_at nb_17_11 h1 h2)
theorem nj_17_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) i = true := block_join nj_17_11 (fun _ h1 h2 => treeBlockF_at nb_17_12 h1 h2)
theorem nj_17_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) i = true := block_join nj_17_12 (fun _ h1 h2 => treeBlockF_at nb_17_13 h1 h2)
theorem nj_17_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) i = true := block_join nj_17_13 (fun _ h1 h2 => treeBlockF_at nb_17_14 h1 h2)
theorem nj_17_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) i = true := block_join nj_17_14 (fun _ h1 h2 => treeBlockF_at nb_17_15 h1 h2)
theorem nj_17_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) i = true := block_join nj_17_15 (fun _ h1 h2 => treeBlockF_at nb_17_16 h1 h2)
theorem nj_17_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) i = true := block_join nj_17_16 (fun _ h1 h2 => treeBlockF_at nb_17_17 h1 h2)
theorem nj_17_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) i = true := block_join nj_17_17 (fun _ h1 h2 => treeBlockF_at nb_17_18 h1 h2)
theorem nj_17_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) i = true := block_join nj_17_18 (fun _ h1 h2 => treeBlockF_at nb_17_19 h1 h2)
theorem nj_17_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) i = true := block_join nj_17_19 (fun _ h1 h2 => treeBlockF_at nb_17_20 h1 h2)
theorem nj_17_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) i = true := block_join nj_17_20 (fun _ h1 h2 => treeBlockF_at nb_17_21 h1 h2)
theorem nj_17_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) i = true := block_join nj_17_21 (fun _ h1 h2 => treeBlockF_at nb_17_22 h1 h2)
theorem nj_17_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) i = true := block_join nj_17_22 (fun _ h1 h2 => treeBlockF_at nb_17_23 h1 h2)
theorem nj_17_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) i = true := block_join nj_17_23 (fun _ h1 h2 => treeBlockF_at nb_17_24 h1 h2)
theorem nj_17_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) i = true := block_join nj_17_24 (fun _ h1 h2 => treeBlockF_at nb_17_25 h1 h2)
theorem nj_17_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) i = true := block_join nj_17_25 (fun _ h1 h2 => treeBlockF_at nb_17_26 h1 h2)
theorem nj_17_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) i = true := block_join nj_17_26 (fun _ h1 h2 => treeBlockF_at nb_17_27 h1 h2)
theorem nj_17_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) i = true := block_join nj_17_27 (fun _ h1 h2 => treeBlockF_at nb_17_28 h1 h2)
theorem nj_17_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) i = true := block_join nj_17_28 (fun _ h1 h2 => treeBlockF_at nb_17_29 h1 h2)
theorem nj_17_30 : ∀ i, 0 ≤ i → i < 978 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) i = true := block_join nj_17_29 (fun _ h1 h2 => treeBlockF_at nb_17_30 h1 h2)
theorem nc_17 : ∀ i, 0 ≤ i → i < 978 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 978 (dagTraceF m_17 s_17 8 f_17) cur_17) i = true := nj_17_30
theorem lb_17 : LowerBin m_17 s_17 g_17 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xffff0000ffff
def s_18 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_18 : Nat := 0x153f000057ff
def ep_18 : Nat := 0x42c000000000000000000000002a000000a80000040c0000020000001030000002000000150000005400
theorem epk_18 : ep_18 = edgePack 0xffff0000ffff g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 6, g_7), (m_8, s_8, 6, g_8)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_7
  · exact lb_8
theorem sub_18 : ∀ b ∈ bds_18, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 6 f_18) (cur_18 0) s_18 6 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 6 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xffffffff
def s_19 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_19 : Nat := 0x151f57ff
def ep_19 : Nat := 0x42e000000000000a00a800000000040e020000000000101002000000000015105400
theorem epk_19 : ep_19 = edgePack 0xffffffff g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 6, g_11), (m_10, s_10, 5, g_10), (m_9, s_9, 5, g_9)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_11
  · exact lb_10
  · exact lb_9
theorem sub_19 : ∀ b ∈ bds_19, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := fun _ => []
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 6 f_19) (cur_19 0) s_19 6 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 6 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xffffffff00000000
def s_20 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_20 : Nat := 0x111f153f00000000
def ep_20 : Nat := 0x42000000000000e002a00000000000e040c0000000011101030000000001110150000000000
theorem epk_20 : ep_20 = edgePack 0xffffffff00000000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_20 : KnownBin bds_20 := by intro b hb; simp [bds_20] at hb
theorem sub_20 : ∀ b ∈ bds_20, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_20] at hb
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_20] at hb
def cc_20_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe40e40dc2dc0dc0d42d40d40d40d40cc2cc0cc0c42c40c40c40c40bc2bc0bc0b42b40b40b40b40ac2ac0ac0a42068001 0x1e35c3a6a06c0b0d012164582a8a04c0f0901a0e13c1a2602c1305022062380a4600c170102a6834fce69790d1ee9a1d824fa64974891e8921d023f9e477208de2919c414f86296f051dc8a1b413f5e276b84dd6899ac12f56256a049d0891a004f3e0967011cc8219803f2e076500dc88199002f1e0563009c48118801f0e0361005c08098001f 12 4095 6 63 11 2047 19 524287
def cc_20_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0c0969090828080808064606060604440404040404032303030303030060000 0x84d720b5080971fa507c171e85076061d014708e1ba346c0e1a834665719154620618014540f148304e57131544a5312144460611014 8 255 3 7 10 1023 18 262143
def cc_20_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xb086808080806460606060444040404040404040404016101002000000000000 0x3191c62234c2271804d2f81c5e034b82916c512d02459044ae49958912a814540249c8b13514260a64b1409409924102381446024 8 255 3 7 11 2047 19 524287
def cc_20_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8888200000 0x332e6550 4 15 2 3 7 127 15 32767
def cur_20 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (cc_20_3 (Nat.sub p 96)) (cc_20_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_20_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_20_0 p) (Nat.blt p 32)
def f_20 : Nat → Nat × Nat := unpackForestF 0xb4f02d2f285cca1400b47bc8e2f234bc4e2f134bc0e2f03402d0ec948b2512c848b21100a4fa8932a244a80a2a0240292c0a470290c0a3f028ee4c5893142494c92502484c921000a378c0a23024028cc094f0252deb5c7ad41ea5c7a941e85c7a140094774061d0140250daa386a8d1a8386a0d0093f605718154600618014024ec0937024cc092f024ad483c520c009274457111544453111444406110140248c084f0212ceb5c3ad400847340b0d0240210c083f020ecac582b1400837240f09034020cc082f020ac693c1a4c008271413050440208c081f0206c2a380a8c008170417010540204c001f 7 11
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 105 bds_20 (dagTraceF m_20 s_20 6 f_20) (cur_20 0) s_20 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_0 : treeBlockF 0 32 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 105 (dagTraceF m_20 s_20 6 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_1 : treeBlockF 32 64 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 105 (dagTraceF m_20 s_20 6 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_2 : treeBlockF 64 96 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 105 (dagTraceF m_20 s_20 6 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_3 : treeBlockF 96 105 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 105 (dagTraceF m_20 s_20 6 f_20) cur_20) = true := by decide +kernel
theorem nj_20_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 105 (dagTraceF m_20 s_20 6 f_20) cur_20) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_20_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_20_1 h1 h2)
theorem nj_20_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 105 (dagTraceF m_20 s_20 6 f_20) cur_20) i = true := block_join nj_20_1 (fun _ h1 h2 => treeBlockF_at nb_20_2 h1 h2)
theorem nj_20_3 : ∀ i, 0 ≤ i → i < 105 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 105 (dagTraceF m_20 s_20 6 f_20) cur_20) i = true := block_join nj_20_2 (fun _ h1 h2 => treeBlockF_at nb_20_3 h1 h2)
theorem nc_20 : ∀ i, 0 ≤ i → i < 105 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 105 (dagTraceF m_20 s_20 6 f_20) cur_20) i = true := nj_20_3
theorem lb_20 : LowerBin m_20 s_20 g_20 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def g_21 : Nat := 0x111f153f151f57ff
def ep_21 : Nat := 0x40042c000000420000042e0000e002a000a00a8000e040c040e020011101030101002001110150015105400
theorem epk_21 : ep_21 = edgePack fullMask g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 9, g_17), (m_13, s_13, 8, g_13), (m_16, s_16, 7, g_16), (m_18, s_18, 7, g_18), (m_19, s_19, 7, g_19), (m_20, s_20, 7, g_20), (m_15, s_15, 6, g_15), (m_14, s_14, 6, g_14), (m_10, s_10, 5, g_10), (m_12, s_12, 6, g_12), (m_7, s_7, 6, g_7), (m_3, s_3, 5, g_3), (m_2, s_2, 5, g_2), (m_1, s_1, 4, g_1), (m_9, s_9, 5, g_9), (m_8, s_8, 6, g_8)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_17
  · exact lb_13
  · exact lb_16
  · exact lb_18
  · exact lb_19
  · exact lb_20
  · exact lb_15
  · exact lb_14
  · exact lb_10
  · exact lb_12
  · exact lb_7
  · exact lb_3
  · exact lb_2
  · exact lb_1
  · exact lb_9
  · exact lb_8
theorem sub_21 : ∀ b ∈ bds_21, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_21_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe1036c6db03681d31f481d2032c7c80f1c1c607180ba32e80b70edc0b702d81b602d41b502d01b402cc1b302c81b2026d760ec87f0180001 0x4a480402b807c53003ca401e144009280016d000a0a801c14c00d29006c510024a0005818009028018150054b301915e03028c00e4b802c2d00505600b03200e50002c0c00481400b0900165100892500a96a0152cc0545780a0a900594a00b0b401015802c0d00581902602c01604408928004a4000b2a0038d80061ae00a25c00d4b80181300262f005c5d01e6d4034d98025af004b5201669c024d0804d35009a660094bc0129480352700824d00d49801c91403521005a3e00b47a0140e4020188048290090421395ac252b384846b0888d41051981ea2f03b45b0728a60c9148171b5809b6a0586ce026d98151af806b5e04e6b601ed68129ab807b560426a601ad4802da7805b4e00b69a02a5ac01cb380395f03a2b600e55c0d0a980394f02e29205850c090a080393f0202760124e40249980493100b0d601219c0242f80585b00b0b401215c0182b00585300909e01612402c2180584100907e0160ec01c1c80383300706201207c01c0d8038171aead634559c63a358c24671788be2dd16c59a2b8a34530154d600e99c01d2f8a025b0074ae26c94c01d2789824b00748e24890c02cb58049670092be01656c02cad0049570f42ac01654c024a786e14e00b29601251c02ca180594200925e0124b401c9580392a00724e00e4980249280586b00b0d401619c3603300585f0c00bc01616c02c2d00585709e0ac01614c02c2900584f00409c01612c02c2380584300b0840120bc0241700482d00703e00e07801c0ef9945bef48afd88d6fa89abf4234fe40697c60d1f749a1ee615bd862afac853f480a5e87147ca62879044ff0b89de111379be26730816e4d02bc5804f752096c4c11d6d821a8903f48c0768a80dcb001990901f1ca03636005c0080980003f 14 16383 6 63 11 2047 23 8388607
def cc_21_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb40a0a9e19079007ca7a17a07a07a07a07a05155005005004084003a33a02c72a12a0224220166160141140048021001 0x202333c45e0f6b41ed59f9a2be1490b0b42c1582c24858480b6881b1b03e323c35c0d69816d202da205b400d8d81f1903da605b480b68816d01d09c039340b070120d02da22b45d0f8b41f159322ab836a6e6cc1ed342da505b460b68a16d11b09d351396826c504c42c2d090560b074160e5981b05831138e8c4db181b22f35c092700e4d01c1c048340b8f0b51a04db42b4600b8a0a4da035b007b54100c81616121aa2946c0f8c8a0d7035a605c604c8a01adb03dac233500e0a890d70363623464446b81ed30249c0393407070120d02da204938 12 4095 5 31 11 2047 19 524287
def cc_21_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa2214402840c98e9301240610742008400fc19f40be807d00f805d4397c6280e4e049c01380220a44007030d021a0034002880402080000200000000 0x3e2d07c56136d426d982dad05b560f69c1ed341c9edf1390726b4c4c4241e858390906a160c42c0c07c5a0f8ac32da865b307b5eba6ba1ed383da6dc139a2262221382c21058390b062161001d2e83a55152d42a5983caf5a15db229d445081c970792d1109c161082c0c85811ae2d81e592b0ae079540b0301205024225215c094c1505b024b407964a62c01e56288a807d6b13ad41f59c3eb307c6b198d41f19c3e3305c5f0b8bc1717465b58cb670f6be1ed6c3dac87b570f6a778d443da787b4b0f6921ed1c3da1db341152d60e59c1caf8395d092b6125641cab839550f2a6125441ca78794b0f2920e51c3ca1d81410727f544ec1c9bd01330b0d61219c242f8485d070b60e164242b848550b0a60e14424278584b0b0921211c2c21858410907e220f82c1d848370b066160c8240f8381b0702ee114035ae0cb58196a81ad402c2c048540b689351c261be07b780f6e92cdc04e3a05b48922700e4d02c1c048340f6a8161216a3287c5a0f8ad1cd79c1a905b4a8c2742a4e4549b0a9310b0b43c1582c1d058398a06c160c465a20e054868c308db43da507b46152c2161842c250d046 15 32767 7 127 11 2047 19 524287
def cc_21_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xb181ad88ad01aa068db98d808d808b848b808b80878887017d937d807a867903622e5d0a462e46003f0e3e81339633802c8e2c80298629012900248900490000 0x603c03a647f16c049647e15c079540504c05818048140484403a6c7c16c049640404c0481c0481004d6b04d670cc6b07c6704c5f04c5e05c5d8f36b8b36704b5f04b5b04b5904b5704b53883518534f07b4b07b47823430a96b039670395f0395d0495b0395703955049530394f0794b03947801430393f7d13b039377b1330586b0586a058670b8660485f0485e0585d0584f0684e0584b0584705843058420583f0303e0583b0583705833058320481f0481e0481d791380393405838780347346404b4c05b4476138039340886405838750340393404c5e04c5d05b5905b5107b49733410795e0395d0395c03955079520394d039450585d058550584d058450481e0481d03a4c0494c7114408864058180481403a440394c039440dd6b08d677746b08c5b7445304b6b04b6704b5f04b5b04b5a04b577235604b5304b4f05b4e04b4d0a96b039670395f0895b03957701530394f6f1430393f0393d0493b0393703935049330586b058670585f0585b0585a0585708856058530584f058430483704836058350481f0481e0481d06b5e07b5a07b5606b5209b4e09b4d0a9390585a0b8560583905d6e09c6f07c6d09c6b06c6909c6707c6509c6306c6109b6f09b6b09b6909b6709b636d3610bb4f0bb4b0bb470bb430496b04969099590394f0a94b039470a9430393f0a93b039370a9330386b03869058590484f0584b0584a048470b846058430483f0583b04837058330481f0381b038170bc6a0bc6608b6a0bb6606b5608b5506b4e06b4d6b139089310585a0685605839058310394c0bc6a0bc6606c5e06c5209b6a09b6605b5e05b5206b4e06b4d0394d039450393d6913903935631310585a068560483d05839048350583103a5d03a550896a0a96606956089556714e089420392e0692d0385a06856058190581104a580696c089640695c65154038580481408968069600695c63158621540495003858058180481406d6b06d6a06d670bd6606c6b06c6a06c6709c6605c5f05c5e05c5d0bb6b0bb6706b5f06b5b6a35906b5706b5306b5106b4f06b4b6834906b4706b4306b410a96b039670395f0695b661590395706953069510394f0394d0694b04949039470394504943049410393f6413b03937611330586b048670485f0585b0585a05859048570685605853058510484f0484d0584b0584a038490384804847068460484503843038410483f0583b04837058330481f0381b03817 16 65535 7 127 11 2047 20 1048575
def cc_21_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x8114fd15f222fbb5d08ae31191224340127f04ea51c441ee83c047608d07198232046400ac715022a0032885c20b0211141e10381038e06040030000 0x59500494c059400686c59064058501c04c058489f0440584003a340592c0686c0481c0481003a6c03a640793c0592c03b6d08b6a03b6603b6503b5e973520aa7a0aa7603a6e03a6d9e25e9425203a3e08a3d0596a801667015e059520493d0393a0393603935039340492d0592a05929059289d1260492504924059210587a0a8760686e0586d0686c0586a078660586558064058621a05e058520383e0483d0482e0482d0482c0582a05829058289c02604825048240582205821058200381e0381d95234049240483404824952587e1640595804954039240686c560640685c0585808854058501904c9a36a03b6603b5d0aa769926e08a6603a3e0596a7d1660493d0393a039360393503934059290592804925049240587a0a8766406e0586a55066058620585d1705c0383e0483d058290582804825048240381e0381d08a64049240483405968059580495405868058600685c05858088541504c048249523c05928049240686c510641405c0482c0582804824058200592c1305c0481c048100ab7a03b7603b6e9736203b5d03b550aa7a0aa769626e08a6a08a669426203a5e03a5d0596a7b1666f15e059520493d0393a03936039350492d0592a0592905928931260492504924059210587a0a8766106e0586a50066058621605e0585d1205c05855058520383e0483d0482e0482d0482c048250582205821058200381e0381d0b844048149136c04b6490138039340f04c0983c05830039440e03c04d7c8e57007c7c8d4708c07c058700d03c0393407c5a07c5605b5a05b5604b4e04b4d0393d8a13a8913603935039340584d058450583d058350481e0481d039340c04c05b408746c0585005848860440b03c068440a03c048148436c83138039340685c0904c0683c058300384403a6403a548116c0685c0481c04810 15 32767 6 63 11 2047 20 1048575
def cc_21_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xde09af3720fe400c2977b2abcec9b8908b162e1463aa07482e901bc5b7806a14cc21825b0405432a11d400a8004c8e960d0c8127d24803e2c05e0002 0x5928049243e05c0482c09c6a09c6606c5e05c5a05c5605c52049490585a860560384a038490381a03816bf576ba56e08c6abe25903a550596a85166059590595804955049540492d0392a03926049250587a0b8760686e0586a0786605862058590585805855bd0540584d3d04c0482e0482d0381e0381d9524803a4405948049440686c078643c05c0684c05848bb044058400393405928049246b06c078640483c0482c0582804824058200dc6a0dc6608c5e08c5209b6a09b6605b5e05b5206b4e05b420393d0493903935049310585a078560884e058420783e0483d03839048350583203831038300481d0381a03816048150dd7a0dd7608d6e08d6208c7a0dc76ba45e08c5d03a4db924903a4508a410596a079660895e059520794e0494d0494c05949049450594205941059400492d0392a03926049250587a0b8760686e0586d6a06c0586a078660586507864058623b05e058520784e0584d0784c0584a05849058480884605845b80440584205841058400482e0482d0381e0381d039380393405928049240482c0595a079560492d0592a08926049250585a078560482d0381e0381d09d6a09d6607c5d05c5905c5505c510db6a08b4204951038510584a078460de7a08d6d0dc7a08c5203a6d03a6cb6261b52600496d0496c05961059600595a079560492d0392a03926049250587a0b8760586db406c05861058600685e0585a07856058520482e0482d0381e0381d04824b224803a4405948049440686c0c8643805c0684c05848b1044058400497c05970af07c058780987405870098640685c0c8543704c03a4405948a81440686c3605c0684c0584004824039380393405928049240686c5c0643505c0482c0582804824058200595a831567614e059420492d0592aab126049250586a0b8660685e0585d05855058523a04e0584d05845058420482d0582a0682604825048240381e0381d9534c05938a71340686c3405c0683c058300481405b4ca8138a71340686c3305c0683c0583005c6407c5c05b4c09b6a09b6605b5a05b5607b4e05b420393d0493903935049317504e058420483d03839048350383108d6a08d66b047aae47608c5e08c5d03a4dad24aac249aa248a924603a4503a44942410596a821667415e059520494d0594a0594905948a61460494504944059410492d0392a03926049250587a0b8760686e0586d0686c0586a07866058655b064058623905e0585d3205c05855058520684e0584d0684c0584a0584905848a504605845a40440584205841058400482e0482d0381e0381d952480895c0494c059406706c078642005c1f04c05848a2044058400ab7a03b7603b6e03b6d03b6508b629a35a03b5608a7a0aa7603a6603a65a125e08a5203a3e08a3d0596a079660895e059520493d0393a03936039350492d0592a0592905928089260492504924059210587a0a8760686e0586d6606c0586a078660586507864058621d05e058520383e0483d0482e0482d0482c0582a05829058280882604825048240582205821058200381e0381d04b4005840 15 32767 6 63 11 2047 20 1048575
def cc_21_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x81a138d01c00cde046e02302dd46768a3244c0a1424f7267a823a06964d8af06528a278393c00892a4401208310204731c1e370ec0876002f181388028e8120409000009 0x7d6b07d670ac6b0ac6707c5f07c5b07c5707c5303a6b03a6703a5f03a5d03a5b03a5703a5503a5303a4f03a4b03a4703a430796b0796a07967099660395703956039550794fdf14e0794b0794707943079420392f0392e0392b0392a039270392603923039220486b048670485f0485d0485b0485704855048530484f0484b04847048430382f0382e0382b03823038220481f0481d0481b048190481704815048130481106d6b06d670ac6b0ac6706c5f06c5b06c5706c5303a6b03a6703a5f03a5d03a5b03a5703a5503a5303a4f03a4b03a4703a430696b0696a06967089660395f0395e0395d0694f0894e0694b0694706943069420392f0392e0392b0392a039270392603923039220486b048670485f0485d0485b0485704855048530484f0484b04847048430382f0382b038230481f0481d0481b04819048170481504813048110696c079640394c0794803944039400896806960079540485406a6c08a640895c0792c0ad6b08d670ac6b08c5bdc45303a6b03a6703a5f03a5b03a5703a5303a4f03a4d03a4503a430a96b0996a0a96709966db15f0695e0895b0795a0895707956da153069520394f0394e0394d0392b0392a0392703926039230486b048670485f0485b04857048530484f0484d04845048430382f0382e0382b03823038220481f0481d0481704815048130ad6b08d670ac6b0ac67e345f08c5b08c57e045303a6b0aa6a03a6703a6603a5f03a5e03a5bde25a03a5703a5603a53dd25203a4f03a4e03a4b03a4703a43d92420396b039670395f0395b03957039530394f0394b03947039430392f0392e0392d0486b048670485f0485b04857048530484f0484b04847048430382f0382e0482d0381f0381e0381b0381903813038120481108e7508d750dc59b045103a5d0aa5903a550aa510596a0c9660495d0595a05959059580c9560495504954059510d94e059420492d0392a03926049250686e0586d0686c0586a07866058650c864058620685e0585d0685c0585a05859058580c856058550c8540585205851058504e04e058420482e0482d0381e0381d038300494c059400b86c078644d05c4b04c05848d6044058400595a079560894e059420492d0592a08926049250585d0585a07856058550482d0582a0782604825048240381e0381d039340483405c69d33694b3610396d0496903965049610486d0386904865038610584a0784608e7e08d6908c79d547108a7e03a7d03a7c08a7903a7508a720aa71d42700897e0497d0497c05979049750597205971059700595a079560894e059420492d0392a03926049250887e0587dd207c0587a05879058780787605875078740587205871058700685e0585d0b85c0585a078560585507854058524a04e058420482e0482d0381e0381d05c50058580484405968059580495405868058600685c05858d0054058504704c03a4405948cb1444605c0984c05840048240595a901567914e059420492d0592acd126049250b85e058524904e0584d05845058420482d0582a0982604825048240381e0381d0481405b4ccb1380a9344505c0983c0583005b4c06b5e07b5a07b5606b520393d0493903935049317804e058420483d0383904835038310dd6a0dd66cf46e08c6a08c66b046203a4dce24a0aa49cc2480aa4603a4503a440aa410596a8f1667715e059520494d0594a0594905948ca1460494504944059410492d0392a03926049250b86e0586a0c866058624805e0585d4405c05855058520984e0584d0984c0584a0584905848c904605845c80440584205841058400482e0482d0381e0381d04824c625803a548d16405958049540686c0c8640685c05858c5054058504304c07c6d06c6907c6506c6104961038610584a8c04608d7dc45710dc5a03a7d0aa710497d0497c05971059700595a8b1560492d0392a03926049250587dc307c05871058700b85e0585a0c856058520584d4104c0482e0482d0381e0381d0482403a7cc12700497c05970c007c0587809874058704004c 17 131071 7 127 11 2047 20 1048575
def cc_21_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x8481c2402061902817d4838eb9c308d7945b612ae59510c86c441441fa20f9087c013dc09e218ee0677003b409da00ed0073862c1b8eaec6a16279b13808784812540012 0x3a440342600e1000925a0492501c3502a1980d0bc038527402700e109fa04c0382502c0f00e0740769809b6a04db300ed68076ac07b4e01da100e4f4072720393501c988120f40b0720483502c1880e0780702408d6a046b302b1e8158ec08c5e0462e80e935fc49403a497e12400e9180748a03a4401d208125340b2920494502ca080e4b80925a0392501c9100e1e8150ec0686e01c3501e198070c4f105e01c2901a1380709a0684c01c2500e12407090fb04601c22be8110070840384101c2000e0980704a0581e01c0e81b174156d40395d02c2882b1a8158cc06c5e03629026da8136cc03b5e01dae80ed70076a406b4e035a680e4f4072720393501c988120f40b0720483502c1881b5ac0dace06c6b0363501b19c138cc03c5f01e2f00f174156d60ab67035af81ad740d6b606b577c1aa81ad4c0d69e06b4b7b9a481ad1c0d68606b4101cb580e59c072be0395d01cad80e55c072aa0395301ca780e534072960394901ca380e514072860394101c9f80e4ec0726e0393302c3581219c090be0585b02c2c81215c0b0a605851024278121340b09605849024238121140b086058410241f8160ec0906e0583301c0f80e05c0702607c5a03e2b026da8136cc03b5a01dab00ed54076a807b4e03da680e4f4072720393501c988121340908a0483d02c1c8120d40b0620381e01c0901f1780728a0584902c2400e0780702407d6b04eb501f59c0facc07c6b03e3380f17c078bc03c5d055b582ad9c0f6be07b5b03dac81ed5c0f6a6f535103da7bd0d340f69607b4703da281ed0c072d60396701caf80e574072b60395901cab80e554072a60395101ca780e534072960394701ca280e50c0727e0393b01c9b80e4cc0b0d6048670242f8121740b0b6058590242b8121540b0a6058510242781612c0b0920484702c218161040907e0583b0241b8160cc0703e0381e01c0b80e04c0702406c6c03e3201ad300769003b4401da00160e00906806c6c03e3201ed300769003b4401da03a04e007268ef368035b001ed500b0b0eb35401c9a3bd1b00f8c8ee35c035a60160e00906806b6c03dac3a8d41d66b806c6c752323a4d700f698e813801c9a02b5ac15ace0ac6b7922dbc514c156d609b6a055b3826d99e06be06b5e769ad81ed69d86ae07b56739a981ad480769e03b4e01da680e5ac072ce0395f01cad80e55c072a60394f01ca680e514072860393f01c9e80e4dc0726a0393302c3581219c090be0585b0242b81614c0909e0584902c218161040907e0583b02c1c8160cc0b0620381f01c0f00e05c0702603812056b582b59c158d60ac6783a2fc0916dfe8aef945301d3580e99c074be03a5b01d2b80e94c0749e03a4b01d2380e90c0b2d604967024af81656c092ae05953024a781652c0928e0594301c9780e4b80925a0392701c9280e48c072440386b01c3500e19c150cc0385f7b02f00e16c070b4038577982b00e14c070a40384f7302700e12c0708e0384301c2100e09c0704c0382501c0f8160780703a0996a04cb300e578072b403956034a900e4a80705c038220240f01207415aec08d6e0463502a9e8074ec03a6e03d3500e9980d4c403a597212c00e954074a80395901caa80e4b80725a0485902c2c012154090a80382e0241680e07807032038120240880e510132d40996601cad00e5580729c0794201c9700e4a80724c0392201c1700e0a407044048210240e8120640902a04811046b5023598158f40ac760462f023174154f403a7601d3701e9a8074cc06a6201d2f3709480749c03a4d01d2638892807492e124801d2300e9140748806a4201d2081a9000729a0394901ca280e5040725c0392d024268121240908a0484101c170120b40703c0381901c090120440f8b407c5604db5026d98076b403b5603da701ed340727a0393901c9a80e4c40907a048390241a8120c40703c03812 17 131071 7 127 11 2047 21 2097151
def cc_21_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xca8d9503241e288c5018a031015d92b3212de65a04ac2958126164c049808f111b0e36043cc70dca2fd2e59e1f3c007800e43189019602a204050020 0x468970092580592401c1a0160623e02803a448c8a6016060076a91825c8e8b601e5900b2500492002c0c4700500f2a91901403e2d01f158136d409b66035af01ad480969c04b4d8d0a4c605040b272059310242b0121540b09a0584502c1e8160d40f8b407c56025ad012d580b69c05b4d01ca680e5140727a03935024268121140907a0483502c0f01207411ad607d6706e3583719c118be07c5b03e2b82314c154d603a6701d2f81e96c074ae08a5301d27c7892c0748f1b243024b58125a8092ce0b966024af81a578092b604957024a98125480929f1714e024a581251c0928604942024978164b80925a0586b02c3381215c090ac0485502c27c581380b0960584702c218161080b05e0382b01c1500e09c0704c058230240b8120580b02a049488a0a2012522242880886402c24012112184c91015c02496016490110c80383402c0c43c050070680381801c0a013178098ba0595902ca881e526182820585d02c2a8161340b08a0483e0241e8375ac11acf1346b0462dc4514c154d603a6701d2f82296c074af0e25301d27c3490c092d604967024af81256c092b404957858ab01254c0929e04943024978164b80925a0586b02c3381617c0b0b60585a02c2b8221580b0a60484f024270121340b05e0382b01c1500e09c0704c058230240b8120580b02a0dd6b046b3d711aeb48cf5745f0462d82315ea48a60aa6b01d3380e97c114b603a57a692980e93e9249603a47a21218125ac092d404967a18b301257e802bc0495b024ad01255e642ac04953024a901253e4029c0494b024a381250c092840492f02c970124b4090d6048670242f81216e2a0b4048570242b01214c0909e0484e0242581211c090870a04201c1580e0a8090520382701c1301208c090420381701c0b00e054138d409c660362f00f168078ac03c5201ca28161280b0920381e01c0902b5da08adc08c6a01d2c80e9540b2b205958024aa8125500725c0492d01c9280e488070f40a8760343700e1b40d0d80386a03c3300e195e80c80386201c2c80e160070ab0805401c1300e0940b03c0381d8312400e9100d098038488282200e100136d409b6601daf00ed480d69c03b4201c9e80e4e40726a039310241e8160e40906a058310240e80e05415af40ad76046b7023588118f40ac768222f0231740749a03a4901d2280e9040929a0594a02ca48165201128c04945024a20165040725c0492d01c9280e488070f40a8760343700e1a80f0cc038627902f00e1480f09c0384d03c2600e12807092038480442300e116060880384201c2080e1000704c0382502c0f00e0740925a0492501c2d01e1581104c0382502c0f00e07413ad409d6603e2e80f164078aa03c5101cae8161440703c038120573d0235b4158f408c5201d3680e9b0074c301260024b68165840725c0492d01c9280e488070f40a87601c36c001b0070c2038600342f00e175f00b80385a03c2b00e1540f0a80385201c1300e0940b03c0381d 15 32767 6 63 11 2047 21 2097151
def cc_21_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xdf29be036c26d80cf199e033c06486c8038e07180df877b88ee11b84b5046902c619703ad815a02b40148428814b0c900d1c09e0b3c00720c01c8000 0x1f1680f8ac09b6a04db3012d68096ac04b55025aa01ed380f69a0394d01ca280e4f67e272039359a8988120f409072048350241881f17a7a292048450242200e974074ab3924a01d2301e57a762ba0392e03c9681213a180840481d0240a816982724a13816c03cb20160600902805858024aa012110074893616c02cb401e5926a2c13415c03caa01f5ac13ad407d6703eb301f1ac0f8ce04c5f0262f013174196d60cb6703daf81ed6c0f6b207b5703da9cf8d440f69f3c34d03da581ed1c0f68a07b43054b580e59c072be0395d02cad816564072ae0395503ca98165440729e0794b03ca480e51c0f2873a14101c9fcdc4ec0726f331330243581219c090be0385d0242d812164070ae03855024298121440909e0484d0242581211c0908a048430241f8120f8090760483702419c2c0c80703603817024098271d009690058380241a01b1b00f8c808b5c03da6012d200968804b4002c1c0120d0138e80db5c02c1c00e0d0136d008c680262c022da00d6c007b540242a0235900d8d808c64045ae01ed300b07003834025a20164e00b4912b15c950a601a522522880594002c0c0120500909808956938a300e4ba340b4048560240a80e5000b030048140240a488928112b408956024a5460168090ac0481d9200d0120580902a0481491128016900092a00dd6b046b3cc51ac118b608c5a0462b4c114e5e6d609b6a971b3826d9a5a6be06b5e045ad81ed68116ae07b56961a981ad480969e04b4e025a682a5ac072ce0395f044ad80e55e502a60394f930a4c9450e462820393f9089d8164e40b266059310243581219c090be0485b8b82d01215c090ac04853024278121340908a0484301c1f80e0f40906e038350241980e06c0702e04813 15 32767 7 127 11 2047 21 2097151
def cc_21_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x888943e0def60f30972cdb8c15b81ccba16403b1c097a28bb83515928a013c129c044d021f4e8f6087b003b449948cc90260882ec316c1485622bae14c20922801900001 0x462d0231580d6bc07b5a03dab01ad480727a0593901c9a8164c40909d1404201c1e8120e40706a048310240c8120441329804940024220235a811acc0dc6e046350231981b8c403a4d0552480e914154820b96e024b5032598092c53115e024a90265380929a0994c024a5012524092915f146024a2d785100928404941024a00164b80925a0d86a0243301217a260a40484dae8250121240b0900484602422812110090820382a0241480e098090420381601c0a81f1b40d8d207c6503630822d280b2c20386d06c2501211811afa0dd710462d00e9f4154e20497dad8be0125c4092e00b95e024ad032558092a40592e024968121f4090f80487102c38036168090ac0382a0241480e098090420381601c0a81a9b27a4c80592802c0c012050138d409c660362f013168098ac04c52045ad016524110b40485601c2300e114070340381606ebb0235b8118d55925901d2a8125e8172ec0696e024b681a5b0092d407966024b2cf0590092c404959024ac012556b02a80592e024968221a8090cc0485902c2c012154090a80382a0241480e098090420381601c0a8168f0092580592802c920124800b03004814045ae012d30118b408c5604db5026d98096b404b5603da7012d080727a0593901c9a8164c40909d1204201c1e8120e40706a048310240c8120440d29804940024220235a811acc0dc7a06e3b023178118ba03a4dab12480e9168c4820497a05cbb01a5b8092d407966024b14c0578092a40694e024a681a5300929404949024a45545180928b54144024a1012504092800592e024968221a8090cc0485e88829012136a60940484902c240121180908a048440242080e0a809052038260241080e0580702a08a48958ae4a85300929151144024a0440140090980584001d3600e9900f2780492c035360164a0092400481401db6822da8076cc03b65a61ad00ed58094f40aa76035370129b40d4d804a6a03d33012996744c804a629412f0129480747c04a3d054bd02a5d8072dc0396da80af5185480727c0893d024970124b4092580492a02c948164a00924d4f12502c92012488092420492004435012198090bd0e05201c1d00e0e40706c0483101c1300e0940903b4e01a0240c8160600902c048150240a012046726c805a3402c9a022490092d004960034ae012562962a80495002432016160090a80ab7a01dbb00edba986c403b5d0253d02a9da844dc04a6a9b933012988094bb2625c01d1f0128f4152ed4a16e044b300e4f80925c0492c024930164923c0d40486601c1d00e0e40706c0483101c1300e09409032058180240a812050070b00696c9a0b201a570092b1481548e834016160090a80492c02c9401649009240058180240a00ed52484b80592802490012050076ba03b5501daa0129e8154ed4126e025354cc998094c52525e0252ec8c970094aa04a5201d1f0128f4152f40a976a38b70225a8112cd4616201caf00e574092540592902c9401249809244049210249046c1a8090cc0485e8682900e0e807072038360241880e0980704a0481da280d0120640b030048160240a8120500902204d6e0463781f1b4138d606c690463381f194138c606c6104db7826dac136d209b6704db1836d841769e08b4b045a382ed0c0b2d60596904cac80e53c1129603947054a180e4fc15276039370549980e19c070ca048550242781212c17094048470242301210c0907e0483b0241b8120cc07036038170240981a570112a80486401c2a01a5b0112c80695c044ac0225500b2a00486401c2a0160600902806d6b036b381b1ac0d8d406c670463301317c098bc04c5d05db582ed9c0d6be06b5d035ad81ad5c116aa06b53035a781ad2c1169206b47035a181ad04152d60396701caf81a56c112b203957034a981a5440729e0394d034a58165240728e0394502ca18165040727f4213b01c9bd044cc090d6048670242f812174090b60685a0242b812158090aa048540242980e13c0709a0484b034250121240908e0484601c2280e11009086048410241f8120ec0906e0483301c0d80e05c090260394c 17 131071 7 127 11 2047 21 2097151
def cc_21_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xb002b82ae02a45a9028099f067c09b126c0941e50093064c08d1a3408d023408b0a2c08a062808906240880620088021c1705cdba01d4001 0x269d17e13c0169e17c2680265a00387c0161c17a26000e97005a505e05a00696001e55164064016160038545cc5517826c01e9917713c01a4b003a6c0169817525001a5b0079585c8541630545cc57006a6c5c89900495c5c44f00792c0120516e4605b4d816b35c5a41716724c01a17004c5e0171756f16a5b05980495e0125496a14e5a05096613e5944c80986a0261980485e0121480684e5901340684c58c114068420120f8048320160780581d6a95ada65676951ada245b68114c0aa6b67c9a803a6765c99803a5f6509799225b00e95d9025362494803a4f618939852435fc9097d16b0265a97b1670265997915f01a5797615b01e5697415701e5597015301a5492114f012538049430125080592f0164b80592d0161ac0486701217c0585b016168048575881580585301213c0482f00e0ac0582900e09c058230160840481f00e0740581b00e05c038158a55ae235678791ae1b45b85114e1326b81c99e0425f7fc96dfc2577b094de924f78890c0596b01259c0495f01656c0595a01255dc815601654c0494f012534049450124bd0a12e0164ac0492701648c059220161ac0586a01619dc406601617dba05e01616c0585a01615dab05601614c0585201213c0484e0121340582f5840b80582b00e0a80582700e0980582301608804b4c 14 16383 6 63 11 2047 22 4194303
def cc_21_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xea4ea0ea0ea0de6de0de0b93b80b8097194186786070b6e16e06e06e06e06e04173e13e028b1e51e01e01c11a11a000d 0x7958064a2016162da0a99d34ace1a301e5281928c0584acd82300f5b8078dc03c6901e31679187348c003b69cc9b080e5bb302da0794a03ca300e1b8070d20386202c308161800b0956c04601e3502b19b268bc03c5dcb1a480ed040f2b40795601ca36545140b0b56a05601c250161240b0900384601c208164900d4d807a64c989e01a4b00b2500592402c9000edb0076c806a6c03d326445700f2580592802c920164800b0300481402c925e89740f4b407a56ba92ae3c5ab1c2cc0395e01caee3453b1829b8b145c08a101e4b40b2540592602c928164900b0b56805602c0d0160671402c05811b382a00eda8156cd8835e01da900ed340726d8713502c2d5981580b0720383101dae00e97007250058180240a0161200b2492224dc20b560c59b042bd8115201ca68164a80b0b56505602c0d0160670002c05811 12 4095 5 31 11 2047 21 2097151
def cc_21_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa03cc7f207a88aef2b80ad0688b9242480910605081020407921dc27701d817018dba2e20b412d00b4027187c81e04741161c5410d2000d 0x98b006b6c045b201ad70076b1be35401da800f140112d006960034ae18c563782a80495002c0c0120500dad606d6a036b382f5980d8d606c6a036338271980b8be05c5e02e2e82edac0d6b7c2359035a981ad440d69604b49025a1812d04172d60b967034af81a56f802b206957034a981a5440d29e0394d034a5efc5240d28e03945034a181a5077a27fbb13302c3581219c090be0585b02c2d016164090ae0685602c298161440909e0484d02c258161280908e06846024228120fc0903e0581b0240b81604c0b0400cb6a065b301ed7b726ba07b4ddc09ceb44c40b072058310440f0160480f4b407a5604cb5026598072bc0595a02cab00e5483829c5314203c9701e4b40903a058190240a8160440b07003a5d03d2d01e958074aa0c96a064b301e57b6a2bbb414ed68a101e4b80f25a0882e02c110160640b023b236c01db401ed90076c1b135c03daa0160e00906803c54024226b85735e2d80496803cb214c5800f2b1ad15003eb58275a80face07d6603e358331a80f8ce07c6602e2f8171780b8ba0cb6b025ad812d640f6a604b5103da581ed240f687b7341064b583259c0f2be0395d03cad81e5640f2ae0395503ca9ed85440f29e0794b03ca481e51c0f287b3141d809feb04cc0b0d6048670242f812174090ae0485502c2981213c0b096058490242381610c0b0820483f0240f8220780b0360481702c09816048074b98f250034ae032560192a80695002c2c0121500b24803a7cd49386a05f00f2f007974d38b800e933084800994c054a402a51009280058480242201649007079a424801d220125700f29869148d18a20125000b26003a4cc092001a530be291a1144024a0016120090897c26503d2d01e958072ca0a95ec78a902a53b082840592a02c2d5bc1580b03205811 14 16383 6 63 11 2047 21 2097151
def cc_21_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xd2133c3ce07341cd03187c603180b642d41b406bc5ad0ab01a61a980a5069409d227409c0658666c19805c295862ea0b8024289001440014 0x3be6d80685c0241e0120c2de0580981c02c085b8072da03804d7cee2b801f1f3b68e1da07c02c385b00700f4b407a56e692772c9080b2b405956ec0a6f5c5140925c0492d024270121340b05a0582502c0e816056d605805b40eaa360161400b091d4044b500e01a112d203804834e90b67445300d0b96802c0340e016042ce039cf36c025b2738d700f6a9cd16002c1c0120d2cc03804844e59307285b0092c96502c0240e01204009ad604d670663581f19c098be04c5e02e2ef80dac096b604b5303da5f78d0fba2d7d9167024af81256c092b204957024a9f58547a629e0794b03ca3f4050f9827fc913302c358161a80b0ce0b8660242f8121780b0ba0584f0342701612c0b08e0584302c210120fc0907c0483d02c0fd880780b0360581702c098160480d2bc0795a03cab01a54b8e29c0992e04c96816168170ac05819054be0125e0132e80a97002c0c0120500badc09c6f03e368271ac0d8d209c6703e3282718c0d8c204b6b025b4826d64176960bb4304cb780e5b4132d60996904cb380e594132c7c6161054a782e52c1528e0b9430549ff144cc0b0b20484f02c258161280908e0b84602c218120fc0903e0581b0240b81604c116d40bb66035ab022d540d69bc31390449881a1580b0720583105d3502e998074ba03a55044b502e5980d2ac08955e08a70225080d25c0692d02c2d01a1580b0320581105d3502e9980d4bc06a5204cb50265980b2bc0395a01cab0165483e29c631420349701a4b40b0b4068560240e8160640902a05811 14 16383 6 63 11 2047 21 2097151
def cc_21_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xc40d725a7da4f419e81322e6404a498f95181e30040577d0ef905f203c87768add4141ea70448185fc4ae41446231645047458d4502e004040020000 0xb290049440242600e120070880384004eb50275980f8ba05c5902e2a817144076b204b51054b500e598072ba0395901caa80e5440729c03949044a100e504070ba0385502c2501e11815cf403e7601eb70235b4078d3fe4610553d00e9d8074dc03a6d01d2f00e964114a403a5101cb70125b4092d80396901cb280e5880b2c20596002cad01e5580929a0494501c9700e4880b0f40a87601c370161b7fa0d80386a01c3480e1a0070cc0386501c3200e1880b0c2058600342f0161680f0ac05852024270121340705c0382a01c1300e08809089fb25c02c940124900d0d80c864c781e00e0d00d05805828fd012016083f00f80587804c3a0161c0130c80685c0642a6380b00704805948024a201a1b3680c80484c02c240121100b0818d02c01c120164a3e22480686c0242a6300f00d0580582002cad7445580929a0594afa0a30125162025c0592202c3502e1980d0bc0585d02c2a8161480909a0584a03423012114090899102e02c168160940b045e525c02c947c04900d0d98b03c0341601608009089f115cf80aa0164b00d0d98a03c0340e016040074d805a6403d1e00e8d00b2580996a04cb300e5780b2b40595601ca9012538092840792e01c9500e4980b2450f02e02c110120740902a03b6d045b5022d98076cbf927afb93b00e9b8074dbf625efa92efcc973e44abe42520451f0228f40b2d5d0166024ae8125561c27c05932024968164a80b25205928f7893012494092480592102c3d02e1d80d0dc0586d034360161a80f0cc05865d9832016188090bc0485dc801f0160f7120780383a01c1b0160d40706805832034170160b40d0580582a02c148160a3dc04c05825f68120160880b04205820f2a2a012510090a804844f2a2c7385900b2b004954034366c41900d0b8058580442a0161431005803824f5ab500f1e8158edea46e01e35023198078c403c5d01d288165ab982cc0495d01ca680e5280b2920594801ca3012514092880394101c9700e4880b0f40a876de8370161ab600cc058620242e80e1380709a0384c01c250161240b0900384602422812110070840384101c2000e0b80b05b8602c01c1500e0980704a0382401c110164a0092498403c01c1a0120b00b0500482402c100361f0070f00987402c3860c0b0070480596802cac0125500b0d0058600342e016160110a803850c101600e09009089e525c02c940124900d0d9ad064c081e00e0d0090580582802412016080072b80592cc001e0120700902003b5df413d79c9dbcc4dc08a6a04533790988074ba0596ae48b30125761a27c05932024968164a80b25205928f1893012494092480592102c3d7141db760dc0586ad6033016188090bb8503e02c1edfc0f0070740383602c1a80e0d00b0640482e024168120b0070540382901c1400e0980904a0382402c110160840b04004844f09b6012d90130e80483c 15 32767 6 63 11 2047 21 2097151
def cc_21_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x80e380c07dcc71726f486dc66d426a8b698469025d3051ae4d904d414d014910488248414801478241d73fc83c0f2eb62c88271619b617491740148b0e1a0038 0x375aa2246e0231a808c6686918803a4d88092403a457a09040596a7805980495d0125340594a0165240594887c518049450125111312e016488058750261d00b86e0161a80c8660161880485d0121380484d012131a502e00e0a803826016089e525c0224f00492c016481c306c01e191a403c00e0d06902c0160a21d0240160800dd7a02358808c7a0371d808c5d7ac97403a4d87092403a450229040596a01e5980495d0125340594a0165240594802251804945012510059410224b8059220161e80b87601a1b80586d7081b00586a01e1980586501e190058620121740484e0121340484c01612805849016120088460121140484401610805841016101a202e00e0a803826016088059480125100686c0321900484c016120048440161000d87c0161e0098740161c00685c03215004920016080059300124b00592001a1b1b806400e0e00583017c0b00582886009005820016d300686c0120f00483001ed7005b4c0235aa1a47a8651d808c5d00e9361724900e915e42410165a9de1660125740494d0165280594901652216146012514049440165051112e0164880587a02e1d80686e0161b40686c0161a807866016195b70640161880485d0121380484d0121300584a016124058488541180484501211005842016104058406800b80382a00e0980582200edd40db6a02ad9803a7502a9b808a6a022999f926202a979e82520165a9dd1660125740495502a4f8059320124b4059290124940592102e1b80586a032198058620121780485d02a0f80583d67c0f00383a00e0d80583500e0d0058320260b80582d0260b00582a0160a40582802a0980582502a090058220160840582001e578059520125340494500e4b80392201e1780585a022158058520121380484d00e0b80382a00e0980382201211003c508451600da680165a1db1640165600495401a1b0058680321900586001a17005858840150058506780b0038240121119d02c6700b19b01c01e5600395483916a0d4560369680595a8305580494d0125140392e00e4880685e01616a0b0560161480484e0121340382e0160b59a02c00e0a80382600e0940382400e088059480125100484c00e1200384400e1019902c00e09007c6d01b1a407c6501b18403b69012d840396900e1b80386d00e1b003865016129da04600e0780381200f9f803d7e0235f61257c00f5e403d7500f5ca0f5718295c003c798251c403a6903696803a5600e5f80497d0125f00397900e5d4039720165c405970016569d91560125340494500e4b80392200e1f80587d8201f00387a00e1e40387800e1d80387500e1d0038720161c40587002e1780585a032158058520121380484d00e0b80582d65c0b00382a00e0980382500e09003822016520049440121300384800e110038406580b0038240271a809c6601b17805c5a01715805c52012d2403b4100e5640395100e5340394900e51403941016169d405600e1340384600e1140384400e0780381200f5e80ad768055b803d6d81916403c510229a803a6900e99803a6100e95803a550165a9d316600e5740395a0165640595800e55804955012550039510125340494500e4b8039220161e80a87601a1b80586a01e1980586200e1780385d00e1700385a0161640585800e158058558141500385200e144038500121380484d00e0b80582d6500b00382a00e0980382500e09003822016520049447041b0078640121700484c01612004844016101e525c0164a00492401a1b00786464c0f00383401a0b005828808090058200369a80da6602297808a520265a8099660165780395a00e558059520125380494201a4b80392a00e4980592201616807856012134048450220b80582201e0780481d01205405812036de80db76022db803b6d00ed9408b620229e80da7600e99803a6580c97808a528048f808a3d0165a807966012574049550224f80593201e4b80492d0124b00592901249405922016484059200161e80b87601a1b80586d7001b00586a01e1980586501e190058620121780485d6480f80383a00e0d80583201e0b80582d01e0b00582a0160a405828022098058258000900582201608405820 16 65535 6 63 11 2047 22 4194303
def cc_21_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xc2976582b45cedf9d0331262cdc3888604fd3de06bb047096df09be036c46d80d519a22296c46325cc0a8414c125124a007a6846c058c09080630003 0x1ad7807b5a01ed5806b520120f80483d00e0e40383500e0c80383100e0c003e7e00f5f808d7d0235f003d7900f5d403d720375c63f57000f1e803c7800f1ca3e4700331680bc5200e5a40895a00e5580394d00e530039418d45000387e0121f40487c00e1e40387500e1c8048710161c00484d0120c409b6a026d9806b5200e4f40483e0120f40383900e0d40383200e0c40383000f5e80ad760235b803d6d02b1e807c6a01b18803c5a8f116003c5200f1400896a00e5a40396600e5840395600e5540394d00e530039418d05000385d00e16804859016160038560121540485400e1440484d0120c407a40026da809b6600ed48079310121040483d0120e4048350120c40bd7a01f5a806d6200e9b408a6a02299803a6500e97403a5c8cc946322500365e80d97600e5b80396d8e85763915c01a544069500224b80892d01217404841012074048190120540481100e9940aa5e03694a3016501e568079560120b40482501e5280c94600f5b803c6e00f1a403c620371863646000e5b80d96d01e5280794600e1b80486d0121b00386500e18803c6a02b19808c5e00f1740795a01e558039460225140384d00e128038460121140484400edb00696c01e590079280369a80da6600e97803a5d8b85740795a01e5580895501e4a80482d01209409a740364f2302680265a00487c00e1c22e2600225a00696001e5500385801215006a6c0229900893c01e4b00dd6b02359c0aa6b8dc9a803a678d499803a5f8d097808a5b00e95e332538c894a3116b0265aa2f16702659a2d15f01a5780895b01e5680895701e55a2c15301a5480486b01219c0485f01216c0485701214c0482f0120b40382b00e09c0482501208c0481f0120740381b00e064048170120540481300e0440dd6b02359e4546a90d16a424529045ae3d1678ec57c0895b02255e3815300e5362b1410121ac0486701217c0485b01215c048530121340483101207c0481b01205c048130239d408d750371661a45100e9740da5900e955f92510165a80c9660125740595a016564059580325580495501255005951012534049450364b80592201a1b80586d01a1b00586a01e198058650321900586201a1780585d01a1700585a016164058580321580585503215005852016144058500121380484d6a80b80382a00e098058220165200494402e1b00786401213005848012110058400160800593002e1b0078646a40f00383469c0b00582889c090058200171a404b69012d840396d8945a40396569c5840486d0121940584a01e1180881e01604808e7e0235a408c798a11c403a7d0229e403a758989c40497d0165e4049750165c40595a01e5580494d0125140892e0164880887e0161f62407c0161e8058790161e0078760161d4078740161c8058710161c00685e0161740b85c01616807856016154078540161480484e012135a602e00e0a80382601608805968016560049540161a00586002215004920016080059300124b00592000e0e00583088409005b4c0261d00483c 15 32767 6 63 11 2047 22 4194303
def cc_21_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c170eaa142428085010419fe2bec47d80f909f203e407a0aef15dc0bb80740ce50dca039017200e401be2ade84f327e80e6592e811d00b601210009 0x7c5e00f1740395900e5440394600e5140384a0161240584800e1180384101f5ac09d6a01f59c07d6601f1ac07c670325ac0c96701e57c0395d01e56c0795901e55c0395501e54e5f15101e53e5e14d01e52c0794701e514079430161ac0486701217c0485d01616c0585901215c0485501614c0585101213c0584b0161240484701610c0584101207c0581b01205c0581301a5700c9580325500695096c5f00797801e5d25a1700121f00587001a9b007a6401a4b00581801205006a6c01e9924a15c01e4b009a749584f25457c94d5c00996800e1f0058709405a00696001e5500585800e1524c1549409b007a6493c4f00692c0160600481401a5b00795892c5424c15c01a9b24b2649285724913c01e4b25c56b96559c0aa6b00e99c03a5f96096c03a5795c94e5516b0265aa5216702659a5115f01a57a4e15b01e56a4d15701e55a4815301a5480586b01219c0485f01616c0485701614c0482f00e0ac0582900e09c058230160840481f00e0740581b0160640381700e054058130160468856ba0d59e8226b9e499e7725f9c896e7025799494c0596b01259c0495f01656c0495701654c0494d0124bc0592b01249c0592398c19a6005e97415a4702e00e0980581e0275a409b5f01ad7808b5b01ed6808b5701ed5809b5301ad480a95f02256c0895702e54c0993f00e4f40993b0364e40993700e4d4099330264c40486501217c0485b01215c048530120fc0483d01207c0481b01205c0481301e96807a560265a80996600e5780792e01e4b40481d0120640481501204407d6b01f59c07b6b01eda807b67026d980c96b03259c0795f01e56c0795701e54c0793f00e4f40793b9104e40793700e4d40793301e4c40486b01219c0485f0121740485b01215c0485501214c0483f0120f40483b0120e4048370120d4048330120c40481f01206c0481701204c06d6b01b59c06b6b01ada806b67022d980b96b02e59c0695f01a56c0695701a54c0693f00e4f40693b0224e40693700e4d40693301a4c40486b01219c0485f0121740485b01215c0485501214c0483f0120f40483b0120e4048370120d4048330120c40481f01206c0481701204c0cd6a02f58803a750229a808a6600e97403a5c02a9463725000e5d40a96e0225a8089660365880a95d02a570099510265400485d0121040481d012064048150120440393c01e4c24045a01b1480895a00e5340394c00e5063614001213404831 15 32767 6 63 11 2047 22 4194303
def cc_21_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xaf0d5e02bc05588a5972d7a445c0df81810302001bd4b6b3ece2162eac405880ae0d5c02a845482a901443a8414b947c6ce64951f25143a402150010 0xa011600da6801a1b00c86401a1727f0549f51680da5a0125340685e9f01580382e00e0980581e01f1b406c6901f19406c6100e1b80386d00e1b00386900e1940586201618403e7e00f5f808d7da055f003d7900f5d403d729f95c67b57000e9a40da5a00e9580397e0125f40497c00e5e40397500e5c8059710165c00494d00e1fa7a07c00e1d80387402e1780c85600e0b80382601607809c6a02719806c5e00e5140384d0161280584900e1180384500e1100384100f5e80ad769d15b803d6d0229a803a6900e99803a6100e95803a5500e5740395a0165640595800e55804955012550039510125340a87601a1b80686c01e19a5e06400e1780385c00e15a7805400e0b80382601607a7625c01a0b27502400e97403a550265a80996600e5580692e0121340481d016064048150160440db7a036dd808b6e00edb403b65022d8808a7a0369d803a6600e9967423e0228f40495d0124b40592a0164a405928022498049250124900592102e1d80686e01e19a5803e00e0d80782e01e0b0088269cc0900581e0275a809d6601f1740395d00e1740385900e1540585102b9e803e7600f5b808d6d02a9e803a7600e9b803a6d00e97803a5902294803a510125b40396900e594059610125340a87600e1ba7106c00e1980386401a17a6205c01e1580785400e0b80382601607a6f25c01a0b26e0240125f0059709b01f00987401a0b00494d0125140b86601a17a690469280b80581e00e5b003a5d00e9540996a0265980395e01e4b80481d0160640481501604403b6d022da808b6600ed966d27a9ac9d803a6e00e9b66a25d9a097008a3e0228f40495d0124b4059290124940592102e1d80686e01e19a5703e00e0d80682e01a0b2670269980900581e02a9780ba5201a5780795a01e558069520264b80992d01606409c6f01f1b409c6b01b1a409c6701f19409c6301b1840996f00e5b40996b0265a40996700e594099639905840a94f02e52c0a94702e50c0586b0161a40585901213c0584b01211c0584301207c0581b01205c0581300f17806c5d02a5a80396600e5780395d00e5240394100e1640585102e9a80ba6601a97803a5d00e95406a520265a80996600e5580395501a4b80692d012074058190120540581101b5ac06d6701b1ac06c6a01b19c09c6602e5ac0b96701a57c0695d01a56c069579885540695301a53c0394d01a52e6114901a51c0394501a50c069410161ac0486701217c0585b0161640485701614c0585101213c0484d01612c0584901211c0484501610c0584101207c0581b01205c0581300e97407a5a01e95803a550265a80996600e5780395d01e4b80792d0120b4048250120740581901205405811 15 32767 6 63 11 2047 22 4194303
def cc_21_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xa2133f167c0cc8c98053002562c8c88e8ce5e1ca038057000de09ae3b5c06b80d5098692dcc43e052d47ca0f801e043c006840718032c00180000000 0x3b5a022d5803b4d00e4da9f135a3c1680485600e0f40483500ed7003a5c00e4a005818012050048140449340895a0225580394d0124aa8d05a0121580481da7006804816012054048140269d00d93c0235f2995700265a00487c00e1c008a6801296003a540225a00696001e5500385801215008b6401a9b008a640224f00792c0160600dd6b02359ea446b02316ea145302a9ac03a6700e97c08a5b02296803a5702295aa025300e93e9e24ea7490e9b242a685ac0996aa6059c09966a5c57c0695e02256c0795a02255c07956a5854c0695204053c0594e01650c059420124bc0492e0124b40486b01219c0485f01216e8c05a01215c0485601214c048430120bc0482d00e0ac038270120940482300e06c0381901205c0481300e04404b4c016d128f1480160e294034a384e005838a349229216c01e5900594801250005818a4405007954a3805007a5a01e95a8f24ea349080996a0265980695e01a5480594e0165080492e0124b4048560121540582d0160940581d01605405b4e012d340795a01e5580493a0124d80485a0121580483a0120d80581e01607408d6b01f59c0dc6b01f16c08c53012dac04b6a012d9c0bb66012d7c06b5e012d6c04b57012d4c04b52012d3c05b4e012d340d96b03659c0895f01e56c0795702254e9314fa4050c0493f0124ee8c1390124dc049330124c40586b01619c048570121580485501613c058430120dc048360160d40581fa2c0780581b01605c058130160480dd6b02359ed746b02316ed2453012dac04b6a012d9ed1366012d7ed035e012d6c04b5a012d5ecc356012d4c04b52012d3c05b4e012d36cb16bb1459ec015f02256c08957aec54eb314fa9850c0493f00e4f40493ba544e40493700e4d4049330124c40486b01219c0485f01216e8a05a01215c0485601214c0484901210c0484101207c0481e01206c0481701204c6e0120239d408d7500e9740da5900e9566d25101257405959012554059510125340686e01e1980685e01a1700c8560321525c02e00e0980581e9680b28702400e5b68516900e5965a1610121b405869012194058610239f808d6900e9f408a7900e9d6862710225f80497d0125f0059790125d4059720165c4059700125340887ea101f00787601e1d00685e01e15a5902e00e0980581e00edd40db6a02ad9803a7502a9b808a6a02299a6d2620125740492d0164a4049250164840b86e0321980a83e00e0d80982e0260b00a82602a0900581e0125340785e0221580382e00e0980581e 15 32767 6 63 11 2047 22 4194303
def cc_21_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f87095a0c1b5326808c91d92032015f14bd05684a0b23e0c7324e409b06330c6600c42184130805824a4313840f601e002a485010a000b240250001 0xe5b00495c0224b009c6a02719803c5e01316804c5600f14805b49016d040395d0225680895600e5540394d01e5240394501250404849012104048390120c40481e1c404806948012500048140131e80bc7601b1b804c6a01f19804c6201717804c5d00e9b408a6a02299803a6500e936a024900e91404a410365e80d97600e5b80396dafc57aa81520125380494d0125300494a01a5240694801251abe145af451004942012504049400224b80892d0221a804866012164048510120b870022012076bc01a012064058180120580481501205004811ae159005c54016d5008b4400eda003b6001ad7003b58022d5003b5001219003c54017182b8450adcdb003b6801ed9003b6000ed6003b500160e00483400f14004b68012d8006b5c012d62b5354012d40048640161600485402b5eaba5620131e80ac76ae51b804c6aad919804c6201317403b7a02addab436e00eda808b6600ed8803b5d012d3803b4d012d3003b4a00ed2403b48012d1803b45016d1003b4200ed0403b4000e5440394d01252803949a785200394600e5140394400e5069306a0121980485100e0f40383a0120e40583800e0d8048350120d00383100e0780381202a5f0059780265d00a9700160600481401a5b00896401a57008958022550059500121900581801205005858ac05b00596801e59135160aac57007954012530059480165100494001606004814ab4df003b78026dd004b7001211006b6caacd9006b5c012d62aa35400ed429206801616004854012530059480165100494001606004814a7092005948012500048140131eab2476ac51b804c6aabd19804c6201317403a5d00e93404a4aa749269b24801291803a4500e91004a41ab85eaac176aa45b80896a02259aa816200e5740394e00e5340394c012528059490165200494600e51403944012508049410125029006a012198048510120b86f022012076a701a012064058180120580481501205004811a9492003a440165700994c02a5200a9440165000584801211004924a8c92003a440165700694c4fc522a21440165000584801211003b6401a9b007a640224f00792c0124a004924012480058180120500484c 15 32767 6 63 11 2047 22 4194303
def cc_21_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xab4152e5a53890c3b86004241a0f06f5a47a413d201df14ed846a98b04a14776a3804f4524c5cee70622a310018800b322568627088d4c86210310014c787a58076c0007 0x895401205008c5a02315809b6a026d9806b5e00ed6803b5601ad4808b4e022d36df149b78504059390164c40585a0221580484d0121140383d0160e4038350160c406d6b02359c0bc6b02f19c06c5f02316c08c5701b14c0aa6b02e9a803a6702e99803a5f01a97808a5b00e95c06a5301a94803a4fb8492c03a47b8090c0896b0225a8089670265980695f0125780895b00e5680395700e558049530125480894fb745380894b02251c089430225080592f0164b80592d0161ac0486701217c0585b016168048570221580484f01612c0484701610c0482f00e0ac0582900e09c058230160840481f00e0740581b0160640381700e0540581301604406d6b02359c0bc6b02f19c06c5f02316c08c5701b14c0ba6b02e99c06a5f02296c08a5701a94f1224fc4092f0e247c0c90c0596b01259c0495f0125740595b01656804957bd05580495501253c0594b01251c059430124bc0592b01249c059230161ac0586a01619ee806601217c0485e0121740584fb881380584b01611c058430161080582fb700b80582b00e0a80582700e098058230160880581f0160780581da9492003a44b6851079020012070058100271d005b480120d008d6a0131d409c7402f1b804c6a03319804c620131740db6e022da808b66036d8804b4a016d2405b4802a5740394da90524039450125040393db644e403935ab84c40d86a01219804851b600e8048390160e0048360120d4048340120c40481e1dc04807b5c012d32a324800e9100895c0125313f148b54510049401d80800481c01604006c6c016d2004b400120d008d6a0131e80bc7601b1b804c6d01b1b004c6a01f19804c65b3919004c620131740db7a036dd808b5d012d3804b4d012d3004b4a016d2405b48012d1ad6345016d1004b42012d0404b40ae85740394da84524039450125040393db504e403935aa04c40886a012198048510120f6d303a0120e4058380120d8048350120d004831012078740120135b808c6f01f1b409c6b01b1a408c6701f19409c6301b18405b6b016da409b59022d2c0bb430265bc0396d0265ac0996902659c0396502658c0d96102a53c0894b02251c0b94302a4feb21330121540484f01212c0b84a01211c0484601210c0483301207c0481b01205c0481301b5ac06d6701b1ac06c6a01b19c08c6601317c04c5e0131740bb6b01ad6c08b5901ad4c06b5101ad2c05b49016d0c05b4102e5ac0b96701a57c0695d01a56c069570225540695301a53c0394d01a52c0894901a51c0394501a50c06941ae44feb11330121ac0486701217c0485d01216c0685a01215c048560121540485401214c0484b01a1280484901211c0484601210c048410120cc0481f01206c0481701204c07b5eb3cd7407b4dae05340393d00e4d40483d0120d40481e1cc04803a5d01e96807a5600e9540996a0265980395e00e5740495a01255804955012550039524a85393514201e4b80792d0120a404821012074048190120540481101f5ac09d6a01f59c07d6601f1ac07c6701317c04c5e0131740cb6b016d6c05b5901ed4c05b5101ed2c07b4901ed0ece3410325ac0c96701e57c0395d01e56c0795901e55c0395501e54ecd15101e53ec214d01e52c0794701e51407943ad84feaf1330121ac0486701217c0485b012164048530121440484f0121340484b01211c0484501210c0483301207c0481e01206c0481701204c7201202f1b804c6a03319804c6201717804c5d00e9d408a6a02299803a4d02a92403a450129040397502a5b80896a0225980d96202a57aae1520125380494d0125300494a026524099480125180a94502a51004942012504049400361a804866012164048510120b80a822012074048190120540481101ad7804b5ab28d5804b52016d3804b4d0225680393d00e4e40393500e4c6c905a012158048490121040381e00e04803b4c016d2003b4400ed00058380120d007c5d01b16407c5501b14403b59016d44039590225280394600e1640385200e144038500361280484600e0780381200f9f803d7e0235f408d7c00f5e403d7500f5c80dd71b215c003c79b1d1c403b7e012df6c637c00ede803b7900ede003b7600edd403b7400edc804b71012dc00bb5e012d680cb56012d4805b4e012d34039690225680395600e4f40393900e4d40393100e1f80487d0121f00387900e1d4038720121c405870036168048560121240484100e0780381201b1b2c346400ed3005b4800ed1003b400160e00483401f17803c5db0cd2403b4100e5640395100e5180394500e1340384a00e118048450121100381e00e04809d6a02759804c5d01b16404c5501314405b5900ed440395d00e5640395500e5440894a00e5180385a00e1640385800e1440884a0121180381e00e04803d7a02b5d808d6e00f5b6c445900f14404b7a02add806b6e012db406b6c012da807b66012d96c2364012d8803b5e00ed7403b5c00ed6804b59012d6003b56012d56c135400ed4803b5100ed4005b4e012d340896a00e5a40396600e5840395600e5540393d00e4e40393500e4c40886a0121980385d00e16804859016160038560121540485400e144048490121040381e00e04805c5c012d3005b48016d1004b400160e004834 17 131071 7 127 11 2047 22 4194303
def cc_21_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f0d1d062c3c5808b0116022c044c38980f57977d2ec05894b0054c529415280a11142028404f849624d1718862c145800ac1111205f2080c0040000 0x131a300460bfc932f706c02213005840022112fd16c0125900695c01e552f606c02207005810be4d6008b50be04f008c5b02315c06b5b01ad5c04b4f012d0c0ba5b02e95c08a4f02292c08a4702290c06a3f01a8ec06a3701a8cc0b85b02e15c0884f02212c0884702210c0683f01a0ec0683701a0cefb02fbe80aef7027bd808c04d6b01359c06c6b01b19c04c5f01317805c5d02edac0bb67012d7c04b5b012d5c04b5301ad3c06b4d01ad2c06b4701ed1406b4302e5ac0b96701257c0495b01255c0495301a53c0694d01a52c0694701e51406943c084ff0113bbf84defc1330161ac0586a01619c0886601217c0485e016176f505c01213c0484e0121340583f0220f80583b0160dc058330160c80581f0220780581b01605c0581301604806b5e022d3808b4d00e4f6f313900e4d6ea131016168088560160e408938bbc9280aa4601a57af114eba85080892e0224b40585a0221580581902249003a7cbbc9c2ee17c0225d005964bac4d2ec17c0225e008974ba85c00996401a57008954016060048140175b804c6b0131a406c59022dbc08b6b022da408b67022d8ef236101ad3c08b4b022d1c06b430225bc0396d0225ac0896902259c0396502258ef016101a53c0894b02251c0694302a4feed13b02a4dee91330161ac058690161640484f01612c0584a01211c088460120fc0583b0120dc0583301207c0581b01205c05813022d3003b48016d1003b40b9452003944b9092003a4401a5b00896400e5300594800e51005940016060048140225500481402296808a56b9493ae42420265a80996601a57806952016538059420224b80892d016168088560120b4048250160640581101b5ac08d6702f1ac0bc6a02f19806c5e02316c06c5301b14808b6b022da808b67026d9806b5f012d7808b5b012d4c04b52016d3c05b4e016d340b96b02e59c0695f02256c0895701a54ee714fb9850c0893f00e4f40893bb8c4e40893700e4d4089330224c40586b01219c0485f01616c0585a01215c0885601213c0584901610c058410120fc0583b0160e4058330160c40481f01606c0481701604edf25c0224b00592400ed52de25c01a5b0089640164a00592001606004814 15 32767 6 63 11 2047 22 4194303
def cc_21_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xcd80cd80c68ec601c600c306a738a504a481a2848cac6c41572a530846993d922f9c2c862a052902290028022506250024021f891f0106320385010500810001 0x996a0265980695e0165680595601a5481c14ec785345f12ec744b40481d0120640481501204404844c6c5b004964c681b00404c5940b00481cca59e804e760135b805d6d0131a7284610129b803a6d00e9b004a6900e99404a62c9c9872426000e93403a4502e5e80b9760125bb2316dc885b00496a0125a4049680125980496501259004962c7c5871c16001a5780795a01e5580695200e5380394dc541e8048760121b80486d01217804859bf014804851012139c90420120b87b0220120780481d01207004819012057190120120440581002e570079540160600d8140361131616c0125900d81c01604004c5f01317805c5d012d7c04b5b012d5c04b5302ed3c07b4b01ed1c0bb4301257c0495b01255c0495302a53c0794b01e51c0b94302a4ff1713b02a4df151330121940485f0121780585d01613c0684e01612c058430161080583f0360f80583b0160dc058330160c80581f0360780581b01605c0581301604804d6bea15a804d670135980cc6b01f19c04c5f01317805c5de8cdaf9d367012d7c04b5b012d6404b57012d4f8f351e28d3c07b4b01ed1f85343e085af7616701257c0395d01256c0495901255c0395501254f53151d2453c0794b01e51f3f143cdc4ff2d13bca84df181330121af1406a01219c0486601217c0485e0121740484f0121380484b01212404843bd0108048410120fc0483e0120ec048370120cdc803201207c0481e01206c0481701204c7a01200f1e80ac7601b1b803c6a01f19803c62c4517803c5d00e96403a510125b40596ac085980496500e53405949012514039410161e80a8760121b80486db9c1780585200e1380384d00e1300384a0161240584800e118058450221100384200e1040384000e0b80382a00e098038220160780581d01a9b007a640164a0049240220b0058280220900582000ed740ba7601a9b807a66c448f80496d0165ab01166012594059290124940587abb41d80486e0121b6e103e00e0e8038360160c8058290160a0058250220900581e0160740495d01656aff1560125540586a02a1980485e0121740f83e0160e80f8360160c80382e00e0a80382600e0880581e0160740ad7a01f5a806d62c3cd7003a5d00e9040496d0165aafe1660125940495d012570059510165400587a02a1d80486e0121b40585d022170058510161400382e00e0a80382600e0880581e01607407a640164a30b1240121930602c01608006a6c0164a0089240220b0058200121530a01cc2817008854c2c5b0089640164b30902c02207005810c1c55005818c189b008a640125b2de15cb904f00592c0160a0088240160600592c00ed7403b5502e9e80ba7601a9bb0d26d01a9b007a6a01e99b0c26502299006a6200e97803a5d0125b40596abf0598049650124b40592a0164a405928c2049804925012490059210161eae90760121b80486db9817805852b800f80383a00e0d805832c140b80582d0220b00582a0160a405828c100980582502209005822016084058200160780581d01ad7007b54bec1b0058380220d00695c01e552fa06c016060088140220f2f805c 16 65535 7 127 11 2047 22 4194303
def cc_21_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xa3013c2a5884ac18ca518061c534bc6786cf018e42f4a5e80af395e02b8153108584ec797981f4039146630bc417802f00466078501b603000600003 0xced1b007c6400ed3053348012d1003b40cf84e003934016120048440271a809c6600f17805c5a00f15803c52012d245334100e524039410121340384900e114038410120f9cf03200e4d004c5e01b17404b59cecd440395d00e5540a86a0121980485e0121740484e012124068420121040483e7380c80381e00e0480484c00ed6807b56cc0d3803b4d00e4db39135012139cd04200e0f40483502b9e804e760135b805d6d0131a73d46100ede80ab76012db803b6dcf0db003b6a00eda403b68012d9803b65012d9003b6200ed8403b6001ad7803b5dce8d7003b5a01ed5803b5501ed5003b52cb8d3803b4d00e5b80396d00e5b00396900e5940496200e5873816000e5240394102a1e8048760121b80486d01217804859c0814804851012139cc04200e0f40383a0120e40583800e0d8048350120d00383100e078038120265d00995c0325533226c01e9933023ccd4570531280124900582801209009c6a02719805c5a00e5340494900e514531410121340481e1fc04804c5e01b17404959cc85440b86a0121980485e0121740484e012124068420121040481e1f80480484400e9b330260cbc5b0049680125905316001207005810cd99e804e760135b805d6d00e9b404a6900e9973426100e9340b9760125bb3316c0125980496401a57b3115c01e55807954cb84bb1707a0121d80486e0121b40485e012167010520121440482e1f4088048190160600481501205009b6a026d9805b5a00e4f40393900e4d40393102a1a80486601217b000520120f80483d00e0780381202b5a804d6601317805c5d03e97404a590129540fa5100e5740395900e5540395102a1a8048660121780485d01213804849bfc108048410120b80f82200e0780381202b9e804e760135b805d6d02b1e804c6a0131a004c62cb118007c5a01b14b2b24c00e5b40396900e5940396100e5340393102a1e8048760121b80486d01217804859bf8148048510121340484c0121040584000e078038120265e00995c0325600c9540265432024800e9100394c0125200394401250003b5cc84970049280124832624dc949140795a01e5580394e00e5340492a0124980484e72c1080481d01205403a5c012550048540120731b0100271a809c6601b17805c5a01715806c5200ed2403b4100e53403945c581a80486601217804859bf4148048510121371b04a01212404846012114048440121040483e7280c80481e1f004b2115cc804f00492c 15 32767 6 63 11 2047 22 4194303
def cc_21_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x97018c168b818b8088078800838983808301828181035f445e81511b510050814c884c014b814b0148062f322e812e802b072b001c9d1c801c801b821788002f 0x5b44d851ab60466d7d17b5e452026da809b6600ed7807b5a01ed5803b5214cd3b1e34dcd4527211410124e404931012124048410120f4038390120d403831d5c5135c25ccc85b005964d6c4f05312c01606004814d64d7003a5c01294325240070573561400121700385075c1035714c0120931e25cd589535513c0335ac07d67dc91af6d467da517c07c5b01f15f6545302a9ac03a6700e97c07a5b01e96803a5701e9589c25300e93f3824ecd092c03a47c9c90f24242d905ac0996ad8c59c0996600e57c0395e01656c0595a01e55c0595627054c03952d8853f5d14ed6852f58147d5050f1c1420124bc0492e0124b40486b01219c0485f01216c0485301213c0484e01212c0484701210dd60420120bc0482d00e0ac038270120940482301207c0481d00e06c0381901205c0481501204c0381100e0e006a5a00e9580996a0265980495a00e54b5214ed2c5080392e00e4a80392600e4880a86a0121980485e01a1480484e7541080382e00e0880481e0120740381900e0540381200e044038100161234d458d2cd635035400ed434f13800e4d0058580121500393401211003924d351834c36c012da34b3600120f00583002b9e804e7601b5e807d760135b805d6d00f1e80ac760131b803c6dd451b006c5e00f17404b69d38d8407b5901ad474a34900ed040396d00e5a40396500e5840695a00e5640395600e5440394600e5140a87a0121d80486e0121b40485e012164068520121440685000e1340384a0121240584800e11804845012110038410120f9d303200e0780381201649005c64d2092003a44d0c5734114cd1c510069400271a809c6601316803c5201ad7407b55d14d274134101a5680695600e5340494900e5140594102e1a8048660121780685200e1340684a0121240484600e114038440121040483e7480c80481e2040480593800e0d343460d08db004b68d04d8003b5c744100058380120d00be7a0139d804d6e0175b404c69d1918406c5d01f15403a6d0129a403a6527098403a5d01a96806a5600e9540697a02e5d80496e01a5b74416c00e5780395dd005380694201e4b80692d02e1e8048760121b80486d0121780485901a14804851012139d00420120b8800220120780481d012070048190120540681201204405810 16 65535 7 127 11 2047 22 4194303
def cc_21_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xf60f51b985cc0e6073038859ca67a3109784bc0503a801400a005001f24f807c03e0181cb825812c00e206041c50230100080001 0x121137e36c012da004b64de8d800483c0160c37913800e4d37946001618007d7cdf15c37b37c00ede003b74de8dc37813800e4d00487c0161c003e7e00f5f804d7d0135f003d7a00f5e403d7800f5d803d7500f5d003d720135c78057000f1f807c7d01f1f003c7900f1d403c7201b1c77f47001317805c5d00ede77d371012d677735100e5a40395d00e5640395500e5440794a00e5180387e0121f40487c00e1e40387500e1c8048710161c00485e0121740484e0121240b8420121040483e7640c80381e00e04804924012090059540120537524800e9136115c02653374148dcc5100994001f5f37157000e9f370270dbc5f36e170d805300487c0161c36c25800e9536b158da85535f14c016160048540120900594cda092003a440165935e15c00e53367148d98510069400269d00c93c01f5f003d700265a00487c00e1c32625000e93004a40d705631e15076014005848 13 8191 6 63 11 2047 22 4194303
def cc_21_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xbb115976ae15542aa0353069645281a309344a5e2cbc097032e025423cf77980e341c40b6885c44b8013eca7c04b1269b4d2018c618e42f0826e0013 0xe9b370260e7c5b0049680125936e160012070058100135f404d7c0135c7a157001f1f407c7c01b1c7a047001317805c5d01ed280397de785c40395d01256403955db45440487d0121f0048710161c00485e0121740484e0121240b8420121040481e22c04809b74012d3009c74032d7009b6800e4d33b36c016d939935c14cd339714800e510058380120d393134e5c9331d24000e5108a020e109ab78266d3c97b48252cf893b202420265a80996601e568079560125380494214c4bb1d12d0120a4048210120740481517cd300393ce484c00484c2240439313cc7492392244e445700394c0335ac07d67e711ac07c5b01f16807c5685514f9b36b026dab9a367026d9805b5b016d6807b57016d5a15353012d3c04b4e012d378316bddc59f4e15f01e56c07957d1854f3d14fca050f9813f00e4f79613be544e79413700e4d790133c704c40486b01219c0485f01216c0485301213c0484d012114048430120fc0483d0120dc048350120cc0481f0120780481b01205c0481322004806c5a026da809b66012d680393de384e403935dac4c40b86a0121980485e01a1480483e0120f40481e21c0480484400e9b36c260e305b00496800e5936b1600120700581002f9e804e7601b5e807d760135b805d6d02f1d804c6ee351b006c5e01ad680396d0125a403965da45840795901a5478b14900e5140b87a0121d80486e0121b40485e01216406852012144068500121240584801211404844012078850120271a809c6601316806b5a01ad5804b49016d040695d01e5540394de2452403945d9c5040b86a0121980485e01a1480684a012124048460121040483e77c0c80481e21004803a6cda09838716c0125a003964d9c580830200160600481402f9e804e760135b805d6d0131a61546101b16806c5601ade80bb76012db806b6de20db007b4e01ad340396d0125a403965d945840695d01e5540393de184e40393501a4c40b87a0121d80486e0121b40485e012164068520121440484e7781080483e0120f40483c0120e40483501a0c8048310160c00481e20804b8424800e9100a94c0265200a94402650004e790279e004d6e0175b404c69e0d18403a7500e9b404a6900e9940aa6101e96807a5600e5d40496e02a5b40a96c0125a8049690125a00496601259404964012588099610265800695e01e5680795601a5480a94e02e5080486e0121b40485e0121640b8520121440484e7741080482e02a0880481e0120740481c012064048150260480481101604003b5c00e0e003c5e01716805c5900f15803c5200f14403c50e04d277a34100e5a40795a00e558039490121780485902e148048510121380484d00e1240384500e1080384100e1000483e7700c80381e00e04804c5e01b17404b59df0d440395d00e5640395500e5440694a0121780485d0121380484901a108048410120f9db03200e07803812 15 32767 6 63 11 2047 22 4194303
def cc_21_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xad00ac81ac80a392a301a300a0859e849e809e019e009d819d809d809a869a019a009a009a0090936ec44e41372e37002a992a80248c0bb20b800709008d0001 0x1df0a2009b6a0136cc00ed7803dad007b560076a44d4d39d69a6bbd1497782820164e802c9c80593800b26200e0f402c1c80383500b062ed0511dd12e3b913c26a2580160600240a12a15c76628000e17002c283b614c768298ed4d51d692e3b32547642d8012591d889e00495400749a00e91404cb500996600d2bcebc574024ad00495675c2aa012550034a912a14e75a29a4fc4b9d609680481d00b03201205402c0880cd6b00facef451ade7233bcb45f00f8b601f15de422980aa6b0074ce00e97c03d2d807a5a0074ae01e958a7929803a4f78e496f1892801d23bc4246786486f085ac04cb53c11670132cc00e57c01caf00495b0092b401e55c024ab14f1530072a4efc53ddd8a73b814b76e28eec050dd58a100592f00b25c0164b402c358048670090be01215c02c2980484f51609c01612c0242380584300b0840120bc01c1580582900704e01608c02c1080481f00703a01606c02c0c80381700702a01604c02c0880cd6b00facf1491ae26a33c4a45f00f8b601f15e23a29c4626b8804cf0f497c03d2d807a578744a70e093e1a125c312478444860165ac02cb500496782c2cc01257dff8af00495d0092ae01255402ca980595200929ea2853802ca580494700b2860165080249791512e00b25601249c02c9180592200b0d60161a802c33bfc0660090ae0121580242a80584f7ac09c01612c02c2380584300b0840160bdd501700582b00705401609c01c1300582300b04401607c02c0f00581d00faca01319402e2d805c5a0136d202ed7c03dad807b570176a6026d3c04da580cb4901368e026d0c04da08099690152be01e56c03cab80b95301329e00e53404ca580c94901328e00e51404ca180994101527ecd84ec0549bb291330090ca01217c0242d80485300909e0121340241f80483b00906e0120cc0240f80481b00902e01204c0362f005c5a00b8ac01b14803dad007b5600729ae9c52401ca2b741410090bc01216405c2900485100909a0261280242480484600908a0121100242080483e3c206401207848809009e780074d8dd4981d28b60049680092c8dd0580034ae0079541200400160600240a004e79013cf00135b802eb6804c697388c201f16803e2b004b6e0176dae98db0025b5004b690096d0012d98025b2804b640096c4026d8404db0006b5e00f6b401ed58035a900396d0092d200e595b90b080393d74827200e4d405c9880486e0090da0121780242c80b8520090a2012138f002100483e00907a0120f00241c8048350130640120c402c1800481e11e02401716803dad00394d74429200e515b70a080484d00903c2380480262f006c5d00d694012565b88a880485e0090ba0121380242480684200908201207846809004844 16 65535 7 127 11 2047 23 8388607
def cc_21_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe37f03f03f80fa0fd03e81d877bcbd01e02ec17603321980cc05e22f017809c84e0270108c7052e2970090a3061410514202004 0x3c584fcd700394c00e4f3da130016143dd14cf6c533dc254eb0923da244f645b004964f605700394c0335ac07d67fed1ac07c5b01f16807c56b5914ff936b026dabf8367026d9804b5b012d6807b57012d5ad6353016d3c05b4e016d37f716bfcc59ff015f01e56c07957fb454fec14ffac537e9145fa050fe613f00e4f7e313bf7c4e7de13700e4d7d7133eac4c40586b01219c0485f01215c0585301213c0584901610c058410120fc0583b0160e4058330160c40481f4580780581b01205c0581301604805924016063d546c01f193d424800e9100994cf4c523d2144026503d017cf3c5c00487c0161c007a64f3496003a5401259389158f3055005858012153ca24800e9100394ce38523c914401a503bd25c4d44b00592401606004814f00934079560164980592401606407c5af14537b51310161040584000ed53bc25cec85b0079640164a0059200269d00c93c01f5f003d700265a00387c0161c3b6144f0096005a48ee8563ad150 13 8191 6 63 11 2047 22 4194303
def cc_21_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xa30a74671b1b446d01a4468058c563018c063016c85b016c053214c053013c44720d913504a8b2124801191c601170448512004411100011 0xc97c0265d00c97c0265e0099740325c00b95c01e55005d6e01319c04c6501f15409b6f026dac09b69026d9c09b63032d840bb4f01ed2c07b4702ed0c0996f00e5b40996b0265a40996700e594099630325840a94f01e52c0794702e50c0a93fff84ec0a937ff44cc0586b0161a40585901213c0484701610c0483f0160ec048370160cc0481f01606c0481701604c09c74fe8db007b64016d2009c74fe8db004b64032d7009b6802a5700a94c0265200a94402650007d7cfd95c3f537c00ede003b74fd0dc00487c0161c007c64fc916004b64d14d63f135400ed4005858012153ef15cd48533ee14401a5013534c00ed2005b4400ed03e114800e510058380120d003b5a01ed5803b4d00ed2805b4600ed1405b44f945280394900e5180394100e0e80583900e0d80383100e0780381200e49007c5afa8d340394d00e4f803939f704c8039310161040584000e07803812f8092003a44f645b00796400e5700394c0165200394401650003924f9cd713534c00e553e414800e510058380120d3dd134f6c4d3e525cf90933ac24001657003944f884d3e124e00e93403a45f809080996a0265980795a01e5580594e0165340594c00e514059424d44bbac12d01606405811 14 16383 6 63 11 2047 22 4194303
def cc_21_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xb842dc1b702d03b306cc0b206b0680b1fc16b51a815651541550144450054004c112c14a05241480520048011433d20f013c00ec13614036 0x114bc02294a0e92500aa4600d2bc01a54a0f8a741a14200925c0124b40242b00485500b05a01609402c0e8058150092490749c20e0be004974832029064180024bc41a1700172b801e55002c0c418014009adc0131ac02634804c670098c601b184025b7804b6b0096d2012d9c025b1c2036101169e01ed2c03da3808b430092de0125ac024b48049670092c7078584044a780794b00f28e02250c0549fc1b13b01526f05c4cc0243780486e00b0da01211c0242300484500b07e0160ec02c1b80583300b03e01606c02c0b80581300929802f1a805e33006c5e00d8a4026da804db3005b5e00b6a4012d38025a6c1114d81428b0544e6018988048560090aa01613402c2280583d00b06a0124e005d3500ba6600d4bc01a94a071254082460132d402659802caf00595282629d00c5080249700492d0090ac01215402c1680582500b03a016054025a24114580096b9040d517d82a00492481c4b0012572068aa2fa0545f207901c1317c02240604c5f269101c9220302440b4580098a1028d62049264081585ee0a901413002c2040201480409100c560024a82f605400b031004050036b5806d670098d60131a80263380bc660098be0171780262e80bb6b0176ce01ad7c035ad806b5700d6a6012d3c025a5c1434900968e012d0c025a080b96b0172ce01a57c034ad80695700d2a601253c024a5c1214900928e01250c024a0c0f13f8182770104de0009980586b00b0ce01215c0242b00485500908e01211802c22af504400b07e0160ec02c1b80583300b03e01606c02c0b805813 14 16383 6 63 11 2047 23 8388607
def cc_21_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xe88fa2bf44066c7b75b5c4a4bbc9018e110f35d91b518629e9f9932321153f0c7e00f811e8238927100e009a47320a6400c02115b06f00d000260001 0xd8d801253002ca03f205c68a0990fc11002c20003d7a015aec01b5b801eb6806c6d00f8cb0f916401e28806a6a0074d200e99801d30803a560074aa0165e8044bb00696e0092da01259402cb100395d0072b401656402cac0039560092aa01255001ca880894e00b28400e4b801c9100587a0150ec0121980243280385600b0aad10151f802700584200705c00e0a801c1300382200b03c01607402ca8005948009288fbc171a902643c04400b08000edb4035b5006b660076ca01a9e805d3b003a6e0074db0ec97803529007a3e00d47a0165e8044bb00696e0092da01259402cb100895e00b2a40224f802c9900692e00925a0124b002c9480492500b24401648402c9000587a0170ec01219802432bed05e00b0a453c0f801c1d00383600b06401a09802c12b5102400b03c01607404db5009b660076bc00ed68025ab003b5226a69c016d0801c9c8039310090ba0121554a02700584200707a0160e401c1a8038310078f402b1d803637003c6a00f8cc00f18a1b22f003c5d0074b200e94402cbd00a97681e2dc0125b4024b28059625262bc01654801ca680394a00b29201652001ca300494500928800e50401c9700392200b0f402a1d8024330048657d80bc016175f582e00585500b0a400e13801c2680384c00709401612402c2400384600b08b0e411001c2100384100708000e0b801c1500382600704401607802c0e80581000d4d801e9900249600592026a0580160a21b81200582000749a0265a804cb300495626a25c00e4a801c930059220090ba0121548f81700582200b03200ed7405d3b006a6e00f4cd0d88f802cbd41b1768182dc0125b4024b280596223c27c0164c802c9480592800924a01249002c3d3fe0760090cc012195e381f00583d78c07800e0e801c1b0058350070680160c802c1480582800b04b0d409002c0f00581d00b2d402a59a048af00495d0092aa01654807c9f00593200725c00e48802c3500a8660090ac01215407c1f00583a01f06c0160c801c1700382a00704c00e08802c0f00581d0138d40271980262d00394d00729200e51401ca080586a0150cd01417802c2900584200b08200e07801c0900ad7a00fad401b58a199ae003a5d0074820165e8054bb40416e0092da01259402cb100495d0092b801654402ca800392e0072440161e80543b0048660090ca0161761902e00585100b0a0016135f482600382e00b05af100b001c1500382600704a00e09001c1100581e00b03a01e990024b242c12c00b240ebc0b002c1000596a0172cc01257402cad0069560092aa012551490a700594223a25c01648802c3500b86600d0ac016155ec82700584276405c01608802c0f00581d00d4d80224b002c9000486c850058016082168aa30a01400b03109405216136008a648562d84605714689e00592c00b0510900918480a42915c75e4d90a099001d2e0049647782b8f804f002c9600395c00b2580160821200e00581084a0b84641314701600581c00749a00e91404cb500996600d2bc012568024ab00695200729c00e50801c9500392600b0d506019a0082f00585252209c0161088e01700582284803c01207402c0c80481500b02401604402c08003b5d0076aa02e9e805d3b006a6e8604db0bc9b003d35007a6685c4ca01e99003531003a5e0074ba0165ea0b8bb40016e0092da01259402cb129015e00b2a446c4f802c9942a12e00925a0124b002c9480492500b24401648402c9000587a7fa0ec01219802432be805e00b0a4f0c0f801c1d00383600b06509c0b802c16bab02c00b0540160a402c1442602600b04b08c09002c1100582100b04001607802c0e806b5e00d6a4012d38025a6c211398342620121580242a80584d00b08a0160f402c1a804938 15 32767 6 63 11 2047 23 8388607
def cc_21_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x849584027f927f417e4472ee643b5f925f415d095d0057574a744a0148864841458b3edb3e813c49349f34413209276b1b701693164114c614030d5b00740001 0xe93401d2280996a0132cc01657803cad00795600b2a407c53a300a686912e8be25b00c1680242b00481d8b60340120640240b004815009028012044024b600394c013ad402759803e2e805c5900f8aa01714401dac803b510072ba00e55401c9e8039350090ba0121640242a8048510090920121040240a45b1580092a0c681500240a004d7a8ccaec0175b8026b6c654590098a200e9763212c803a550094a200e93401d2280b97a0172ec01a5b803cb500796600d2c4012578024ae80495c0092b51845662f0ac0049568ba2ab170550024a90049510092a000e53801ca6c0006a0090d2012198024308048560090aa0120762d00d00481900b0300120580240a80481400902201b5ac046b3804c6b0098d401319e4ca33004c5f00b8bc01317405db580bb6700d6be022d6c045ab806b5300969e012d2e471a4804b47009686012d0405cb580b96700d2be02256c044ab80695300929e00e534024a5c8314900928e00e514024a18049418f827f1c84ee3389bc591330090d601219c0242dbff05a0090b201215c0242b0048530090a201211c0242300484500907e0120ec0241b80483300903e01206c0240b80481300d8ac01257402cad0069560092aa01255006ca700594201b25c0164880342b0058557f409c016109ea81700582200b03c01607402c1000593000b250012491ea01e0038347a60580160a22b01200582000f8b401f158035af004b5a0096ac01ad4801c9ebd313900726b1504c405c2f00585201b09c01610804c1f00483d00b0720120d402c1900583100b06003607802c09007d6a00facc01b1b805e36c5746c00f8d401f19805e32807c6400d8c400e9362a924803a4501748202e5b8024b680496500b2c403657802ca900994e00929a01253002ca480494500b28401650402ca000d92e00b24401219802432bfb05e00b0a402613802c2680984c00b09401612402c2400b84600b08b14c11002c2100584100b080f440b801c1500382600b04401607802c0e805810009258016481e78160058288a204801608002ca6004c6d00f69400e5b6278b480396579e2c20161840242680484501b03c01604803ebe806d7100f8b400e9f62813880497d0092f80165c402cb800b95e0092ba01255402ca900d92e00b2440161f62703e00587100b0e00121580242abce02e00705400e09802c1100581e00b03a0160400353600492c00b240f340f001c1a38902c00705113009002c1000bd7600dadc01b1a803536807a658964b200e95402cbd00897600d2dc0125b4024b280596200b2b2016560024aa80495401125c01648802c3d00b8760090cc01219402c2ab8805479605c00e0a801c1300582200b03c01607402c1000593000b250012491e501e00383471c05800e0a22481200582000dad401b5980363d00bc7600f8bc01b17401d26c4824900748a01a90402cbd00897600d2dc0125b4024b28059620112bc016548034a700494d009298016524024a280594200b2820165000449700592200b0f402e1d8024330048655ac0bc0161480342300584571a088f200b801c1500382600b04401607802c0e803b7500f6d401ed9801d3a806a6e00f4d401e9980353100aa5e0174a402e5b8024b680496500b2c403657802ca900a93e00b2640264b80249680492c00b25201249402c9100592100b24001219802432bf705e00b0a402a0f801c1d00383600b0640260b802c1680982c00b0540160a402c1400a82600b04a02a09002c1100582100b04001607802c0e806a5a00d2bc012574024aa80595201b29c01650801c9700392200d0ac016155fb02700584200705c00e0a801c1300382200b03c01607402c1800494c00b280fd013002c2444404400b08000ed7002c9c0038340098dc0131b401e34803c650078c400f18401e304423697e86c200e5a403ca50039460070dc00e1b401c360038690070ca01618802c3080b84e00909a01211402c2100d83e00b06400e07801c09003e7e007afc01f5f403ebe003d79007aea00f5c8036b8c455700078f310d1c401d34807a5a0074ac00e5f8024be80497c0072f200e5d401cb900597100b2e002e578024ae80495500b2a403653802ca100392e00724400e1f802c3ec4107c0070f400e1e401c3c0038760070ea00e1d001c3900587100b0e00121580242abf304e00b08400e0b801c1500382600704401607802c0e805830 16 65535 6 63 11 2047 23 8388607
def cc_21_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xf44f910b3c6c42b102c01ab16a81a2225cb9702446727d9cb6605980650564c47491c047011813e20722161834907181c007000070000000 0xf1a805633006c5e0078ba00f15401e29003b4d00769400ed18025a2804b448fe27400e4e401c9b0039318220b401215801c26804845013ad402759801e2e805c590078aa00f144319ac804b510072b200e54401c2e8038590090aa00e14608025004846009af402b5d802eb7004d6d0098b52011663f22c004c560098a200ede8055bb006b6e0076da01adb001db5007b660076ca022d9001db1004b5e0076ba012d7001dad003b590076b0012d5801daac7d3540076a400ed4401da847334e00769a00e57401cac8039550072a200e52401ca0c0f06a0090d2012198024308048560090aa00e0f40241c8048350070620365f004cba47a14400d4d80229923c8ae0631280092491a891005d33006a5e8ee29a0124940249240e05a0090ac01209404eb5009d6600b8b200e574318ac8039550092a200e4f40242ac0d04a00908c012570318ac4741540092a00160600240a004d7a8f6aec0175b8026b6803a5d0094b51e09663b12c004a560074aa00e95002528803a4d0172ec01a5b8034b60079660112c8012578024ae0049568ea2a91cc4ba060350048690090cc0121840242b00485500903201205404db5009b6600b6a400e4f401c9c80393500726302c1680242b00483e00907a00e4d2378a600ac6a00d8a51c0d3401ca680393e0072731b84c801c98c0a05a0090ac01213402426004c6a0158cc0171780262e804a4d01f49203e9140252080394d00729200e51401ca0c0905a0090b20121580242880484600908b1a853005635006c528d629b1a44c60402d00485600909a012130026bd00ad7600badc0135b40563d007c6a00d8c401316a38a2c004c520098a0012d6a369ac46c24c0072ba01256801cacc681580072ac00e55401caa00395100729a00e4c6020350048690090cc0121840242b00485500909a0121300242080584001b2f80265e004cba00d97000b03001205231124003a440072b800e530024a40039440092800160600240a003b548c64b80124a00249000581800902800e972318ae46213c00925916c0a002412004814 14 16383 6 63 11 2047 23 8388607
def cc_21_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xb80cb800b683a1aa88b271ae71016d876d016a8561135e065e005d815d805a073cbb3a843094300130002d852b842b802b012b00280605460500048100880001 0xd2bc01e56803cab00695238e29d2805340549749f12d8340b401215a4e80d0048190092f12745c00240a004e7e950afa0135e4026baca75710098f32991c401d3e804a790074ea02a9c401d26803a450092fd2945f6520be00497a0092f20125e0024bb0049750092e80125ca508b8c9e1700172bc022568044ab00b95200729c00e53402434c1705a0090ac0120764e00d00481900b0300120580240a8048140090220135b802637cc146d0098d60131a402633804c650098c7301184025b7804b6b0096d2012d9c025b1cbb36101769e022d2c045a380bb430092de00e5b4024b58049690092ce00e594024b1caf16101529e02252c044a380b94301527f2a44ec0549bc9b1330090b201213c02425c1604a00908e0121180242180483f0090760120dc0241980481f00903601205c02409804d6e00b8d60171a40362c809b6f0136d6026da404db3809b6301b6c201ad3c045a5808b4700d6860265bc01cb680996b0132d202659c01cb280996301b2c201a53c044a580894700d28602a4fe3d89d80a9378cc26601219c0243280485500909602e128024238048460090860120fc0241d80483700906601207c0240d80481700902600e4d002db6008b649306b818cd3001caa4961480072892484d23f92e49624c8be48001257001ca248124e00749a00e9163112100996a0132cc01a578034a900494e00929a01253001ca28049420c625d17c4b60a82d00485600903a01205401e2e06934c0072b800e4f24889800484c9242791b89522f9244912449202b800e53002c0c00481400dad602359c05e3580bc6a0178cc01b1780462d806c5300d8a402edac04db500bb670136cc01ad7c02daf008b5b00b6a6016d48025a7804b4e00969a02e5ac05cb380695f0112b602255c034a9c8014f8fc29b1b4516328a1c9713f00727b2544ee4a09cc9313700726b23c4ce2f09880486b0090ce01216e0a02d0048570090ac01214c0242780484d00908a01210c0241f80483d00906e0120d40241980481f00903601205c02409c7725800949122c562300a8009b6a0136cc01ad7801dad003b5600d6a418cd3a301a6c791498c62820124e80249c80493800926304c1680242b00483d0070720120d401c18c871449164b80165b0044b248a13c0c625807c572430a000485c0070a121c532349aa46025c90c4a92144f002c0c00481400dad602359c05e3580bc6700d8be02316c0462b806c530154d602e9a801d3380ba660074be01a9780452d803a5700d4a601a94801d27c7824b8ec49400e91e341234642430172d60265a805cb380996600d2be016578044ad80395a0072ae00e55802ca980595291a29f23053a448a5c881479082871785080249780492e00925a0121ac0243380485b8240b401215c0242b00485300909e01212c0242380484300905e0120b401c1580382700904a01208c0240f80481d00703600e0640240b80481500902600e0464109a006c6c0118c800ed30319a4004b440076812044e001c9a46f144 16 65535 7 127 11 2047 23 8388607
def cc_21_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xd83b600d316ae8a712552940650094024438d123408c0630088115b254094435101287402899a20185c90f20381052414005000050000000 0x55274a224200d2bc01e56803cab00695200929c0125080549749f12d8420b40121580240e80481593e49002a9125e8ae00394c00b03002316c05e2980bb5f00d6bc022d6c03dad008b5700f6ac02ed4c035a9004b4f00969c012d34054af80895b0112ae02e54c054a7ca614301527e00e4f65f89dcbe13901526e00e4d65e099c9e1310090be01216e1002d0048570090ac01214c0242780484d00908a01207c0240d8048170090272b0960025244b81589402a001ad7803dad007b5600d6a52d8d3a501a680a9490152820124e80249c80493800926307c1680242b00483d0070720120d401c18cb31449704b92dc4f25b0961c715c96428001217001c284b314c9404b92c89525889e0058180178be02316c0462b80bc530074be02a9780452d803a570154a602e94801d2780aa4b95649400e91c0552300aa430172be01a578044ad80795a0112ae01e55805ca980695297429f2e453a5a8a5cb41479602872785080249780492e00925a01217c0242dc1e05a0090ae0121580242980484f00909601211c0242180482f00905a00e0ac01c1380482500703600e06403cb600b96400d2b80225500243200ba5e95829a0124940249241d05a0090ac01209403e2e806c5900f8aa01b14401cae8049590072aa02a5460e025004846009cfd2b95f4026bc804d7595aae20129f801d3e803a7c0094f200e9d40253900aa719564e000e934024bf4aa17c0092ec0125d005caf00895601525c0121a60d82d00485600903201205403cb600b9680172c801e58005cae00795400d2d8022590034ae0089580112a801a5400243200581800902928892001d2200394c00929000e510024a000581800902801259003e2e806c5900f8aa01b14401dac803b510072ba00e5540242cca315c9442780124b24e814004824 14 16383 6 63 11 2047 23 8388607
def cc_21_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xff2dfb0ff217e40fc03f11fe00f1aae283b153600e714cd839b032a36501c9838b22b19d504a70d1ec22c4454181a4dba18ea266e33e437c007a0003 0x76ba02e9b80453300aa3e0092ea0165a98b8b300592900924a0121d66803700586a9960cc0161880541f00383a00706c0160c802c1480582800b04a03609002c9600d81c00b02001606006c0a00d8149b82d936c5926d0ae4c713c00b2580160a006c1200592c0076ba00ed5405d37008a6a0114cc02e98801d2f003a5d0092ea0165a98a8b300492d00b2540164a402c944dd12600924a01249002c9080487599a0dc0161aa650330058629900bc0161480541f00383a00706c0160ca6c81700582d01b0580160a802c148058289b004c01609406c1200582200b042016080034a6006c5e00d8a4016d7802da9006b4e00d69a02a534054a280393d9ac27200e4d66789880585a00d0ac0121340242280483d00b0720120d402c1880693800d4bc01a94a6912500aa4600b2bc00e56801cab0059529a829d33c5080349700692d00b0b401a1580241680482500903a0160640240a80581100d24934896001d2a00696c0112c801a572688aa00481400b8a00225a0034b000695c99e2b1338550034a800581800902801717c02e2f005c5d00d6be01ad6c06dac806b5700d6a601ad44035a7806b4b9aa69201ad1c035a1806b4100d2be01a56c06cac80695700d2a601a544034a780394d00d29734c524034a380394500d28601a5040549fcd013b01526f3344cc02c2d80585a00b0b201215c0342b00585300b0a201211c0342300484500907e0160ec0241b80583300903e01606c0240b8058130172d801e59005cae0079540172d801e5a003cb200b96000f2b002e54002e2f805c5e00b8ba01ed7c03dad807b5900f6ae01ed4c05da8807b4f00f69601ed2403da3807b4301768201e57c01cae80795b00f2b201e55c01caa8079530172a201e53c03ca580794900f28e01e50c05ca080a93f99627602a4de6509980485f0090ba01213c02c2580584900b0860161040241f80583b00906e0160cc0240f80581b00902e01604e63924003a4400729801652001ca200594000b0300120500240a00da5a0154ac02a93a6392100695e00f2b401e558034a900594e00b28402a4b806c9680585a01b0ac0120b40241280581900b02203716c05e2980bb5f00d6bc036d6c03dad00db5700f6ac02ed4c035a9005b4f00b69c016d34054af80d95b0152ae02e54c054a7cc814301527e00e4f406c9dcc613901526e00e4d406c9980d9310090be01616c02c2d00485701b0ac01614c02c2480584300b08201207c02c0d80481700b02603716806e2b006b5e00f6b401ed58035a900db4e01b69a02a524054a080593900b26201616806c2b00484d00908a00e0f402c1c80383500b06202f17c06e2d80dc570178a600e97c0552d803a570154a600e93c05525803a4701548602e57c034af00d95b00f2b403655c03cab00b95300d2a403653e620a700d94b01b28e03650c06ca100592f00b25c0164b40242f80585b00b0b401215c06c2b00585300909e01612c024238058430070560160a401c1380582300b04200e05c01c0a80bc5f01b8b603715c05e2980aa5f01b4b602a95c05d2980aa4f9bc49602a91e6b9218049650092be01656c02cad0049576282ac01654c024a780594b00928e01650c0249780592b00924e01648c0243280585f9980bc01616c02c2d0058579920ac01614c02c2900584f98a09c01612c02c2380584300b0840160be6181700582b00705401609c01c1300582300b04401315c0262b004c5500f6be01ed6c05dac807b5700f6a601ed4403da780bb4d00f69601ed1c03da2807b4300f2be00e57403cad80b95900f2ae00e55403ca980795100f29e01e52c03ca480794700f28602e5040549fcae13b01526f2a04cc0242d80485900909e012134024238048450090860120fc0241d80483700906601207c0240d80481700902601317c0262f004c5d00d6be01ad74035ad806b570116aa01ad4c035a7806b4b01169201ad1c035a1806b4100d2be01a56c044ac80695700d2a601a544034a780394d00d296022524034a380394500d28601a5040549fcad13b01526f29c4cc0242f80485d0090b601a1680242b8048560090aa0121500242580684a0090920120fc0241d80483700906601207c0240d80481700902602a9324f920003944 15 32767 6 63 11 2047 23 8388607
def cc_21_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xe2077c3b7a2d81b602bc7af02b03a422708990e4c6920644185321407f19f427d01f017c01b4f6d01a4467099c065097095b055463190031 0x120527f09600481c00b02000ed7401daad0627a0094ec0129ba82935004a66a084c400e97801d29003a3a00746d4085ea808bb4ff16e0112d402259a7e8b100395e0072ba0124b802c9680592c9ba0f40121d8024373080620090bc78c1480241f09303200905c0120b40240f00481d009038012066770090048119d20200120927d91e0059280092480261d27d02e18403c0090580361f27c02618302c00b2d0016560024aa00586800b0c00221500a82618202c00b250012492730360078640090580160a0318120058200098a801616002c240059680092c80165627a03600585800b0a0012110024124f225c9e24780164a00249200686c9c40c8050170c081e00482c00b05014c09002c1000395c00b25804c170c001e4ef02c0090393941720100a00394c00749a00e916768ad00495600b0d53a019a7202f0058529d809c0161367581700582d00903c0160767500e0049780132d00160627400a30715400b031394162010244e616800d2c001a570318ac0079540092a001616002c0c4e40148522b801a5b0024b40079640a62c001e562710a8003b5d0076ab3e49ea7b93b4f626e9ea4d53cc99a78131003a5e0074ba0165a98c8b300492d00b2540164a402c944ee12600924b3a449002c3d4e70769c60dc0161aa7083300586202c0bc0161740902e18503e00b07a5fc0f00241700482d00905801607802c0ee0b56bbfaacf7e11aef8a2dde94530154d600e99c01d2fde525b0074af77c94c01d27803a4d00748b7685aeec8b55d1167ba02cd70457ede0af57d15baf42b559455eb00ab531153a5c2a400e53c01ca700394d9ae0d726c19e2c82fc2205b6300aec0c14d530279e204328805e00e0ac01c13892023a3e03e0120768380d8058199f802e01205670009805811 14 16383 6 63 11 2047 23 8388607
def cc_21_40 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e0268496123498a0e04981020407c15ec17519d40720dc027001c0060417825e0160657055424a2c8a820085c911184400e0c2840904009 0xa3c8f00252c00b48006c240095f002d700091d004c6400b58002d580095500346ca121900245c00b1619785400b14002d280094927f0240095b002d6000b5423a06c00b1a00246400b1828605c00f1528c25ca2e8f00252c00b480044240090528a96c2485714e13c00b4b0024249de05002c580111500444400b128044460095aa89966a245780255da225700255500954a8814e0095368792e0094b402c5a0111580241600b056750140095d004d6400d5b28616400957003d588e85500355000f55002c5000b12001e6ca149819796c00f5a00256400d5828495c00f55002c6001107002c10007d7401f55a3a9ea8e276a369ba8d26aa3299a8b26200797801e5d00b5ea4e1768b45b802d6254e57802d5228a4f802d32a284b80252da1c4b00252500b48802d2100b48002c7aa1a1da8586e00b1aa8406600b18801c5e00714801c3a0070d8024260090940242400b07802c1d0139d002d28a009b003e6400d4b002d2886e49003d200090b2768200090500366c01199003d2c00b4a00452400d4828192c00907002c1000b5e004d680091f002c700091528016800d5800255c86e5600255400b5418586000b16002454 14 16383 6 63 10 1023 22 4194303
def cc_21_41 : Nat → List (Nat × Nat) := unpackCursorV4 0x80010001ea5bd017982ed19d80bb007504ea01d20ba407288c389705a9d13d5a7418e801c43358c6320be2148d1fa63f006e40dc01b8035085068028 0xa7e49a00e91405cb500b96600d2bd4f85769e8aa80394e00729b45c0667880880795400f2a94d89b003d3253b15ca742780160600240a53715ca6e2a94d40629a8ae538264a6c2d94d00a299812003b5d0076aa02e9e805d3b006a6ea9a4da01a9b29913555e266ab84cb55899001d2f003a5daa22f553c5daa70b754d16da962bd524576a28ae54313ea8027b4f04f29c89753212d00f2594a40b68b014cfd0259e004201207402c0c80481500b02202f1a803629009b6a0136cc00ed4803c989e504100907a0160e40241a8058310154d400e99801d2f006a5200749c0265a804cb300395a0072ac00e53803ca100382912a04201207402c0c80481500b02201b5ac036b380bc6b00d8b601b14c05535803a670074be01a96c01d2b806a5300749e01a5ac034b50069670132cc01a57c034af00695d00d29f4c0538034a680692fa5e25c01a4b405c3580b86700d0be01a16c0342b80685355009e79010ca301780382b00704e25008c0340f80481d00d0360160640340b80481500d02601604404d3a00ba6ca464c80164a002c0c004814a582f802e572910aa00696ca422c93d0552160340058580090a801a9b29293200492c00b2504d4490024900058180090280165e004cb451301800902801a5b0044b400896400d2c001a570044ac00795400b2a10ac1a002432004854a2403001205001d26803a450172d402e598034af00895a0112ac01654801ca700394d8560b401215a8a80d004819a220300120580240a80481400902201a5b002cb400796426a2c148457003cac007954a4a2a001612002422003a4d00748b48c5aa910b352115e00b2b401e559d70a900394e00729a0120640240a8048110076ba00ed569693d52b276a544dc0229a8045335292620074bc00e974024bd528176a4e2dc0125b6930b600496aa482cc012596900b200496224a2bc012574918ae29d13e00927aa6c4f002c9700492d00b2590a81a80243351402a0090534380a0024130048250090480120840240b004815 15 32767 6 63 11 2047 23 8388607
def cc_21_42 : Nat → List (Nat × Nat) := unpackCursorV4 0x843081e33b1760ec1d839259ab0158ab0560995302243c8690d01732e04d0981302602e05084608010002000 0x2af96c00d9b001e5caba5b2a315ca7a4f003d2c00b122ac84aab011801e4d007916aa16aaa059aad95eab4576ab95ca9853aa514da884baa112d00b06402c11aaa5700366caa8992a995caa44f00652c00f5e004d6800d572a8154a6c5a003d5400b16002454a70992a395ca7c4f29b12c00d5b2a616400f5000366ca94992a396ca824f2a424a0175a805d6600d57aa395da8c5568c0199e404401d4c007d7001f540079700356ca8859003d2000d9b2a1264a7c5b2a095c 11 2047 4 15 10 1023 22 4194303
def cc_21_43 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d9af599d65370f55e2a9095202a015286a405421a7444c0a93151e2234245068a010c221804108820104020413e0a54a0a80124b24803a3c05c0002 0x749a00e916c08b5580166afe2bc01e55a998a900394e00729a0120740240c80481500902200ed7401daadba27ab704ed6d89bada936dae26c00f4cd59899403d325322620074bc00e976d50bd5a9176b502cd598596d30af5a315db422b967c4facd89ed9913cb2c25d4c84b40349600882da340520220967a81080481db22034016066c480c58201600902b5f805002c08807c5a0136d4026d9801dad00693101109a0120f402c1c80483500b06201e96801d2b003a4e0132d402659801caf00395200729c01a5080441680382500903a0160640240a80581100fad601f59c06635807c5b00f8a602a9ac01d33803a5f00f4b600e95c03d29803a4f00f2d601e5a803cb380996600f2ae01e55803caa80794faf829c01e53403c97d7b12e00f25a0221ac0443380785f00f0b601e15c03c2980884f0110860220bc01c1580382701104601e07c0240e80781b00f03401606402c0c00781700f02c0120540240a00781300b0220265d0034ae57817c00d2d8032562aa0a800b95c00f2f15d45c0034ae56824800d2d94e052003ca053d24800d2d800e57003ca45381400076a95a4970034b653812800f241518970034b6007928a702400161600242a56f16c00f2b1550540036bc009d6800f8f95b51c29b2b653845cad60900221129a8ae53626cad22b95a04f29c096567018af2cf55dd9dabb2bd574576accadd4e55b401e34803c61ae68b35c914401d36803a65ae24b35c094401d26803a45adc2f55b05dab50b754e16d00d2d95a857803cad56615900f2b157854aae0a8d5615000729c00e534024368058690090ca0161861702cb0c05101103b4640640440acf30110078b4032da8065b3007b5eac86ba01ed3401ca6d44139a702620160e402c18803a5d0074ac00e954054b500a96600f2bd588576a60a753814200725c01e4b401c1480882100b03201604403eb5809d6a00face01f59803e3580cc6a00f8ce01f19803e2f807c5e00f8ba032dac01dad803b5900f6a600ed4403da5807b4900f68758cd04054b58039670072be00e57401cab80395500f2a600e53c03ca580794900728e01e50eb08a080393f0110d602219c03c2f80485d00f0b601616403c2b80485500f0a601614403c2780784b00f09201e11c03c2180884101107e0220cc0440f80381b00702e02204c02c2c004854 15 32767 6 63 11 2047 23 8388607
def cc_21_44 : Nat → List (Nat × Nat) := unpackCursorV4 0x9208e28e08268016ca6c06c06446406216015e15075004c24c0482461460422211200184180142140102046040040002 0x2cf154b08052cea6c00f992b4164b38572c9018b0605003d54a9093401e45b3457403d56ad055403d5400753801d4d0110740441500d9b29c264b30572cb93cb2a55003d5400f552ca26c00f992b3964b26572c913ca684b002414b2057003d5400b1200444400f55002c4ab1611801e4d007916c796ab1c59ac695eb18576c515c00f55ab395500f5529a15200753801d4d00b07402c1900b05402c11b10152c304cb080b002c1cb0c57003d54b0857003d54b0e9b003e64b0a172c183ca660b002c1c80412002444 12 4095 5 31 10 1023 22 4194303
def cc_21_45 : Nat → List (Nat × Nat) := unpackCursorV4 0xa60260e5cf16825419500510d3c24a15106410cf443d00ec23b00e422940a0126089801f1c6c41908640160c58014083860d041870600006 0x1d2e803a550152d402a598034ab5be155b4e29d4d850801c9700692d00d0b401a15802c0c80581100dad601b5a8036b380bd6600d8d601b1a803633809c6600d8be01b1780362e80bb6b00d6b76fcd64035a9806b5100d69600ed2401da1803b410152d600e59c01caf80695bb7a2b200e55c034a980695100729e00e534034a580394700728a00e4fc05c3580b86700d0be01a16e1782c80685700d0a601a1440342780484d00d09601a12802c2480584800d08e01a1180242280484400d0860161055481f9e603328e03e00e06c01c0b896013aaa2a964006004d3a5bb16c00f2c801a4a2c7814581024b722f9638062c000a00581880402957c552db82c008854b1a0315fc05003d3255d164b442b96684f00349658c01800b0b16c8122d80225a514cb3c259654062c400a5b215400b03162c172d802200b96a0172cd6d055ad98aad57154b4e29d690536d009759d12db620b56bc15aca00d005819b1403161c05802c088079540172b801e55005d36007a64b5a2b96b04f2d589600581800902801a5e004cb400b95c00f2a801a5b29c0a85a716c00f2c801a502d28aa586014b484d801e992b48b259c13cb2603161405003caa53f24ab442ba01e55ab48aa80795401103a02205401dae003b540074b96805b003cb2006920 14 16383 6 63 11 2047 23 8388607
def cc_21_46 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c8b160e261c2c8773ac6a1861b0c06180be157a0af405d84a168f731e423b067600e619c0337046a10cc218452e88591098692041ba20bb0160000b 0x2dd8b400696000f2a80161600242a00696c00f2b002e54004d3a5d31740152b800e916e98b280b95e0172a400e53801ca6d1e0199f602200ed7401daadd22750134e802e9badd13556e2660174c400e97801d2edd2175bbc2dd6a85aaee8b35511620152bc02a574054ae00a93ebb827b76c4f296816d1d029a0404b3e40840240e80581900902a01604405e2d80bc530074be02a96c01d2b80aa5300749e02659404caf80695e0132b601e56804cab8079560132a601a54804ca780a94e01329a0264bc0549700992d0170be02e16c05c2b80b85355c09e7a010c0541780382b00704e02a08c04c0f80481d01303601606404c0b804815013026016044034b400b95c00f2a975d162eb12c00696cada2c801e562e992400a95cba62797499faec2bedcb579aeeaeb7555c401e3cdd44690154d200e93401d22dd21690132d002e57adc0ad56c1560172a400e53801ca680487d00b0f20121d402c38d2b01da380334040567b808809d6e0138de01f1b404e35806c690138ce01f19404e31806c610076d600eda404dac80bb4b01768602656401ca780a94b00728e02a50c01c9f80986f0090da0261ac02c348098670090ca02618c02c3080b84f01709602e11c05c21aac03f3ce06602a07c01c0d80381701502755455002c0c007964b9e2b001a54005cbc5cd17000f2a803255002c2c00485400f2e8026592cd12400796400d2914d85029f124007964a6c29001a50001daa5a225c00f2c801a4a29b09054725c00f2c94d84a0034905b116800d2c15ac5500242a003a4d00748a02e5a805cb35b715aad62ac01a54801ca700394d00b03a01606402c0a80581100b8b96bc1a0034300088440098b2013144024a700494200727a00e4d405c3500b8660110b40221580342900484e0090940121180242100383e00707b7399eae633b5cb57ab94aed6595baa6ab6dc9469b908c200f16401e28dc7269b8c4c200e97401d2a803a4d00748a02e5e805cbb5b616ab6a2d36b85a2b50b3006962a9a2c201a582b50ab5a815500f2a800e53801ca6c3006961a0c2012176e282d005859b880b170c1580242adc205400b0a34a80768d80ccff0159ec02202eda805db3006b56b806aa01ad36d009cd3613100d0b401a15802c1c805831 15 32767 6 63 11 2047 23 8388607
def cc_21_47 : Nat → List (Nat × Nat) := unpackCursorV4 0xad9533a2640cb459507270e10fc1047d14f419e023b047504bdb56a42bc6550aa6114a0a8054f0472b0e011b8235083bbc7210d831b0032105c2002e 0x695eb9a2bb80453b000a680a92ebfe25a01207402c0c80481500b0238299fb052b4df6479c128e200e9f40553c803a750154e200e93401d22e0817ec0e2fb8185f003cbd5aa17900f2f001e5dabb8ba807974c0a2e58085c6ff0b800695eb982ba02e57003cad007956ae82aa01e550034a900394e00729a0121f402c3c80487500b0e201207402c0c80481500b02200f140064b4006960bf82a80161600242a00b96c00f2b002e54001d220099740072997dd5aafda375f646abf48cd7c118801d2e803a4dbf249402a926ed92400aa4600748a00e912ea0ba8099740172dc0325a8064b300b9620072ba00e53801ca680394c00909a0161240242280584100903a0160640240a8058110074880265d003cb2003954b5849000e91005cb60079640072996ac52001ca200794000b090012110054be0069780132e802a5c005cae00795400748801e59001ca6007940a7469801e59001c9e00393000d6b801ad32fbabd5ee562bec8f57d51daf722e803a5d00749b7d092acf924d99248be648c00e91401d225392410172f402e5d8034b75c916db7e2d801e5a803cb357316500f2c801a58801cae80394e00729a00e530034a559614900d2917c851801ca280394400f2854e450403ca000484d00b09201211402c2080481d00b03201205402c08d5224800748801a5b0064b200394c01929000e510034a000a97c00f2f00265d0054b800695c0192a97b0910034b60079640072a801e51001d2200696c00729801a50001ca25ec35cb2e69801a5b001c9e00393000f6b801ed32f72b55f047abde8ed7b917401d2e803a4dbda49550c9269e1245eb24600748a00e912cb12080b97a0172ec01a5bae40b680696c00f2d401e59ab90b2d6316400d2c400e57401ca700394d00729801e52a9c8a4807948bd428c00e51401ca2006942b2c28201a5000242680584900908a0161040240e80581900902a01604403cb2007920a764b801e59001d36003a6400d27801a4b0055bd003b760076dc00edb401db2de13620076ba00ed5401daa00aa7a0154ec00e99801d32da625ebd04bb684972f392ad3925200747d7848f4054bd00a97600d2dd71c5b6de8b600796a00f2cd5c459403cb20069620072bc00e5740349559612900d25179849803c9153912100f2400120b402c1480482500b04201207402c0c80481500b02201a5b00349059825cbc447801a5b2f112a00696c00f2c801e49001d36003a6400f27801e4b001db6de136a0076cc00ed9401dae803b550154f402a9d801d37003a6da964bd790976a292e5e3255b2c4a400e8faf091e80a97a0152ec01a5bae30b680696c00f2d401e59ab80b2d6116400d2c400e57801cae80792aa7225201e4a2f0093006922b2c24201a48001c1c89703100905a0160a40241280582100903a0160640240a805811 15 32767 6 63 11 2047 23 8388607
def cc_21_48 : Nat → List (Nat × Nat) := unpackCursorV4 0xa5074a02920d240a481441639440d96dd0b3a12cea112392456709c413412602451c88087280d0412202208401039205080a00140000a00000000000 0x592c0090398700430e80e005928c3824986c1730d01e00482c015ad602b59c01d35803a670074be00e96c01d2b803a5300749a02a5ac04cb500a9670132cd53857c034af53915b00f2b56a055c03cab59615300d2a400e5340543580a8678e60bf0d816d9702bb1105300705e00e0ac01c13803823c4403e0120770f80d805819c3c02e0120570c809805811c80ad78e559c05535803a670074bf8d096c01d2be2e25300749b8b459b150af627156c3025d3781ae54833c7205f8680b6cb415d8802994902f00705600e09c4c01180581900902a01f5ac03eb3807b6b00f6d401ed9c04db300396b0072ce00e57c01cae80395b0072ae00e55401ca980393f00727a00e4ec01c9c80393700726a00e4cc01c9880886b0110ce01e17c03c2d80785700f0a601e0fc0241e80783b00b07201e0dc0241a80783300b06200e07c01c0d80381700702601b5ac036b3806b6b00d6d401ad9c04db300396b0072ce00e57c01cae80395b0072ae00e55401ca980393f00727a00e4ec01c9c80393700726a00e4cc01c9880a86b0150ce01a17c0342d80685700d0a601a0fc0241e80683b00b07201a0dc0241a80683300b06200e07c01c0d80381700702602b16c0562b80aa5b0154ae03e93c07d2580fa4701f48600e56c01cab80394f00729600e51c01ca180392f0150b602a15e36027c3304b65608ec3c10c07c1780f82b01f04e03e08c01c0f80381b00702e00e04c0562d808c570096b6012d5c025a7804b4b00968e012d0c01c2d80385700709e00e12c01c2380384300707e00e0ec01c1b8038330158b602b15c01cad80395700729e00e52c01ca380394300b0b601615c02c2780584b00b08e01610c01c0f80381b00702e00e04c056b580ad670158d585916b0aa2961424c0072d600e59c01caf80395b0072ae00e54c01ca68039310150d602a19e3382fc3105b6540aec3814c02426e1304c00b08384810001c0f80381b00702e00e04f07124003a4400d2d803259001ca600694800728802a500064aa00c954b9e4d8032993078ae60e13c00d2580160600240a00695cc14ceb8295d70822cdf04510074ba02a96401d2a80aa5100749a00e914034b75ce16d00d2d801e5a803cb35761650192c801a588034af5cb15d00d2b803256b068ac80c9580192ad830554064aa006952aa22a201a54001ca700394d0090ba0161640242a80585100903a0160640240a80581100d2d801e59301924003a440172d801e59001ca600794800728802a502d5b3e00797400d8d200eda401db080396d0072ca0121b402c3480486500b0c35e05f0034ae5cd26caea4c98105730189e00792c 15 32767 6 63 11 2047 23 8388607
def cc_21_49 : Nat → List (Nat × Nat) := unpackCursorV4 0x890712021a2c3408290ed61d613a817308e409870b0036000bb156c2acc349c0747ce801b0821544200744042a07040e001a08301028e05000610003 0x7a740072f801e49003d2b63d14d00f24a01e49002c1480396d0152d200e594054b080486d00b0d201219402c30e3f67ec7ead202a9f801d3e803a7c0154f200e9d71f13900aa71c784e000e9371d8bf63a17c00f2ec01e5d0034af00795601525c0121f402c3c80487500b0e20160640240a807a6400f25001213003cab63714600725c01205401d3200693c0156f400edd801db7003b6d0076cb8c0d8801dae80aa7600d4dd8ac9b003d33007a6400747c02a5e8054bb0039660072cb8e05771b0ae00393ec6027a01e4a403c94635125a5e24800e0e44d01880582900904a01207402c0c80481500b02200ed90035360069280152cc01a57b190a300392e00b03201adb003db2003a6400d46801e4d001db2003a6c00f27800edb7181b5003b660076ca00ed9001dae80aa7600d4dc01a9b003d3362826400747c02a5e8054bb00396e0072db8cc577188ae00393ec6027a01a4a40349462f125af62485300f401c1a80582900904a01207402c0c80481500b0220271bc03e36809c6b00d8d202719c03e32809c6300d8c20265ac04cb480995900729e02a52c01ca380a9430130de0121b404c358058690130ce01219404c3180586101709e02e12c05c2380b84301503e00e06c01c0b80a8130074ba00e954034ab62c15500725c01a4b40240e80481500dad601b59c03635806c6a00d8ce027198054b58039670072be01a56f158ac80395700d2a601a54401ca780394d00d2974bc52401ca380394500d28601a50405c3580b86700d0be01a1740342d8068576620aa01a14c0342780484d00d0960161240342380484500d086016104a500f80381b00702e26404c01d2e803a5500f2bd8a457401c9700792d00903a01205403eb5809d6a00face01f59803e35807c670152d600e59c01caf80395d00f2b601e56401cab80395500f2a75ec54401ca780794b00f29200e51c03ca1e281410110d602219c03c2f80485d00f0b601616403c2b80485500f0a601614403c2780884d00f09601e11c03c2280784301103e00e06c01c0b808813c420300120500240a004814c4c2d9894593120ae62313c00b2598800a00241262115cc3a0298804b002c90004824 15 32767 6 63 11 2047 23 8388607
def cc_21_50 : Nat → List (Nat × Nat) := unpackCursorV4 0xf68ded03da07a05dd5db1276206a87d501a41aed74efb9c853512680cb477fdcfb11f213d447a80ec257f6afc05c0e82d90401ec722ec14c400a0000 0x1257002ca80059400110b80161432e02665d15ccb82a8012530044a20069400076da01ada8035b3003b6500d4f402e9d801d37003a6dcbe4bc01a96b2f12b006a5201147c01a8f402cbd00b97600d2dc0165895e0af00595229c27c0164c80349700492d00d25801249402c9100592100b2400161e805c3b00386e00b0d401219801c3165b05e00b0a453c0f801c1d00383600b0640120980241280482400b03c0160772c12e65625400d2d8016591a409e00393400b250808490034906581500092989d452002ca01f105000b090012110024ae202150cac28001217002c281f00400076da01ada8035b3003b650174f40129d801d37005a6a0094cc00e9880252f65925200947c00e8e801d1b09c23200d2f402e5d801cb700396dcae2bc01a56b2a8ab00695201127c01a4f40249700592d00b25802e1e80243b00486e00d0c4012178f782900483e13a0640120b80241680481e00903a0120700240c80681200902201a040036b580bd670178d602f19c0362fe8545bd068ae01b14c05535803a670074be00e9773112de6025a0074af9ec95801d2a803a4fc5c49600e91eef92180696bcf22d402e59f3b8b300395f0072bc00e5773b0a7e6914e00d2979a051c034a1d2e142cc425f9844bb3009680b86b0170ce01a17e1d02db3f05700d0a6aec13d32825a380473d80865340bc01c1580382713604601a07c0240ee5a01b00b03395005c0240a80681300b02201ad7001da6007c6400f69000ed0001c9a00484c0076b401ed5801da6803936ca026a00e0f40241a80ad7ac9aac400f1e80563b006c6e0078db9191b001e35007c660078ca01f19001e31003c5d0156f402addb269ae803b4e00769a00ed3001da5007b4900f69000ed1b291a2d3034400768400ed0401da000395100727b9444e801c9ce4f13800726c00e4d401c9a0039313d60a200e13402c248048450070820120f402c1c80483500b06201b5b003eb2006c5400f6a801ed7001da6006c6c00d69000ed0001c9a003b6a0156cc01ad7801da9003b4d00726d9284d402c1c803831c9aad400f1e80563b006c6e0078da01b1b001e35007c660078cb90d19001e31003c5d0156f402addb269ae803b4e00769a00ed3001da5006b4900d69000ed1b261a2d7c34400768400ed0401da000395100727b92c4e801c9ce4913800726c00e4d401c9a0039315740ba00e13402c248048450070820120f402c1c80483500b06201ad5b239aa806b4d00727a00e4d40241e80483500dad601b59c03635806c6a00d8ce02719801e2f803c5e0078ba02adac035ade4635900d6a601ad44035a5d3034900d68601ad0401cb58039670072be00e57401cad8039570072aa00e54c01ca580394900728e00e50c01ca08039330150d602a19c0342f80685d00d0b601a15d9d02a80685300d09e0121340342580584900d08e0121140342180584156807e7a80cc01c0f80381b00702e00e04c03daf64435d00f69a00e4f401c9a80483d00906a01f5ac04eb5007d6700facc01f1ac03e33803c5f0078bc00f174055b5807b5b00f6b201ed4ebe1a8807b4b00f69201ed0f219a080396b0072ce00e57c01cad8039590072a600e54401ca780394d00729600e51c01ca28039430072660221ac0443380785f0090ba01e16c02c2c8078570090aa01e14c02c2880784f01109a01e12c03c2380784500f0860220fc0441980381f00703600e05c01c0980ad6b015ace02b1af2722de484530076d600eda801db380ab660076bf914d7801dad803b5a0076af908d5801da9803b5200769f860d3801da680396b0072ce00e57c01cad8039570072a600e52401ca18039410150d602a19e3e02fc3805b66e0aec4814d598279e904300707e00e0f401c1d80583900706e0120d401c1980383100703e00e06c01c0b803813c7eceb8fd5d401d2e80aa590074aa02a94401d2680696e00f2cc01a578034ae00c9560192a802a4b80242e8058590090aa01614402c0c804815 15 32767 6 63 11 2047 23 8388607
def cc_21_51 : Nat → List (Nat × Nat) := unpackCursorV4 0x834082447ade6df469d05e6e5c4850ee46a945c345c0458144454344430141c540854080404140403e48303928dd278527802684268025451b680d7801ee0007 0x3a4c00f4899f80a00441200ac5b0158ae01ad6c035ab803b4f00768602a96c0552be8224fd024979fc91f3e921806a3f00d47601a8dc0351980885b0110ae02213c0442580884701108601a0fc0341d80683700d0660220bc0441580882701104600f5ac01eb3806c6b00d8ce00f17c01e2f006c5d0156d602ad9c01daf803b5b0076ae00ed4c035a7806b4d00d69601ad1c03da2806b4300d2d601a5a8034b380a9660072be00e578034aee7c15c00729e00e53801ca680693f00d27601a4dc0349980886b0110ce00e17c01c2d8038570070a601a13c0342580684700d0860220fc0441d80883701106601a07c0340d80681700d02601b17803629006b5e00d6a401ad38035a680a94901528202a4e405498a6f0493f60820120f402c1c80483500b06201b17c0362d806c5700d8a600e97c0352d806a5a0074ae01a95801d2780aa4b00748e02a90c034b280695f00d2bc01a574034a7e7a14e00d29601a51c034a180694200d25e02a4b80349680685f00d0b601a15c0342980d84f4da09603611cfc82180a82f00705600e09c0541180681f00903a01a06c02c0c80681700902a01a04c02c08806b5e01369c026d340549c80483d00b0720120d402c18806d6e0078d600f1a40362c809b6f0136d6026da404db3809b63cf06c201ad3c05da580bb4700d6860265ac03cb480995900729e02a52c05ca500394701528c00e4fc0549d8039370152660261bc0243680986b00b0d202619c0243280986300b0c201a13c05c2580b84700d0860360fd3581d80d8373ee06602a07c01c0d80381701502602f5e805ebb006d6e00dac402f1e805e3b003c6e00d8d400f1880362f006c5d0074da01a9a803533003a65c664b379094401d26e2f24900f48201a5e805cbb00396e0072da01a564034ac00695200d2a201a5433289700692d4d40b27d41440242680584900908a0161040340ee5f019cae02a01a046a4128007a4000d2a001e4e003d2454c164ccc2b99d00633980a65835c00b6999c01200242266d03400b2a19c053002ca000585000908801b14002da61f40500090799b00c33681e005948cd828800e1b0da03265d05c0090999ac0b001c12006d6b017ace02f1ac05e3500bc6600d8bd94916c03629806c520176d6026da805db3809b6600d6be00ed7b291ad803b530076a401ad3c035a7006b4d0152d600e59c01cafe6515b0072ae00e53f188a4d4b143a8a28200e4ff3a89dd7b139ce426601e4c405c3580b86700d0bf0ec16da002b80685357e09e9a0124fb0219f3041ce207e0120f73781d805839cdc06e0120d7350198058312a003e00e06c01c0b89e013017af401b5a801eb100bc7a00d8c400e9b403535006a660074ca00e976f0128de324100d2f402e5d801cb700396d00d2bb4c0570034a0806940cc625c01a4b40242e8058513e408201a0772f00ce5501500d02201a923330ae66415400728800e50003d2466615c00728800e50003d285e22400072b801e543320a600ab7a0076ec00edb801db6803b6c0076cc00ed9401db2003b5ec606b400ed5af09a9007a7a0154ec00e99801d32803a64cce4bc01e948034bd00a9760072dc00e5b401cb666515e00d2b598c558034a900883d00707200e0d40441880482d00b05201209402c1080681d01103202205403408806d6b00face02b1ac05633806c5f00f8b601f15c03629803a6b0154d400e99c01d33003a5f0074bc00e97401d2b803a5500749e00e92c01d23803a4300f2d601e5a803cb38099660072ae00e55801caa80794faf829c01e52c03ca380794300f2840221ac0443380685f00f0b601e15c0342980884f01109602211c0442180382f00705600e09c01c1180781f00903a01e06c02c0c80781700902a01e04c02c08806d6b00dace02f1ac05e33806c5f00d8b601b15c03629807a6b00f4ce00e95c01d2b003a5500f49e01e92c03d23807a4300d2d601a5a8034b380b9660072be00e57801cae80694f00d29601a51c034a180886b0110ce01a17c0342d80685700d0a602213c0442580884701108601e0bc03c1580782700f04601a07c0340d80681700d02601654002ca4004944cba0b801213004422005840 16 65535 6 63 11 2047 23 8388607
def cc_21_52 : Nat → List (Nat × Nat) := unpackCursorV4 0x91c4918190c390038ec58d077f777f017d477d407d017853706062f653bd52c351c444b5414d3d5035603093272617fd13910ae3074e009b0080008000800002 0x271d34f9b6003b640196b8026da29f928006a4000f2a001a922d38b666615c0112b802253002ca000785c00908802255002ca40089443820d800e1900442e00484c019ad601f59f50235807c5b00f8b401f15b26229e9e36b0136d5a74d9c04db3003b5b0076b401ed5c01dab64c35300f69e01ed3803da680a96b0072ce00e57c01cabe6715300729f8d8526d30a1da114100727fa704ee9789ce9b13300d2620361ac0443380885f00f0b601e15c0442980884f01109a0221150182180883f00907ba680ec02c1c80883700906ba640cc02c1880881f00703600e05c50809e950400074c801a94001cae006950d2e2980221734a02869514c0194d403299803d2f003a5d0074aa01e94803cb500c9660072ac00e5574a09700792d00b0ba01615402c2680581d00b03201605402c0880bd7a007ad401b58803e3500ca7a0194ec01e9b801d36803a6500f4c400e976f3128de724100f2f40325d801cb300396500f2bb5f057003ca0807940d2c25c01e4b40242e80885c00b0a3a4c1400442680781d01103202205403c08806d6b00dace02b1ac05633806c5f00d8b601b15c03629803a6b0074ce00e97c01d2e803a570074ac00e95401d27803a4b00748e00e90c034b580696a00d2ce02659801caf80395e0072ba01a53e980a700694b00d28e01a50c034a100a86b0110ce01a17c0342d80685700d0a602213d3a02580884740208600e0bc01c1580382700704601a07c0240e80681b00b03201a05c0240a80681300b0220335ac03eb3eaf46bd588cfaa917c03e2d807c57d528a602a9af54135003a67d4c4cc00e97f5292f003a5d0074ae00e95731129e6025200749f8d092c01d23de524300f2d7a8c5a8064b3ea21660072ae00e55801caaea114fd3029c01e52f490a3807943af42859884bf4889766012d01b0d602219c0442f80785b00f0ae02214c04427a7204b01108e7fc10c0441780382b00704e28008c03c0f80481d0110360160640440b80481500f026016044044a6005940009088016520044a200885c00909802b5ac03eb380ac6b00f8b601f16803e2b5ea4530156d6026da8055b3809b6600f6b601ed6803dab807b56bd46a600ed3c01da7003b4d0072d600e59c01caf80395b0072a600e53c01ca680394500728600e4fc01c9e80393700726a00e4cc054358088670110be01e16c03c2b80885301109e7f810c0441f80483dd1e0760160e40441b804835d1c0660160c401c0f80381b00702e00e04c0362d009b6a0136cc00ed68054b50039660072bc01a54801c9e80483d00b0720120d402c1880ad6a007acc00f1780362e80a96a0072cc00e57801cae80394e00729201a50801ca080585d0070b200e15402c2880ae7a007cec01b5e803ebb003d6e00dada02b1d801e3768c46c00d8bc01ad68054bd0039760072dc00e5b401caf00395900d2a400e544034a800394900728a0121b401c3480386500b0c201e16403428805849d1609001211404422009c6a0138cc00f168035ad006b5600769201ed04054b50039660072bc01a54801ca480394100d0ba01e1540242680584900908a0161040573d003e76007adc01b5b401e34dea46100d8b401b15803e2a006b7a0156ec00edb8035b6e8936c00f69c01ad34054bd0039760072dc00e5b401caf00395900d2a400e54401c9e80393900726a00e4c4024368038690070ca0161840342e80785500907a0160e40241a805831007ad602b5a801eb3803d660158d601f19c01e2f803c5ecc28ba02adac055b3803b5f0076b600ed6401dab803b53d1a6a3a28d3c03da5807b47d1068600e5ac054b50039670072cc00e57c01caf00395d00729e00e53801ca58039490072879ec50801ca080393f00727600e4dc01c9980a86b0110ce00e17c0242e80385b0070b200e15c01c2a80385300b0a202213c03c258078470110860220fd3801d8088373f806600e07c01c0d80381700702602f1a805e33006c5e00d8a4026da804db3003b5e00769c00ed08034ad00695600727a00e4d40241e80583900906a0160c405ebd00bd7600dadc01b58803e3d00bc7600d8bc01b17401d36806a6a00d4cc00e99401d26e2f24900748a01e904034bd00b9760072dc00e5b7290af00695200f28c01a517430a200792e00d25a01213402c2480484500b08201207402c0c80481500b0220275a804eb3003c510176d401ad0803ca880694a00d28c01217402c2c80485500b0a201a13403c2280be7a00dada02f1e803629003a6dbc04c200e9740352d006a560074aa01e950034bd00b97600d2dba105b001caf00395d00f25c01a4b40243680586100d0ba01e1540240e80581900902a0160440442e680050 16 65535 6 63 11 2047 23 8388607
def cc_21_53 : Nat → List (Nat × Nat) := unpackCursorV4 0xb481b3c3b303b300b2c1b2c0b146a3b79f129d08955f8d9f7dff7a8d76906bac6949678761595cd2559d4ce3426a3d54326c25742150166c0b6c012900040000 0x1aec0d35f0a6005940009088016d300241e6ba030d760780165235d0a26b905c0090986580b001c12006d6b015ace02b1ac0563500ac6600d8bd7c916c03629806c520156d6026da8055b3809b6600d6be01ad7af91ad806b5300d6a400ed3c01da7003b4d0072d600e59c01cad8039570072a600e53c01ca680394500728600e4fc01c9e80393700726a00e4cc0543580a86700d0bf0f816da502b80685358809e81810f5f81f80483dd7a0760160e75e01b804835d700660160c401c0f80381b00702e00e04c0563500ac6600d8bc01b14803db500ab6600d69c01ad3401c9e80393900726a00e4c402c2e80585500907a0160e402c1a805831015ad401b174055b5006b420072ba00e54402c2e80585100d8b602b15c055ad80ab5700d69fad8d2f5a9a3806b430072b600e55c01ca580394700728600e4fc01c9d80393700726601616c02c2b80584f00b09601611c02c2180583f00b0760160dc02c1980381f00703600e05c01c09806c5b0118ae012d6c025ab804b4f009696012d1c025a180aa5b0154ae01a93c04525808a4700d4860128fc0251d804a3700946600e16c01c2b80384b00708e00e10c01c1f80383b00706e00e0cc01c1780382b00704e00e08c036b580ad670078d600f1a801e3380ac660078bfa4517801e2e80ab6b0156ce01ad7f611adec135700d6a600ed3c01da5eb734900768e00ed0c01da080396b0072ce00e56f528ad0039590072ae00e55801ca980395100728e00e51801ca280393f00727600e4dc01c9980a86b0150ce01a17e1e82db4905700d0a600e13c01c2680384b0070940161275a02400384700708c01211759822003843007082b000fd3b81da3b03740806600e07c01c0d80381700702601b15801d2e803a5500d2ac0325574f8a700c94200d25c01a4b40342d00685600b03201604403e2d007c5600d6bc00ed6801dab006b520152bc02e54801c9e80693900726a01a4c40241e80583900906a0160c403eb5007d6600d8dc02f1b758a36007c6a00f8cc02f19403e32006c620154dc00e9b401d3280ba6200749a02a92401d2280aa410072cc00e597500af00c95201329c02e53404ca600b94a00f29201e52005ca300c945d6028802650803ca080794001525c02e4b40242680584900908a0161040240e80581900902a0160440362d003a5d0074aa01a558064aa80692e00d25a0120740240a803c6d00f69401a584024368058690090ca01618403ebe807d7c00dae3ab95c003e2d003a7d0154e202a97801d2e803a550174a40325f7568be00797100f2e000e55801caa80a92e01725a0121f402c3880481d00b03201205402c0880ba6a0174cc01a97801d2e803a5500d4a401e5a805cb30039560072aa01a4b80349680585d00b0aa01207402c0c80581500b02202f5d8036b7006c6a0174f402e9d803537003a6d0074ca01a98af312c803a5500f2f402e5d801cb300396500f2aba245500349700692d00d0da01e19402c2ceab0580090aa0221500240e80581900902a016044036b5006d6600d8f402f1d803e2f006c5d0174f402e9d803537003a6d0074ca01a98801d26e3524900748a01a90403cbd00b9760072cc00e597260af00795200d28c01e517460a200692e00d25a01213402c2480484500b08201207402c0c80481500b02202f17c03e2d807c570178a602e99401d2b803a560074aa03293c03d2580ca4700f48600e594054af80695e0152ba01e55c054aa80995300d2a402a53c04ca580a9470132860264ac0349500885f00f0b601e15c0442980884f01b09602211c06c2180782f01105602209c03c1180881f01503602205c04c09806b4f00d69601ad1c035a180c93f00f2760324dc03c9980684f00d09601a11c0342180883f01b0760220dc06c1980781f01103602205c03c09803d6e0078d600f1a401e33803c630078c401b18753a30003b6f0076d600ed9c01db180bb4f00f69601ed1c05da180396f0072dc0325b401ca380394600728a0324fc03c9d80c93700f26600e1bc01c3700386b0070ce00e18c01c3100884f00f09601e11c0442180883f01b0760220dc06c1980781f01103602205c03c09806d6b00dace00f1ac01e35003c670158cc00f17c0362f003c5d0156d602ad9c035af806b5b00d6ae01ad4c01da7803b4b00768e00ed0c03cb58079670072ae00e55801caa80394700728c01e5173e0a200793f00f27601e4dc03c9980886b0110ce01a17c0342d80685700d0a600e13c01c2580384a00708e00e11801c2180883f0110760220dc0441980781f00f03601e05c03c09807c5a00f8ac01ed6803dab007b4e00f69a02a524054a080a9390152620221340442280483d00b0720120d402c18807c5f00f8b601f15c03e29803a5f0074ae01e94c01d2780aa4b00748e02a90c03cb280795700f2ac01e55403ca7ea414e00f29601e51c03ca180794200f25e02a4b803c9680785f00f0b601e15c03c2980884f01109602211c0442180882f00705600e09c0441180781f00903a01e06c02c0c80781700902a01e04c02c08807d6e0078ce00f19403e2a809b6f0136d6026da404db3809b630196c202ed3c03da5807b470176860265ac034b480995900729e00e51c054a180393f01527600e4dc0549980886f0090da0261ac02c348088670090ca02618c02c3080884f00f09601e11c0442180883f01b0760220dc06c1980881f00703600e05c05409807d6a00facc02f1e805e3b003c6a0078cc01b18803e2f007c5d0194f40329d803d37003a6d0074ca01e98b1c12cde825100749b8d49240352080797a0192ec00e59801cb280795900f2b001e54803ca8807950cce25c01e4b40442e80885500909a0161240242280584100f03a0220640440a8078110138e9a7cdb003db2007b48 16 65535 6 63 11 2047 23 8388607
def cc_21_54 : Nat → List (Nat × Nat) := unpackCursorV4 0xd827ae0b369e156c0897e0efc05e84bc83760ee61dcc0b9037202da2d1e69d1b341a4e6be6e759ce5198ef2c955318a01916a947a145207840c08006 0x1a968034af00495d0092aa016549648a700594200725c00e4880242b004855dbe09c01610801c1700382a00704c00e08802c0f00581d6f227000e4d00262f005c5d0096b3b74d4401cae8039590072aa00e544034a500485e0090ba012138024248068420090820120f90601900381e00702401ad3f709a5ee034700d68600e52f538a500393f00727600e4dc01c9980684fdbc097b7011c03421ac803f4f60768fc0dd0501980381f00703600e05c01c0980bc6c00f8c802ed70035a6006b6c00f6b002ed436c1ae005b4cdac0900121136981a6d614c00b28001211002da600483cda4061b4c0f002ca46d2144da20b8012130cc8166cd45b0178a602ed7c035af6da35b00f6b5b64d5c03dab00bb5300d6a400ed3c01da7003b4d0072be00e56c01cab80395300729e00e53401ca280b85f8860b6df415c05c29ac704f412087b5c0fc0241eed503b00b073b500dc0241aed003300b06200e07c01c0d80381700702601ad58065aa806b4e00d69a01a56801c9e80393900726a00e4c40241e80583900906a0160c4035b6007b6400769801ad2001da2003b400078b200f14801e28803c500076b201ad4401cac80794a00728c01217402c2c80485500b0a200f9f801ebf007d7d00faf800f5e401eba803d7200dae3b395c001e3cecd4710178bc02f14801dbf00cb7dd986f800ede801dbc803b780076ec00edd401dba003b7200f6e201edc005da700bb4d0072d201e56801cab00393d00727200e4d401c9880387e0090fa0221f001c3c8038750070e40161c76303800483d00b0720120d402c18803c5e00f8b403316401e2b003c520078a200f14001cb480795a0072ac01213402c2480484500b08201b17401cae80395100d29401217402c28803e7e007af400f5e001eb96ca5700078fc01f1f403e3e003c790078ea00f1c803638ec94700178ba02ed0801cb480395d0072a201e52801ca300387e0090fa0221f001c3c8038750070e40161c76283800485d00b0a2012d7c025ad804b570096a601297c0252d804a570094a602e8fc0451d808a3701746600e16c01c1f80383b00706e00e0cc01c1780382b00704e00e08c05e2f00bc5201769c02ed3401c9e80393900726a00e4c402c1e80583900b06a0160c405e2e80bb420072ba00e54402c2e80585101769fb18d2f629a380bb4300729e00e52c01ca380394300727e00e4ec01c9b80393300b09e01612c02c2380584300b07e0160ec02c1b80583300703e00f5b801e37803c6edca8dbb911b001e35803c690078ce00f19401e31803c62dc48c3b6d18001db7803b6b0076d200ed9c01db1ecf36101769fb2cd2f641a380bb430072b200e53c01ca5ea614a00728e00e51801ca180393f00727600e4dc01c9980386f0070dc0121b76383600386b0070d200e19c01c328038630070c40161876203000b84f880096dd811c05c21ac503f4f20768f40dd0381980381f00703600e05c01c09803d7a015aec01b5b801eb680ac7a0158ec01b1b8036315f24590078a201ede8055bb003b5600f6aba10d50035a7006b4d00d2d400e5a401cb30039610072ac00e55401c9e80393900726a00e4c4034368078650070ba00e16802c2ceb60580070ac0121540442a00385100907a0160e40241a805831015cf401b5e803ebb006d6d0078f402b1d801e36e8646c00d8bc00f174055bd006b5200d6a000e5b401cb080695a0072b200e55801ca880394600728a0121b402c3080785900d0a200e13401c25005849d6a09000e1180242280884400708200e4d0035b62c3364d806b8016d335f024004844 15 32767 6 63 11 2047 23 8388607
def cc_21_55 : Nat → List (Nat × Nat) := unpackCursorV4 0x900690008fc18fc08e46807880407f05752872c97089708070806f06652862c962c0608960805e49546848313ea638d72c721f3519d514d406b9025100090000 0x1d1c006a3000b2582ac0c00240e6fc010dfa0380164a37e09205c064df60b9bcc0f002416006d6b017ace02f1af8322d80aa6b0174d400e99c05d33003a5f00d4bd8d496c01d2b806a5300d4a400e93f24927543243a7848402e5ac04cb500b9670132cc01a57f1a8ad80395a0072ae00e55b4e0a7d7c14ee0428601e5080349780692e00d25a02e1ac05c3380685f8900b6e1815c03429ad404f42e0865580bc01c158fc02900704e2b008c55010f0101f00903bbfc06c02c0cefe01700902bbe804c02c08807b5000f6817b05437c0a400394400dad401b5980563d003c7600d8d400f19801e2f5ea45200d6f402addb7b9af006b5d00769c01ad36979a600a97a0072ec00e5b8034b100395ebd62a400e53801ca680393e00727a00e4f001c9c80693200726201a4c00242680384900708a0161040341eef4039dd606a01a0c401c0c8a901100b2600164a0024926f303c0070680120b001c1400882400b04001253002ca000592001109800e12001c22005840de405800e093799246f2244007298012520044a200694000dad401b5980363d00bc760118bc01b17403526ef5249de848a01a90402cbd00b97600d2dc016589698af00595200d29c012534034a600494500b28401650402ca015312e00b2440161e805c3b00586a0090ccb5817802c2900484600908a0121137881700382a00704c01608802c0f00581dddc491bb0910034b60059646bc2b800e53002ca40bb14400d28000e9337712010514c00929000e51002ca00a802000b030012050025a6003b480076882ecd0001c9e6ec13000909801610053808006d6a00dacc02f1e80263b005c6a0098cc0131790aa29006b7a0176ec022d78035ae804b4e00b69a016d3001ca680494900728bbbc5040349eeed139dd626a01a4c405c3d0048760090dc01a1880242f21605200909c0121340241f00483d0090780120e40341900483100d06001207853009006d6b017ace02f1af8522df0845ae208ac01adaf871b500bb67e186cdc28d3f849a770834d0172d602e59c034afea915bd102ae01a54f240a7de914300d27e00e4f78389def9139dec26e00e4d403499d2e1310170d602e19c0342fc4705b70a0ae01a14d69027a1404300d07e0120f77801d805839dd406e0120d4034198058312a403e3e406c7000b8a3013017adc02f58805e2f00bc5d0074ea01e9a803d33003a4d01549200e9140552080397500d2dc01e5a803cb30069620152bc02e54803ca700a94d00f29802e52804ca480994801528c02a514054a200794201328201e5000242680584900908a0161040240e80581900902a01604404f3c00bd6d0178a400e9d401d3680aa6100f4b401e95801cba80a96d0152d802658404cb000695e00f2b401e558034a900486d00b0c201207402c0c80481500b02202f17f7422dee74570178a600e99401d2f80aa5bd504b400e95c0552b00aa5300749e02a92c01d2380aa430072ca02a57c054af00995bd462b402a55c054ab009953cf22a402a53c054a700994b01528e02650eec8a100b85f88c0b6e0815c05c29acb04f50409690411d0982180a82f00705600e09c0541180981f00903a02a06c02c0c80a81700902a02604c02c08803c570078ac00f15403daf807b5b0176b201ed5c03da9807b5100f69e02ed3403da5807b4900f68e01ed1403da180bb410072b600e56401ca780394d00728e00e51401ca180394100727e00e4ec01c9b80393300f0be01217403c2d80585900f0ae01215403c2980585100f09e02213403c2580784900f08e01e11403c2180884101107e0220ec0441b80883300703e00e06c01c0b80381300f69e02ed2c05da3807b4300729600e4fc01c9d80393700726601e13c0442580884700f0860220fd4081d80883742406600e07c01c0d80381700702601b17803629003b5e0076ba00ed7001da9006b4e00d69a00e52401ca080393d00727200e4d401c98a800494220820120f402c1c80483500b06200f17c01e2f003c5d00d6be01ad74035adece35900d6afb24d54035a9806b5100d69e01ad2f719a4806b4700d68601ad0401caf80395d0072b601a56801cacea71580072ae00e55801caa80394b00d29400e52401c9f80393b00726e00e4cc0342f80685d00d0b71141640342bb7f05500d0a601a1440342780484d00d0960161240342380484500d08601610406c1fa7e03b01b06e83c0cc01c0f80381b00702e00e04c0362f006c5200d69c01ad34034ad00394900728200e4f401c9c8039350072629f41250702080483d00b0720120d402c18806c5d00d68400e57401ca880694a00726201217402c28a0d031 16 65535 6 63 11 2047 23 8388607
def cc_21_56 : Nat → List (Nat × Nat) := unpackCursorV4 0xd537a80b4a1e844ce8973aab2d5640ac815902ae155c0aa0738722b1c0d26cd4d12153429444632659c7b40568088811002200401058a07100c08006 0xbc5d0176ba02ed3c035a7007b4b01368601ad08054a780794b00f28e02e50c04c9f80b93b01526e0264cc0442780784b00f08e02210c0441f80b83b01106e0260cc0440f80a81b01102e03604c04d3a00c93c00faf800f5c004cb4005930011258016480024120059280112480220f00241600cd6b00face02a9ac01d33803a5f00f4b601e96801d2b807a56bc04a7c745ac04cb571c1670132cc00e57c01caf00795b00f2b401e55c03cab5e01530072a40361ac0443380885f00f0b601e15c0442980882f0070564040a401c138b602316a04202207c0240ef1b01b00b03202205c0240af1a01300b023c7d5a806635807c67e128bbc78dab881a16e716bd902ce00e5778c8a8ec114f00f29601e51f418a180d86b0110ce01217402c2880884f00f09601e11c0442180881f1fe03602205c5980980885ce2a0a001e5138980c0088140178b602f15c035ad806b570172b602e55f8b8a7f1614be2828fc4850c0349f80693b00d26e01a4cc0442d80885701109e02212c0442380884300d07e01a0ec0341b80683301103e02206c0440b80881300d8d601b19c0362e806b6b00d6d401ad9c05db3006b5de226b802e5ac05cb380694f00d29a01a52c034a380794500d28601a4fc0349d80693700d2660221ac0443380684f00d09601a11c0342180683f00d07601a0dc0341980881f01103602205c04409806a5e00d4a402a93aa912100695e0072b400e558034a900a94e01928401a4b80349680a82916404201207402c0c80481500b02201b16c0362d006c5600d6ca01ad7c035af006b5d00d69e032d38035a680695f00d2b601a55c034a980a94fbe028601a4fc01c9e80693be1e27201a4dc01c9a80693300d26201a17c0342d80685700d0a603613d0d02180683f00907a01a0ec02c1c80683700906a01a0cc02c1880d81f01503602a05c5800980695ec0229c0264b804c9680481d00b03201205402c08806d6e00d8b2026dac03db4809b5901769602ed2805da300996f0072da0265ac04cb48099670072ca02658f868b080694f01729602a51c034a180a93fbde2660261bc0243680986b00b0d202619c0243280986300b0c201a13c05c2580b84700d0860360fd0c81980d81f01503602a05c57009f05248df048801a57001ca600bd7a00f8f402f1d8035bd00bb76c9a2bb7b854401ca6f0b14900728a01e5040349ef06139dee26a01a4c40442e80885100909a0161240242280584100d07a0220e40441a80683100dad601f59c05e35007b6b00f6d401ed9c04db300b96b0172ce01a57c03cad80795700d2a601e4fc01c9e80793baf627201e4dc01c9a80793300f2620221ac0443380685f00f0b601e15c0342980783f00907a01e0ec02c1c80783700906a01e0cc02c1880881f01103602205c04409806d6b00dace01f1ac03e33806b6b00d6d401ad9c05db300b96b0172ce01a57c034ad80695700d2a601e53c03ca580794700f28601a4fc0349d80693700d2660221ac0443380685f00d0b601a15c0342980784f00f09601e11c03c2180683f00d07601a0dc0341980881f01103602205c04409806d6a00dacc01b1e805e3b70645e00d8ba02e9e805d3b006a6e00d4c592c97af6929006a4e00749a01a93001d22806a4200d48201a90005cbd00b97600d2d400e59b260af00795200728c00e51401ca200692e00d25a01a1377a824eed04500d0823f80a45681080481d00b03201205402c08f0524800748801e57001ca600794c00f4b95105938289e704018e06029bb84f002c96700028009049bf405002c9870012c00b24000e0e002c18004824 15 32767 6 63 11 2047 23 8388607
def cc_21_57 : Nat → List (Nat × Nat) := unpackCursorV4 0x88627ee67956716071406f4869d669c06981655159704fe646663c683c403c403a09398239803845378336063486273626c12546254024c22013152c08730021 0x2f58805e3a809c740178ba01adb805db6f4136c00f6cc02ed9403db2006b6200d694026d24035a400a95dbee2a200e537970a480394501928200e4f79f89c80393501726202217406c2880484d00b09201211402c2080483d00b0720120d402c1880bc650176be01ad7805dae807b570176aa026d4c035a9009b4b00d69402a57c03cad8079570172a601e53c064a580a94700f2860264fc05c9d80a93701326602217c03c2d8078570110a601e13c0442580884700f0860220fc05c1d80883701306602207c0540d80881701b02601b184065b680a94f00f29601e51c05ca180793f01927602a4dc03c9980884f00f09601e11c0442180783f0110760220dc03c1980881f01503602205c06c09806d6b00dace02f1980362f007b6b00f6ce01ed17889a200b96b0172ce01a57c034ad80695700d2a601e4fc03c9d80793700f2660221ac0443380685f00d0b601a15c0342980783f00f07601e0dc03c1980881f01103602205c0440980393de7427200e4d6d589880483d00b0720120d402c18807a5e00f4b401e95803d2900aa4eb5848400e57803cad0079560072a402a53ad58a100792e00f25a0220b40441480882501104201207402c0c80481500b02202e57003da180794f00f29601e51c03ca1f3713fe6c26601e13c03c2580784700f0860220fc0441980881f01103602205c04409807c5300f6ca01ed5c03dab007b5500f69fce4d3803da680795f00f2b601e55c03ca980a94fbec28601e4fc01c9e80793b00f275ce04e79a89c00793700f26c00e4d401c9a00793300f26201e17c03c2d80785700f0a602213c0442180783f00907a01e0ec03c1d00583900b07001e0dc03c1b00483500906801e0cc02c1880881f01103602205c04409807d6e00f8aa026dac035b4809b590176860265bc01cb680996b0132d202659c01cb28099630192c202a53c03ca580794701728602a4fefa89980886f0090da0261ac02c348088670090ca02618c02c3080884f00f09601e11c0442180883f01b06602207c0540d80881701b02601b5ac036b3806b6b00d6d401ad9c04db300b96b0172ce01a57c034ad80695700d2a601a4fc01c9e80693ba5e27201a4dc01c9a80693300d26202e1ac0443380685f00d0b601a15c0342980683f00907a01a0ec02c1c80683700906a01a0cc02c1880881f20803602205c5d00980cd7a019aec01f5b803eb1007c7a0198edc2d17803e2e807a6a00f4cd94497afa129007a4e00749a01e93001d22807a4200f48201e90005cbd00b9760072dc01a58b290af00695200728c00e51401ca200792e00f25a01e1340442480884500f0820220b40441280481d00b03201205402c08f3046c00f8c9cbc92001d2200a95c01329802a520054a20069400134e80324f003ebe003d700132d00221f396038006a5cb402d9c144f00449e00892c00b24001e0f001c1a0048240112680164a00449206b06c0110780120b0066b5807d67e5c8d7c2d14c05535803a670074be01e96c03d2d003a5700f4ad8bc94c01d27e4f24eb3e48766490b968b580996ae562ce02659801caf80395e00f2af8bc54c01ca967514fa6029dca850c034a100792f00f25c01e4b406c358088670110be01e16c03c2b80885301109e87010c0441780882d00705600e09c044128b902301103e0120779480d80581901102e01205794009805811e4806001b140035a07261380072680221339182072413800726802b1a805633007c5e00f8a401eda8055b372334e00f69a00e4f401c9c80393100b0ba01615402c1e80583900b06a0160c402c0e803815015af402b5d803eb7007d620158f400f1d801e37006c620078bd7c914803dbd00ab76e4a6bc01ed7401da7007b4daf669801e5a801cb300395ebe62a400e53801ca680393e00727a00e4f001c9c80793200726201e4c001c2700484d01109800e12401c2280384200b083c8810003c1e80883901106a01e0c40440e803815019ad601f59f9f235f3d46ae788cdced17b85229f0845200f6d7cd0da8065b3f33366e1469fcc8d3b841a6ee816bd962cfb0857c03cad807957d0a2a793853ef88a180793f00727bcc44ef9389cf2113700726a01e4cebd09880d86b0110ce02217c03c2d8078570110a602213d0d82180783f00907a0220ec02c1c80883700906a01e0cc02c1880881f20403602205c5b809807d6500f8b601f16804cb480a95f00f2b601e55c05ca980994f00729a02652c064a480994700728a02650c04ca08098690110be01e16c03c2b80885301109e01213404c2580584901108e01211404c2180584101103e02a06c0440b80d813 16 65535 6 63 11 2047 23 8388607
def cc_21_58 : Nat → List (Nat × Nat) := unpackCursorV4 0xf613cc3f207b84ed07a83e70f9c0e607980e603845c572c93a92626088060868105f837b0dec07a05e8075152ea39489d20c6c0c90300003 0x5d36007a6401727801a4b0034b60079580172a0012053ae09e00592ceb4050012093ab80a75a12c00b24001209002c9600481ceac021d5c07002c94756124eaa0b9d500f002416003a5f0154b600e95c0552980b95f00d2bdd7856c03cad75d15700f2ac02e54c034a900b85f8a00b6e7815c05c2980a82f00705600e09c05411f5b01f00903bd6406c02c0cf5801700902bd4c04c02c08f6146debe8c3cf0d2801cb6f5216101529fab052c054a380b9430090da01618405c27c4d04b73a08e02e10cad00f80a81b01502e30804c034af00992e01325a02a0a46081080481d00b03201205402c08806c6b00d8d201b16405da500996f0072da0265ac04cb48099670072ca02658fa80b080694f01729602a51c034a180986f0090da0261ac02c348098670090ca02618c02c3080684f01709602e11c0342180d81f01503602a05c5f80980482400d2d84f4593a709e00592ce98050012093a480a74c12c00b24001209002c9600481ce90021d2407002c9474812407c0b9d1c0f002416006d6b017ace02a9ac05d35003a670174cc00e97c0352f5e625b0074ae01a94c0352900b96b0132d402e59c04cb300695f00d2bd79856c01cad0039570072ac01a54c034a900b86b0170ce01a17e2582db8b05700d0a65640bc01c1580382717c047d3407c0240ef4b01b00b033d2805c0240af4601300b02201b16c05e2b80b95b0172ae01a53f558a5e8b14700d28601616c02c2b80584f00b09601611c02c2180581f00b03601605c02c09806c5b0118ae012d6c025ab804b4f009696012d1c025a180b85b0170ae01a13c0442580884700d0860120fc0241d80483700906601b5ac05eb3f4f466e648bdcecd6805cb580b96700d2bfaa856f450ab806953e8a29200e51405c3580b86700d0bf12816dc502b80685300b093d1012002422f430442ae03e41c06c7180b8bc01300d6ac032d54035a6f3013901926201a1680342b00583900b063cbc92001d22740144 14 16383 6 63 11 2047 23 8388607
def cc_21_59 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a84890687c57bf06ff06c4e5ff2552b4c244b0449864884484146c64546454044c2444242c6382b35c935c034462b642987298027491e64136c0b60088b0022 0x30012e7802540172d9dfc4f002c9800892c00b24000e0e002c1800482400b25002249005c3600883c00905802f17c03e2d807c570178a600e97c03d2d807a5a0074ae01e95801d2780aa4bc7849400e91c0552300aa430072be00e57bc38a7f8614ef06297e0851fbf0a1dfe14200f25e01e4b803c9680885f00f0b601e15c0442980884f50c09602211d1302180882f00705602a0a401c1380a8231a804202207c0240ef7d01b00b03202205c0240af7c01300b023e615bbcc22cf9636f00f6d7cd0da403db3f94363f1c6c202ed3c03da5807b4701768602a5bc01cb680796bd462d201e59c01cb2f88163ef62c202a53c03ca580794701728602a4ff1c89d80a937bfa2660221bc0243680786b00b0d201e19c0243280886300b0c202213c03c258078470110860220fd4181d80883744606602207c0540d8088171a202601a9780352900695e0072b400e558034a900a94e01528401a4b80349680481d00b03201205402c08806c5f00d8bc01b174035ad806b5ae826b201ad58035a9806b5100d68c01a57c034adeb115900d2ae01a54c034a880694f00729a01a52fbc8a480694700728a01a50c034a080a93fbf626601a17c0342dc5705900d0ae01a14c0342880684f00909a01a12c0342500584900b09001a11c0342300484500908801a10c02c2080d83f44406603607c0540d80a81719e02601f17c03e2f007c5d00f69601ed2403da180bb4100f2be00e57403cad80795900f2ae00e55403ca980b95100f29e01e52c03ca480794700f28602e5040549fdfa13300f0be01217403c2d80585900f0ae01215403c2980585100f09e01e12c03c2480784700f0860221040441f80883301103e02206c0440b808813017ad402f59805e37009c6a0178cc0271880553700ba620154bd7e494804d27003a4d01349800e91404d21009a4101348002e5b805cb500b9660172c400e51801ca280394401325c0264b404c26f6a049ec808a026104054148ce02100903a0160640240a8058110174d801e99005c9e00692c0074d802698005d2800696c00f2b002e543b289e00592cee4050012093b780a005930ee425801648001c1c00583000904800e8e004d1800592c19a060012073b7008008854ede0380160600440a005928edc24802e1b3b683276903c009059cfd16c05e29803a5f0154bc02a96c01d2b80aa530174a400e93c0552700aa43bb648402e57c034af77515b00f2b5dd055c03cab00b95300d2a40264bc04c9700992d0170bf15416dd202b80b8535b209e88010c0541780382b01505200e09c054118cc021ee603e012077b880d805819ee002e012057b600980581100b2600164a00249276903c0070680120b001c1400a82400b041da49200552200394c00929002a51004ca000bd6a017acc02f1b804e3500bc660138c4026937b512480aa4501348202e5b802cb12d815e00b2a4026538024a680994c00928a01650802ca08059402ba25c01648805c3700586a0170cc01618802423004845009089da00b801c1500382600b04401607802c0ef6524801548802a57001ca600594801528802650001d2676524001529801252001ca20059401960400160600240a008d6a011acc0131b805e35004c660178c402edb8045b5008b660136c4012d3802da6805b4c00729a01252401ca2f6614101327bd904e40549a8099310090dc02e1880242f21f05200909c0121340241f00483d0090780120e404c190048310130600120786500973e45be7a8b5c7915805e2980bb5fef06bc026d6f9a1ad00bb57eee6ac026d4f871a900a95fd5e2b602a55c05ca980a94fbf02860264fc01c9ef7613bed627202a4dc01c9a809933bb226202e17e2902dba30570170a6b5c13d0f02180983f00907bd9c0ec02c1cf6303700906a0260cc02c1895c01f01503602a05c6380980795f0072ba01e56c05cac8079570072aa01e54c03ca880794f00f29601e52403ca380794301728201e17c0242e80785b00b0b201e15c0242a80785300b0a201e13c0442680784b00f08e01e11403c2180881f01103602205c04409806a5e00d4a400e5580349700692d0150523180840240e80581900902a016044035ad006b4a00d2be01a56f570ac80695700d2a601a544034a780394d00d297d80524034a380394500d28601a5040342f80685d00d0b601a15dd002a80685300d09e0121340342580584900d08e0121140342180584101b03e02a06c0540b8c4013 16 65535 6 63 11 2047 23 8388607
def cc_21_60 : Nat → List (Nat × Nat) := unpackCursorV4 0x19142d73565296d8fdc19b8314858a8ac1522da38341187d14f419d4527cc4a14883110022003e1837185c403a006040c000c3008401000008000 0xca5a0154ac02a93b0712100695e00d2a401a538034a100a92e01925a0360b40541280481d00b03201205402c08806c5e00d8a601b148035a7806b4e00d69a01a57c064ad80a95700d2a602a53f080a180a93f00727a0324efce89c80a93700726a0324cc0649880685f0190b603215c0342980d84f01b0860320fc0241e80c83b00b0720320dc0241a80c83300b06203607c0540d80a81701b0260331680662b006b5e0076b400ed58035a900cb4e01969a02a524054a080693900d26203613406c2280483d00b0720120d402c18806c5f0198b603315c03629803a5f00d4bc00e95c03529806a5200749e02a92c01d2380aa430072ae00e558064a7f9b14e01929603251c064a180c94200d25e01a4b80349680685f0190b603215c0342980d84f01b09603611c06c2180a82f00705600e09c0541180c81f00903a03206c02c0c80c81700902a03204c02c08f98565f308ca01ad7c065ad80cb5700d6a601ad3c065a5f9c34901968e01ad0f871a080695f0192b602a55c034a980694f00729a03252fcd0a480a94700728a01a50f3c8a080a93fc8027602a4df0589980685f0190b603215c0342980684f00909a03212c02c2480c84700908a01a10c02c2080d83f5100760360dd1481980d81f01503602a05c6b809807b6f00f6d601ed9c03db1806b5f00d6b601ad5c035a9806b4f00d69601ad1c035a180796f00f2d601e59c03cb180695f00d2b601a55c034a980694f00d29601a51c034a180a93fc7e27602a4df0509980786f00f0d601e19c03c3180685f00d0b601a15c0342980684f00d09601a11c0342180883f0110760220dc0441980881f01103602205c0440980aa7cf084e002a5f003cbc003974b562e001a57003caa007e7ee72cf801f5f803634807c5900f6f401ede003da500a97d00f2f201e5d7c68b8f971690072ca0221f403c3c8078750110e20161a40243280aa7cefe4e002a5f003cbc00397400fcfc01f5a403e3d007c7900f8f001f1d803e3a007c5a00f8ac01ed3803da680a97d00f2f201e5d7c60b880393df2a27200e4d70289880887d00f0f201e1d40443880483d00b0720120d402c1880aa4cbfe48000e5100552760324200f2b401e55803ca700794201525d7fc4b40240e80581900902a016046ff92400aa440172d9e2857001ca600894c00b28001211002ca40089440170d802217002426007c5b00f8b401f15803da7807b4e00f69a02a57c03cad8079570172a602a53f048a180a93f00727be4c4efc909c80a93700726be444ceff09880885f00f0b601e15c0442980884f4500860220fc0241ef9003b00b0720220dc0241af8f03300b06202207c0540d8088171aa027e109e001d3a5ab1780152e9e2c533bf924003a44f142b800e530054a200a940f168f9e291c0055be007b780076e001e4e003f3f007d69f1a8fa01f1e403e3af8c4710074fa01e9e803d3c807a7800f4ec00e9d403d3a007a5a00f4ad8f89280552300397e0072fa00e5f001caf78914ec0a28401e4b803c9680887d00f0f201e1d40443880882901104201207402c0c80481500b0238f496003d24785158c002a000ed7803dad007b560076a56acd3b001a680a949015283cdc4e803c9c80793800f2620120f402c1c80483500b063e04513c292e78413cb56259804573c00a078114c 15 32767 6 63 11 2047 23 8388607
def cur_21 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_21_60 (Nat.sub p 1920)) (cc_21_59 (Nat.sub p 1888)) (Nat.blt p 1920)) (cc_21_58 (Nat.sub p 1856)) (Nat.blt p 1888)) (cc_21_57 (Nat.sub p 1824)) (Nat.blt p 1856)) (cc_21_56 (Nat.sub p 1792)) (Nat.blt p 1824)) (cc_21_55 (Nat.sub p 1760)) (Nat.blt p 1792)) (cc_21_54 (Nat.sub p 1728)) (Nat.blt p 1760)) (cc_21_53 (Nat.sub p 1696)) (Nat.blt p 1728)) (cc_21_52 (Nat.sub p 1664)) (Nat.blt p 1696)) (cc_21_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_21_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_21_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_21_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_21_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_21_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_21_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_21_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_21_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_21_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_21_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_21_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_21_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_21_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_21_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_21_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_21_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_21_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_21_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_21_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_21_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_21_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_21_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_21_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_21_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_21_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_21_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_21_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_21_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_21_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_21_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_21_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_21_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_21_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_21_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_21_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_21_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_21_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_21_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_21_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_21_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_21_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_21_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_21_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_21_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_21_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_21_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_21_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_21_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_21_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_21_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_21_0 p) (Nat.blt p 32)
def f_21 : Nat → Nat × Nat := unpackForestF 0xf3a4e7cd349f3653bcd14900316fbdc59f2e5a7bdb6ff2a4e7bdb63f1e4efc7939f1e4cfc783bf1e0cfbdb61f131f7c4c71f151f3c5470f1253bbd963ef853fbe14ef08973c213cef852fbe147f02533bfa54efe4f3be143ef806fbe013ef658400c57ef2527b1b5eec6d5bb193bed856fb6157ed807fb912ced806fb6017ede073b6924eda193b6013ec64e7b4249ed2923b402eec60efb2141eca903b2139ec60dc00b5bea51b7b0149ea5187a995bea655fae13cea607fad12cea606fa9817eae073aa124ea8173aa03cea604fa9161002d5fa8161e8719ba713ce8c07fa612ce8c06fa3017e92073a3924e8e0f3a3013e86527a1848e8611000b4fe7edb3a0144e7e4e790c6be431ab90c66e4317b9d139e6ad3b9a939e6c4ff9b133e6a4e390b6ae42d9b90b4ee424ef97c6ce5e9239446be505af96070e5059f94143e5006f94013e424e793138e44d7b92138e46d3b91040e424dc00b4be335ab8cb6ae345af8d167e3406f8d013e3254400b47e2453f8914be2a14389147e2606389143e22d7375456e1e4e77536ae1a58775366e165277534fdd4d3b7534ddd44ef7d45be064f381818e060537d143df407f8012cdf406f7d017dfa0737d924df61737d013dd44e77c148deed7b75137de292778a45de492379244de20bb7503bdd650777240dd64e776130dd64d775037002d0f73c5bdcf15c0095bd891b76246cdc6d2762461db8d2f6e347dbe13b6e04bdbad476e047d891836835bda0d5f6c35cda00ff6b14cda00ef68037da60f368944da217368033d88d8766570d991c76637cd88d2f64d70d931c362347d881b362b4bd8ad1f6206000255f59b5bd66d5f6035cd700ff5f14cd700ef5c037d760f35c944d721735c033d66d275ab4bd6ad1f59848d661100094fd611b358144d231af56d70d5a5f348c67d5616348c5fd2314f48a6ad4f18348a66d2297b5214ed225ab48966d2253f4cc6bd3edb34cb6bd32d9f4c93bd324cf4c83bd320cf4894ed2e5334992ed2a5334a12ed2614348947d224b80094bd1c0ef47033d10d4745c6cd161234434fd12db34434300251f43144ca916f4216cca915f3ea4fcfa92f40050cfa91f3f028cfa90f3e15cca895b3d14eca85ab3c361ca859b2a14fcd44ef39818ce605335133cd40ff3814ccd40ef35037cda0f335944cd60b335033ca853b2a147cc697b3315ccc657b3214ccc655b2a12fca84bb2a12dcb697b2da56cb85732e154cb617b2a01bcaa94b2c150caa57b2b140caa55b2a01700250f27b45c9e4eb28135c9e4e32145bc92d7724b45c924eb25135c924e321453c8ed5723359c84d7b2235dc86d07213560024ff0c56bc755a71d272c7a5371d270c745fb1d17cc3159f1a95dc6e51b1a95cc6a4970c25bc5e57719146c5e5731793dc5e4970c253c3059b16155c565670c15ec5257714141c3055b1196cc465931195cc464f30c81fc425731012cc3206f0c817c3a0730d124c341730d03cc3204f0c12e0024ef0945ac2514b0924cc24133090400024df06459c1c5730713cc18567061559c15aeff569bfd1c6ff17ebfc5f6ff17cbfc5cb0195cc064f2ff171bfe53aff94dbfe4b6ff1709c159efe154bf31bafcc66bf292a7046bbe55eaf947abe51daf924abe491af91469c116ef547abd51daf545dbd492af635cbd491af51469c114ef325dbcc956f31269c096ef025dbc0956f1254bc08f6f01269c094eed96ebb659aed93dbb64f27016b9c05aae957dbad162eb258ba55c6e9469ba64f2e91699c059e70166b9e562e167ab9a5c2e1676b855eae1576b851a6e1461b849a6e1261b8416ae1058b8415ae10549c057ee0355b7ad66df155b7a5667015eb765b2bf27ab725f2bf276b6e162bf26eafc9b6d7956b5e556d9154b5e16ad8044b5e15abf26cb56572d593cb564b2bf17aafc5dabf166b4e5b2bf15eb4a552d226cafc576d115dafc572d016cafc4facf154b389b2ce15cafc4f6cd15dafc4f2cb95cb2e4f2bf12eb2a552c926cb24572c913cafc06ac815cb145aac5166b1457ac515db1611ac515cafc062c4054b069b2c315cb06172c215cb060f2bf016afe5aabf966afe57abf0149c056ebd94eaf64ba7015aacd9eabc17cacd9dab357aaea5c2b3576acd166b3451acc966b3251ade5b2b317aadb1c2b3176ad6122b315eace572b393cace062b31599c055eb235dac2d06b115dac250670156abe5b299266aba5b299265aae57aab95dab012aac046aae57299264aaa572a9264aa4572a913ca645eaa8154a645da9916ea645b6a6164a6457aa5264a64576a324aa8c576a3155a64572a2164a644faa0a64a825729913da7a9369e95da7a5569913ca745729d13ca644ba99a64a6e5529996ca6a57299828a660929912d9c054e9794ea5e4ba70152a409ea9617ca409da9026ea4098a90176a405ba9016ca4a54290166a425aa90966a4257a901649c007e8f23ca109ea84276a109ba8426aa1099a8ba5ca2e8f284262a2a5b28412ea1e59a8795ea1e5728794ea1e4ba8412ca101da86164a101ba84a60a12572840669c006e7ea7a9fa9aa7ea62a064b27e97a9fa5da801689fa5ba7f12c9fa58a700179f48f27d05c9c29ea7c04c9c29da70a6e9c29aa7a06c9c299a78a5c9e28f270a629de0b2709269d456a7504e9d40ba7501c9c2492740149c21da721689ca162720149c21ba711509c219a700130024ce61a4b9b049a6d16c9b45926d15c9b00ba6c02698690e6b13999ad266a14e99a52668a589a25526693b99c5626715499a4ce6185e9944ee6513398615a6314398e90a6313998613a6214e9860b80085b9371b64dc619784ee5e13997a5725e133936d865814f96053a5b25c96c4f25b12c96052e5814796653258a549624f2581439365865557d9555c65614d9549c25517c9364ee4e57d9395c64e4719385f64e17c9445725113c9385c64f94d93e4b64e17093a5c24e01a9364cc008578b319a4c35c91e4fe4b24c91e4ee4793991e4de4913c9209124815c91e4ce2cb4990853e4214e9149724513c90852e4214790e53242a5490a4f2421438b2526411349024e23ec598fe4ea3ec588fad522c93f8e75da3d1448f257239a598ee53639a588e65523a1548e64ba2c93b8d11623734d8de532371328d0d623424c8d25363514c8d24c6341588b24de2d5768b51662d2598c45723113c8b45662f94d8be4b62d1588b45562d1548b65622d01a8b24cc0084f8a71b22b0248a69262a1318a6111d546b8a20922727189e5a62707c75519e26024896965d545f8920922424975514dd526b8835c2220448831c6213698821f1d526787e1121f45975497e1e044876979d5253872111d524f86e0921aa3e86a091d524b864d721905c75491e11a6d8469b211a6585a55215a6c8565b21192e852572142648460ba1182684a1721201e846091d52438424e60bb6183e53a0b9618389c20e17c82e4ee0c1708321820c01482e4cdd516682a4e60034982653a00149821162083548004fe06a5881a5520013b80b16202b5880a9320295880c9220304880a132001378025620104880205200133754579fe93b7fa4cdd50667af1adfd36c7aedadebb677ae5adfa5707e8df1fa3707ae59df8c587e2d51eb95f7dc571f71447ae54deb94f7ae535f534d7ae515eb9437ced71eb93f7c8971f224c7ae4edf11347c0939f02427ae4e5eb9377ba531ec2547b6531ec2447b05b1ec15c7ae4cdd504e7a51b1e92487a4521e91447571ade797c79e5c1d5c67798961e615475717de4a48792511d5c5375692dd5a4a78a535d5a4675690dd596b75659de025875653ddf144778525de141756539dca5c7724f1d594b75651ddb14c762d51da14c762951d896c7624f1d5943758575d6155758535d612d756509d502e00212d8a56a74e525d236c74a5b1d2139628dadd114973d5c1cf47073e5b1cf171628d9dc846b720dadc8367732d71c813f72e931c813b7204e5c81377264f1c8a44722571c8133628d45c71397171b1c616c7165258a34f712525c336c70e5b1c3139628d0dc22487071858a16b702d25bbd706ef1c1bf36c6eedc5bc5706f0df1bc3706f3181bc1386eed458a1676e6921b99486e6511aa46b6dd5c1b72706dc5f1b71706a919db52586d4561b51546a917db32486cc521b31446a914daa16b6a859daa14f6bd1a9af4666bd179af4526a8539ada5c6b64f1aa14b6b2d71aa1476ae531aaa546aa4f1aa143628545a914e6951b1a7b5469e4e1a5361697181a5b6c696d81a534962853da3a4868e511a046168ad25a016c683181a0b6c682d81a014e62850d9f1386711859c36c676d459c35c6724d59c1606284fd9767a66a5719726165c5b19915165c57197a6065e5b19712e6284ed95c606569318a1376339e98cc6163298592a4d64a9158ca606325b58c96c6405719013c6325858e94d63a4b58c9606345b18d06c6320498a13362a4ed8b16c62a4cd8a06a00211d6e24f6228f96e24b61ed716e2476089b5822656125b18505c6120b18212660e5518326c6080b9820265b890d7a93f5ea4ed7fc605fe9317a9375fa5b17a9335ec0bd7b02b5f0d617c13c5ec09d7b0235ea1716e1565e64e574b615e2539749615dc9c17717c5d24ed7517c5d64d1751705d24cd6e0665c653d719435c8939722425c64e56e04e5ba92d6ea435bc5256f1415ba5396e02e00210d6d1445b04e56c03a5151ad69b455aa511699395a60e945453514d994535e59ed7566b4159a545453565145ad64b565921696357058d1c56337c51459d60c59586d2560b64582d514515f5785795e1455785115e01a51454d5a5625691b95bc5056edb15a46656ad515a36e51453d53c7654f1b95816c54f1995397a55adf153976554d915535454e5b95396254e0694514354a9214b46b5449215114452d14d4b25353e4d54b24e52c90d4e01a52c9094b16b5335c14b16752c57d4b1535144e54a03451653d4896c5220514594351a9394701451a909459395160794505a0020fd23d6b50e0914227150a5a54207c48f59d23a6b4f55f13fc584fe1513d5714f91693e0564f55c13d07c48e99d3c05448e97d3aa5c4ea09139a3e4e609123a5b4e21b123a574dc971370244cc9e93607c4cc9d93325d4d21193325c4cc0993302448e94d3216148e199309554c25252385e4bc5452f14d48e1592456b4b45f12d17049159d2425b49094d2b13c4905ad29d7c4a75c12416749057d27a6c49e4f12415b49055d2615c4929912495c4924f12415348e0b80083b4571a92213945716915c524565ad2045a47d5c11f47045659d1e45845657d1c95d472571159534589a91b4604589991625e45894d162524585ad1826845859d1726045857d16153456504008372c35ad1247144e0911227144a5a51207c2c359d0fc6e4420910fa4943e518b0c6b43a0910e2492c316d0ac7a42b1d90c02442a9250a94642a118b0c532c29ad0457c421161080544115c505c5a41715905956416159045704111c50407c2c299d02c5940a150b0a5f400979010244008f9000242c296cfec613fa1b0b0a573f4970fd0243da9e8fc07c3da9d8f6a5e3da974fa1463da970f6a553e0570f81543da498f68263da090b0a533d55a8f546e2c293cf1a7a3c69d8f1a6e3ca970f1a623c6498b0a433c2db0e4b6b3bedb0e4b433925aced5703b51c0ed07c39259ceb94d3ae514e49513a91b0ea04439253ce896c3a2530e494339adb0e6b5c39a580e493f394980e516c3924ccb095638e538e296138a4ccb08663864e4ddb59382538dd959376524df3543764fcde1543764ccb085e370d74dc139358d04d6151368574da14e358504d8b6c362d70d613f35a5b0d715c35a540d61332c2158b156b34e9c0d397c34e5c0b15672c51acd1a48346510b145b342510b14532c49a8cc461336d28cdb46336118cc460330d84cc16d2c4998cab4932a514b125e3264f0b125b322570b12533145a8c5166314538c514d314514c50162c4948c3b5e30e4d4b124e2c490cc016a300598c015e300548c00162c4908bf13c2c45acbe2682c459cbd2602c457cbba6c2ee4f0b115b2ea940b11572e6570b8a642e24f0b11532c65a8b6c602dad80b19662d6d70b194e2d2170b19422ce930b193e2c64c8b184d2c6114b10562c20b8008332ba518ae9442ba1288546b2b65f0854672b0964ac15421517ca9a492a6518a99442a6128854532a2510a715e29c494a701a21494ca5362296550a516e21492ca415428a5b8a296228a06885243214598a093b2824cc8515e27e4e499b5127a52499b4d276574999412709409c16c2664ec9a16c2685809a15c2664cc851562431ac90c53242dac90b67242d7c90b532525709494c2525109095324e5189094924250c9201a242504912502424ec8514e23e0508b24b2385b08e01422c90c8c1492320508c14122c5388b04e2141688a1442171ac8914421714c8795c21e05085a5321690c861412165588504200207c840541cd17c82a4820a11081c5e2061107345b2009808006c1cd15c7d24a1fa0987d2481f41187d0441cd14c7bb551eed247305e1e8d447a34d1cc15873c5b1cf14c73b5f1dd1b07735c1ced6c73b571d6d70744641d0d70741381ced4c7304e00206c722581b317c70a4a1c29206cc531be5386ca5a1b29486d4531b457c6d1531b2908008170055ac6b0441a51c4692701a6da46907c00559c680541911b86424a19a498642481964e064146190118640440051ac62a5818a15061d711861f0014671809c06007c17b5d85ea5917a1500145f1761105c45e1709245c04400516c5a2611689805a06c00515c58a481621105247a15e1f05247614892852249156498522481489185393814e4d0521461481185204400514c510441429780125b13e1104e25e1384984e02600494c4cb6a1329b80124b126d8849a6e12a8f049a6212649801243120db0481380f6dac465701191c04607c0f6d9c4493a1124d83db5110d1b0430440f6d3c41b6c1064e03db431025b03d9430fc5b03f15c0f64ec3e16c0f64cc011560f04e03c0340df1ac3a9380ea0d037c530e6d0437b560e2510379530de50c0114e0dad84010660d64e430b590d24e430b490ce538309590ca5503093b0c4560311540c24cc0105e0be4e4283510b8d742e1390a0d042c95d0b2538281410ac5b02b15c0a04ec2896c0a25802915c0a25402813300415801d6b0971c025b7c096dc001d670924e001c6b08ad782293a08a0d801c6a0851842136d0071981f46607cd141f1490071781e35c00716c1d13800714c19b6a066d981993a0664e4199360660d801c5205edb017b6405ed7001b6b05b1a001b6705718001b5f0511b01435c006d6c13450006d5c1235c0451901135c006d4c0f15c03c5300f14400656c0d94c036510019530305780c1460065240194302657809952026058019410229400193b008da807360008d980635c008d380525c008d080224d0089140304c0080e4020310061580104e00204c0003f 11 11
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 fullMask g_21 ep_21 1950 bds_21 (dagTraceF fullMask rootStock 10 f_21) (cur_21 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_22 : treeBlockF 704 736 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_23 : treeBlockF 736 768 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_24 : treeBlockF 768 800 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_25 : treeBlockF 800 832 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_26 : treeBlockF 832 864 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_27 : treeBlockF 864 896 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_28 : treeBlockF 896 928 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_29 : treeBlockF 928 960 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_30 : treeBlockF 960 992 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_31 : treeBlockF 992 1024 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_32 : treeBlockF 1024 1056 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_33 : treeBlockF 1056 1088 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_34 : treeBlockF 1088 1120 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_35 : treeBlockF 1120 1152 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_36 : treeBlockF 1152 1184 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_37 : treeBlockF 1184 1216 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_38 : treeBlockF 1216 1248 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_39 : treeBlockF 1248 1280 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_40 : treeBlockF 1280 1312 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_41 : treeBlockF 1312 1344 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_42 : treeBlockF 1344 1376 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_43 : treeBlockF 1376 1408 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_44 : treeBlockF 1408 1440 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_45 : treeBlockF 1440 1472 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_46 : treeBlockF 1472 1504 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_47 : treeBlockF 1504 1536 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_48 : treeBlockF 1536 1568 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_49 : treeBlockF 1568 1600 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_50 : treeBlockF 1600 1632 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_51 : treeBlockF 1632 1664 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_52 : treeBlockF 1664 1696 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_53 : treeBlockF 1696 1728 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_54 : treeBlockF 1728 1760 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_55 : treeBlockF 1760 1792 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_56 : treeBlockF 1792 1824 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_57 : treeBlockF 1824 1856 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_58 : treeBlockF 1856 1888 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_59 : treeBlockF 1888 1920 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_60 : treeBlockF 1920 1950 (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) = true := by decide +kernel
theorem nj_21_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_21_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_21_1 h1 h2)
theorem nj_21_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_1 (fun _ h1 h2 => treeBlockF_at nb_21_2 h1 h2)
theorem nj_21_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_2 (fun _ h1 h2 => treeBlockF_at nb_21_3 h1 h2)
theorem nj_21_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_3 (fun _ h1 h2 => treeBlockF_at nb_21_4 h1 h2)
theorem nj_21_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_4 (fun _ h1 h2 => treeBlockF_at nb_21_5 h1 h2)
theorem nj_21_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_5 (fun _ h1 h2 => treeBlockF_at nb_21_6 h1 h2)
theorem nj_21_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_6 (fun _ h1 h2 => treeBlockF_at nb_21_7 h1 h2)
theorem nj_21_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_7 (fun _ h1 h2 => treeBlockF_at nb_21_8 h1 h2)
theorem nj_21_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_8 (fun _ h1 h2 => treeBlockF_at nb_21_9 h1 h2)
theorem nj_21_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_9 (fun _ h1 h2 => treeBlockF_at nb_21_10 h1 h2)
theorem nj_21_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_10 (fun _ h1 h2 => treeBlockF_at nb_21_11 h1 h2)
theorem nj_21_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_11 (fun _ h1 h2 => treeBlockF_at nb_21_12 h1 h2)
theorem nj_21_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_12 (fun _ h1 h2 => treeBlockF_at nb_21_13 h1 h2)
theorem nj_21_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_13 (fun _ h1 h2 => treeBlockF_at nb_21_14 h1 h2)
theorem nj_21_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_14 (fun _ h1 h2 => treeBlockF_at nb_21_15 h1 h2)
theorem nj_21_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_15 (fun _ h1 h2 => treeBlockF_at nb_21_16 h1 h2)
theorem nj_21_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_16 (fun _ h1 h2 => treeBlockF_at nb_21_17 h1 h2)
theorem nj_21_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_17 (fun _ h1 h2 => treeBlockF_at nb_21_18 h1 h2)
theorem nj_21_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_18 (fun _ h1 h2 => treeBlockF_at nb_21_19 h1 h2)
theorem nj_21_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_19 (fun _ h1 h2 => treeBlockF_at nb_21_20 h1 h2)
theorem nj_21_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_20 (fun _ h1 h2 => treeBlockF_at nb_21_21 h1 h2)
theorem nj_21_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_21 (fun _ h1 h2 => treeBlockF_at nb_21_22 h1 h2)
theorem nj_21_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_22 (fun _ h1 h2 => treeBlockF_at nb_21_23 h1 h2)
theorem nj_21_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_23 (fun _ h1 h2 => treeBlockF_at nb_21_24 h1 h2)
theorem nj_21_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_24 (fun _ h1 h2 => treeBlockF_at nb_21_25 h1 h2)
theorem nj_21_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_25 (fun _ h1 h2 => treeBlockF_at nb_21_26 h1 h2)
theorem nj_21_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_26 (fun _ h1 h2 => treeBlockF_at nb_21_27 h1 h2)
theorem nj_21_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_27 (fun _ h1 h2 => treeBlockF_at nb_21_28 h1 h2)
theorem nj_21_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_28 (fun _ h1 h2 => treeBlockF_at nb_21_29 h1 h2)
theorem nj_21_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_29 (fun _ h1 h2 => treeBlockF_at nb_21_30 h1 h2)
theorem nj_21_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_30 (fun _ h1 h2 => treeBlockF_at nb_21_31 h1 h2)
theorem nj_21_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_31 (fun _ h1 h2 => treeBlockF_at nb_21_32 h1 h2)
theorem nj_21_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_32 (fun _ h1 h2 => treeBlockF_at nb_21_33 h1 h2)
theorem nj_21_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_33 (fun _ h1 h2 => treeBlockF_at nb_21_34 h1 h2)
theorem nj_21_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_34 (fun _ h1 h2 => treeBlockF_at nb_21_35 h1 h2)
theorem nj_21_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_35 (fun _ h1 h2 => treeBlockF_at nb_21_36 h1 h2)
theorem nj_21_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_36 (fun _ h1 h2 => treeBlockF_at nb_21_37 h1 h2)
theorem nj_21_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_37 (fun _ h1 h2 => treeBlockF_at nb_21_38 h1 h2)
theorem nj_21_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_38 (fun _ h1 h2 => treeBlockF_at nb_21_39 h1 h2)
theorem nj_21_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_39 (fun _ h1 h2 => treeBlockF_at nb_21_40 h1 h2)
theorem nj_21_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_40 (fun _ h1 h2 => treeBlockF_at nb_21_41 h1 h2)
theorem nj_21_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_41 (fun _ h1 h2 => treeBlockF_at nb_21_42 h1 h2)
theorem nj_21_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_42 (fun _ h1 h2 => treeBlockF_at nb_21_43 h1 h2)
theorem nj_21_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_43 (fun _ h1 h2 => treeBlockF_at nb_21_44 h1 h2)
theorem nj_21_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_44 (fun _ h1 h2 => treeBlockF_at nb_21_45 h1 h2)
theorem nj_21_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_45 (fun _ h1 h2 => treeBlockF_at nb_21_46 h1 h2)
theorem nj_21_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_46 (fun _ h1 h2 => treeBlockF_at nb_21_47 h1 h2)
theorem nj_21_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_47 (fun _ h1 h2 => treeBlockF_at nb_21_48 h1 h2)
theorem nj_21_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_48 (fun _ h1 h2 => treeBlockF_at nb_21_49 h1 h2)
theorem nj_21_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_49 (fun _ h1 h2 => treeBlockF_at nb_21_50 h1 h2)
theorem nj_21_51 : ∀ i, 0 ≤ i → i < 1664 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_50 (fun _ h1 h2 => treeBlockF_at nb_21_51 h1 h2)
theorem nj_21_52 : ∀ i, 0 ≤ i → i < 1696 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_51 (fun _ h1 h2 => treeBlockF_at nb_21_52 h1 h2)
theorem nj_21_53 : ∀ i, 0 ≤ i → i < 1728 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_52 (fun _ h1 h2 => treeBlockF_at nb_21_53 h1 h2)
theorem nj_21_54 : ∀ i, 0 ≤ i → i < 1760 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_53 (fun _ h1 h2 => treeBlockF_at nb_21_54 h1 h2)
theorem nj_21_55 : ∀ i, 0 ≤ i → i < 1792 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_54 (fun _ h1 h2 => treeBlockF_at nb_21_55 h1 h2)
theorem nj_21_56 : ∀ i, 0 ≤ i → i < 1824 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_55 (fun _ h1 h2 => treeBlockF_at nb_21_56 h1 h2)
theorem nj_21_57 : ∀ i, 0 ≤ i → i < 1856 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_56 (fun _ h1 h2 => treeBlockF_at nb_21_57 h1 h2)
theorem nj_21_58 : ∀ i, 0 ≤ i → i < 1888 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_57 (fun _ h1 h2 => treeBlockF_at nb_21_58 h1 h2)
theorem nj_21_59 : ∀ i, 0 ≤ i → i < 1920 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_58 (fun _ h1 h2 => treeBlockF_at nb_21_59 h1 h2)
theorem nj_21_60 : ∀ i, 0 ≤ i → i < 1950 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := block_join nj_21_59 (fun _ h1 h2 => treeBlockF_at nb_21_60 h1 h2)
theorem nc_21 : ∀ i, 0 ≤ i → i < 1950 → (dagCheckNodeV4 fullMask g_21 ep_21 bds_21 1950 (dagTraceF fullMask rootStock 10 f_21) cur_21) i = true := nj_21_60
theorem lb_21 : LowerBin fullMask rootStock g_21 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def wg : List Gate := [⟨GateOp.or, [5, 4]⟩, ⟨GateOp.and, [5, 4]⟩, ⟨GateOp.or, [2, 6]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.or, [7, 0]⟩, ⟨GateOp.and, [2, 9]⟩, ⟨GateOp.and, [8, 0]⟩, ⟨GateOp.and, [6, 11]⟩, ⟨GateOp.or, [1, 12]⟩, ⟨GateOp.and, [3, 10]⟩, ⟨GateOp.or, [15, 13]⟩, ⟨GateOp.and, [16, 14]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4007717568 * 2 ^ 32 + 3940591616) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4007717568 * 2 ^ 32 + 3940591616)) (12 - 1) := by
  rw [show canon fullMask (4007717568 * 2 ^ 32 + 3940591616) = g_21 by decide]
  exact lb_21

end PEqualNP.Outside.L_meta_88113

theorem PEqualNP.Outside.L_meta_88113 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717568 * 2 ^ 32 + 3940591616) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717568 * 2 ^ 32 + 3940591616) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_88113.table2_from_lowerBin (4007717568 * 2 ^ 32 + 3940591616) 12 PEqualNP.Outside.L_meta_88113.root_lb PEqualNP.Outside.L_meta_88113.wg 17 rfl PEqualNP.Outside.L_meta_88113.wfits PEqualNP.Outside.L_meta_88113.weval
