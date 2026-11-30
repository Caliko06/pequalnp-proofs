import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_87547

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

def m_0 : Nat := 0x2020202020202020
def s_0 : List Nat := [0x20002000200020, 0x202000002020, 0x20202020]
def g_0 : Nat := 0x2000202020
def ep_0 : Nat := 0x20200000000020000020000000002000200000000000000000000000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x2020202020202020 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x2020202020202020 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xa0a00000a0a0
def s_1 : List Nat := [0x202000002020, 0xa0000000a0, 0xa0a0]
def g_1 : Nat := 0x20000020a0
def ep_1 : Nat := 0x208000000000000000000000002000000080000000000000000000000020000020000000000000000000
theorem epk_1 : ep_1 = edgePack 0xa0a00000a0a0 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xa0a00000a0a0 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xf0000000f000
def s_2 : List Nat := [0x500000005000, 0x300000003000, 0xf000]
def g_2 : Nat := 0x100000007000
def ep_2 : Nat := 0x600000000000000000000000000000000000000000000000000000001000000020000000100000004000
theorem epk_2 : ep_2 = edgePack 0xf0000000f000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xf0000000f000 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0x2222222200000000
def s_3 : List Nat := [0x202020200000000, 0x22002200000000, 0x222200000000]
def g_3 : Nat := 0x2022200000000
def ep_3 : Nat := 0x220000000000002002000000000000202000000000000000000000000000000000000000000
theorem epk_3 : ep_3 = edgePack 0x2222222200000000 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0x2222222200000000 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xa0a0a0a00000000
def s_4 : List Nat := [0x202020200000000, 0xa000a00000000, 0xa0a00000000]
def g_4 : Nat := 0x2020a00000000
def ep_4 : Nat := 0x208000000000002000800000000000000000000000000020200000000000000000000000000
theorem epk_4 : ep_4 = edgePack 0xa0a0a0a00000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xa0a0a0a00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xaa00aa00000000
def s_5 : List Nat := [0x22002200000000, 0xa000a00000000, 0xaa00000000]
def g_5 : Nat := 0x2002a00000000
def ep_5 : Nat := 0x28000000000000000000000000000200080000000000020020000000000000000000000000
theorem epk_5 : ep_5 = edgePack 0xaa00aa00000000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xaa00aa00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0xf000f000
def s_6 : List Nat := [0x50005000, 0x30003000, 0xf000]
def g_6 : Nat := 0x10007000
def ep_6 : Nat := 0x60000000000000000000000000000000000000000000100020000000000010004000
theorem epk_6 : ep_6 = edgePack 0xf000f000 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xf000f000 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0xaaaa00000000
def s_7 : List Nat := [0x222200000000, 0xa0a00000000, 0xaa00000000]
def g_7 : Nat := 0x22a00000000
def ep_7 : Nat := 0x2800000000000002080000000000000220000000000000000000000000
theorem epk_7 : ep_7 = edgePack 0xaaaa00000000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xaaaa00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_9 : Nat := 0xff000000000000
def s_9 : List Nat := [0x55000000000000, 0x33000000000000, 0xf000000000000]
def g_9 : Nat := 0x17000000000000
def ep_9 : Nat := 0x600000000000000120000000000000014000000000000
theorem epk_9 : ep_9 = edgePack 0xff000000000000 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0xff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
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
def g_10 : Nat := 0x2022200222222
def ep_10 : Nat := 0x20200000000220000022000002002000220000000202000000000000000000000000000000000000000000
theorem epk_10 : ep_10 = edgePack 0x2222222222222222 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_10 : ∀ b ∈ bds_10, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xa0a0a0a0a0a0a0a0
def s_11 : List Nat := [0x2020202020202020, 0xa000a000a000a0, 0xa0a00000a0a0, 0xa0a0a0a0]
def g_11 : Nat := 0x2000a020a0
def ep_11 : Nat := 0xa0208000000020000020000000002000a00080000000000000000000000020000020000000000000000000
theorem epk_11 : ep_11 = edgePack 0xa0a0a0a0a0a0a0a0 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_11 : ∀ b ∈ bds_11, 0xa0a0a0a0a0a0a0a0 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0x3030303030303030
def s_12 : List Nat := [0x1010101010101010, 0x30003000300030, 0x303000003030, 0x30303030]
def g_12 : Nat := 0x1010103010303030
def ep_12 : Nat := 0x20200000000020000020000000002000200000000000000000000000000000000000001010100010000000
theorem epk_12 : ep_12 = edgePack 0x3030303030303030 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_12 : ∀ b ∈ bds_12, 0x3030303030303030 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xaa00aa00aa00aa
def s_13 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_13 : Nat := 0x2002a00aa00aa
def ep_13 : Nat := 0xa8008000000028000000000000000000000000000200080000000000020020000000000000000000000000
theorem epk_13 : ep_13 = edgePack 0xaa00aa00aa00aa g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_13 : ∀ b ∈ bds_13, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xf000f000f000f000
def s_14 : List Nat := [0x5000500050005000, 0x3000300030003000, 0xf0000000f000, 0xf000f000]
def g_14 : Nat := 0x1000100010007000
def ep_14 : Nat := 0x600000000000000060000000000000000000000000000000000010001000100020001000100010004000
theorem epk_14 : ep_14 = edgePack 0xf000f000f000f000 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_14 : ∀ b ∈ bds_14, 0xf000f000f000f000 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xaaaa0000aaaa
def s_15 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_15 : Nat := 0x22a000022aa
def ep_15 : Nat := 0x208000000000000000000000002800000088000002080000000000000220000022000000000000000000
theorem epk_15 : ep_15 = edgePack 0xaaaa0000aaaa g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_15 : ∀ b ∈ bds_15, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xf0f00000f0f0
def s_16 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_16 : Nat := 0x1030000070f0
def ep_16 : Nat := 0x60c000000000000000000000002000000080000000000000000000001030000020000000100000004000
theorem epk_16 : ep_16 = edgePack 0xf0f00000f0f0 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_16 : ∀ b ∈ bds_16, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xff000000ff00
def s_17 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_17 : Nat := 0x170000007700
def ep_17 : Nat := 0x600000000000000000000000000000000000000006000000000000001200000022000000140000004400
theorem epk_17 : ep_17 = edgePack 0xff000000ff00 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_17 : ∀ b ∈ bds_17, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xaaaaaaaa00000000
def s_18 : List Nat := [0x2222222200000000, 0xa0a0a0a00000000, 0xaa00aa00000000, 0xaaaa00000000]
def g_18 : Nat := 0x2022a00000000
def ep_18 : Nat := 0x228000000000002002800000000000202080000000000020220000000000000000000000000
theorem epk_18 : ep_18 = edgePack 0xaaaaaaaa00000000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_4, s_4, 4, g_4), (m_5, s_5, 4, g_5), (m_7, s_7, 4, g_7)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_3
  · exact lb_4
  · exact lb_5
  · exact lb_7
theorem sub_18 : ∀ b ∈ bds_18, 0xaaaaaaaa00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_18_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0158025f32648f247823c0ed97223711ac6ce46703381944ca04cca4111088233d21d0cd886c03601a08d006803210ce4070001 0x1f0301c1407a746d082c9d0a420b1e838e81c6c0e35071a405380a94054678a1034f82a7a0d2e0696830e550621429301087075d0321c150808a85003a680c44061a164c03a4814340a1201d25b68206496920875340a94054602a2815103a7c99320e9714488089c1c4d641f030e8186c80326017050a8284c2822020f0107542801d340222010d092601d240a1a050901a680434020a28d001a680444020a220b028480f4e59a1038e554621d4e4ca1074f41a740d36069a834d03a5c4122482701128088c8042061f070f4f05c142a0a1304088183c0c1d2ca0074900888042424980749018680c240a920109008285a400a92011100828152406120305094601524061a0305060780c340c26011102c9c6a420b1f188c83a9c51420e9f104c83a5a152a0a93054942a48384e0225011185084203e061d030d82064142e0e1685078283a0e3f031d818de8466153f029d814de4266152f06958349dc2461c3f021d810dd70661c2f06158309ce0461c1f0a0d8505c1026000f 13 8191 5 31 10 1023 17 131071
def cc_18_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208205194844804801790e4083004000000 0xf4d03a501d180e8a07440327039340c7c063d02a4ce5041a7319310a96d44a42a4af1210224b61041872b0310e16d20a4384a80218920058d01a880d3403a4ced042c9a064a0323019140c88163e8519015382a9b313e069d034d9e264052e029681125a082142934108707650321c151408c49002c680544029a038d00a68052489a0038d00a880524 12 4095 5 31 10 1023 17 131071
def cur_18 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_18_1 (Nat.sub p 32)) (cc_18_0 p) (Nat.blt p 32)
def f_18 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 43 bds_18 (dagTraceF m_18 s_18 6 f_18) (cur_18 0) s_18 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_0 : treeBlockF 0 32 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 43 (dagTraceF m_18 s_18 6 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_1 : treeBlockF 32 43 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 43 (dagTraceF m_18 s_18 6 f_18) cur_18) = true := by decide +kernel
theorem nj_18_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 43 (dagTraceF m_18 s_18 6 f_18) cur_18) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_18_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_18_1 h1 h2)
theorem nc_18 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 43 (dagTraceF m_18 s_18 6 f_18) cur_18) i = true := nj_18_1
theorem lb_18 : LowerBin m_18 s_18 g_18 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xf0f0f0f0
def s_19 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_19 : Nat := 0x10f070f0
def ep_19 : Nat := 0x60000000000000e00080000000000000000000000000100020000000000010004000
theorem epk_19 : ep_19 = edgePack 0xf0f0f0f0 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_19 : ∀ b ∈ bds_19, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xff00ff00
def s_20 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_20 : Nat := 0x15007700
def ep_20 : Nat := 0x62000000000000000000000000000400000000000000100022000000000015004400
theorem epk_20 : ep_20 = edgePack 0xff00ff00 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_20 : ∀ b ∈ bds_20, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xff00ff0000000000
def s_21 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_21 : Nat := 0x1500170000000000
def ep_21 : Nat := 0x200000000000000000000000000040006000000000010001200000000001500140000000000
theorem epk_21 : ep_21 = edgePack 0xff00ff0000000000 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_21 : ∀ b ∈ bds_21, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xaaaaaaaaaaaaaaaa
def s_22 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_22 : Nat := 0x2022a00aa22aa
def ep_22 : Nat := 0xa8208000000228000022000002002800aa0088000202080000000000020220000022000000000000000000
theorem epk_22 : ep_22 = edgePack 0xaaaaaaaaaaaaaaaa g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 7, g_18)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_18
theorem sub_22 : ∀ b ∈ bds_22, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 7 f_22) (cur_22 0) s_22 7 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 7 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0x3333333333333333
def s_23 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_23 : Nat := 0x1113133311333333
def ep_23 : Nat := 0x20200000000220000022000002002000220000000202000000000000000000000000001110100011000000
theorem epk_23 : ep_23 = edgePack 0x3333333333333333 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_10
theorem sub_23 : ∀ b ∈ bds_23, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 5 f_23) (cur_23 0) s_23 5 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 5 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xcccccccccccccccc
def s_24 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_24 : Nat := 0x404040c04cc44cc
def ep_24 : Nat := 0xc840c000000008000040000000000800c800880404040c0400000000000000000000000404040004004400
theorem epk_24 : ep_24 = edgePack 0xcccccccccccccccc g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_24 : KnownBin bds_24 := by intro b hb; simp [bds_24] at hb
theorem sub_24 : ∀ b ∈ bds_24, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp [bds_24] at hb
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_24] at hb
def cc_24_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xf40f40f40f40f40f40dc6dc0dc0d42d40d40d40d40cc2cc0cc0cc0cc0cc0cc0b46b40b40b40b40ac2ac0ac0a42068001 0x1e4583a8a070930d9201a14c322805c0b0b0121213c222603c170702a0d04c180882c0b05012062380a4600c13010226834fce69790d1ee9a1dc24fb64975091e8921cc23f8e477188de2919c414f862970051de8a1bc13f76276e04dda899b412f66256c049d6891a804f460968811d0821a003f3e076600dca8199402f260564009c48118801f0e0361005c08098001f 12 4095 6 63 11 2047 19 524287
def cc_24_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9082808080807270706260606060525050424040404024202020200400000000 0xfc4f3e134e91639450dc0636014c80f31030bc572e154b0922b244a852291449c1326044940b24024 8 255 3 7 11 2047 18 262143
def cc_24_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc096909090909090909066606052505050503430303030141010101010100200 0xc68e31234c24e30134be0e2f034b4d72cb50b0572b950ac172a850a64a29124a04e279349c0e26834969725254924a2412484d720b50 8 255 3 7 10 1023 18 262143
def cc_24_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8888200000 0x332b99550 4 15 2 3 9 511 17 131071
def cur_24 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (cc_24_3 (Nat.sub p 96)) (cc_24_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_24_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_24_0 p) (Nat.blt p 32)
def f_24 : Nat → Nat × Nat := unpackForestF 0xb4f02d2f295cca5400b47bc8e2f234bc4e2f134bc0e2f03402d0c0a4f0292eab5caad42a95caa542a85caa1400a47a44a291240290e69389a4d268389a0d00a3f909724254904a24124028ec0a37028cc094f0252e0b5c82d4009477c4f1f1340250c093f024edcc587314009376c061b014024cc092f024ad883c620c009275c57171540248d4a4852911494852510084f481312044480b120240212c08470210c083f020eccc5833140ca4c32900c94c3250008372c0b0b024020cc082f020ac893c224c00827141705054141305044140b050240208c081f0206c2a380a8c008170413010440204c001f 7 11
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 105 bds_24 (dagTraceF m_24 s_24 6 f_24) (cur_24 0) s_24 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_0 : treeBlockF 0 32 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 105 (dagTraceF m_24 s_24 6 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_1 : treeBlockF 32 64 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 105 (dagTraceF m_24 s_24 6 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_2 : treeBlockF 64 96 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 105 (dagTraceF m_24 s_24 6 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_3 : treeBlockF 96 105 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 105 (dagTraceF m_24 s_24 6 f_24) cur_24) = true := by decide +kernel
theorem nj_24_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 105 (dagTraceF m_24 s_24 6 f_24) cur_24) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_24_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_24_1 h1 h2)
theorem nj_24_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 105 (dagTraceF m_24 s_24 6 f_24) cur_24) i = true := block_join nj_24_1 (fun _ h1 h2 => treeBlockF_at nb_24_2 h1 h2)
theorem nj_24_3 : ∀ i, 0 ≤ i → i < 105 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 105 (dagTraceF m_24 s_24 6 f_24) cur_24) i = true := block_join nj_24_2 (fun _ h1 h2 => treeBlockF_at nb_24_3 h1 h2)
theorem nc_24 : ∀ i, 0 ≤ i → i < 105 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 105 (dagTraceF m_24 s_24 6 f_24) cur_24) i = true := nj_24_3
theorem lb_24 : LowerBin m_24 s_24 g_24 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xf0f0f0f0f0f0f0f0
def s_25 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_25 : Nat := 0x1010103010f070f0
def ep_25 : Nat := 0xe060c000000020000060000000002000e00080000000000000000010101030100020001010100010004000
theorem epk_25 : ep_25 = edgePack 0xf0f0f0f0f0f0f0f0 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_11, s_11, 5, g_11), (m_16, s_16, 5, g_16), (m_14, s_14, 5, g_14), (m_19, s_19, 5, g_19), (m_6, s_6, 4, g_6), (m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_12
  · exact lb_11
  · exact lb_16
  · exact lb_14
  · exact lb_19
  · exact lb_6
  · exact lb_0
  · exact lb_1
  · exact lb_2
theorem sub_25 : ∀ b ∈ bds_25, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x2b20946250078718186001314490d24049012404510a5c01a0001 0x3c5e1c5d0b5d6b590b556b516b491b411a5e1a5d1a4e3a491a421a410a3a0a36295d795929557951194d2945292d2925485d585948555851184d4845582938211b5e6b5a6b561b520b4e3b4d0a4a0a490a463a410a360a35293d893929358931484d0845483d583948355831582938210c5e1c521a5e1a522a4d0a4a0a460a458a3a2a36195e695a69561952094e294d393e893a89363932092e092d28296021481db019481520116c591c51195e195d49551952094a094618564855684e084a08466842383e583a58363832782e282a28267822181e181d494d094a09460945185e685a68561852084e484d383e583a58363832802e282a28262022081e081d492408440824185c4054383c30347a5a2a562a4e62422a3e3a32393e3932492d292a29262925185e785a78561852504e084a08462042383e583a58363832282e482d281e281d0b4f6b4b0b471b431a4f3a4bd2471a43c23f0a3b0a373a33194f794b29471943293f093b0937a133292f892b29273923184f904b48471843483f083b08377033382f582b48273823481f281b28171013001f 14 16383 6 63 11 2047 16 65535
def f_25 : Nat → Nat × Nat := unpackForestF 0x191c63fb064533112e02e10cca422138c5430d0842104c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 14 bds_25 (dagTraceF m_25 s_25 7 f_25) (cur_25 0) s_25 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25 : treeBlockF 0 14 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 14 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 14 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 14 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := fun _ h1 h2 => treeBlockF_at nb_25 h1 h2
theorem lb_25 : LowerBin m_25 s_25 g_25 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xff00ff00ff00ff
def s_26 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_26 : Nat := 0x17003f00ff00ff
def ep_26 : Nat := 0xe800c0000000280000000000000000000000000006000c0000000000120030000000000014000000000000
theorem epk_26 : ep_26 = edgePack 0xff00ff00ff00ff g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 5, g_13)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_13
theorem sub_26 : ∀ b ∈ bds_26, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 5 f_26) (cur_26 0) s_26 5 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 5 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xff00ff00ff00ff00
def s_27 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_27 : Nat := 0x1500170015007700
def ep_27 : Nat := 0x600000000200000062000000000000000000040006000400000010001200100022001500140015004400
theorem epk_27 : ep_27 = edgePack 0xff00ff00ff00ff00 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 5, g_14), (m_17, s_17, 5, g_17), (m_20, s_20, 5, g_20), (m_21, s_21, 5, g_21)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_14
  · exact lb_17
  · exact lb_20
  · exact lb_21
theorem sub_27 : ∀ b ∈ bds_27, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xe40e40e40e40cc6cc0cc0b4606c001 0x325c0ca035714a8145c38a018e0d1a11381a6870e0a1a434f76968d1c5a1864f0c96191c321863f0c7618dc3198d4f1a96351c6a18d3f1a7634dc699852f0a56149c291944f2896511ca21943f287650dca19842f085610a821384260846307c60f0c1b182e304c609001f 12 4095 6 63 10 1023 15 32767
def f_27 : Nat → Nat × Nat := unpackForestF 0x74f3a5d972aa074751a24e0e8601f 3 10
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 9 bds_27 (dagTraceF m_27 s_27 6 f_27) (cur_27 0) s_27 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27 : treeBlockF 0 9 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 9 (dagTraceF m_27 s_27 6 f_27) cur_27) = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 9 (dagTraceF m_27 s_27 6 f_27) cur_27) i = true := fun _ h1 h2 => treeBlockF_at nb_27 h1 h2
theorem lb_27 : LowerBin m_27 s_27 g_27 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xffff0000ffff
def s_28 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_28 : Nat := 0x173f000077ff
def ep_28 : Nat := 0x60c0000000000000000000000028000000880000060c0000000000001230000022000000140000004400
theorem epk_28 : ep_28 = edgePack 0xffff0000ffff g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 5, g_15)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_15
theorem sub_28 : ∀ b ∈ bds_28, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 5 f_28) (cur_28 0) s_28 5 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 5 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xffffffff00000000
def s_29 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_29 : Nat := 0x1517173f00000000
def ep_29 : Nat := 0x2280000000000020028000000000406060c0000000010121230000000001514140000000000
theorem epk_29 : ep_29 = edgePack 0xffffffff00000000 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 7, g_18)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_18
theorem sub_29 : ∀ b ∈ bds_29, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 7 f_29) (cur_29 0) s_29 7 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 7 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xcc33cc33cc33cc33
def s_30 : List Nat := [0x4411441144114411, 0x33003300330033, 0xc030c030c030c03, 0xcc330000cc33, 0xcc33cc33]
def g_30 : Nat := 0x413043304334433
def ep_30 : Nat := 0x20400000000020000040000000000000000000040204000400000000000000000000000410040004004400
theorem epk_30 : ep_30 = edgePack 0xcc33cc33cc33cc33 g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_30 : KnownBin bds_30 := by intro b hb; simp [bds_30] at hb
theorem sub_30 : ∀ b ∈ bds_30, 0xcc33cc33cc33cc33 &&& b.1 = b.1 := by intro b hb; simp [bds_30] at hb
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_30] at hb
def cc_30_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xd80ec03601ac1d01e8033839c0cc0e603283901c21e103081840c2061030816c6b605a06b875c0ac0d602a83540a41ad940d8001 0xe03401c02803c4900742600d84401926802e0d00541200a02001826002c0c004c0a00885c0100a801e1300382200682c00c03800a0500189200484400304800a0d00140a0031240040880060502792d04e25609a49413291825d1f049a320902b411c558230a504514608827c1084c80209680112a08224c1004941d09203785e06a0b40d21581842902f04e05c09a0ae1301502502684604a08a0481100802100f83e01a0740240d802c1900502e00805a00e0780080ece2b4f9ac697336d1e5b1a1caba4f94249721291e32121c53a3f8874770ca8de06519bfe14f7d6296f8651deb4a1bc613f76e276e524e9bec9bb37936649266c4e4bd81495ae112754c246a4e13d3d425a6f0474c408692e0fd1dc1da0803a3ce06e5440d89d01992682f2260563a409c5141188a81f0e103614205c0040980001f 13 8191 6 63 10 1023 23 8388607
def cc_30_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa47482904e29833026048290110a10c20840f0de03c0780e85d03a0702e01c0380684a18388600c018001800 0x80a2194d1f828f434780a2c111c888e014521a360914038cc442e1a320517048ac344e1a150916874b036541529099403c98128ea54651a1a75093682973e489d894e8466e1d350d9a05cc422120e84069802cbc154a0a231311058841c 11 2047 5 31 9 511 17 131071
def cc_30_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f4c645208cc6222f474b85a4c960ae562b0511bcd061221008032148a0501a050040000 0x16944c09c534d2c0897c38a21a050d2ea4954446c1236092da756936b21d580d828681414ac9255111b04910146c12380527850a424a6a2524e212694444a01c350d27029301c9692231304858101c929a4805160891544880a290d1b048a01c 9 511 3 7 9 511 17 131071
def cc_30_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xc07786e0da1b03586a0cc498128548a61482885009a3340680d01a0248480710e01c0304600c014201400000 0x7f4d16869c41458124f0d14848a0344e1215093ca89e1344c1a140526069f94afaa37c4ebda6de92eee917013b4085743dac1d4e0da586a94343c151309bb03dd41d929a3d0d17049c438e6a4721238029b84cda226c0b358399834c612660531829a124ce266511320798834 11 2047 5 31 9 511 17 131071
def cc_30_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xde6e34799c1d92c14ba0ce6630d80be5b8d861ae546a042200d6612c9445a280d0601401 0x1409127c922384473048fa552742e2303444069364914822300247b289164d1681e210347a25882112601220034190687e0d2592a4aa44942487c11060121e8343c0692451244921d84472028fa5523c2e1d034380691a49140222f8147b289164d1601e1a8347a2586811224121983417068640d21caa431448524862110580a18044830585e112041617024 9 511 3 7 10 1023 19 524287
def cc_30_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x8404105e88f407613b01d80e817013801c00dc16a13501984c816403201882c015822c01504a8054029053849424610284082001 0x141a5f940be2717a102ac1a5d92c1e021700d2e4985b830b40696a522cc245882c68020ac040141a02a30ae2815a4e2b02055834a90583c042981a53930a5060060b0180e0182c06039bc97b6d2d6d256d94a5ac93b55256a246d1485a08fb3d1d66236c74658657b04a96014abc28d744ead89b5112e0725b6417ac0295784aaa08d500ea901b5182e0a05b4607a880cc101280022e8041241a24034 13 8191 6 63 10 1023 19 524287
def cc_30_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x954a242fd78bc1e0f0712f562b058251128844220f478389c0d237180c0521a0c0280200 0x1c05137c223f810dd299b851318923f020b5028fa043609a6b834be489a6482b4223e020d2020f60434c965f924d20315c051e8086713ccd078f2041e0086595cca2a99253320a25c924770414e053141a63148c4091844b1a0082b010 9 511 3 7 10 1023 19 524287
def cc_30_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a0c4061830c0860400df82f817a0b815b82dc06c0b601986c816402e11604ac1540a905480a40520290120a8c14018080000000 0x4181440824701447d84c7d04463024358503901c1b0247b144699386c13410838288347984c798347a1447905c788541b024699487793428844770385f8242f81c060280b01c6713c7405c738547304c728445c82403010031241184c2a8448925a88a568824a87a468723e852328395e831528294a819468113a7f9367f12e7e92d51125011227e05e7c85a7c0567b8527a84e7804a76846760427583e7503a748367203271826510257101e0101d 13 8191 6 63 10 1023 20 1048575
def cc_30_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8804306102f847a0bd01e80f407221980c806402c19504a8044420090008004001820c0058224210086083001020608300102002 0x1b0241b0348f1346b84c8e83c8e034668248c8548c0448b82454814a125ea0a52a024a9fa469f23a9da369d15e9b95a9b1569a9529a14e9794a96946961429593e9513a94936921327112e0412d9085a900568f84a8d8468d03e8b0327f02a7e829518260402151816718158a24489924610247005c821346c04c7b03c778346702486a5486244859245d824849348414847844358147714410814821347a0380601480934801304483c 13 8191 6 63 10 1023 20 1048575
def cc_30_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x94ca2431284c2210f374b857ab1582a55093481d0c459289249048241204a201002c0200 0x69249e8344c13c9e0306f8449c94c9c1445a814361503992c11138299348e844690386b8349914c9913499a449895c981542994497138690488e0343012c57014069280c12c6683c9415c939549314c92944538149184491024588146f85c 9 511 3 7 10 1023 20 1048575
def cc_30_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a24a0e5012809404a0220d100860c30210304182041020810017e0bf01f02d0a6803401a00d0060208a04001c10a10404104002 0xb193ab1136b083aaf8360b0208b81c42810ae05cad854ad04cac8440682ca381ca8024aa824aa038a80240a020a6834ab93aab136a984ea9042a883aa7836a382aa70268b81ea6012a4854a4044a382401814e824ae7246e515ee4952e414ae2946b513da313ae0936df9358b12e42122df05ede85ddb85cd885ad7056d6855d0054cc852c984ec804dc504cc204ac0046be845b9844b6042b583eb503db482eb202daf02c7202aae826ac025a582405822a501ea301da20344e944a1848361249724411124999388f034 13 8191 6 63 10 1023 20 1048575
def cc_30_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x901e6781d1705b16c1b068591604ea380e0380e0380e0218801c4701c0701c070094200441004001 0xbf8b97e152e0265942cac84948072a01255424bd071500902a125d420be2757b4daf2275e042bb875760da90155d0268c03c8604ae42e5c454b80996f0b2dc125b41c0186968172ce2a5984cb2888b9092c01258024 10 1023 4 15 9 511 19 524287
def cc_30_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c4e271389c43a1101803e5f0c7603013a9848a412089361a0d068341a08a401c8e00e00 0x19f1733c2667444ce0599b093340e0d824c6049985232ea265938caa698b113281c14434c90b9911530e225982cad0498c093181263d3ac726d8d0eb161b6245cc40a9871130c16614241b04963522aca260d38c126851113021c5d834 9 511 3 7 9 511 19 524287
def cc_30_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4245902318c230885e4781e0781e0781956419058d06400f13c0e1344d0340d0304c02c4a102800 0x6d854c90997f112d01657024dc849b9093789d6ed36dd075b80db6c2a6d44cda089b30b364126c050d4099af1033e2e6444cbf089670b2b6125241cd2849aa093521c69424d1849a2083589d6ad36d409da710b4c1d69036a4855a109a320f21c12 10 1023 4 15 9 511 19 524287
def cc_30_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xce06607283940c80e403183785bc05d06d856817503a01a0ccc1583aa093089804229d10b8c5c02620c1c5041840c00114080001 0x3b6071db270ed828764123bc901dd470ee034768163b0081d60680193c754180060f2226bd10b5a86dab434d4a1669d0ab4a841a341ad09d347ca523d82ca540a51a0427d0193d8009e2544e4cc26aff1327ec98be04c1e70b4f185677c253ae119d407cb583d750173a60a5c1044df8213fc0d148059bc0b8d60546602630611163058e882471c1238c4d1bb0b8d585473c262ac11197078c10346a81a2aa091cd268d48445e81a2a8051cc290d405472c222f20d153028d78545e0222a4091b0028dd05c6982a30211161058a88246500a372131a5088e383c5401a38c4d1b80b8d205462c1e2ec0d15f038a781468c1a02a091c4268d10445d41a028051c3260d08545d0223840f14e028e003c 13 8191 6 63 10 1023 21 2097151
def cc_30_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0f40c8ad5b06b1a4a729c26198206801f14b51138cd1304c0300b12846418060144320c03008402 0xff9446713cea83c8081853014fe94cfe1448002852824538140c9340c934f0828ec82480818f9014fb034f783af2836fa82afa026eb01ee2012f9034fd13dfc93afc136fb935f9934f704af2046f003aec036ea82ee18228001af8816f5024f7934f6834f4814f5024f6820f5024f4820f7130f6044f583cf4014f2824f3250f2020f0934f113cf0130 10 1023 4 15 10 1023 20 1048575
def cc_30_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0582c13d98cc26129863b1d0e1703656ab05825120823c9e0e270310f46230148a01801 0x880d721f3508785721d150870171e60248240d2081448644e21813485c0d20212c7e4481dd044348082071440644d21445884d1421214c8445020613483c4a20e1243480a1de0248304f1f91300644d20902481cd00192308089220a2408208f2062347700d01813c76c0d20213a8044d9e203a7680d9d602c 9 511 3 7 11 2047 22 4194303
def cc_30_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xec7d83b0760ec1b17606c0d43a8350605c01786e0dc0ac7582b0503985286503e60f81802084000400000000 0x2402911f9446682447a1323c0891d82c8e812360070360491b1448d49c4684d16d070288348c8a206c09230268288448bc1c45a0b22c048ca01c3389e0304c00c030cf85c6d82a2e0131870880682c2e41249892a4b48d2415a91cab48c52a4428d2193e9089eba64d5462648112a2a09347c17a390b51c0568dc2946613a31095170468ac214540d9d306b1482e3a8154500981a0451381e5180ec4a4d22429111944 11 2047 5 31 10 1023 21 2097151
def cc_30_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4bc8380f00d47a8340e80cc388b00e00c01786f05c1a88770e01632c0580818e11442803104104208000800 0x2624b930a54980944be491de049048249709e4b64d24f0686683c95c1a43851256090f5824948124120b2172992893c9409a49e0d2734bd3925a9b52b4d094a6549d3224a98d234bc90a2747cb523d974a54b4518d025b2c92996092a48486550bd2a05294c2549c11a43075210397501b2d40c5d404d150254680f11004a452691b03c8c01a49411249048cd01472c2e45e5116d029229348c81c384091c006920934 11 2047 5 31 10 1023 21 2097151
def cc_30_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xf81c1b70ee0dc1a0f40661cc17914da80500a0140280500794f01e03c0780a29402421983000300000000000 0xd327429936a001ecf40ea7f06d3f0359d8a24f60b27a048018140d8124f04ea7726c288369d81ad4092a9e48d4494d9e4a553651a9928b4c05ea4c2d52415a8c0a54504ea2426d100fa2b075438365b01950c0ba8505b4182c3b01550409a8104b3e824080114f807a7903b3a81c9c5ae4e0d426f2b9371508702e4d89326b489351289a4923cc092520692e14499c9c4cc4d2510886903885c1a4b64d0d209128034 11 2047 5 31 10 1023 21 2097151
def cc_30_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a44220f47836db0d86c361b0bc5c2e170b85c2e12a8936168b0582c12882241002c1001 0xa7534a7c4ca2c3c9dc1ca7534a704ca101c9fc14a684c9f8249d81ca5c4ca582ca5424a501ca443ca4034a3c2ca3824a341c0d824a2d4418138361341443400c44a00242fc249ec1c0d82434d3a14d369ec3aa1036a004c0882c9e81c0d824 9 511 3 7 9 511 20 1048575
def cc_30_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xae056069874c0a40d106707341980cc025832c092149024030c57e23f01f02f807a0bd01e02f00760ba05c82c870580200004000 0x56a0f2bf2795f134af41a06c090360695d934ae81e5720d2b10680b934ad412566d001746158928add2456c902b447959234ac01a55a132ab0895482ca9c1255a092ab04954834a9c1206c0903606957134ab02e554152a809953044a941e5480d3ca69fe334bf11a3f84d0fc149fdd24eed525f6891fae487ce242e6d1ff288fa7547bc914fe38a5f0651f7a287bc93fde09dee64df6e267b512fd8096ebc4af5d24fa8925d2891e8e13f420979f847cf021e760ff380779b837cd419e660bf2c05b9502bc841564009f0d04d7f825b141258008ebc03f5c01babc0bd4604ea10493c01c 13 8191 6 63 10 1023 21 2097151
def cc_30_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc998330660cc1792f05e0bc1782f0564ac1582b04e49c1382704e08c9182304607c83e0700e018228412001 0x5c4932e14817014cb7ca05ba0f2dc0696d82cb68125acd22d56815893cb50985a4132d10896802ca9c12598d22cb680eda3c76518592132c80896383c5401a5f88fef94777c237bd919de64fef027777937bb499dd44bee725773127b9491dc80fee30776f037b6419db00bed705769827b3c11d9c07ecd03765017b180986c0903604962134b0c265840f2c10395a824 11 2047 5 31 10 1023 21 2097151
def cc_30_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x912214080e9ab462c182a50a111d3864c18244080a0a040000000000 0x2fe2717e934bec965f4492f74617bb44bd51c5e88d2f227978934bb8985dc912ec09975844ba4265d01102924014a34 7 127 2 3 10 1023 21 2097151
def cc_30_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xc41882f15e0bc1782d15a0b41682d05a0b41682d05a0a48eb1c0b42642c05802c2580b0141280500a0140014 0x18f13cc7496634063190298904cc44226200f30f0598f94ec70a563651b182858b93eb049ee2c4ba7725b8a81dc500ce260570e0221ea38c142260c092b50497e934c20165f40930648182a30c31a7616d08f44721aa31c289ed644d70909d8384ac102360610b0207d6103dc04175d40aae604d80022af40f57606ab002d57012 11 2047 5 31 10 1023 21 2097151
def cc_30_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0731c0ed3b06b19d2438c5f47c1c3701c0689a0681a0465103c8f03c0d2340c1300c03003900c00 0x1b0240d81a6064d33e0799e8343d11c5848c30106976024bac125d44d33a0b99c8544701a15a93336061730240a41266c513002696103c0d41a6689330206991824cc49260c0933249d98242cbd1f65c8f6b425b96925c0813656097220498b934cac1a6504931e04988024ca52764e90b2647d3c23dc9496e484972304d8b825c88126040b31705162020 10 1023 4 15 10 1023 21 2097151
def cc_30_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0b13c4310bcaf0bc2e1b82e0b82d1b421c805f1785d1705b151d31484d5304b128491114400c403 0x35f2698a034d58966480a313049ac124d6c126b090354289ae34ed69a14648e576463ac94ad5ca36ac4fb4d27baa92ed4c916a40f6b206b89024c441261e0d2b50481b0240d8126a05734f2a9a714cd349e61c0d34c031a58140f51a5fa09349691a4344c31266609030904984034be81206c0903606983934d182668a11344079a1834c1812682973404a182024 10 1023 4 15 10 1023 21 2097151
def cc_30_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xf07c0ec7a1cdef4b4ac1ac6a1a4636886027c5e15a16054541398e0380c2300c02c4b02c0b002c00 0x2dc034df4092dc024e0853381144dfc4f37e134b640d37c018dec05232238d348c355134b380d250134b340d2cc034b2c0d1db13c76409377458dd9141dd24cdd413374040b28092c9024d50492c802458009150024d4c8d37215cdc45534d13c5d84d2c6034dc00636f0140d809036124db493356134c940e315034db00a36b024d6049368024ad40936924ed9c90b6623ed948f756126d7c496b402dd900ab63026d8809761024 10 1023 4 15 11 2047 22 4194303
def cc_30_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0380aba82a02719c270986607a1e0691a0645905514148911440f23c0e1344d0304390841104001 0xeb527758937ab47dd523dd9c96f524aba624dd2925e90926600b7a2055cf826e7812f3a093262718b134e681a72e0b39909dcc0421441f1a40f632055cb0263d00d72a05b934b9ae24cd9d205c809391049aca34e409e71e4d2e306970024e21a65be0d2e2079ac124e2812710902e2299c2824e35ae718d438b4b9c4a50e1d266ae493860b9c2050b78125b60d2da049c0024 10 1023 4 15 10 1023 21 2097151
def cc_30_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc730c87209b2518ca21845c5689a06456354541320c02c4b0284822008011040100400882008002 0xbc41277a0f3b869dd634df0124f7e907be473cc231e4ca6f0e5175c27bde135c301ef760d71d069ac124c181206c09036249dca4cee11e6380d3b7051db024eb52e6360931a049d424cca014632090360481b124eb1ae766933b2251d8924c9c1c6300d3b0051d7824ea09274e49358249d0824ea0a674e4f3a3031d0014e8c9260c093a1031d0014 10 1023 4 15 10 1023 21 2097151
def cc_30_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xb22d806b835c0ac0d602b015029e2cf02685340980cb063891813759a04c8260128214009824811830c00486201062800c000000 0x1f189a3e103c77c068f80071ef80a3d90347b0068f6c091ec8a03d81307ba6a0f70d01e292e3da2507ae048f544d1cc01c03602406c26800c931e981a3d20287a204800c13206a2f40a45a8128ad02114a031af40235279e69c9f0d3600926a6424942048aff0905fc91ebf82357ee29a4bc5246a0a2bf61417e827afc84e9f889b3f01357d4268f94179ef02d3d60567a80a4f4013945026bd003e736074f3c0e5ca01c29b0325320629380b9220151d702638a04446c0788180d0aa016114024bd01117a8122f413479a488f30121e58222f3024792048bc4491e01ae3b823c77c468bc00d1e40143c7024786680f14971778122ee0347868a8efcd71cc11c3b82305da068eb09419481431f024 13 8191 6 63 11 2047 23 8388607
def cc_30_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208207667607607226e26c16636606226205e25834a74814424214204201b41a01811611410a50a0062060041021001 0x20025c7fe950c3a447fc4a1fe9243bc091fd9347f40e0c3b404641206b8340aa5105602415c051f99347ea0e1f993464c0e1e982c62c0a14e8200aad00999381e81208f01c2080605581411604024a387b0111ec824412091f7a4e7dc90899a3e0848c9f692d40c495f304e7c6129eb8467aa109f603e5ce0e9730367d60c9e982e5160b52781e48a068ee01638c0497a8245e85117a2347d2d21e6a447d0121f38447cc091f203c5e20d1f102479209178824 12 4095 5 31 10 1023 22 4194303
def cc_30_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a0ca0e5012809404a0228b140880c402008f827a0bb089524412200e0c7003801420a003861c00a105002801400418008000000 0x3c24d20f93c83c4c1cb0448381720d8543021120d02c832090798341e85120b05c82a1507704472a112090100700d2091240a01123b34f8e6d2e393478d6d0e3524f8d292e312478b690e2c23f8ae8ee2b2378a28ce2714f89252e2414788e50e2313f88a4ee2213a8864de1e1368764ce1d12f8724ae1b12785e48e1584f84e12e1304784610dcd8378440d9ca0358420be1002b83a09e0c02382e07e0a01b82605e088130924d20794881c511f793480ed12061388164d1f48347dc511ee0547ba0d203b4873010202a348084d2018387da5110b834 13 8191 6 63 10 1023 22 4194303
def cc_30_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xb86e0966328c2308c22180a008020080200801a66819160553541505412344510440e30ec3004801 0x18782488493a2024287e8f93c23d87c4b61e9256460998b0256440913c12c6680500b8348700f21b83086a5721a154866532191448620621801485c4d1cd02485a522161447320d2150448520b21402484a102129547305121204475a939dc2424ec8f86923d69a4b5af9255840b56082a646099958256440911914445e111cb834 10 1023 4 15 10 1023 22 4194303
def cc_30_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x984c26106803e5aad06130180c060275229041201008040190c060259044812080400400 0x8c2932302448be4a22f1248ba0a22e02456a0d21f1448b44e22c93469a111a703487a4d1af8348aa9722a2548a64a2291246da0901e8348a01222784489a53226144896062250144ee4d1610445860d21fa444ee4da1f9355820d99303587e4e1958348824918e824 9 511 3 7 10 1023 22 4194303
def cc_30_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x940c906403104860c00de866642e11700b8050326092049004801e18f007021880c006003001800c006003001800030000000000 0x5b40a1cb81a0191348fa2791f04c1cb022194030042030e541102f81008d0100440582fc0906900e49624a92a48d24857a478ad48e15691a2a522853a448a6b9b14679e28ae505113c8a125313e48c27477c4d8e409911f12e20a2542bc4984609148605e9060b520415a4002947f04679e08b1f80f91881d47b0363080651e80b8780154790260a80451e00793c80ec4213475a0691d44e23a09a3b30348e26811bc8d2379a24411346b0068c180d238a2a4702388dc4691005123689c46c134770088ee40d2341ae4673508cc2b91945423202e463050 13 8191 6 63 11 2047 23 8388607
def cc_30_36 : Nat → List (Nat × Nat) := unpackCursorV4 0x9604b025812819404a021108223e09d08e027003411a00d005842c0130c9804c02018e0868230110208004001430a00308102002 0x12704924e92749b2421a647a14c8d64d096c99125916054f4409a61a2f4c045297e6bd2f0d6a5c9ab4b43528f069ca24d3659126cb124542c47b2c08e65791aa5e23195c29b2b452a560a34ab1459482883584f65189d4a213994027127c4da4f09ac9813425826322812a44824bd0046512082f400da3f81ac2203464c288c584d1f981a42e13492829124c5121502249102c920048a34052410aa4240445280292304e24589a29c0344ec288a681102489a39a02491029121c5114682439903480e0892140b242012294050904080e60511f989a276038 13 8191 6 63 11 2047 23 8388607
def cc_30_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xe83a0dcf70d8742d0331cc330b5ac1a12629464184de36cd92641905c9705c1703a4b3248900d803 0x97c4e25e9347d20d25da3452ed425d3409524d25c23896e8d25414496c4e25a9347ba0d15a8342e0d124d1449664d1a68449324d1af8342e093252934046d11459345841114594453e4d160834542931e9834646092509386560d2549247b20925524e95090a53a3e94c8f50412d94a495e98267e6095910245165106c1347a40d250a440465302d93d1a64e8299369424d64603a7a40d945b440c0931e8824 10 1023 4 15 10 1023 22 4194303
def cc_30_38 : Nat → List (Nat × Nat) := unpackCursorV4 0x8fe8e08838808618608418027e17c17c07c07257016a36a06a06a06816236016005845805805231bc1621030e1026001 0x4df45e9908bb3d0d765e1acc093559e26a33c09753912ca1b2559d64a33a893674922ce815d26e2b2368556738a8ce613a9c626d38017a6b82ece004e9be09336810a6c020c8e03a7ac06c91c0a8f181312001e11c024f544d26a81e4d10349b60b9364170398a40e01440060a80d80926a8a24d41389a6268a500e02881a0360249a22681441121201c4cd13499c2793304c0d801806b01852e09901c110360160c602498e2893184900180a4dd24a9b848d358576628ad4da1569b02ab234529ea0a325413e3922644184a8580934d705e9ac0bb34813a400254d004651808533c0f91b81d4cb0363320653280b87b8154c90260c204532007a6280ec9d13475a0692ecd124e09a35803460c0692e91514b9a24c22349362893044d1dc0224aa134 12 4095 5 31 11 2047 23 8388607
def cc_30_39 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e04b12581281920c902402f8a7c01a90b865c02c090188004002001000800286140090440220010008003821030800304084001 0x13fc1327f02206c02c98c038bc40903881c4f90349f82753ec4da7d0274c6042920074f7c0d9248151e802624403d3e004a92925523246a402bd47c5766f8aacc515291e294f785192409d1e713624225c24048a8f02b4df055a3209d4601368a02648304aa2208d44011685022293042a1207c8e40ea8401b1b1032a0e05d4100b6808160f902aa0004d3f40967b81206a0229ec03d3140767289a0d204078a068f6c0d2720a24f31389e4268f681106901c3dd03436c4a93bc932771224ed1289d8248798090db2280df0447b2049394972721283d70249c404800cd727081c00305c 13 8191 6 63 11 2047 23 8388607
def cc_30_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xd8360d4750d06d7a8ea0a469095250905d7651906057158560328b12c0b02c0b020c801c43400c00 0x1b048f8824a3aa451c5128da71469347c22228d0e02886901c44a0c164ff091f104945d3aa2c9b5150e9f086c0d824a06a44fb51289a71449340a22242a0e1df068a5c4ca0a164fe09263838bc42405c1250d0e287a7543936a18274c710a85874ef836494151ec0989183c24812334145061328288831824792125034ea8126d2443a7c01b0720809103824410 10 1023 4 15 9 511 21 2097151
def cc_30_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xc02df06e856c2b605a06d01506a80530631b1418a045022811407e33e05f00f02760ba05a8a4e22600f10702245100850c088001 0x54014ca7e2884200a0598120b50140922690b80a17a812109018a6c0294e80d29101d4e2036a720554e00992b80f1cd012a6c0694f44f69689d53c136a7626b4dc4d2908254e1046928074fa00d92b0171cc0222100354d4058399ae53124da5248b4c04f69789ac9302a7ce04c1244d2968a452c144092468bd0092951a45293447de4992a0901f30124f645e9ac8bb034d36a49a4d4834596868351c976a292aa2224da8849350c915341208de14da822954f85269a0a4533146a6428b4b85109a8a0d2b13aa5026d48016a8f82cce00569ac0a338011a8f022c9203a7ca06c9540b8e501110701a16402d4741328982250302ca4c048f90091f189a52404c9f60894700f28901a02e024a442694340d03880a5211489b60894300d27d00a4d9054 13 8191 6 63 11 2047 23 8388607
def cc_30_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xae0d702b03484a405202901480983490e40320090047063811818c03c28a50500280101060828214008083821810a0820c100002 0xaba049574092af89d55e1368620755700daad02e559054ab009955c112a801600c01c03024042c0a04a0101e903854e048050082aa0a7553142aa42755444daa809554f126a9c074a980d88580c9f1011b7c4bd6f494ade1255bb246ad447b5988eadb91b5b5235b682bd6cc576d80ae5aa15ab4e2ad698556ce0aa595152b2229d638536c40a658214ab0028d5f4516b98a256c142ad627d5a84f6b489756612d85e094a8c1188501489302124803b58406ab000cd5b018aac02d554056a680a00b011a962715284d06901c3e9034a5a2b14a45506902c3cd03433e8a94c0552978a254605033e4b88701727101a0e0144a842693841108480c0b4014 13 8191 6 63 11 2047 23 8388607
def cc_30_43 : Nat → List (Nat × Nat) := unpackCursorV4 0x982067c5e1781e0745c16c5b06850a401004010040100298a0244902409015050140501400500000 0x2bfab95f954ae0a65674b2b103155c143d41257c0e15384805424aee102a7092bda9d5e942af29d5784dab3a555d926aea1d5740d88603225411ae4ae571552b82995bd2cadc0c56d05001a695a154acea2003492a80295955cac8aa563532b128829c14 10 1023 4 15 9 511 21 2097151
def cc_30_44 : Nat → List (Nat × Nat) := unpackCursorV4 0xc06f196a509425094250941f67c1f0785775c170495204451044101310c0300c0300c01d47001c00 0x167c24b3c105a353ad12856853ab409b5684aacea4d0d03a5541b10d0644b02366d5cb34a6599512cc25965c18b2c0a58a0d2c6289651380a69a4331215288964c38b241a590572c7aa961544ac60c558052c504962824b1a9d58c4dac587562436b0eae586552c2a8961018b060a053512c0a715e134862242a611219070a9034 10 1023 4 15 9 511 21 2097151
def cc_30_45 : Nat → List (Nat × Nat) := unpackCursorV4 0xe2e92ed3f9c4aa18e570365b0b5582a5188844221108832980c04b0f0602209040200200 0x168d54b82a257b4d2df89155014b50aa57a512d4a4954c14b64ae5a1552c0a8965124abe0c552052d8ab968154b189e5784d15706957818aa20a59f0d00a84967944aee9a5b90d00a02967554aeca25ba4f2dc06153c14b6c9e5af552c82995fd44aca0c55a051568496c93ab629b4350e95606d6bd54b5ca65ad512d60316ac14b52a85a3532d428166d5cb1ea657e512b425959018ab20a5a5092d2070aac24 9 511 3 7 9 511 21 2097151
def cc_30_46 : Nat → List (Nat × Nat) := unpackCursorV4 0xb005802c015c1a6252067873c09a14816383103860c2060830017e0bf01e84ec2740ba01d00e41720390198c98d0d00600204004 0x5624a15ba3abba8daee03abb60dae282cb9e4f2ec84419a0f09e81c1700509e12c16e492eb84cbac1105c8242aa092ea134b940d0aa014b92092e68345a8092e283402e0d2e68285a80909e81c29a050aa824b900d2e503ab920dae382ab8c09ae281eb7204ae994aba451ae893aba04dae792eb7048ae703d86e0eae6036b960d6e2034278074a6015c02d7b0035abf4d5afcb52bead3afa34abded1af6342bc08fab4a3dbd056af3156bca52af1146bc24fab593dbc24baf0129b6e48ada92186c12957846bbe0faef03dbb40f0750391980d6ec032baa0c6e18302760745b015b4a0d0f5024b48512be134b800d0f4814 13 8191 6 63 10 1023 22 4194303
def cc_30_47 : Nat → List (Nat × Nat) := unpackCursorV4 0xb85c2e170a6d0673389c471f8f878bc1d2c56030148994c244e87031148a049128481201 0x2ff9ae5fe350bfa2b97f0172fd8285e712456a0697e04d15a0225f7038bec06978c510698902b702c86e040acc1100b81a5f3458be48a17c4132f80202b20341a6251790492f70145ed024ba8040550082f58a25ea13cba60617a4052f39285d2020bb80797440c15880e5e4240bc6470ac00d2ed8165d002000627973c0c00189e01623c 9 511 3 7 11 2047 23 8388607
def cc_30_48 : Nat → List (Nat × Nat) := unpackCursorV4 0xf41e07c0723e41c8390720d0ba0340680d01796f05c1b8158eb0560a0730a033e17c01f03004108000800000 0x30f034b305230e848c381130d14cc32512d492cc300630b814ade4e02993457411309838c240d3082440a6513071385720d2ca12cc180630581419a0f00b030b36572d7954ae0532c29440180605381401a0b31225ac4695b1124ac4291b1023ec3e8f6f0235acc8cb0d95ec2c56b0a956c2854b0894ec1e52b06946c1450b04936bc04d70412eacc4b61c84a5701189f02d1740949501dc0e0670301503404702034c0612301044 11 2047 5 31 10 1023 22 4194303
def cc_30_49 : Nat → List (Nat × Nat) := unpackCursorV4 0x8807e57e07c17067006a36a06a06a06a06056005e15a25815805805615604e44e04c115c1401400e30c1082042021001 0xc8293320244bce4931f828c7c09316834c5851069938bf04d15f844c780e31d8341a65231593457c0d31ba5cc6c952f2124c6a0a31a024c640d2fe944c62122f5124c5a092fc14cc584f31593457a0d06712cc9097b23a5ac8495b1ea52c7493b1ca4ac7091b19a42c108fab523dc6057b17952c5c52b15146c404eb0f939bc24dab5131bc249b049258741295e0461a00b714829c500947202121c0644b811c4c512cc124c4a052e095cc1c912b7924c204e15d834b74492db134 12 4095 5 31 10 1023 22 4194303
def cc_30_50 : Nat → List (Nat × Nat) := unpackCursorV4 0xfcbd9391720e41c0751ea0c4978af05e0b8351271ce09c138260cc080c2ec500a0140280500a000a00000000 0xcc64f331134cc24b330018cbe050299345841102f8381ae0d001944c9c0532ba4400649329818c9a05029936cae4d53c03a5820db2992c15c0501b024ca64eb291361a40e828836c9c1332682c0420701b024c9c4f72693ac984db259351a40e828836cb89372c24acda91b35a45cd457b3295acc855b2f152cba53b2e14dcb64fb0513acb44dab6132cb24bb2c12dcac4b21d84a5801189601dcaa06b2a019ca206328016c9e057250140400472335cc8ad42fe95cc8817321850 11 2047 5 31 10 1023 22 4194303
def cc_30_51 : Nat → List (Nat × Nat) := unpackCursorV4 0xb265806b83581aa0d406983307921c8063830c4801bf05d882f01600710380103080040020010008000100000000000000000000 0x344b4ed0ed0b08239af08c74314ad0851b4193ecf44f74112ed0048b3f83d40c0d589024622091880344120901b02406c0933e95ccf85533d94ccf44f187034cf20633c0142668f145a307d8091748245d009173934cea1733a0541de0d05f24cce20c173024052093389447d64d14583c0840d37bb4fde6d2f78b47dded0f7724fdce93b7124bdc291f6da43d9290b6423fd828fb2b23dd7e53f5d94bd6051f53943d4c4ff5293bd404df4d933d2e4bf4692dd164af45127cfc4973b923a5013e9184b9c611e6e043cec0ff3983bce40df380339580be5202d92a0ae1e02a7e209d868267d40956282453c08d2d01f49606d0281739c04f3714c5880d329018c980533614ccae4b325814cd25333412ccce06333014 13 8191 6 63 10 1023 22 4194303
def cc_30_52 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4a819c5f87c1e1745765c1705495054141501405009b2407210c401002208020044100401000400 0x3409245a2092ae82454e09340234d3e5734f154cf44f2bc13459e0d34e818d380501b02406c4934d24cd064d21f03862a0d34c828d3009342924d2a09104824d2c93b4a242d268fb4923dd0649b461254100b74882ad2009b47825d1c093461346280d34192c87a0a189824d0a49344024d0a90340944 10 1023 4 15 10 1023 22 4194303
def cc_30_53 : Nat → List (Nat × Nat) := unpackCursorV4 0xd4341d0304bc6d2b06c0a8aa0a4681a02717a5d1705c06c5a16819160517350b2284912047105801 0x6be024d0c469af44f35e09a2e30345c4049ad4d317081a2e003cd0a249adc0935a9202e014cd64049ae8d735c9a86b825cd6c4a1ad0933420926b305cd620a0b780916e81a2dc024d5a048b680d3550122da024d5e299ab85135609e6ab1345b2069aa40635400a610238cf4461a084d16c01a62b1345ae068b580d16a81a2b113c5a8049a9116351a285e324cd44099a84101698122d2024 10 1023 4 15 11 2047 23 8388607
def cc_30_54 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0f31c86a8a8291a428198a6098224882208820280200789e07810e388e0344d0340c13004810004 0x36aa4c8820a18c82406c0901b124db2d737024cdbe4a36f1248800e18c034dba0a36e024daa4936a124d0a49367024daa5336a13cda006366814da0491ec824d9c06366814db493b6ca4ddb08fb6ba3dd284b76b12ada649b69125da24925402dd9e0ab66026d960976502487e0e18b834d8e0d36202cd8c53b629420a64f86993dc204ab6192626607761015d8097344a4cd2890172024 10 1023 4 15 10 1023 22 4194303
def cc_30_55 : Nat → List (Nat × Nat) := unpackCursorV4 0xca0e407086dab6a0b405982bc45e02e056829c64e0240d1827853619b00d806813401904c8034c1808a084822010628108080001 0x18a60d814417a2481541105f81272645ee468b5c8915b90a2971f35ee366a5bf8d3b2c9a6f1a24dc724937bc9178a920f1223de2246bc3457b840ad703156e042a5bfc53b2e8a6eff13ed90275bf84e76089c66d132cd62638a84bb108955e2126b76245bf4134780248d4045df80832ac0f62181d3200367e006abfc0d09f80e90f01917802a2640457e8222fe0245fa269be89137c8246f80445f8049bd80917d0926ed35cdca479bac8d17c81a6f5028de8049bc0d037912e2f80245ee069bc1153761ae6c5238dca460bd80d36c92844202863e048be80937501e6e534edb269bbb492776120eeb239d8a463b005375a0a2e8913ddd226afbc0f77401ab1e034d0a248f640901b012036124dcc499b948f18e01a6e4028dc6049b689718d81231a024 13 8191 6 63 11 2047 23 8388607
def cc_30_56 : Nat → List (Nat × Nat) := unpackCursorV4 0xb85c2e15ba55229148a447a3118853e9f0f174b1580b958aa50a79389c0d245190a44204 0xe3c8d38e938e380d2fc1346141138ca5ce30952c2a44bc84938b828e2c0938a138e260d2c2b40c205217f0245fa4d388348df491387848e1c11184824e180937b0245f40938593cdd64d183834e140638481460c0d182834e0a09383b50e0cd037925ce0894182024d8a4e18183406c0901b12400693181034e020a380024 9 511 3 7 10 1023 22 4194303
def cc_30_57 : Nat → List (Nat × Nat) := unpackCursorV4 0xb405a02b8730b9804a0a4832018a1c5022811408a04015f82fc07623b01c84e016c10da460230012189004801440a0020c100002 0xe7c95362a44e7a5136d24edca90b2ba3e1a68f73d12dd184954582d4ee0a9918267e609591024c2091307144d880d2e6834d865139c03ce6e0c39a95ce68552c0944e66063990142644d099a44e605739795425c51361144e5604022034e5649029044edad3fb534bed2d1fb1343ec293fb024beb291fa9243e9e8ffa723be9a8dfa4233e8853fa014be7e51f9e143d904df9d936d824d79d12fe724af9b127e6248e9584fa4a12e730479ba10e5683f92c0ee2203a7e40dd908365400cd2e82f4980ad058273a008f9701fe5a06f96017e5404c1e834e50123938446180d390344e204d392838e480d383154e0e4d185844e40d2362940 13 8191 6 63 10 1023 22 4194303
def cc_30_58 : Nat → List (Nat × Nat) := unpackCursorV4 0x88442211088399c0e070381c0e05b2c15285401c8e070381c09a48208e44620100801601 0xebed73af350eba573ae150eb6173ad050eb0933aba44eac4a3aa924ea80a3a98244120d33d144cf64d192844ea20e3a8034d184d192034e98973a5a54d34493a5028e92093a3834d8e09363134e8c123a2844e86513a1018e820539f140 9 511 3 7 10 1023 22 4194303
def cc_30_59 : Nat → List (Nat × Nat) := unpackCursorV4 0xa20cd12681340941ca024051c18a144061830817c23b0dd02dc327211088804401c18d04602300180090c4802010040000000000 0x363812661148d8c269dfc123bf022720144ef8031dec053340a8779140d8a48995c4e19581a56f128d8806805c0d3618a2594130ee8079dcc0c06989602101815c0280880b361122060120136041e2497bc312d785256f084a5e0493bc0126ec8246dfc48bb049132c12162e23ec444757948dade11977d15eef42b5de055bbb8a9776146dfc28bdd44fb0789d772136b04265dc44bb2c096c4504a65408c5000b4880148c00251340424bc077b800cf6f0150a8023b684d19481a6e0134ed8071dac0d3b41a0766234ecc689a144d19401a3d9034ed08a9d9c8e3b291a6e5144dcc268c9c113b201c763034 13 8191 6 63 11 2047 23 8388607
def cc_30_60 : Nat → List (Nat × Nat) := unpackCursorV4 0xb00521a8833449614a064831838813e19d86ec07603b01d02e8074032208443c11e00d0868034012209003061800c0030c084001 0xf42471e808d38389a330044f3e071e780d10481a570344cf4289e3c113ce01a68c134f1c0695c09319681a70113458408835c0d1fa8a202304cf06275c044d82c81e8d203a0a206cfd40d5611a205f23ce00049e44493c91a77903421a44741448dbc789ef8e135f04075c000dbd622f7a9452f506bde94d6bd11ab79d352ee269d970d37cd926f9a245bea47be648e7cc11ae33231f02295e005277f8a365c141dfe26ddd84d79d89a4ae04d88c094ccc119fa022b2c0441ac07be5c0ebcb01cf95038f2806de4c0d7c681a0ec031e8e069e2c123c5022743144cc2249e20063c380a779254e7a2899a04933709a783038f0406995c913360a203d034 13 8191 6 63 11 2047 23 8388607
def cc_30_61 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a28818808807e578378078078076170368468068062360160029c2421e31c11060e10e00e0083080061022020001000 0x1c81206f822003154cd027014c4d19f0227bc038f7606814c5139e89c33d034f6c0696a44c3db81e7b5030cd2299c805103580c0b5014f6448800c493d881206c02cf7a4bbec096be092b7bf255f08495c0891b1791f5bd232f7c2bdef4577dd0a777714af7228d97850bdc09f61413af6826d6544cbd98977b012d88e094cf0118a08168c102526a03bebc067d700a861011db4269e480d3d21a2685134f22068f640d3d1a2a669344f56469b94513c80227aa034664069c404d3d381c7a6034f484699a4d43d19a0331034 12 4095 5 31 11 2047 23 8388607
def cc_30_62 : Nat → List (Nat × Nat) := unpackCursorV4 0xd826c03601a04ca1e40720168a6d2330d980c815832c01600b005802c0130c9804a0a501202882420a00500009e0400104080001 0xf10275c284da2581d7df036fba099f70113d881606b01c0e624044c0a04f810071038fb229dec450bc389d709136c4a2557a449bec01d3450362260334d4047fc92f7f825df8c4abec094bc3125708246c484757a08dbfb8ab7c6155fe829dfcc537f78a677a14afdc28dfb4517f38a2665142fcc27d8584ebf289b5aa132fc825dec04b6248253420462240522780849b80efe101afc0033f78063ed80b7da015fae0281a8044698a06f2134682069c140d3820a20d3138e0e268d00113ea01c7d3034b5e4a9f40933e79225e7124f9c051f34092d7a287c90240066b9f200e0018ae0e0154f8c8bdecd177ea9aefa5359e446abf48d47e892ee47259bf44abf30947e5926fca245f8e2bdef8577e38a77c6149f82285efc507c289d703136c4625579849be282e8f90591b40abf101462401d33f036222032270047e10ae7c015c 13 8191 6 63 11 2047 23 8388607
def cc_30_63 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc05819b44d41641ae11682b405a02c0528e88344022010827442c39210882401200100078214a0808400200100080010c080001 0x80023d3482357ff14d7fe14578a02a70e0267e445e7bd45d72634d81634981534579d34181425d81225560124d81124981024563d2417f915a7f81597c71567bd1517c71467f714578913a70d13663012e5be1220de04d80e04a80b0498030488020468010457fd0440f704144e03a34703614201d0c301502e0247ec1347fb0340710147c21447eb1347fa0487d90147c015470c03470b14466113805313444d0483440447f60387f50347201447e30187dd01470c0247f213a70b1367f103a7f00360531447431386eb13444b04834504444c03834303466914c7b212c7e20187dc01402e0247ec0382fa0247eb14e7b21427ea13a6eb13662612a5eb1267e903a7e80361140190a00115981287e314c7e21440b50146f6024 13 8191 6 63 11 2047 24 16777215
def cc_30_64 : Nat → List (Nat × Nat) := unpackCursorV4 0xc406107081840b243399980cc05e22b11484a404e12605282901421a100f846853209708a84540280940070c04d0008000000000 0x81e23481f34e81d34281c23d81b2350d213a05113674903a67803686345e86145283f34d83c34a85f34685d34585c25e85b25d85a25c85425a85125685025584a25484225284124e83f24d83e23e83c23d74814a67714663312d83912a83812983712883412683312582d12456c12145104a34a04625e02d82802a82702982602882102682002581a02416c0210d31387101348180388170340d31586fa13445005834805459b4547ff0548131507fe04459b25c5fd15c7c90347c81440df04480f03414401c0c501414312c0c412480d04c80c0440c602403d0347470282fe02414401c4f90148070347fb03a7c903680602a80502663201e5c00127fa14a7c814678b13a70f13663112e5bf12280a03d45003a80903680803580403414301d4f801507234c 13 8191 6 63 11 2047 24 16777215
def cc_30_65 : Nat → List (Nat × Nat) := unpackCursorV4 0xa42909ca709c225881e4781e061980601805c5705c0f83c0f03c0f0294a019060180601800600000 0x41ea540034690769720e92a2f212482a05104609034c9d0299364530746980da0d8ae41a95482f298ade4b20a40c411014831469064d3a0c1a1417a3d82e46a1a64e814c9b22903a34b06d0589720ad2a4151288292483bc091d289d33c9360d20740a20da094ae41215481c2982da4b208c0c411014 10 1023 4 15 10 1023 23 8388607
def cc_30_66 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4354d4305b12c0b02c0b02c09d6709863371dc0701b16c1b04691044110441104411029c4610004 0x425a5485e49905c49206c1242ca5483b25106c4920b01441282474c274cfa4d91541d1a80368594a90b04a215c9242b02885504909c8d214da8427b4c8526810929721012641ea3c83a25106a4920ac1441202484e46909ed3a135a142023d83d4750988da12d1aba593a67c26c8a80e8d3c1b424a5c84849908e8f2118944229248440510860919e8a22ca1385f826869a1106501c10b8348404a80069120bc9240e024 10 1023 4 15 10 1023 23 8388607
def cc_30_67 : Nat → List (Nat × Nat) := unpackCursorV4 0xa60520690144192449024812408c1c6022050828014001e08e43700b705b80dc0681b305980cc06018e887002840e18214100002 0x35b03468803487534487223468714487e13887d13435a04487c03887b03487934c87813487703487535087124468613435903468513435803487235087124468412435702400324c68313435603400324c35203458514486c01886b01467f13418704486802c86702488645e88545a87f45687a45287635a87435686e34e83e34d87325a87025686f24e84124d86f23e86e23985f23285d23186d14d60f1495ef14586a14179a13d74d13a68a13671113567e13486904d2310492100458660414b103d45603a35d0363f803535103484f25486424483212481f02484e24483112481e02486234485225485324483012481d02484c25486024c 13 8191 6 63 11 2047 24 16777215
def cc_30_68 : Nat → List (Nat × Nat) := unpackCursorV4 0xf03d87b0760ec1d83b06c5d81b03606c0c4b78a93520a41406614c0981286310fc144280500a014028050005 0x85e24484724888435c89b15c89a15089905c89805087524489612889512489402889302468c13435f03484925c85925456f1285e412416d0281de02401703488e02c88d02001913488a12c8891208a645e8a44528a335a8a035689f34e89e34d86e34583c34289d25e89c25a89725689225289124686e24589023e83c23d74e14a68b14663912d88f12988c12558212145704a35e04626402d88b02988802518402168913435c03488435c88315c88215088105c880050 11 2047 5 31 11 2047 24 16777215
def cc_30_69 : Nat → List (Nat × Nat) := unpackCursorV4 0xe22f103881c01e006f0740f8c5c215b1ab0b5419c3ce026832058c14019f82f42702b70580e2280c106002040c10600300084001 0x85334c8c21388c11348c00388bf0343680346950348722346941448bc1388bb1343670448ba0388b903467a1445f81343640448b10388ac03471424457014c58d13d0d313a05313671413545a03a36c03667a34459423c3630448b00288ab0243620440d323a0532364b303d45903a36b0363fb0353610342b50346911448b11388b013434d0442170343fa14417004c75113a69913618d03d0d203a0510363fa0352090342092342b513434d34419423c6900448ac0288ab02468f1440d223a05123679c03d75003a69803671303568e0348c545a8c44568c335e8be35a8bd3568b835289034e83f34d89f24a89e24986f24683f24186f23689123579b14d74f14a69714671214568d1445f513d8b713a8b61398b51388b41368b31358b213460a1314b204d45804a36a0463f904536004421603d8af03a8ae0398ad0388aa0368a90358a803422b0318a13548842448a53448792448472348a23508a134c860234 13 8191 6 63 11 2047 24 16777215
def cc_30_70 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e047023810468204102081040782bc01d82dc46e03701b80dc06233101880c406202b183c81c00e0040c1820030000000000000 0x11bc93637522c6e13a6ae26c8bc0e8dec1b46d24c8d94891b04a235c920f30246aa048ea84e9aa49b22e83a8d406d198572348a646894419a2591a006233c0a46624d8cb48b1944e8e049b3a983a6a806d206d763a5ad483b569056ab20897a40d2ec7f24e8fd49b1ee9322492547b2468f548b1d891210921475a3e8e947aea4529a9ca331e92d8e62551ca4a638c944701268df24b1b649165490a2d84a37a08c4d00b63581546a8298d305119c09a33412c64824199043090d1231c9a4630348646b9090d21a589a1b4834 13 8191 6 63 10 1023 23 8388607
def cc_30_71 : Nat → List (Nat × Nat) := unpackCursorV4 0xda315c4301c0300bc6b48e1c7701c0701c06c5b06c1a14a12048102401002d4b0284641806001800 0x1d60a43561449022712024d1184241bf8449000711fe0d21d5224741288e22491b40a23481247c8248f90491f84ea3ec9b47d03a8f806ceac521ab8a23ab9386ab2688ba120e042223003837e0691e89721212647523c8e72511c2492364144688248ee0491dc0923d126c7524a8f348d1e49163c49d4781368ef0751da0da3a922001a348e84991ce91179c9246c0288d00486fa091d589d47213645f0746f80da378ae47114c8e1288b304b235c0c467814 10 1023 4 15 10 1023 23 8388607
def cc_30_72 : Nat → List (Nat × Nat) := unpackCursorV4 0xba05816b055419e34f027813c09e04a165012808c246023011808c04115f84f817030cb060028214006103000840400104080001 0x91f35c91e3505fd15c91605c90e05081325c5af15438502481314d5a214575c13a91b13646503a3840361b045c91925c91825091705c91605038d24d91324575b02a6b302691135c91035090f15c90e15021c05c54615c1b60546b202475a13a6b113654604d1a704546303a90b03692645e8eb45d94135e94035d93a35c8be35987f35593935293435192b35092934d92834592725e90425d92724e9262499072429052418a023a87023692315e92215d92015c6161595fa15591d15291c15191a15081214d7ca14575913a6b013691505e91405d91205c23905921b05590d05290c05190a05054504d4e904546203a38303690825c8f323490625c8f22448dd1248cb0240032548f42448de1248cc0243800346ad034 13 8191 6 63 11 2047 24 16777215
def cc_30_73 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0380dc770cd2e5b82d1b42c1831d3741d06c9b06c1b064918440d42c8a124490240451004001000 0x93d03c93f13e93e13293c03e93b03288435c92415c91e15091805c91005038a0346b703492a45c8593548a224887223475e1486b614493813893713446704838904493603893503484e24493112492e02493112492d02492e12492d02492a34d84d3458a223a93323693213a93013692f03a92c03692a3508a12386b413438703485945087123400335c00325c5a945c92525c92425091705c90f0506ba24d92124546602a386026 10 1023 4 15 11 2047 24 16777215
def cc_30_74 : Nat → List (Nat × Nat) := unpackCursorV4 0xd40d40d40d40d40ca5ca08fe8c18a17e67e07c17c07a16c76825c65c05c05c05a15625605605605415021da125028001 0x19f05c95d04c95c04495b02c95a02494d45e90345d96b35d96a35588634d9653499643458b834195625a95525992725690325192724695424581415d7cb15560114d95f14995e14561414176113a6bf13654705d4ea05522204d95904995804523704146a03a39203690824490625488435c8533505fd15c5a915021c05c1b00503910346be0348472386bd1449531389521343900449510389500346bc13438f03484824c8752445981285e712419a0281e602494a03494b02c94902094513494612c94412095635e95535d9263558e93528a334a87334695425692625594f24e89c24a94e24685424294d23e8e923d76014a6bb14664712d94c1299481255aa12146904a38e04627202d9470299430251b102185335c92515c91f15091905c9110506ba14c75c14075f1386b813438d04c46304046803838b03493d03c 12 4095 5 31 11 2047 24 16777215
def cc_30_75 : Nat → List (Nat × Nat) := unpackCursorV4 0xde1681f383807c005e0af01741ac3d40a70d3419614a06405047800b91c6d82831400a0050028014005142801400a00500280005 0x6851343a00346e534466123c97f12897e12439f04497702897002439e0440d323a0532364c103d46c03a3af03640403539d0346d013435803430603497a2389792346cf1449781389771343b80443dd03440314429704c76413a6dd13651503d0d203a0510364030356ce0343581346cd0343d90343d92343061343b834428d23c9731289721246cc0449710289700246cb1440d223a0512367aa03d76303a6dc03671c0356ca03499545d99145a99945699745599635e99535d99434e99134d8a42498612418b823d99023a98f23998e23898d23698c2359852348422317a914d76214a6db14671b1456c914479d13d98213a98113998013897d13697c13597b13465e1314c004d46b04a3ae04640204539c0444b403d97603a97503997403896f03696e03596d03428c0318494546c013439303484935c96913896813496703896603459b15c96314c962144961018960014 13 8191 6 63 11 2047 24 16777215
def cc_30_76 : Nat → List (Nat × Nat) := unpackCursorV4 0xea0e62e60afcae0aa2aa0a249e29648e48c18a18247477406c45a95054c24c04c04824804422502402021270e2026001 0x99f15899e1549aa45e99445d9ab35e99635d9ab34e9aa3499993429973419a925d89c25987f2559a425196a24d9282458c423d8742359a115d77a1597221559a015176913a6e113699d05d48305940905599c05147203a3b403699a35c98723499835c9862347681484710486da1343ad03400335498b2346d91443ac0446681387101342940383e903498a1249891240033449882349931449920448722346d614498413897f1343a904497a03897303476713a6df13647003a3b203698b25c98824c84723c6d314498312897e1243a60449790289720248533408a52488622406d21443a50446d51343a803498a13498903476613846f03898b34d98834a9873469863458a52399332317ab13d76513a6de13671e1356d11344c203d46e03a3b10364050353a40346851343a30349842389832346e51447071343a204497803897103471d24466914c7f213d0d313a05313671d13546d03a3b00363a1034 12 4095 5 31 11 2047 24 16777215
def cc_30_77 : Nat → List (Nat × Nat) := unpackCursorV4 0xa21d10268924492049020910408203e0df00e847403a01b08d806c02e206442c11408a005002801400a0020c0c10600108080001 0x7101349b70389b20340d313a05313647503a3b703699324c66823c9b60289b10249b934e9933420d323a0532368c713d87813547403a3b60369b71389b61343e903476c13a6e41360d203a05103699224c29423c9b20289b10249ae34e9923420d223a0512368c613d87713576b03a6e30369c445e9c345d9aa4559914529c23569aa3559c134e99134d8c524d8762458be23d9c02399bf23585423176a14a6e21467a513d9be13a9bd1399bc1389bb1369ba1359b813466513147304a3b50464bc03d9b503a9b40399b30389b00369af0359ad03429303100335c00335c8592548752449a81289a71249a60289a502403d0349a30589a2054049134 13 8191 6 63 11 2047 24 16777215
def cc_30_78 : Nat → List (Nat × Nat) := unpackCursorV4 0x10017e0bf01f02f806e3b701b80d03660b301980c035e08d885062411200120002000 0x84925c3bd0246ea02488434c9d214c9d11406e91349d004c9cf0403bc0347201449cd0189cc0143bb0344070449c902c9c80246e81349c145e99545d9c435a9c33599ab3569953519ab3469c234596b25d92925588624d9d32499ce2458922418a623986323172614d9cb1499ca1457771417ac13d76d13a6ee13671f1356e713440d04d9c70499c60454800414c303d47603a3c10364060353ba03499a3449b91349ae0349983548472388722346e51446611387071343b804428d0383dd03484824c 13 8191 6 63 11 2047 24 16777215
def cur_30 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_30_78 (Nat.sub p 2496)) (cc_30_77 (Nat.sub p 2464)) (Nat.blt p 2496)) (cc_30_76 (Nat.sub p 2432)) (Nat.blt p 2464)) (cc_30_75 (Nat.sub p 2400)) (Nat.blt p 2432)) (cc_30_74 (Nat.sub p 2368)) (Nat.blt p 2400)) (cc_30_73 (Nat.sub p 2336)) (Nat.blt p 2368)) (cc_30_72 (Nat.sub p 2304)) (Nat.blt p 2336)) (cc_30_71 (Nat.sub p 2272)) (Nat.blt p 2304)) (cc_30_70 (Nat.sub p 2240)) (Nat.blt p 2272)) (cc_30_69 (Nat.sub p 2208)) (Nat.blt p 2240)) (cc_30_68 (Nat.sub p 2176)) (Nat.blt p 2208)) (cc_30_67 (Nat.sub p 2144)) (Nat.blt p 2176)) (cc_30_66 (Nat.sub p 2112)) (Nat.blt p 2144)) (cc_30_65 (Nat.sub p 2080)) (Nat.blt p 2112)) (cc_30_64 (Nat.sub p 2048)) (Nat.blt p 2080)) (cc_30_63 (Nat.sub p 2016)) (Nat.blt p 2048)) (cc_30_62 (Nat.sub p 1984)) (Nat.blt p 2016)) (cc_30_61 (Nat.sub p 1952)) (Nat.blt p 1984)) (cc_30_60 (Nat.sub p 1920)) (Nat.blt p 1952)) (cc_30_59 (Nat.sub p 1888)) (Nat.blt p 1920)) (cc_30_58 (Nat.sub p 1856)) (Nat.blt p 1888)) (cc_30_57 (Nat.sub p 1824)) (Nat.blt p 1856)) (cc_30_56 (Nat.sub p 1792)) (Nat.blt p 1824)) (cc_30_55 (Nat.sub p 1760)) (Nat.blt p 1792)) (cc_30_54 (Nat.sub p 1728)) (Nat.blt p 1760)) (cc_30_53 (Nat.sub p 1696)) (Nat.blt p 1728)) (cc_30_52 (Nat.sub p 1664)) (Nat.blt p 1696)) (cc_30_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_30_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_30_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_30_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_30_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_30_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_30_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_30_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_30_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_30_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_30_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_30_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_30_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_30_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_30_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_30_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_30_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_30_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_30_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_30_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_30_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_30_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_30_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_30_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_30_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_30_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_30_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_30_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_30_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_30_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_30_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_30_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_30_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_30_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_30_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_30_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_30_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_30_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_30_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_30_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_30_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_30_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_30_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_30_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_30_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_30_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_30_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_30_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_30_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_30_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_30_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_30_0 p) (Nat.blt p 32)
def f_30 : Nat → Nat × Nat := unpackForestF 0x9c649339e53273ca04e784c9cf08138c9167300c4e60149c629338c516720164e40249c609338c114005a7cd6c5e9ad8bb35ad5a6b5a74d6a399ad46b35a4ea6b49ccd69389ad26d35a4d66e5a74d69349b627136c4d26b41d4d68399ad0713620a26c4124d68369ad06b35cd3a6b41a000b4b99c69d338d266712ecd29289a524934a0a2694124ce2519a20b1344152670aecce15199e2b133c5526702ecce05100168f334d725b62b4cc35c96d8ab2dad7a5b5aecb6b4e9922893241125b5a6cb6a3a96d4732da8e25b51b4b6a3598669b3124d26241a4c334a98668d30cd165b51a4c1a389834692da4ea5b49ccb693897e2512fc4925b49b4b693596d2692ee8e25dd1a4bb9389772692da0ea5b41ccb68389702512e04925c0144b802496d06d2da0d65b41a000b439586bb2b0d565989c4b31349660712cc0d2561a4cac3459602992c05125800c4b00149582932b0516568264ad04495a0592b409256024cac04500149f286d7a50daeca1a569502712a04d25401c4a803494349d28691a50d1f4a19299490592940d2524104a19259430532884b25149a4a212094304a00292e429af48535d93b27d2764ca4f41e49d83e93b065214d72429a949a93893526926a0e24d41a48535192c46d2584ea4c49249613692c07525a4924b41249603690a6a1254d42429a6c8534590a49d2149264912e49225090a2bd21457648522c8515c91e6b923cd42428a948515191b26d2145424592e48b2509160b922c1424282f48505d91348b214172439ae48735090e2b921c5424282948505190b06d21414000523c8425c8c96ad20c972325aac64a5e8c94bb1fe4e23fc9a47f8388ff06919293a32526c7c13a8f826d1f00ea3e41247c0368c949919291a32522c76a4d8ed48d1da9163b49d4769368ed0751dc0923b41b464a448c947d1d49123251ec73a4c8e74891924aa32494c721368c92511c2532384a24649268c924b1b893637122c6e13a8c92491ae93235d2246b9288d72491920aa32414c6a0368c905119e53233ca24678188cf02919209a32412c6524d8ca48b1944ea32412000a438c626918c0d22a22d4544568a86bd17e4e22fc9a45f8388bf069150d6a2a1ab45c9388b92691720e22e41a4543528a82751504e62a09c4541368a826b1504d22c09c4581348a80751500e62a01c4558288ab0491500da2a01ac5403400147f11117a295a24444528886b5142d42285a644435688869d110d362212f44425a8982b91305422602e44c0508884ad1264a224c9244982889304911094a2212344423e88825311a0b2234104441258880531124b2224904440250014770cd17a19a2d44035c8802b91005422002e4400508668ad0f64e21ec9a43d83887b0690cd14a1dda643b9348770690ccd6a1d5a84333568664b50e2d421c52243325686647d0cc8e6198a6c3581886b0290cc50619826c3382c8670490cc1040051bc3224481a8bd0c4d1206a2943024c81a68d0bc932069a2c0d25e81a4bb0349721552a42a9288552490aa0a21541240d25a8526a10a4d020692b40d25584b69d09c8d212da1425a3684b46b03495210d2e421a4c8434790864a210c9242182884304903494a0692742025481a49b0348fa0f52a40d23d83a4b90749520689540d12981a25106a5720d4aa40d12681a24b05cd3a0c51a41734282e47b05c8d606892414a5c8294a90524a20a49240d02a81a0530340a2088ae4111548220310440520681340d02581b69d03c8d206da140da3d81b46b03409000519c0b838817068ffad25ff5a2bfea5d8132a0ffa955ff524bfea4580f068ffa12a030264060447fd0930080f60101b40203580706900a0aa014134020347fd090ffa119ff422bff23d7fe29affc515ff42200094f7fb068ff4121f5d2f3eba5d7d72acfea0e1fd41a3eb94e7d729afe04e9fc01d3f80367d7298fae519f5ca2bf60387e829cfd04e9fa01d3f40367d7288fae4f9f5c9b3eb92e7e2298fc4511f5c0d3eb8197df06cfae061f70263ee0447d702cfae055f60a73ec03a7d702800252df11aebe98387d3068f88d45f112ebe6a4c7cd488f9a0a1f34123e22517c449af88915f24123e40387c429cf88525f102ebe205100128ef84571eb92b3e015c7ae4aaf5c579eb8aebdd8387bb068f5c539eb8a33d713e7b5078f6c0d1ed4183d71367ae25cf62911ec4123d712d7ae032f5c054004a1bc6c5e7aa468f540d1e36293c6b5e7a6070f4c0d1e35ad3d22347a3680f1ad59e791c3cf23479e070f3c0d1e35a93ce03478d49af1a915e351cbc6a3578d074f1a0e5e341c3c683678d06af1cd39e44923c734278e27af1c4d5e341a00093f78a090f14111dbd2f3c3818787028ede969dbd2b3b7a52782070f040d1dbd273b7a4d77e090efc111dbcaf3bd81877b028ede569de4a03b795676f2a4ede519dbc9f3b983c773060ede4d9dbc973b781976f02a0024edca9a7bb583876b068e54d2dca9a3bb1c54763470eccd11d8d1a3b1838763068e54d0dca927b9524b75a6b8eb4d41d68ae3ad15075a0b8eb4141ca923ba9a4c753488ea64a1d4c923a9828753048e5490dd401c3a803472a47ee548edca91bba4a5c7494a8e920a1d2412395233747068e8a121d142239514f741288e82061d040a39514b72a28ee7a951cf4a239514372a26ce544bdca895b9b83c737060e5449dcc8ae399154732030e64051ca891b9795c72f2a8e5407dca80db9501772b248e5404c0049d393848727088df9179c901c3920346fc8b4df9159bf2293903486fc6bce388d1c709c38e0346fc6a4df8935c592e38b254716050e2c091bf120b89938713068df88f5bf11ab8734870e090e1c111bf0af386024709278e12061c240a37e15a7046a0e08d01c14123822506fc2acdf8549c00143800246fc27cdf84e5bf026b7e04100126edf0911be02437c04467069edec091bd01437a024670696de49719c1a3b78454670686ce093dba124b742416e8472dd40f1ba09ab7403567049cdc6931b8d1e3718286e3048ce092d9c123b6e24c6dc250db8491b701436e024670486d94939b2926b6523e6ca47ad944a9b50a636a13c6ca24cd94495b28923681246ca054d9a061b340a3650266ca04ad940919c12133823f6c7068d84539b08a136202c6c224cd840559c11f36025c67029ed7c091af09e35e134670296d62d71ac5a8358a5c6b7048d62941ad520358a4c6b10b8d64091ac4283381476a8298d50511ab41235413c6a8268d54091aa00c354014670286ce04fd9c09db50c586a18a0d42131a842033813769c2b8d38551a700c34e014670266d30931a601434c02467025ed1c939a541234724268e47cd1c8f5a381534702668e04ad1c0919c096b46134670256ce049d9fda734402467f684cfe529a152033f94667f27ccfe4b9a04a233f92267f07ace04959e0ae33c154678298cf04f19e00c33c014670246ce00fd9d02e33a054670076ce00dd9c4a233803300126ccdc5319292333614c64a48ac94579998a633312c666030ccc051928ad32515665f278cbe4d197c9632f81865f028c94549928a732514d64a27cc944d99289732512d65726ac944b19280d325019652274ca44d99280c32501664a02ac964f592c9d32593664b26ac9405000499b1425e6284b4c86d7190da832185c6430a0c509598f92631f24463e050c7c0918a12931d83863b068c509398a1253142466344b8c689518d01431a024628484c640d18c42431415e6282a4c505298b41231593c62b268c505198a014b1402500125ec4a5118940a30325a6064acc0c9298192330323e60647ac3c0d18702430e0446062bcc2e53185ca230b818617028c0c569818ab303152612070c240d1818a7308244606294c1c4e1818a330581860b028c0c5098189b30312e606032c0c05400495b02034602090c0411170daf2e1b5a5fb6b8bf6d417ecae2fd85c5fb0a0b86d5970da92fb1345f6070bec0d170da72e1b4a5f08b0be11417c0262f80405c368cbda0a17b4122e1b425e9288bd24f17a40a2e195a5e74a0b8655970ca52f1a405e3470b8651970c972e19295c307cb860f576d1b2ed83a5db06cb860f1764222e18325d6098bac11170c18aea1345c4294b885197109d2e21365c425cb880f5734142e20365c406ab8a0e97141b2e40345c5054b8a0997140f2e20345c306000249d6fca22e00345bf090a9a979535292a6a4a54d48cb704f16e41a2dc03054d46cb6c4f15351aaa695e54d2bab624e96c49b2a695c5ab2a8b565316aca22d58185ab028a9a5696a0a82d414054d2aca9a555694122d203859d29cb3a5096749d2ce93659f048b3c081674932a69545962b8b2c531658a22cb12c596030b2c051534a92c9138592070b240d1534a72c795c58f2a8a9a5356249d2c4936589074b140916241b2a694c5832b8b0655160ca22c1818583028a9a5296049c2a694657e2b8afc551534a2abe03857429cae85095d09d2ba136577040ae84995d01d2ba03654d288ada5715b4aa2b694c56d258ada0615b40a2a694254d27ca9a4f5534972b3954567288a9a4b5588ae2b1154562298ac45115340d2a681955c274ab84d9574122ae03654d030aae17155c2a2ab84c557088a9a0595340aaa714e54e284a9c4e95389b2a712a54e24ca9c0e95340a00092354a270a944d14a1a4a943455284baa8c1414a12aa9424952848aa844d14a0a529f94c53f288a505254d49ea9a93653526aa740d14e01529c026535268a6c0d14d40b29414852828ca505154bd26a9793d52f26aa505114b0a4296144528274a52d214a5a229413600109ea4c0913d92529204c4f648ca444d1484a427b15e4f62ba9ec159468a428d14451a270a344d13d82727b04d515274a2a4d94541d27b04c512270a244d13d82327b04550b274a164d94341c28584e50b0749ec1113d81f27b0364f605ca0a1314142227b02d502274a044d93d81627b0264fe0989fc1113d812a7c13a4f826c9f01393e41a27c0124f60489ec07800425a6fb5d4f22709e44d137da8a6fa5d4ec4989d89113b0942761244df4a29be93537d22a6f95d4df2a29be4e93912e2722504df26c9c40913841c26f84e4df09200211d31525262a464db0b898a5593642e2629554c50bc98a17534ca22699384d326898a1393449a2628464c507c9984f13349a2661304c506c98a0b93141326281e4c628898c4913140e8008434988bc9828d13049a24c4524986bc97a4e12f49a24c35a4bb468974d01261ab25aa384b546896a4e12d49a24c3524b326893093526122a4c23949846a930535260a524c14649828a94a9392a492252a424a547c94a8f529492a4c1444982749304e52849aa4c13849826c9304d52652724e1244994849324b526492a4c13400107e8f09291e1232499484932888f0579240162480244782b48f05591e0a924593848b2688f05391e0a6a439484872888f0179210162420244780b49041011e02b23c05247808c8f00f91f09e23e13047806c8f00b91e01323c01e001076822d3d1d09c23a134411696822d1d1b22a23623846f6888d88d11b09c23613441168682293d04525a31b5c4636a08c657118ca823185c4630a082291d1712622e24445c2508b84911701422e0244114868b24e11649a208a3f4114768228dd1492e2292544522508a449104519a2784844f08882253d128a622514444a030894051044a5a089474112868224fd0449da0893a41126e87a9391049221ea4243d47c87a4b50f492a089364112668224bd04495a1b83c43706082249d0c0ae2181544302988605110c00c21801441124685c4d10b0a421614441109e8501110a01621402441109682211d090aa2120444110868220d904417a0882b41e27883c4c104413a0c85c4190a88320b10641220882341103e82a1710542a20881b41102e8244910440980083a40e29081c510f3e2f20593840b26879f168f3e2b1e7c5240769079ed7900d1a20193440307079ed48f3d269fea5c3fd4a87fa4a0ff4921e7a413fa2687f40e0f3d1e9e7a353cf29a79e504fd41c1e793d3f326879e4e8f3c9b1e79353eb49c7d6908fac969f583e3eb06479e4d0f99a41f30483e60887cc090f3c2f1f203c3df2687c4090f7c1e1ef81c3df02879e168f5da81ebb403db0487ae940f60a01ec1303d704879e158f549a1e78523d10687a20a0f44121e783e3cf0720020dcf2d221e58483cb088546d3cf24121e38283c7048546d2cf152e151b473c38a8546d0ca8d279dda493bb4827768e4ef41e1dd9353bb06a546938ed9261db23c3b605076c090a8d25951a473af49875e4a0ebc921d78283af04854690ce75271cea4d39d47c73a8f4e74951d394c3a727873a498e74929ce9243a324873a0a8e800c1d001439d04c73a094e7412151a422a347e7340d0e54271ca84239705872a098e540b151a3e3934b854653ce44121c793c38f26854652ce11ae1c23503844b8714090e11281c4240384498708170e14121c20502a328e6f6530deca21c002437b2786f64d0df4121bd81837b02854650ca8c9f95193b3748b06e9140dd0261ba0402a326e6de570dbcaa1b781836f0285464ccdad261b582836b0485464bcd85271b40243614846c28f8d851e9b082a36104c6c2094d841215192d35f2685464aca8c939a934e35b0486a4d08d48a51ac24035228c6a44f8d48971aa1443522446a40f4a8c929a595c34b2a8696530d2c9e1a581834b02854648cd21a41a43442a309e686130d0c221a183c34306854612cd012e1a02502a308e67a0f0cf41a1518432a307e672170ce42a15183b2a306e66c510a8c1999a24c2a305e65a938cc492196a4232d47c65a8f4cb49295182d32b0685460acc89271941243224846448f8c889699112532204c644090a8c1515182730e29c63a4f0c749618714a30e28c632060c640a18714230e27c61c4b8c380e98701930e02a61e130c3c2218783c30f05861c044a8c1318034e3006846004f4c002718402c30009460a900c15181800463000846000f8c00171800222a304a5fa4e0bf49a16323f2fa2585f4490b191d9632372f768858c8ccbd11c17a2342c627e5e24f0bc49a16313b2c626e5dc910b189997584c2eb08858c4bcba0261740442c625658c49cb189196303f2c60765be930b7d2016f94c2df28058c0dcb681e16d0342da0585b4090b181996302f2c60565a8d20b51a016a1302c604e5a0130b402216802c2c604658c07cb180d965b482cb68058c05cb1c261638442c707858c04ca8c121609342c10985820f0b040e1518232bd27857a4d0af41a15181f2b92685720f0ae41a15181b2b0490560900ad41215823c2b36805608d0ac4941580342a302e5484d0ab41215205c2ab048548150aa41a15204c2a7048548110a901e1520342a30260020d8a841213aa4a29f0984ea918a709a14e04c27528c5341309d4a293a85e2940985280b0a501214a01c2750b44ea158a341e14683428d05851a090a340e13a85228b2884ea1389d42693a83e27506c4ea0b89d4169420362750584ea0989d41293f03d27e06c4fc0d49d41213a81e27a0584f40909d40e93b13a27626c4ec0d49d40e00083324e4bc49c9689b9ae13735026e2b84dc5409392b134a4c2694884d24a09a4921272522662704cc4d09392712724a24e48c4be97097d2a12f92825f24849c908938a512d93c25b26849c518938949271252570684ac1209382f12705224e0944a409093c9e12793424f06849c11800417913a4a22748c4921109241211395a2272ac44e5289149a11394622727c44e4f49049a11f94823f28844e1788e82611d04423a05847409089c2d1138562270a44685108d09c11a13422709c46451089c2511793422f07044e1188b01611602422708444e0d889c1711382622703c0020ac8949a1119482232883a6d7874dad10e35c21c6a0438570870a810e05c1d36ac3a6d4885c9c10b9342170683a6d3874da5108c582118a0422530844a00e9b4620e25041c49074da110613c1d329440c9008241210323c20768040c8d074ca30e993e1d327a4024e88049b0e993c1ff2883a64c87f0a60fe1441d32623e24f47c49d0f89361f126a3ec0d07d0150fa0261f12683e40d07c40b0e99301ef2683d04c07b4100f40441e80783d40907a4100f40141d30b43c8940794120f20201d30ac3c04f07849a0f01301d30943b09007611c0ec0341db0503b00b0764120ec0201d308c3ac0d0754180e982e1d305200209c744120a324a1cf09828c9187349a0e59481cb08828c578518a90a314a1c707838c4d0518a30e21341c22603840f05189b0e003c14626a28c1785182e8dc13a1b826c3700e86e4120dc0361460b83641506c8260d90441b20583640905182d0d78501af08028c1585182a8d093a1a126c3540906a41c0d084e1a10843420e8694120d08361a3048344080684130a305419a0b8334130668220cd02c19a048334070518290ca1481942883284e06509a0ca03814609c3221706442a0a304d18b2743164d862c1d0c602418b06c28c1306142e0c285418508830a0b0614120a304a1812703024d06041c0a304617e0b82fc150518228ba13a17426c2f40e05d0270ba0421740742e80d85d4100ba0261460882da1705b42a0b684c16d0582da0905b40e0a304214607c28c0f4518170b285c1650a82ca130594220a302d15f2742be4d857c1d0b002415f06c28c0b0518130ac85c1590a82b2130564220a302514c2742984d8554120aa03814c09c2981085301d0a802414c06c2980985341a0a601214604828c07851c2a0a384414704828c074004118a203414309022c9784592908b24a11648c22c8e84f41a09e03011646c22c5784e0a609c1441162b422c558458a908b14e1304882644d04c0ae09815411629425c4e0458a308b14211627c22c4e84589b09295c1252a824a530494a208b1321220882440904582d08b0561160942384d04701e08e03411608c22c0f845c2a08b84411704822c0c80040f889a441132481c49683892b07124a0e248c1c48f842d2a085a4410b2481c48c84249a0841480e22bc1c4548388a50821340e228c1c44e84049a0801300e226c1c44b83889687105e0fa0981f41103882d0710560e20a41ec510388270789440f30681e21703c42a07104a0ee2681dc0e0388230710420e207c1c40e83881b07285c0e50a81ca130394220710320e204c1c40780040d86f9440df088144978370a606e1440a24b41449582892906b9340d7068144938289250512460d22581a40602892105123e0a247419a4f03341e0512360c82b8190550320a60641440a24641885203141a0620480a22bc1844b0288a905114a0bd28017a4e02f4200511460bb2581444e82dc9805c0340b70601444d82cca405a0340b30901441782c4160510520a20941565002ac9c0558400ab0681441182a41605103a0a526014c0d0294180510360a203c1440640040b84fa4409f2480049682742e00125609b2480049280092304c02400247c1289502512204a1240024641225102449200115a08f0b80045582349200114a08b2680045182241200113e0852a810a510214920011320830580044982041600112507f2680ea5281d4a303a93a07526c0ea4b81e0a203c1340752440ea0781d40e8011240702900e01201c41c0380140020bc0d61301ac2203582c06b0380041680082b0311240620980cc0501882203103c0630280c40d00082902f93805f0700041381749200104d0582740b04d81601d02c0360020980aa4901542200104a04e28809c4e01382202703804f05009c0500082302601c04b2480041141209a02401402529404a518110a202201402527404a4d80949701f94403f02804a4880f01a01e01402509404a1180e02201c01402507406c0900941b01282e0320880640500941101281602502a05c0900981d01303602b06804c0a80981301301e02706804c0480940a0010440210980420b00840e00104200207c03649006c2600e01401b0880040e80649a0099300170680260c00541200a0200130280040d80302e00605400c0980181100301600601c0020640040b80242200102d00203c0064900140a0018440030280040740040980001f 12 11
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 2516 bds_30 (dagTraceF m_30 s_30 7 f_30) (cur_30 0) s_30 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_0 : treeBlockF 0 32 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_1 : treeBlockF 32 64 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_2 : treeBlockF 64 96 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_3 : treeBlockF 96 128 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_4 : treeBlockF 128 160 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_5 : treeBlockF 160 192 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_6 : treeBlockF 192 224 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_7 : treeBlockF 224 256 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_8 : treeBlockF 256 288 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_9 : treeBlockF 288 320 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_10 : treeBlockF 320 352 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_11 : treeBlockF 352 384 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_12 : treeBlockF 384 416 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_13 : treeBlockF 416 448 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_14 : treeBlockF 448 480 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_15 : treeBlockF 480 512 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_16 : treeBlockF 512 544 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_17 : treeBlockF 544 576 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_18 : treeBlockF 576 608 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_19 : treeBlockF 608 640 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_20 : treeBlockF 640 672 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_21 : treeBlockF 672 704 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_22 : treeBlockF 704 736 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_23 : treeBlockF 736 768 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_24 : treeBlockF 768 800 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_25 : treeBlockF 800 832 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_26 : treeBlockF 832 864 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_27 : treeBlockF 864 896 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_28 : treeBlockF 896 928 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_29 : treeBlockF 928 960 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_30 : treeBlockF 960 992 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_39 : treeBlockF 1248 1280 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_40 : treeBlockF 1280 1312 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_41 : treeBlockF 1312 1344 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_42 : treeBlockF 1344 1376 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_43 : treeBlockF 1376 1408 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_44 : treeBlockF 1408 1440 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_45 : treeBlockF 1440 1472 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_46 : treeBlockF 1472 1504 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_47 : treeBlockF 1504 1536 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_48 : treeBlockF 1536 1568 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_49 : treeBlockF 1568 1600 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_50 : treeBlockF 1600 1632 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_51 : treeBlockF 1632 1664 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_52 : treeBlockF 1664 1696 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_53 : treeBlockF 1696 1728 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_54 : treeBlockF 1728 1760 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_55 : treeBlockF 1760 1792 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_56 : treeBlockF 1792 1824 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_57 : treeBlockF 1824 1856 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_58 : treeBlockF 1856 1888 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_59 : treeBlockF 1888 1920 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_60 : treeBlockF 1920 1952 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_61 : treeBlockF 1952 1984 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_62 : treeBlockF 1984 2016 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_63 : treeBlockF 2016 2048 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_64 : treeBlockF 2048 2080 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_65 : treeBlockF 2080 2112 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_66 : treeBlockF 2112 2144 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_67 : treeBlockF 2144 2176 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_68 : treeBlockF 2176 2208 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_69 : treeBlockF 2208 2240 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_70 : treeBlockF 2240 2272 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_71 : treeBlockF 2272 2304 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_72 : treeBlockF 2304 2336 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_73 : treeBlockF 2336 2368 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_74 : treeBlockF 2368 2400 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_75 : treeBlockF 2400 2432 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_76 : treeBlockF 2432 2464 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_77 : treeBlockF 2464 2496 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_78 : treeBlockF 2496 2516 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
theorem nj_30_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_30_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_30_1 h1 h2)
theorem nj_30_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_1 (fun _ h1 h2 => treeBlockF_at nb_30_2 h1 h2)
theorem nj_30_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_2 (fun _ h1 h2 => treeBlockF_at nb_30_3 h1 h2)
theorem nj_30_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_3 (fun _ h1 h2 => treeBlockF_at nb_30_4 h1 h2)
theorem nj_30_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_4 (fun _ h1 h2 => treeBlockF_at nb_30_5 h1 h2)
theorem nj_30_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_5 (fun _ h1 h2 => treeBlockF_at nb_30_6 h1 h2)
theorem nj_30_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_6 (fun _ h1 h2 => treeBlockF_at nb_30_7 h1 h2)
theorem nj_30_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_7 (fun _ h1 h2 => treeBlockF_at nb_30_8 h1 h2)
theorem nj_30_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_8 (fun _ h1 h2 => treeBlockF_at nb_30_9 h1 h2)
theorem nj_30_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_9 (fun _ h1 h2 => treeBlockF_at nb_30_10 h1 h2)
theorem nj_30_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_10 (fun _ h1 h2 => treeBlockF_at nb_30_11 h1 h2)
theorem nj_30_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_11 (fun _ h1 h2 => treeBlockF_at nb_30_12 h1 h2)
theorem nj_30_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_12 (fun _ h1 h2 => treeBlockF_at nb_30_13 h1 h2)
theorem nj_30_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_13 (fun _ h1 h2 => treeBlockF_at nb_30_14 h1 h2)
theorem nj_30_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_14 (fun _ h1 h2 => treeBlockF_at nb_30_15 h1 h2)
theorem nj_30_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_15 (fun _ h1 h2 => treeBlockF_at nb_30_16 h1 h2)
theorem nj_30_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_16 (fun _ h1 h2 => treeBlockF_at nb_30_17 h1 h2)
theorem nj_30_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_17 (fun _ h1 h2 => treeBlockF_at nb_30_18 h1 h2)
theorem nj_30_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_18 (fun _ h1 h2 => treeBlockF_at nb_30_19 h1 h2)
theorem nj_30_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_19 (fun _ h1 h2 => treeBlockF_at nb_30_20 h1 h2)
theorem nj_30_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_20 (fun _ h1 h2 => treeBlockF_at nb_30_21 h1 h2)
theorem nj_30_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_21 (fun _ h1 h2 => treeBlockF_at nb_30_22 h1 h2)
theorem nj_30_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_22 (fun _ h1 h2 => treeBlockF_at nb_30_23 h1 h2)
theorem nj_30_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_23 (fun _ h1 h2 => treeBlockF_at nb_30_24 h1 h2)
theorem nj_30_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_24 (fun _ h1 h2 => treeBlockF_at nb_30_25 h1 h2)
theorem nj_30_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_25 (fun _ h1 h2 => treeBlockF_at nb_30_26 h1 h2)
theorem nj_30_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_26 (fun _ h1 h2 => treeBlockF_at nb_30_27 h1 h2)
theorem nj_30_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_27 (fun _ h1 h2 => treeBlockF_at nb_30_28 h1 h2)
theorem nj_30_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_28 (fun _ h1 h2 => treeBlockF_at nb_30_29 h1 h2)
theorem nj_30_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_29 (fun _ h1 h2 => treeBlockF_at nb_30_30 h1 h2)
theorem nj_30_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_30 (fun _ h1 h2 => treeBlockF_at nb_30_31 h1 h2)
theorem nj_30_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_31 (fun _ h1 h2 => treeBlockF_at nb_30_32 h1 h2)
theorem nj_30_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_32 (fun _ h1 h2 => treeBlockF_at nb_30_33 h1 h2)
theorem nj_30_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_33 (fun _ h1 h2 => treeBlockF_at nb_30_34 h1 h2)
theorem nj_30_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_34 (fun _ h1 h2 => treeBlockF_at nb_30_35 h1 h2)
theorem nj_30_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_35 (fun _ h1 h2 => treeBlockF_at nb_30_36 h1 h2)
theorem nj_30_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_36 (fun _ h1 h2 => treeBlockF_at nb_30_37 h1 h2)
theorem nj_30_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_37 (fun _ h1 h2 => treeBlockF_at nb_30_38 h1 h2)
theorem nj_30_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_38 (fun _ h1 h2 => treeBlockF_at nb_30_39 h1 h2)
theorem nj_30_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_39 (fun _ h1 h2 => treeBlockF_at nb_30_40 h1 h2)
theorem nj_30_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_40 (fun _ h1 h2 => treeBlockF_at nb_30_41 h1 h2)
theorem nj_30_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_41 (fun _ h1 h2 => treeBlockF_at nb_30_42 h1 h2)
theorem nj_30_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_42 (fun _ h1 h2 => treeBlockF_at nb_30_43 h1 h2)
theorem nj_30_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_43 (fun _ h1 h2 => treeBlockF_at nb_30_44 h1 h2)
theorem nj_30_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_44 (fun _ h1 h2 => treeBlockF_at nb_30_45 h1 h2)
theorem nj_30_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_45 (fun _ h1 h2 => treeBlockF_at nb_30_46 h1 h2)
theorem nj_30_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_46 (fun _ h1 h2 => treeBlockF_at nb_30_47 h1 h2)
theorem nj_30_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_47 (fun _ h1 h2 => treeBlockF_at nb_30_48 h1 h2)
theorem nj_30_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_48 (fun _ h1 h2 => treeBlockF_at nb_30_49 h1 h2)
theorem nj_30_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_49 (fun _ h1 h2 => treeBlockF_at nb_30_50 h1 h2)
theorem nj_30_51 : ∀ i, 0 ≤ i → i < 1664 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_50 (fun _ h1 h2 => treeBlockF_at nb_30_51 h1 h2)
theorem nj_30_52 : ∀ i, 0 ≤ i → i < 1696 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_51 (fun _ h1 h2 => treeBlockF_at nb_30_52 h1 h2)
theorem nj_30_53 : ∀ i, 0 ≤ i → i < 1728 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_52 (fun _ h1 h2 => treeBlockF_at nb_30_53 h1 h2)
theorem nj_30_54 : ∀ i, 0 ≤ i → i < 1760 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_53 (fun _ h1 h2 => treeBlockF_at nb_30_54 h1 h2)
theorem nj_30_55 : ∀ i, 0 ≤ i → i < 1792 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_54 (fun _ h1 h2 => treeBlockF_at nb_30_55 h1 h2)
theorem nj_30_56 : ∀ i, 0 ≤ i → i < 1824 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_55 (fun _ h1 h2 => treeBlockF_at nb_30_56 h1 h2)
theorem nj_30_57 : ∀ i, 0 ≤ i → i < 1856 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_56 (fun _ h1 h2 => treeBlockF_at nb_30_57 h1 h2)
theorem nj_30_58 : ∀ i, 0 ≤ i → i < 1888 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_57 (fun _ h1 h2 => treeBlockF_at nb_30_58 h1 h2)
theorem nj_30_59 : ∀ i, 0 ≤ i → i < 1920 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_58 (fun _ h1 h2 => treeBlockF_at nb_30_59 h1 h2)
theorem nj_30_60 : ∀ i, 0 ≤ i → i < 1952 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_59 (fun _ h1 h2 => treeBlockF_at nb_30_60 h1 h2)
theorem nj_30_61 : ∀ i, 0 ≤ i → i < 1984 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_60 (fun _ h1 h2 => treeBlockF_at nb_30_61 h1 h2)
theorem nj_30_62 : ∀ i, 0 ≤ i → i < 2016 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_61 (fun _ h1 h2 => treeBlockF_at nb_30_62 h1 h2)
theorem nj_30_63 : ∀ i, 0 ≤ i → i < 2048 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_62 (fun _ h1 h2 => treeBlockF_at nb_30_63 h1 h2)
theorem nj_30_64 : ∀ i, 0 ≤ i → i < 2080 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_63 (fun _ h1 h2 => treeBlockF_at nb_30_64 h1 h2)
theorem nj_30_65 : ∀ i, 0 ≤ i → i < 2112 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_64 (fun _ h1 h2 => treeBlockF_at nb_30_65 h1 h2)
theorem nj_30_66 : ∀ i, 0 ≤ i → i < 2144 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_65 (fun _ h1 h2 => treeBlockF_at nb_30_66 h1 h2)
theorem nj_30_67 : ∀ i, 0 ≤ i → i < 2176 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_66 (fun _ h1 h2 => treeBlockF_at nb_30_67 h1 h2)
theorem nj_30_68 : ∀ i, 0 ≤ i → i < 2208 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_67 (fun _ h1 h2 => treeBlockF_at nb_30_68 h1 h2)
theorem nj_30_69 : ∀ i, 0 ≤ i → i < 2240 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_68 (fun _ h1 h2 => treeBlockF_at nb_30_69 h1 h2)
theorem nj_30_70 : ∀ i, 0 ≤ i → i < 2272 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_69 (fun _ h1 h2 => treeBlockF_at nb_30_70 h1 h2)
theorem nj_30_71 : ∀ i, 0 ≤ i → i < 2304 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_70 (fun _ h1 h2 => treeBlockF_at nb_30_71 h1 h2)
theorem nj_30_72 : ∀ i, 0 ≤ i → i < 2336 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_71 (fun _ h1 h2 => treeBlockF_at nb_30_72 h1 h2)
theorem nj_30_73 : ∀ i, 0 ≤ i → i < 2368 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_72 (fun _ h1 h2 => treeBlockF_at nb_30_73 h1 h2)
theorem nj_30_74 : ∀ i, 0 ≤ i → i < 2400 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_73 (fun _ h1 h2 => treeBlockF_at nb_30_74 h1 h2)
theorem nj_30_75 : ∀ i, 0 ≤ i → i < 2432 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_74 (fun _ h1 h2 => treeBlockF_at nb_30_75 h1 h2)
theorem nj_30_76 : ∀ i, 0 ≤ i → i < 2464 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_75 (fun _ h1 h2 => treeBlockF_at nb_30_76 h1 h2)
theorem nj_30_77 : ∀ i, 0 ≤ i → i < 2496 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_76 (fun _ h1 h2 => treeBlockF_at nb_30_77 h1 h2)
theorem nj_30_78 : ∀ i, 0 ≤ i → i < 2516 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := block_join nj_30_77 (fun _ h1 h2 => treeBlockF_at nb_30_78 h1 h2)
theorem nc_30 : ∀ i, 0 ≤ i → i < 2516 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 2516 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := nj_30_78
theorem lb_30 : LowerBin m_30 s_30 g_30 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0x33cc33cc33cc33cc
def s_31 : List Nat := [0x1144114411441144, 0xcc00cc00cc00cc, 0x30c030c030c030c, 0x33cc000033cc, 0x33cc33cc]
def g_31 : Nat := 0x1104130c11cc33cc
def ep_31 : Nat := 0xc820c0000002080000220000000000000000000004020c0000000000000000000000001104100011000000
theorem epk_31 : ep_31 = edgePack 0x33cc33cc33cc33cc g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_31 : KnownBin bds_31 := by intro b hb; simp [bds_31] at hb
theorem sub_31 : ∀ b ∈ bds_31, 0x33cc33cc33cc33cc &&& b.1 = b.1 := by intro b hb; simp [bds_31] at hb
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_31] at hb
def cc_31_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a0440620110084142020050008003f05f80fc07e03f01f02dc76e03701b80dc0681b401982cc06603301980cc06602d180d8001 0xf0441c0983611058220881416068220d060a20b85c150a8281304c220902c100481a510302605844090880e170182a0284c04088060f0081a4e34f9b69734d1e4da1c624f8b4971491e1d21c223f7f476fc8ddf519be14f79296ea529c4a3b294663286c44fd849db013759266b04bd5c95a91274f2469613d2025a18473c086720fcd01e9903b2e06e420d47c198e82f1a0563209c3c118701f0a0361005c04098001f 13 8191 6 63 10 1023 19 524287
def cc_31_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa42908da21881f3785e0781e0619805c5705c1614cd304c112441104050040100388e03441c04001 0x2104c82112003c7e0d1f02c7a0911834768e1d234441111834708e9ba366c529a946440d99835661118144625317940440f162404a0d149444c5012834464a1694a56519513e504c9384a48119103e400f4f02e30088681a12059004c 10 1023 4 15 10 1023 18 262143
def cc_31_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0d0d0d0d0a6a0a0a0a0a0a0848080727070705b585843393130220400000000 0xbe572f154ba4f2e134b6062d014acd22ab40a80f29830a257281549c55269489851139449413248448a51130348a4f128248e9723250885112034 8 255 3 7 10 1023 18 262143
def cc_31_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x84210806007c5c3701c06c556541505051344101401003c4f03c0f03c0d23401c040010000000000 0x3c144e05137a54f64f3d134e0513c146de517b92dec495b03d5a0d79834e8d739350de5238124da0934a34d00d37b4ec8d37724ed890b5a3dd48d7393dcc4d6703d880d5a82d56097212c 10 1023 4 15 10 1023 18 262143
def cc_31_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0e0cbc8c1c0c0c0c0c0c0969089888888814f48414040323030222020202004 0x6b2a93c52274a23514499471308d25c9c4b13495071280d1a49a340449269122d119caa481488f2891c1223422331448925110492181c42834834b904952049440124 8 255 3 7 10 1023 19 524287
def cur_31 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_31_4 (Nat.sub p 128)) (cc_31_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_31_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_31_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_31_0 p) (Nat.blt p 32)
def f_31 : Nat → Nat × Nat := unpackForestF 0x275489d510074f01d2c0747948e25234944e25134940e2503401d0e37488dd1235488d51234488d110064f0192c0647884a221240190e1438850d0063f809720254804a20124018ec0637018cc054f7a4f1e9340152dd946764b5d92501529cb5c730d1cb500151dc12466d399a4e6d0919a42668f59a35688d1a034664f5993501519912c0150c053f014ec05375a57169545a4f169345a0616814014cc052f014ad4f4853d014c3c530c005275057141540148d31544c52131440113d244c49110044b449711250454f111440111cf44c3d110f43c3d0d0f42c3d09004433a8e0ea34010fcd63a358d8d54a35518043d33110043b2f530c1442f500043722528b24022518893e295108932221289540250d08846234a0883e010d4804c010cc7844010bc6c4c1b110042b0109c414410170583410150404c10110402c110d040240108c041f0b5102c4c0b110041b091100417021700854021300844020f008340104c001f 8 10
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 159 bds_31 (dagTraceF m_31 s_31 6 f_31) (cur_31 0) s_31 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_0 : treeBlockF 0 32 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 159 (dagTraceF m_31 s_31 6 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_1 : treeBlockF 32 64 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 159 (dagTraceF m_31 s_31 6 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_2 : treeBlockF 64 96 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 159 (dagTraceF m_31 s_31 6 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_3 : treeBlockF 96 128 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 159 (dagTraceF m_31 s_31 6 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_4 : treeBlockF 128 159 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 159 (dagTraceF m_31 s_31 6 f_31) cur_31) = true := by decide +kernel
theorem nj_31_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 159 (dagTraceF m_31 s_31 6 f_31) cur_31) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_31_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_31_1 h1 h2)
theorem nj_31_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 159 (dagTraceF m_31 s_31 6 f_31) cur_31) i = true := block_join nj_31_1 (fun _ h1 h2 => treeBlockF_at nb_31_2 h1 h2)
theorem nj_31_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 159 (dagTraceF m_31 s_31 6 f_31) cur_31) i = true := block_join nj_31_2 (fun _ h1 h2 => treeBlockF_at nb_31_3 h1 h2)
theorem nj_31_4 : ∀ i, 0 ≤ i → i < 159 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 159 (dagTraceF m_31 s_31 6 f_31) cur_31) i = true := block_join nj_31_3 (fun _ h1 h2 => treeBlockF_at nb_31_4 h1 h2)
theorem nc_31 : ∀ i, 0 ≤ i → i < 159 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 159 (dagTraceF m_31 s_31 6 f_31) cur_31) i = true := nj_31_4
theorem lb_31 : LowerBin m_31 s_31 g_31 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xcccc3333cccc3333
def s_32 : List Nat := [0x4444111144441111, 0x333300003333, 0xc0c03030c0c0303, 0xcc003300cc0033, 0xcccc3333]
def g_32 : Nat := 0x404133304cc3333
def ep_32 : Nat := 0xc8200000000000000000000000002000c80000040402000400000000000000000000000404100004000000
theorem epk_32 : ep_32 = edgePack 0xcccc3333cccc3333 g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_32 : KnownBin bds_32 := by intro b hb; simp [bds_32] at hb
theorem sub_32 : ∀ b ∈ bds_32, 0xcccc3333cccc3333 &&& b.1 = b.1 := by intro b hb; simp [bds_32] at hb
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_32] at hb
def cc_32_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xce067033819c0c03e0030017c1be05e06f01606b005802c01600b005802c01447a2051027853c09e04f027813c096229880d0001 0xf05c03a1500e04c0361100703c0120b00201c0300500b1200320b80b8220120740201a02a0580a015024170088540201300784401c0f00682c018070048340060900305400a110020340060503513e0d04c80412d0044a8329260c64943105e0c21743005c0b41682c8560b0154290540961482504e08e1342304c0801281f8460781141b04405e1081703e0520f41403c0440e80f8360340d4098340160c80502e0100b40381e00407707b4fc08d2ef9b47b52d0ec8a4faf692eb3a47ab090e9c23fa3a8ee7da379c48ce6914f98052e4d9478ba50e2313f84c4edf89377424cdc412f6da4ad9c1275d848d6584f56a12d4d84751810d3183f4900ed1003740e0ccf782f3a20acda02720e08c6f81f17206c3601700204c0001f 13 8191 6 63 10 1023 22 4194303
def cc_32_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x80401acd06832590c15228140a0502814076381c0e070381349048241209048128803203 0xf85cf454cc4ca83c6c34141ce814e120ec2ee422141adc16d45cd054cc4cc83cc434c01cb45cb054ac4ca8448c349c5c9854944c90448c3460148430642c8020 9 511 3 7 9 511 16 65535
def cc_32_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x84422110872b816cb0582a550a142201008040201005628140a02d140a05028140a00a00 0x17c54bc265d112e0796c34a22e48131e888b03c3a1a06072b0295120ae175508830354c16a22e501327889383c9a1a4c07248b9205486222b0f0e069145c882a4311210790434 9 511 3 7 9 511 17 131071
def cc_32_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x980ca0a50128090148023831c08c0c30e1810818404105f06f807813b04dc06c02e2140c78a30318007143801420a00014000000 0x3f92080460fc151f0a03d92077058ee0a1e5183c13876058e4051c8103a13073240e2091bd180182c030596c97ad52d58256af4a55893aad2553246a5485488fa8d1d50a39a04713c8da65194ba318c461144ea209b3692e0725b0816a042b3e84a7a08cea0e9c01b3702e0a05adc079b40cb281263022ae150ec220c8346b048ac110e81a0c02469248aa150e4221003421028a8110e01a0b01467460a6150dc220a83466058280d190162f854490987c110b41e0f034 13 8191 6 63 10 1023 19 524287
def cc_32_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xb4ad0b42d0b4249902228820280200789e0781b36c1a1338c0288911c861180510c8300c01200400 0x1308f27c1e45a389d2b9385526ca64d14489248f20e1cc1a3a01498278de0f24c9a48924932892049244a2481348e0291c09258a6ca9459427b244d62c96c7925870950411a001d3d8366f05cce089e40d468168b460f00e1c81244930710490c0d2189043a30850890654208903f844 10 1023 4 15 10 1023 19 524287
def cc_32_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xe01c0323602a8c86900200384700e01c0380700a2121240480710e01c0380700e00c81041082004000400000 0xc1134c005cbf054be04cbd0448902498238a22305105c5f0543304c430440e03c23034dd15adc156da14ad9146d813ad7136d612ed512d6d12502122d205ecf05ace056cd052ca04ec704ac6046c5042c403ec303ac2036bc032bb0266d025ba01e0201db8248b7244b435cb3350b225cb125083014ae238ad234aa458a9450a824ca72407c014a223ca213c 11 2047 5 31 11 2047 20 1048575
def cc_32_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xb14a85095222be72d5a3456a142240810202e50a0e18304850804000 0x3782226014db0a860050300a3583cc1040cc05190126a248d348898123442668044cc471968d0c01c6485cc80a8180a0840e39014 7 127 2 3 10 1023 19 524287
def cc_32_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1b83706e0c8b90320640c8180b00600c01802b2d41a4340680500a0140232c41805001e13a1740e0582018 0x3f8531fa288fc13c7d89a20c051ee8b0f64507a0ae3cc551e4278f11343e00a0344a1c60609f03c760ae3ac551d4298e91443a00a3944b1ce2689f0243b812394051c4048e20287211c38c4e1c2048760148311d4108da062bd0215a7f8ab3e8549f229cf814a7a8a33c0509de27cee13a7689b3a04c97425c0812d7301f3800c9ac054d502937013020084dc02cbb015 11 2047 5 31 11 2047 21 2097151
def cc_32_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xb20570ab03580ac05602a83540aa05406a01500a80520a60d300980490dc22e006e0b6059861ad08104001040800400200100002 0x8a1348f124390248c9248b13489834890248c13a8b9368a92a8a126710198881187844870340c02496a4a9624694a3a9423693929479219204a910468f83a8e8368e02d8482a8d8268d025880247081e868123901439024851348482401814d8b5ad8356d6b4ad6346d5239d3231d195ad0956cf14ace146a393d8413acd136cc135c61347012e34122c485ec385dc105cbe05abd856bc855b9854b6852b504eb304db084cad84aad046aa845a7844a4842a403ea383da302ea002d9f82c5e02a9d0269802586024058228581e8401d0692472030828307382c80b5c80350 13 8191 6 63 10 1023 20 1048575
def cc_32_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xac2b0a0e627ddb46c1a16819164181601713e0f03c0d22c8b02c0921c86118060108400882008002 0x9f1449e934470140b1207102851230939389e1309d834108207081c348109c04c9b0449a03c990349c0249b0249a024990249c9349b85c9a8549984c988448e03c0682c8481c97a34970248b8449183495a44950248a0348f0247101c93034928248b944919349084490024 10 1023 4 15 10 1023 20 1048575
def cc_32_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c46230f578389c0e06cab950a150281327c3c1e0f0783c154a03b1c0c46030180c00c00 0xb005caf854af044ae82cae024ab84499014ab824ac934ac05cab054a604ca082c98824a8834a8934aa24aa9a46a904aa8046a705ca6854a604ca582ca502485134018348e02439014a2934a205ca1854a104ca084444824 9 511 3 7 10 1023 20 1048575
def cc_32_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c4e22b1081359a0c96432182a45028140a0501f4f0782e144a050130804020100100000 0xc0854c004cbf844bf02cbe824ab8349b014bd134b905cb384cab044a182c9a824ba824ba924bc23abba36bb03aba036b905cb884cb8044b782cb7024b2244b6238b1044b58389a014b4934b405cb3854af044a102c99824b2a3ab2236b183ab1036 9 511 3 7 10 1023 20 1048575
def cc_32_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xd8ba0af2de0b45682b1541a0538660c828c318230403801000f89e03c0590a08861002004008000800000000 0xd0154cf934bb0548f824b5814ba8448f014c9244cea34ba054b103c8e814cd83c8d814cc83c8d0248c814cba348c0148b8148b014ca2448a8148a014c8944c81340b014cb24acaa46c9a3ac923671929c7921c404dbd045b483dac835c702ec682da281d6081a9d8169c81588014c2a54c5a48c1854c50489c014c4134c0854b404cac044a202c9b824c324ac2a46c204ac1846 11 2047 5 31 10 1023 20 1048575
def cc_32_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xc01c00be1b07b00ac2aa1a43a029c26b96816615c55255014e14453a53813042e12c12a12051e11c11250e2045021001 0xc8820c8020df95cdf154de94cde14411934c78303a014dd23c608203901411a30dc030388140193c8512c0183c8501ce735ee5b5ae5356e4b52e334ee1b4ae1346e0b42daa3e85a3de013d771394f135dd931dc92ddb925db03ea403ddb02eda829cd022cc021c60206b81a380169782497014d9b44d9134aa044c583496824ca954d1144c284ca9834960249582495014d7b54d7134bc054b603494824c9144ce934bb854b203c940247282c7213c7192c93834d58249f0249e82447024d4a54d4244d39249e034510249301492814d2944d2134a904492024c5014a882491814caa54d1244c184ca8034910149081490014 12 4095 5 31 10 1023 20 1048575
def cc_32_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xe45c8380ee1dc1b83516a0d0398720e21a8e770e01c0304600b09031c2380700e01442804082300200000000 0xf004cef844c501ce4234ed05cec854b581c85020060184c23885134b905cc0854a604caf0440682c44824f6b5af6356f534af4b46f4239f2231f193ef113dda935841326c12a3a926f085eef05aee856ee052ed84eec04aeb846eb042ea836da835ea02e6182ae982611022e901e8401de8244e7844cb820e6a4ce6244cb030ca820e4234e3834ca020e2a5ce2254c9830c9020 11 2047 5 31 10 1023 20 1048575
def cc_32_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xd81a0b40661c83902f1dc1b43682c0d61ac1506909bc340604b0960282484710e01c03803204104200400000 0x1ff4b8ff2545b11e01c8d1ab478fc83039c0e01c4f09f078fa84473cae3e4151c72990325e80d2d40495a014a50024e7f5253f8919fb484e923e51d1ebf44f5f826a5212d7dc94bec494e8242fa05a7cc2b3e2129f008cf183a7881cb6c0d947062db026754129cc0786a024f73447402e3d6d51c80983c134260123ce951e6488f29246e81233609199068e8244 11 2047 5 31 10 1023 21 2097151
def cc_32_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x98330250ca094120640480901202404807cae89c0b80700e01c0380700d09908b41022004004208008400800 0x43e1321d0990d04c85c1e42c0d2150590a02484c0e2d88e1c84680184482c2e414150030290814d820a543c51a1c28b0d85e8642d43015a120a50884e84026c1e0f9d6075070365241941a0b8c5055060260bc1141207a0803ae7844815264089118b478e3834 11 2047 5 31 10 1023 21 2097151
def cc_32_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xf41f40ec2ec0d85d41d01d00cc1c42c40c40c40c40c40ac6ac0ac0a42a40a01a00a00a00982902900882880802020000 0x8a01123d34489c1123f4548f88d23c1348981523b03871c0d15e2448dc0e15e3406740823315c8c8550431448c44f2301341f00522d45010cd022b03c8a0492270248a4d422624000c932241288881700304c91517a4445a90d15a42452900d7a3a352884d3a0934d8e4935fd249708916382418d88f6352358d0534f81492985162f1418b84f62c1358a816a2505688c13a1104d88c0fa210398780ca1c0317c00b99c0223640687a016 12 4095 6 63 11 2047 22 4194303
def cc_32_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xf05e03c0704d85b03606c0d81b03035c2b8168692501a01402614a19412807f0e01c02884086108210010801 0x2550b90e844975244b8912560a9098488282a444112594952c24695c254ac11a5507b110358282a4821120b0b8f902e680111b60687e02d0585c5ac1833e080300313115a984ab4be53a5e29b10945820a13e24f99e2646d12a1f4934b617a5a0bb2a05c94c2d4a415a510ab2805493c2949c11a2108b2683e7601d4980d95b0652582e31c15494098400452481e8200ec8e9224648920b448fda04520d2416911e934 11 2047 5 31 10 1023 21 2097151
def cc_32_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x8408407a57817617227207206a46a06a06a05e65c15c05c05c05a15245204e24c14c04a146244144009e061041040002 0xa008e27f2349f84e27d1348a40d14c3449cc8e1c82348900d2733449e0972772545309327524d9d09156523d9cc8d66003a8900d96c24c9b84926f24e9b490a6b12d99c494333449ac912682449a09026945099c8d03314ca2d17a88452a1cd7a8435aa04d5a7c352924d3a1034d9ec9367a2457188f67923a9d88e6722389c48da702359b08d1fb2319a8536661452b04f6651399904d4f013197c12a5e04988c11a1004188c0da4e03584c0525604c9808e21f034 12 4095 5 31 11 2047 22 4194303
def cc_32_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x9614b02484a6052028054009c14a12405200900480240120090044121046a83011800a0828a1400a005001840c00408008000000 0x335ca7c4e00305ca741329c45ea39176b435da10d6643355accd46b2349ab8d06ad25d80c965ca255ab0946aa24daa4916a815d408564b0155a8c546a214da805169e05ea581769e04ea7012699042a5c1066103a8940d9f302e684088dc01a20405a9a05ca601718b248740910030548681324104400c0529515da3456a99156a5c5569605ea541769404e93c12a9304684810a9203e7700ea910365b40ca9002e3340aa8f02612c08a8e01ea340766f234a0cd126e134a091521a3449b49128a234a244d286238a148d283134868d4282340 13 8191 6 63 11 2047 22 4194303
def cc_32_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xf8df03d0f24e41b8b60ec0d80c7970ac1542a052124034a604b0960282408801002004008004608010001000 0xb088eac1236b001369d045afc0ea2b036868131f502e694088de01a2140598a0306900804c018b2457ac815da705568d15298852a2a1467d04f9a31323744a884126b1c15a9c055b1013ac304daf81325304aaf411abc045aec11219042ae80f9de03aae40d97c032ae00b8cf02aadc0985a022ad807a8d01d82915229034828d72280348f4d12270348fd152b1234ac04d226044abc0e1cf044604952ab048605141a202017c552a714ca98512a513ca904d08301417d142a1350 11 2047 5 31 11 2047 22 4194303
def cc_32_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xec9d83b0760d4da0740680d01986f25e0b45606c0561a454068015e280408610c01803002200200000000000 0x2dd3545c8972e024cb7c9118624db74916dc23db6c8d6ca04aa7c1198b35cb58492d7239b548c6d313db3c4d451454b4c952d0244b408c2d1350b3c9105115cad917a9545dbacd66e8351914d36e7349b90d167c341b8c976e2255738936e124ab78926da248b6491ad8245b5091201241b48576ce1552d8536cd149b30514fa141b2416ac8059a7815a95051a7811ac7045b289229a044a60152c004cb188e2c52348ac11213038a7415241044 11 2047 5 31 11 2047 22 4194303
def cc_32_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e047023811c0842c2021010808404202100ec7701b801c00e006e0b1187c43811c00c0838a1c00e006042040c10408008000000 0x2fe15cbf4552fc14cbec51074014bdc172f6054bd4132f4044bc40f2f002c030070a21307940e1a7030058082f112dbc04aaef126bb8495e50292340870123dbfc8eb36236ccc8d73215ecc45773015cca856b29156ca055725154c7854b1d14ec685371914cc4c52b12146c3c5170c144c1450b0413ec044f70012ebfc4b5e40396980c4e801dbe806af9019be0062f3016bc8056ed01402c046d7254b98d12d6144b951520b354b54952ea234ba44d2e613482d142e53405c9152dd2487409129f044 13 8191 6 63 11 2047 22 4194303
def cc_32_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x87422110872b81c0e070381c0bd5c2e1708e44204c86030180c060300d86030180502002 0xc915cc8d4cc8944c853cc8018c7c14c715cc6d54c5944bf018bd414c615cc5d54c5944c5418c5014c455cc4154c254cc093cbec18bd014c3820c092dc3525798296a021c2d5cc2954c254cc213cc1c18c1814c0d54c094400d34bc41400d24bc014 9 511 3 7 9 511 20 1048575
def cc_32_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xa204f0a7813c09a13f38fc07c03a11d00d065452a0101480040020010008004001628b0028c14008080100000000000000000000 0x19d83443c0a6761110e029a224ad0d236828eb4046d9f929cd090e7c1373d08b9e03dce81abf20b41704a8281d4340aed4d7b696b5b2356d8da96c0d3b5f695ad346d65a16ae96b554ada9a4ad452369e8fb0047ba813ec109eea04bb4f2539b122ccc90e9c0fb4d07ba603c30c1c93c0d74b065a3031ce4183f00b5b704a8201d2200ae6e4f2ef02993944c389a02c053262a986944cd49e6680c2ee02997954c70a6622512fe0317b814cbcaa65c5332d28996018cac0a6485731b29988144c0c9e5fa062f602993820c0c96e4c495e7052d4821 13 8191 6 63 10 1023 21 2097151
def cc_32_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x8020080200711b16858260162545324c112404e2344d0340b22c0b02c0b00a420044100400100000 0xd791635d450d701335b040d488d345020d6091344030d5894343020d0808354254d040c352240d000800313c00c4f33f0300848f33f23c27c0f1f913c6e04d10512cd2817349054d201334704408c0d089024d148d342244 10 1023 4 15 11 2047 22 4194303
def cc_32_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1b8322e40c8190320602c0180300600acb48a334418424e0901201c4380700e01c03803204108010001000 0x38014cdfc51356134df80637d014de516378450dd857375154d484d374018dcc0509f03c0840c32415ccbc5530914cc585100c0181d00500d02c2604e38723ee188f74f235bfc8cb8515ee1056b81156df054b7b14ede852b77146dc850b71136d3c4d77012ebfc4b5e80396a80c50602d228094ee01ddbc0676e0150880476c048dac1136835cd9cd436605cd9414356234d880e361034 11 2047 5 31 11 2047 22 4194303
def cc_32_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xac158291520a4148261cc098120a4048090120211c20840f89f03e0782f004d0610821002004008000800000 0x73a9530846990a48e682473211397499cb244c211c7240e391069c7a5ce392a01c0f39f6b5cf356e71a5736d1b984bdcaa5ae512b72694b9049dc6a4ae312371690b7047d80a3de1c9d70c4e75026d80931d40936e2495fa07adc83529016f140a78904a5e021cdc9266a4d3836b9c1350 11 2047 5 31 10 1023 21 2097151
def cc_32_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xf40f01f00f00ec1dc4dc0dc0d42d40d40d40d40c05c00c00c00c00c00c00a86a80a80a80a41a40a40a019040a2080002 0x3be134eecd03bf34eef4d0bbc13dee84d7b715400c493b515ced0553b313cec84d07c014eb8173ad054e94133ac03ceac0d03001ce9c4d3a4340ea0d3ba6342e944f7a3135fbd17bed452f24937b624afac91be8245f9c57be615df94573df15af7055bdb155f50553cc152f2c53bc914df204fbc513df104f37213af0c4dbc0135ee44d305132ee04bbb612d3c0077b101aec0067af018ea805ba9015e880502f011e8091321234 12 4095 6 63 11 2047 22 4194303
def cc_32_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xa450656f7783c1d2e8743856cb0582c160b0582c0fe783c170b0582c0d46030180c00c00 0x1ec934f79a87b4d33dd681e995cf28a678c4f3c1269db92ced00c75a053d9269eb340f69a77b0d0bca27bdb93af5c9b7aa4d7d32b9e914cf449e7a04d3cf259e7018f340a79455003289de134e940a78e573c62a9a9134ecc0c758053c22b9e0954ef0a66104f3b2031d5814 9 511 3 7 10 1023 21 2097151
def cc_32_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x9604b025032028e0c702303102860c302085040800a0810007043219414a004821e18f0050a2800a285002801400a00500280005 0xff4d31ff2283fc3587f2688fe48c1fd1a83f8244006498fd5140018a604304484a8bd09116a1122cc2145883e8ad06914a0c228c0d4508146b501cd59fa1a73b834d80c49ae34925ad122c0524180247affc8d5fd8ad3f71567ec29cf2c535fb09f3f41397d6264fa04c5f98268c704914c08afc81053301ea2c0357b42a8fc0511df89a3a80147b2288ef8491d380a3ee2447ba2a8f78511de89a3a60147ae2a8fb0531eb0a23bb134748028fa9141ea8aa3e914c774268e8c051f20aa3c713c784268ed4061d700a3e41547c6278f884d1f080c3e0014 13 8191 6 63 11 2047 23 8388607
def cc_32_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0300c03009e67094a4190222882207cdf07c1f0748fe3c0e12ccb0284731c061144501042208002 0x8188b1021152049a241e23883a468ff8561fd09a41c038836068fd51720c9ae4141348262490400920a12241312481e0490404920781240c34d82e68b01093600122c1623a82a46cfd4525f50a0bfe13a82426c9a413516822c1103a81c06cff45220622840b34c7f82b0fe44d2049a84083407f0288c58912018224033408088a10080d2001a8316340 10 1023 4 15 11 2047 23 8388607
def cc_32_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xd4398b20e21c03802f0dc1b43682d05a0b41416614c0981302413c6780f01e03821301843006008210020002 0x21f9a644035087c698fb04d1f48a23cf1488724890e1142101ae40914486a2790d04d21980c4320148328b108d1421701e42d0307a62b8f905518409e3521340600301f00521489c42813088a8bd10d14a2092d43d25687849d0ec935fa122bb62428742bd0dc56a1b0ab43115286028cfd05161789f37a13a85826cc4c4ca158973b612d1f003b0a80661380a8400118468b908cd720ca2e42035c 11 2047 5 31 11 2047 23 8388607
def cc_32_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xb623989c02d826a0b405a00cc16603301980cc05a32d01584ac05602b01406a00500280128694016d09084021040410008000000 0x1190d26311a0c6114d8be28b2651664ba28c9025d8e44b525495a4912ac9115e9202bb23c53a470a6c8d14c86229522c51a450a2c851447982852104fa4089ec8013c6f82751fc4da3e09ac7513463c2651d04ba390968fa01d8da0351b00663580c4660168ca02b17805025808bd23447e06b915cd01e91a43de34c7f226915d1522b11c4552347f42691500e22981a3093448a20691389722692a30924c8940b91241501982645c45a8b68ad168d7a2c9ad4583568a46a50acd39e49a6c5024d89e48ad808f62611cc4b2357164630f052a1d8a4bf6146792282fd84da1809aa6a04d45c08a2b00f62401cc4703518a0630f8952100a24391488844b11109121c0ac40b1447fa4890fc512212283cf124 13 8191 6 63 11 2047 23 8388607
def cc_32_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xd8d8aea8a8a1a0a0997c78786a68686868454040404040401610101009080801 0x23c15c8fc5323e9446424f2370188ce0523d1348eed023db498f2d063c14d8ec516399440064923894c8e05123793c8dc4d0418148c21723504c8d21123403c8ce0d02601c8c64d230340 8 255 3 7 10 1023 22 4194303
def cc_32_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xae15702b02da06c03211786a855402809286940402a000e087002e29700b024c31838c0060030016085182801400a00014000000 0x49f4500062b817c1524f22f47445d97e6bd2f8d765e9ae45935983e6ab2f0d4a5b9a8cae35095669b2a4d165412eb952596c84ab29c94651926ca12459402bd244576500a749e14992a2852485061e89d3f713693a0ba33c1645802ac9c05159c09aa80116448aa49a1448f62691900520a0a247a1248c6029260912460aa4231448f22691880524b0ae4871347ac2891dc4d23000a4944509262b92185123b09a45f0140062a92205123c09a46101481228920c4f23f09a4710188d40290504d211a284893589186a1220571e90a648213c8fa2691cc4b23800c4690147ac681224d260b9a0c8814d8e629521c51a430a2c8314c904288d584d23780c468014 13 8191 6 63 11 2047 23 8388607
def cc_32_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0300b8ae0b82e0b8259942328c20380200801e2438f13c0c32c4832007118460144320c01200400 0x93e8b9080d725622e4aa4547c86a92ec8e25d11a4401487f42692e40e25c01a4b4124962048f649125a0924b00249622492c0092561a6bd834594c49b2889165b11d4b523693e2932505062009d4b31365a209aa841165901d4af03687e2912b5172561a843e1387f2268f91142551a03f813465e4a9294112529204a6350948088cbd142511a000335c 10 1023 4 15 11 2047 23 8388607
def cc_32_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xa40a40a02a00a00a009a39a09a09a094394061a5c25a15245014e14a2481461460460460422366360360360322038001 0x19222a4dd0446484b93689326c92205105c9ac09935411262a2f49045d9c26bb380d56129a6cdf3499bc68b148d066e12ecdb2556d449b3609266b922b9324199c2b5334566500ab49015194028d3305156902eaa205516c09b350126698228cd0417f84a90645121c8a44422589a04890e0562568a24961449262a9080d71ef1a83cf1388328b13200f2638183d214c812288c844f1ab09a04c01810602930c4e2610984d145999e8a333897a6692ec9e2558e44a5104929fd9234cc15693c2ab32c53a1b8a54ca1467be2853244f9c209d4c61366542653144ba3909690201d9880333040542d008bde35c 12 4095 5 31 11 2047 23 8388607
def cc_32_39 : Nat → List (Nat × Nat) := unpackCursorV4 0x90347063029a04c0250528090148024011828c046023011808c04601e14e046c13601b00c846013001800c0060008a0304084001 0x2810ae50115462c288d484d28000c4ff0143904885781128d22f51945aa308ad45d14a8a9af50f352a0869d3a0d368692d508256a0c49d3b09368311f5042399f24653dc8c6818a6b7a1496b428b3f85062789ebff13573625ad444967e8269d804938408b3f01053d01ea350353d20526b00867d1264f824c9ea4993c88f2788944f01249de0513b8090b581c1c70340064893a89727492a0032349d669b39cd2a7c9a34f73459ec4bd3d096a7992b4ed2529d849d3ac9367411f4e723d71625b3984a672892b051213f605b3900a6718129490217a68a92691722b9a03d335c 13 8191 6 63 11 2047 23 8388607
def cc_32_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xd84c7980300584a8540a614c090510a20440788e092524040480100200308410800841000100000000000000 0x2d84606b80c29b9ad536356a6869d4ccd36821a2ce7342a604bd4bc9769492e52825aa4e4ad4989569292a524252a4648d4109169111f4e723d73827ad4c4d5c6896d21129a4024ac4c484f501c9ad0313fa05b47c0a68f01295b021a3809146c1128b1a2514340a18469458d228909a512344a162894285128a22a509254a264714444d28801a50e23ca16249428092861a850924000649941c0a28292e00324c 11 2047 5 31 11 2047 23 8388607
def cc_32_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xf83f03e07c0f43c91bf341642c81712a2540a81121e23c0780f01e03c0498710e01821101082004000400000 0x5ac8f29d81253c34ea746851440f60101ad5745eaa88a554cd7aa81ad54d356a906a5488d3a759a6d3424aa6649341891a75920d06236a4646b140536008a2b6013da8e2735184d5b9098a7b04d46c08a7180f6a281d542039a7e0714f80da9e81ad390343ac0633c88d2969264fa234a6a0714b09727c12252d2549e44914c8122988224e9254a0a4894b892a9692352c23da0a46b4ac12a950234e9254a2c4893a8971ce896b541253d60526bc0867512e30813c 11 2047 5 31 11 2047 23 8388607
def cc_32_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0598730660cc1981fa3c1704e0172ae05c0b81512a050290920240480900d2981300508a014018830060006 0x27a926516244006469584d76ae9ad565356ac66ab58897ab092ed6024ea4849557c91a7692155e23eaba47ae4c4b6ae094d5b12563c2428040b6ad014d590252da0434f00d2a79a253b034a9c8a93d4d12ab09a53a044aaa0695480e2a881a54f1349ea6a1538d028611a54c138a962695280e2a481a30914ca0e46871c0d11b8a254405ca860a85301329a91d507236a8209b500114b181ea37035 11 2047 5 31 11 2047 23 8388607
def cc_32_43 : Nat → List (Nat × Nat) := unpackCursorV4 0xb805c02d04f1e760ba05c82e406e1360588ac405e12f01684b405a02d01680b404e326052821600a004042000c10210004000000 0x3164606c80c2c79af58e35dae06ab574d4a9b9a550d346b1a4ad5c0956c512758924db084994a092ac1923582245b024893d090ac011f55d23d73e27ad5c4d5ca896d7f129afc24aca8484f681c9b103140605b5f40a6be01297c0219d28a94308d2749ae512344a162694284d28a22a509244aee4715d84d2ba81a00335cae607000c972b892632f154adc2995b4511ab09a56c018ad6028740950c082a57045eabc8bb5e8d76a81acd18355af26a35e0d26ba1a0d7225eac44bb5c893ab8124d65242ac64834d88ea8411b56f15d7082b2d90556b50a8cdb14d94228ae784b5aa892d6905d3bc0b2728156b4028ae204d55208a7b00a4d8010d6625cac84b8628120e7822003254 13 8191 6 63 11 2047 23 8388607
def cc_32_44 : Nat → List (Nat × Nat) := unpackCursorV4 0x8828808808048008007467217207207207016842de2c02822422402402401c41821801801801800c60c00a1024020001 0x2b99221cf0445562a85c8172ce82659c044b204955cc918c2026aab045b3407b6640d4c51a6594024b2a49364c9066e826ca4045b008bd585176d41acda5351a3469b690d26d09a2d48341b1e4b5638966b912b561251ae448d6349166e0aeca31556d429b680526cf8a2b7c1415c60baaa8154e7026d9e04ab36093660122cb823596045b24088770106b3122590048ac84a9620932871224f2238b1807162c0d2b892a516244b1049b5c4916c391d50e236b0c0756140da7a9263a012d6b024a7b80a4d9810b2113c 12 4095 5 31 11 2047 23 8388607
def cc_32_45 : Nat → List (Nat × Nat) := unpackCursorV4 0xd035746b03580ac05602b015419e34b123891428a045022031008804305e8cf407220cb458224212004142001000608108002000 0x21c91cdc3231b8227b4484d6df81ea3d035b9269b720d2ae39a35c6345b7c68934092609120c4423996646369c536bb0a2d5613da2226aba413558022a8903d47806b6e04d2dc1a25bc454b764716e88d2dc89c5b7134452068abc5511d8a220b05c43409895c13557822abf03d47606b6c4492d70125b1344b5c6896cd1510991e5b2128b602496bc0a2d68125a614daea28b5544f68809ade345dbc08b57c515af7a2ade5454bc86bd78cd76f11a75e034db4a4bb5d0956aa126d0f245a9047b7788eaee91cddc238bb446d7648d6ec11a4ed23199e2b325c546218a4bed1418a427b7504eae989cdd2138b9826d7284d6de89a3cc1315d00baab815544026a3a0454f807b6d80eada81cdb4038b5806d6ac0d6d501a212031b2a0a968cd12ca0225a24549d46a969c4d2c982a5a6034b462693a9142d11a032415c 13 8191 6 63 11 2047 23 8388607
def cc_32_46 : Nat → List (Nat × Nat) := unpackCursorV4 0xe1b44c12e2a1a80912318c230759d07419464181601713e0d219c511044010040100220801104001 0x2efa2a50c234bac27173c4d2dd81c5b2034aee6a944cd127512e4f524ca5c49b5dc916c391ed13235b9c2496c4092eda2a4f223cbaa251734492dd0145b00245d409aac41154501ea3e0357f226975d152eb11c5d52347f42696e40e2d781a5d0128b9c2496e00a2d70125d0344b9c689745152e492e5c824c79e47973c4a2e68925b7028b5a048f58d021c8a45cb4548466a0f78d02680ac498150888290fb8501fc9a23f9344b8a249710092e101a5c0134 10 1023 4 15 11 2047 23 8388607
def cc_32_47 : Nat → List (Nat × Nat) := unpackCursorV4 0x9809809809619609418678608417e37e04d94c04824804424404404213e23e03e03833613221111000a30a0081023001 0xbd46817a4d02f42283e41548122897f04f2fd89a5fa018bf202979c8c2f31a05f7258bec4a980917af122ee0335ebc86bb80cd3b011a4df1342bde683794d02ff92ed28259a304ab7f8946fe8aec3715983e2ab7e0546700a6ca91458b627b01c4d6fa82ea530594860ab7d0146f91ae5c7134be06b97184d2e10125c1134bd8088f58512f509a5e9014b8024979c912df89a5ee34ebda69b7ac9368a122ddf23abb646d0e0526f40a0c5713dbae2757444dae589adbe134bcc09a8fc116de01d5b3036bc28a800cd52e489a3f9134bc28a800cd12e409a5d0134 12 4095 5 31 11 2047 23 8388607
def cc_32_48 : Nat → List (Nat × Nat) := unpackCursorV4 0xa21a20a019e19c19c065c6216015e15074e14e04c14a148148011c0c2082080061003 0x28b1223d315c84069890411305a2f5e345dc1c6b5834d67019ab5e3351c0668d830d168d126e15249c2848b490906ab91ed152359c22bb2ac556128a6e13149c2428b0c45062289cbef13148a09b84412708022a4f04151607a9000d6f91a25f0354bc26817851527911c50c23479e270fe84d10981c2290349d24a8f485320c9ac20a054c1c8bd8351770122ade0452c186ad808d57059a75e034db504bb5e0956a811ee0a239c1246b3d08c6688acc991518b829b0285162c89ee08139c0e26af7c4c57582eab205550807b8180e70281aa190310066b9784d30019ae5e134cbd84617acd030082c600054 12 4095 5 31 11 2047 23 8388607
def cur_32 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_32_48 (Nat.sub p 1536)) (cc_32_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_32_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_32_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_32_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_32_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_32_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_32_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_32_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_32_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_32_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_32_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_32_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_32_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_32_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_32_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_32_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_32_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_32_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_32_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_32_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_32_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_32_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_32_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_32_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_32_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_32_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_32_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_32_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_32_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_32_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_32_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_32_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_32_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_32_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_32_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_32_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_32_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_32_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_32_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_32_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_32_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_32_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_32_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_32_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_32_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_32_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_32_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_32_0 p) (Nat.blt p 32)
def f_32 : Nat → Nat × Nat := unpackForestF 0xc2092708245c2052708145c2012708045002d3f02c5ec0b17702b56c0ad3b02a39c0a8d702939c0a4d702839c0a0d400b4bbe8d3afa349c0016300054be8976fa251be8576fc93cbf24d2fc818bf2052fa151bec962fb254be8176fa051002d1ef935cb5515af835cb55156f334ebccd36f6044bcc936f4934bd2052f3141bce912f304db55152d535eb54d76d534ebc3152d534dbbf152d523ab548e6d5238bb7152d5236b548d6d5234bab152eaa38baa8d2d513ab544e6d5138b9b152e8344b9a4a2e7344b9a492d5136b97152d5135b7cd36df34ab7cd1adf345b88492e2024b7e8c6e1034b7e4f6e0134b7e0f6df344b544d2dbc54b6e8e2dba34b6e4e2dc344b6e4d2d503ab540e6d5038b5b152d6928b62d12d6924b5a0a2d7344b5a092d5036b540d6d5034002d0ec9359b4c4d2d3034b24d46c9349b464d2d1340b24d16c9149b24516c904ab38132ce044b24126cc83db320d6c9048b2411ac9045b26926ca024b26906c904400293ec8048af8d7abe35daf895ac5838b160d2be24eaf8936c2a4db0a8eac283ab0a0dabe24caf891abe245af8912be23eaf84a6be125af80a6be02500292eb435dad0d46b4349aea8e2ba934aea0d2b4341ae60e2b424eae2932b4249ad0576b594cad6512b5818ad6052b4151ad0176b405100291eb325cab2d5ab225cab2d56aca5eab2976aca4eab291aaca3eab28f6ac929ab2496ac829ab209400a43a7317aaa934aaa0d29cc52a72d7aa8838aa20d29cb5aa9e4d2a7340a72d5aa4938a924d2a4838a920d29cb52a724e69c935a720eaa185ca861529c839a80136a0045a720e29c836a720d69d34ea760929d342a720d000a3fa3cd6a8f356a6a0e28f34ea3cd3698848a621128f25ea3c9769524aa5491a9523da5412a95046a3c9728f25aa3c95a8f255a3c9528f252a3c91a8f23ea3c4a68f125a3c0a68f0250028ee8d848a361127e45e9f916a7e4569f914a8b3489f8d7a88454a208e289344a204d2880349f8d4a8723c9f896a84b50a1449285024a129027e256a0e0a27e23ea0a9727e2399f85367f95c9fe5527f8189fe0527e1419f81367e0410028de7d24c9c6d1a7c24c9c6d1671a5e9ea93271a5a9c695a7723c9dc4a2771249dc0a2770249c694a71a4e9c693674a5c9d295271a3e9c68f6719299c6496718299c609400a339a6d7669b559a6d2669b459ba11269a5d9a69566ca4c9b291269a499a69166a84c9aa112698499a61140094f9831666824498314660a5e9829766095698253a609469824fa6383c98e0c2609369824ba608199844e2611309820540094b938d7a4e35d938d724e3529708e25c2349700e25c034938d4657a3a95e8da5a12495e4da5783a9604925802495e0da4e35095917256350938d3655340938d164e25d9389465235094a90252044938936513409389164e14e93f1424e1499381764e05100251e4d1448bd1664c2448bd1464b15c8bc95a49c509265722f2558bc57a2f15d8bc53a2f14d8bc532463508bc51a2f14590cd264314d90c51a431458bc5122f13e904532411448bc4f62f13c8bc4da3e94c8fa5122f1358ecd263d1348ecd063b14d8eed023b1458bc4d22f12e8e65122f12d8dc532371448dc4f2371348bc06a2f0198bc0623384c8ce1123383c8ce0d22f0168bc0562fb498c64d22fb418be536303408be5162f01400250e23c5a88f15a23b5e88ed6a23b568a715229a388a68d2298388a60d223b528a20d223a4d88e91626a5c89a95223a3988e8d62485c8921522383988e0d40093f84f17a2224484f14a2145084e96a1f35087ed321f34c84e95a13a4e84e9361395e8729121c45084e56a139568644f2191348640621901484e54a1394684e4fa1683c85a0c21393684e4ba138198504e21413084e0540093b7e5179f945a846d71f94597e51621035c7e515a0da388368d20d8388360d1f9452832d71f945181cd160723a81c8da09a448264920713681c0ea0792481e092070367e514205c50816d31f935a810d42043407e4d59f924d7e490601450806d02010347e48f6003507e48d5fe4507fad31fe3587e4569fc3507f28c1fc2447e4559f913e7eb141f91397e4135f90410024ddf8144745179f7244745149f614c744919f4c507d2531d1245744579d115d744571f01547c04f1f01347c0061f0014744569eeb507bad01d1156744555eab4e7b24d1eab427aa4d9eb3407aa4d5d115479a571e694c79a4f1e693479a4b1e681879a051d1152744539e5154744535d113e78c571e31547444f5d113c7444d9e095c782551d1135774d39df134774d09dd13d776d01dd1357444d1d112e76e551d112d764571d91547644f1d9134744069d1019744061d585c756151d583c7560d1d1016744055d1b4e74e4d1d1b427464f5d23407464d5d10140024cdd0244712d69c4b5673a951c4b4a712d19cc848732111c4a5e72c931cb244712969c4a56712949c88387220d1c4a4e71c971c7254712929c4a46712909c48297120940092f6dc8f9b723d6dc579b715a704d71c13506dc559be94c6fa511be8186fa051b71526dc539b714a6f1161bc4506dc519b995c6e6551b98186e6051b71426dc4d9b712e6dc065b70150024adb58486d61119cb5e672d69b2b5c6cad41b285c6ca1419cb56672d49b08386c20d19cb4e672d29adc586b7141ad84c6b61019cb46672d09ac244672969ab250672959aa254672929a92406729199c92e6724a59c83e6720f59c83c6720c9a385c68e151a384c68e1119c83168a8d19d24a674919a12446748e99d2366744a59d04d6741159d03d6761119d0356720c00092766e4f176a366684f19a0305da8d57695e5da5757695c6565519594c656511958186560517695a5da5597695564e081931255da5518f95c63e5318f94463e4f18f81863e051769525da5398d95c6365517694d5da5318a15c6285518a1446280618a0145da52976946620571881545da5158702061a4957694460c5718315460c5318313c60c061830145da5097693e604551811445da4f57692e5da4b57d95c5f65517d94c5f65117681a5da065768185e81717a0545e81317a0445da059768155dc4b57712a5dc499771255da05000923598d6574a345d24d166351598d25731345cad0166345598975662555989296fa4c5be911662495b69156da3d5b68d566248598919662455aa8e56b1245aa8c5662445a69516615d59ed416823059e911661555985256614500213d6524856c5795b15d56c15962a3858a8d15b04e56c1355fa3a57e8d95f84d57e0e95b04c56c1195b04556c1115b03e56c0d95b02e56c0995b01e00212d4e35d538d454e34955e8d15793455e0e14e3415389754e2515561214e24d5389154e15d548531521445484f1521345385454e14d542d414e14553e4e14e04e53a1314e04900211d4d05c51a5594c05c51a5554685e51a1754684e51a1194683e51a0d94682e51a0994681e51a074008434c917944a345124d1324524c8d7942a3850a8d13235a5064d1413404c8d593ea384fa8d13e9384fa4d1323524c8935322454c88e93ba5c4ee951322394e693539a454e68d5322384c88d9322354da939371244da909322344d69113214d4cf141342404ce8d1321454c84e5321350020fd2495a492559302384925392494d4b89212e2444921792485d4aa9292aa464aa1292a8464aa0f52485c4921692485649215524854492149248464920f9248364920b9248264920780083b48c9212324444317910c5a44315910c52482d2110b5e4771511da3447ad111d9344760e110b5244293510a4146e0e110a3d4428d51094d460571181544604f1181344425051093d45b141109354560f11085a44cd411392444e09113240442159121284420f91105c4420e40083743e1310414643a131041454101790d04c410169040564260f1098344260b109824426071040524101390404d4100f9040364100b904026414171050544100790401d0020ccf825e408931022443e0968f82563e0948f824e3fc970ff2543e0928f82463e0908f813d3f20c0f81353e04a4f81253ea110f805a3e0158f90543e0128f80460020bcf73443a4d68e93563d6d50e934a3a4d18e92393ca950f2a443ca490e92313a44f8e913d3a4178ef84c3be110e905a3a4158e90523a4138ec85c3b2150e904a3a4118e90423a40d8e902e3a4098e901e0020ace7a4439e110dab5e398930e624436ad68dab5636ad48e3a3438e0d0dab4e388970e225436ad28dab4636ad08da93d378570de154378530de14436a4c4dd23c36a4b4dc03036a494da82e36a0a400827364d10d9134210d688435635cd50d7134210d28843463560908423934e950d3a4434e49084231348510d2134210568d1244210558cf95433e4d08414a33a8d0841463360f0841363320f08413532e8d0c6a4a31a918ca24431a8e8c6a36320510c813431a484c682e31a0b484134314920c5048210178c4134210174c1a4a306918c184a3061188405c2fa150be84c2fa110be82c2fa0908405a210158bd134210154ba23a2e88d8ba03a2ea490ba036210150b705c2dc130b70442dc0b0b7024210148b5a382d60e08404e2ce4d0b385c2ce1508404d2c48e8b12362c40e8b1036210130ae05c2b8150ae0442b80b0ae024210128840462ac4d0ab05c2ae090ab054210114a824a2a0918a804a2a24d0a8046210110a505c294150a504c2940b0a50242101088403e2100f48402e2824d0a085c282150a084c2821108402d2100b09e94427a4d09d9302760d0840262624d09c0242621709b0242621509a024262130990242621108402525c8d09702421a92886a462549109502421a8e886a3621a4a49283424a0908684a2464d0868462401109002421a0e88f12421a0d88682d21a098868252324908893a2224d88b1342224a8889262240d0890242220448682421c1108703421a04884024210078849342120908401d00208c7023a20a0c0702361c05787015a200d70803501c05587d94c1f65107d93c1f64d0701521c05387014a1ed1607b4501c05187895c1e25507893c1e24d0701421c04f87013a1c04d87495c1d25507494c1d2510701321ce4d07003e1ca05070a381c24e0710281c20907003200207c6f0441745685d1561b61505d14a1745185d13a1744d85d12e1744b469a481a69105d05e1a0130680441741685d05617414865a381968d05d04e190170640541741285d0461741085d03e1740e85d03617a4d05e85c17a1505e84c17a1105d0321740985d01e00206c5ba4816e91036a5e0da96858b5c162d4058a5c16294036a560da94856a3815a8d036a4e0da92853c5814f14053a4c14e90036a460da90836a3e0da8e85113c0da8e436a3813e0f036a361345704d1541345304d1440da8c84c13c0da8c44694d11a5144693d126510469351205104813411a4944702411a05836a301168c03693a1124c03693610a8c04312010a1103685a104540411200da1583f2300fe4803f0540da1283d9400f6480368460ec8c03b1380ee0a03b02c0da0e8389300e2480390200e2090368360de8c03681e0da064008170d60900113e0d2490011320cc8c03302c0044983202c0044940105e0041740105c0b61502d84c0b61102d83c0b60d00105a004158010550a60b82b0140a60882a1200a6058010540981702604c0981102603c0980d02601c0041480104e090170240540041340104c082170208540821102083c0820d00104a0041181e85c07a1500104506e0b81d01406e0881c12006e05801044060170180540601301803c0600d01801c0041080103e05417015054054130150440040f40103c04617011854046130118440460d00103a0400c0100200040d80d85c0361500d84c036110010350280b80c0140280880b1200280580a0150040d00605c0181500604c0181100603c0180b00601c0040c80102e0120d00102d00407801854006110018340060500101d00204c0001f 11 11
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 1558 bds_32 (dagTraceF m_32 s_32 7 f_32) (cur_32 0) s_32 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_0 : treeBlockF 0 32 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_1 : treeBlockF 32 64 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_2 : treeBlockF 64 96 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_3 : treeBlockF 96 128 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_4 : treeBlockF 128 160 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_5 : treeBlockF 160 192 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_6 : treeBlockF 192 224 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_7 : treeBlockF 224 256 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_8 : treeBlockF 256 288 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_9 : treeBlockF 288 320 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_10 : treeBlockF 320 352 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_11 : treeBlockF 352 384 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_12 : treeBlockF 384 416 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_13 : treeBlockF 416 448 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_14 : treeBlockF 448 480 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_15 : treeBlockF 480 512 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_16 : treeBlockF 512 544 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_17 : treeBlockF 544 576 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_18 : treeBlockF 576 608 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_19 : treeBlockF 608 640 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_20 : treeBlockF 640 672 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_21 : treeBlockF 672 704 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_22 : treeBlockF 704 736 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_23 : treeBlockF 736 768 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_24 : treeBlockF 768 800 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_25 : treeBlockF 800 832 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_26 : treeBlockF 832 864 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_27 : treeBlockF 864 896 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_28 : treeBlockF 896 928 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_29 : treeBlockF 928 960 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_30 : treeBlockF 960 992 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_39 : treeBlockF 1248 1280 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_40 : treeBlockF 1280 1312 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_41 : treeBlockF 1312 1344 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_42 : treeBlockF 1344 1376 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_43 : treeBlockF 1376 1408 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_44 : treeBlockF 1408 1440 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_45 : treeBlockF 1440 1472 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_46 : treeBlockF 1472 1504 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_47 : treeBlockF 1504 1536 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_48 : treeBlockF 1536 1558 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
theorem nj_32_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_32_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_32_1 h1 h2)
theorem nj_32_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_1 (fun _ h1 h2 => treeBlockF_at nb_32_2 h1 h2)
theorem nj_32_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_2 (fun _ h1 h2 => treeBlockF_at nb_32_3 h1 h2)
theorem nj_32_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_3 (fun _ h1 h2 => treeBlockF_at nb_32_4 h1 h2)
theorem nj_32_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_4 (fun _ h1 h2 => treeBlockF_at nb_32_5 h1 h2)
theorem nj_32_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_5 (fun _ h1 h2 => treeBlockF_at nb_32_6 h1 h2)
theorem nj_32_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_6 (fun _ h1 h2 => treeBlockF_at nb_32_7 h1 h2)
theorem nj_32_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_7 (fun _ h1 h2 => treeBlockF_at nb_32_8 h1 h2)
theorem nj_32_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_8 (fun _ h1 h2 => treeBlockF_at nb_32_9 h1 h2)
theorem nj_32_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_9 (fun _ h1 h2 => treeBlockF_at nb_32_10 h1 h2)
theorem nj_32_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_10 (fun _ h1 h2 => treeBlockF_at nb_32_11 h1 h2)
theorem nj_32_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_11 (fun _ h1 h2 => treeBlockF_at nb_32_12 h1 h2)
theorem nj_32_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_12 (fun _ h1 h2 => treeBlockF_at nb_32_13 h1 h2)
theorem nj_32_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_13 (fun _ h1 h2 => treeBlockF_at nb_32_14 h1 h2)
theorem nj_32_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_14 (fun _ h1 h2 => treeBlockF_at nb_32_15 h1 h2)
theorem nj_32_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_15 (fun _ h1 h2 => treeBlockF_at nb_32_16 h1 h2)
theorem nj_32_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_16 (fun _ h1 h2 => treeBlockF_at nb_32_17 h1 h2)
theorem nj_32_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_17 (fun _ h1 h2 => treeBlockF_at nb_32_18 h1 h2)
theorem nj_32_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_18 (fun _ h1 h2 => treeBlockF_at nb_32_19 h1 h2)
theorem nj_32_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_19 (fun _ h1 h2 => treeBlockF_at nb_32_20 h1 h2)
theorem nj_32_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_20 (fun _ h1 h2 => treeBlockF_at nb_32_21 h1 h2)
theorem nj_32_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_21 (fun _ h1 h2 => treeBlockF_at nb_32_22 h1 h2)
theorem nj_32_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_22 (fun _ h1 h2 => treeBlockF_at nb_32_23 h1 h2)
theorem nj_32_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_23 (fun _ h1 h2 => treeBlockF_at nb_32_24 h1 h2)
theorem nj_32_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_24 (fun _ h1 h2 => treeBlockF_at nb_32_25 h1 h2)
theorem nj_32_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_25 (fun _ h1 h2 => treeBlockF_at nb_32_26 h1 h2)
theorem nj_32_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_26 (fun _ h1 h2 => treeBlockF_at nb_32_27 h1 h2)
theorem nj_32_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_27 (fun _ h1 h2 => treeBlockF_at nb_32_28 h1 h2)
theorem nj_32_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_28 (fun _ h1 h2 => treeBlockF_at nb_32_29 h1 h2)
theorem nj_32_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_29 (fun _ h1 h2 => treeBlockF_at nb_32_30 h1 h2)
theorem nj_32_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_30 (fun _ h1 h2 => treeBlockF_at nb_32_31 h1 h2)
theorem nj_32_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_31 (fun _ h1 h2 => treeBlockF_at nb_32_32 h1 h2)
theorem nj_32_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_32 (fun _ h1 h2 => treeBlockF_at nb_32_33 h1 h2)
theorem nj_32_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_33 (fun _ h1 h2 => treeBlockF_at nb_32_34 h1 h2)
theorem nj_32_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_34 (fun _ h1 h2 => treeBlockF_at nb_32_35 h1 h2)
theorem nj_32_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_35 (fun _ h1 h2 => treeBlockF_at nb_32_36 h1 h2)
theorem nj_32_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_36 (fun _ h1 h2 => treeBlockF_at nb_32_37 h1 h2)
theorem nj_32_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_37 (fun _ h1 h2 => treeBlockF_at nb_32_38 h1 h2)
theorem nj_32_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_38 (fun _ h1 h2 => treeBlockF_at nb_32_39 h1 h2)
theorem nj_32_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_39 (fun _ h1 h2 => treeBlockF_at nb_32_40 h1 h2)
theorem nj_32_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_40 (fun _ h1 h2 => treeBlockF_at nb_32_41 h1 h2)
theorem nj_32_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_41 (fun _ h1 h2 => treeBlockF_at nb_32_42 h1 h2)
theorem nj_32_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_42 (fun _ h1 h2 => treeBlockF_at nb_32_43 h1 h2)
theorem nj_32_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_43 (fun _ h1 h2 => treeBlockF_at nb_32_44 h1 h2)
theorem nj_32_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_44 (fun _ h1 h2 => treeBlockF_at nb_32_45 h1 h2)
theorem nj_32_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_45 (fun _ h1 h2 => treeBlockF_at nb_32_46 h1 h2)
theorem nj_32_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_46 (fun _ h1 h2 => treeBlockF_at nb_32_47 h1 h2)
theorem nj_32_48 : ∀ i, 0 ≤ i → i < 1558 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_47 (fun _ h1 h2 => treeBlockF_at nb_32_48 h1 h2)
theorem nc_32 : ∀ i, 0 ≤ i → i < 1558 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1558 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := nj_32_48
theorem lb_32 : LowerBin m_32 s_32 g_32 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xffff0000ffff00
def s_33 : List Nat := [0x55550000555500, 0x33330000333300, 0xf0f00000f0f00, 0xff000000ff00, 0xffff00]
def g_33 : Nat := 0x17170000ff7700
def ep_33 : Nat := 0xe8600000000000000000000000000000000000000606000000000000121200000022000014140000004400
theorem epk_33 : ep_33 = edgePack 0xffff0000ffff00 g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 5, g_17), (m_9, s_9, 4, g_9), (m_2, s_2, 4, g_2)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_17
  · exact lb_9
  · exact lb_2
theorem sub_33 : ∀ b ∈ bds_33, 0xffff0000ffff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x861410a080f057413a01c82e40700b11c0e0001 0x19480944193809346340825c2a5019580954523430345344334464542a3842341938093418382034a34f934b734713432a4f2a4b2a472a432a3f2a3b2a372a33094f094b194a094709460943093f093b193a093709360933092f092b09270923184f184b18471843183f183b18371833182f182d182b182718251823081f081b0819081708131811001f 13 8191 6 63 11 2047 16 65535
def f_33 : Nat → Nat × Nat := unpackForestF 0x2d3c5a5c25c168e51515a21234368840d05a1801f 4 11
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 11 bds_33 (dagTraceF m_33 s_33 6 f_33) (cur_33 0) s_33 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33 : treeBlockF 0 11 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 11 (dagTraceF m_33 s_33 6 f_33) cur_33) = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 11 (dagTraceF m_33 s_33 6 f_33) cur_33) i = true := fun _ h1 h2 => treeBlockF_at nb_33 h1 h2
theorem lb_33 : LowerBin m_33 s_33 g_33 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0xff00ffff00ff00
def s_34 : List Nat := [0x55005555005500, 0x33003333003300, 0xf000f0f000f00, 0xff00ff00, 0xff0000ff00]
def g_34 : Nat := 0x17003f15007700
def ep_34 : Nat := 0x280000620000000000000000000006000c0400000000120030100022000014000015004400
theorem epk_34 : ep_34 = edgePack 0xff00ffff00ff00 g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 4, g_9), (m_5, s_5, 4, g_5), (m_20, s_20, 5, g_20), (m_6, s_6, 4, g_6)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_9
  · exact lb_5
  · exact lb_20
  · exact lb_6
theorem sub_34 : ∀ b ∈ bds_34, 0xff00ffff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_34_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb59db580a998a901a881a880a7829525812880027f027f007c857b827a037a00778561ac60826001600060005c085c005b815b805b01560a3f2e14d500a80001 0x36bc006d4801da50203460034b40069580f927002a4200147c0028f4004ad00195600127a0024d4004968009250030bc0021480042501804600107a0020e801c1b00083500606800a0980041280081e00103a00716800e2b001b5e0036b4006d5800da9000b4e00169a0548f401d1c81d235007462002524004a080093d0012720024d4004988008490010820020f40041c80083500106200a0d00052600424403229800717800e2d001c560038a4006d6800dab000b4e00169a06c93401d2481224500748200256800cab00094d001292002514004a080093900126200216800c2b01a04e00109a002124004228008420010820021000d01f0008390010640020c40c01700082200103400205800da7801b4b00368e006d0c00d27801a4b00348e00690c01d1f803a3b00746e00e8cc004a780094b00128e00250c0049f80093b00126e0024cc0049780092b00124e00248c0042780084b00108e00210c0041f80083b00106e0020cc0041780082b00104e00208c0040f80081b00102e00204c0041c0028340014680140f009a2c001c500012800021000201600f3440014680028e00041c00283400148003c8c0048a6000940005098006d7800dad001b560036a4054d380a1a501234602268400697800d2d001a560034a404093801d2500e2460074840028f80051e80095a0032ac0024f40049c8009350012620024b40049480092500124200216800c2b00383e00107a0020e40041a8008320010620020c001c1700082d0060580020a4004128008220010420020e00141a00503c0148b00071400391800914c00128000a1300042000402c00e688006d0000d27001a4200a4740108d800ca500194600125c0024b40042500184600369e006d2c00da3801b4300349e00692c00d23801a4301847e02c8ec0411b80623300129e00252c004a500094700328c00250c0049f80093b00126e0024cc0049780092b00124e00248c0042780084b00109400211c00c2300084300107e0020ec0041b80083300105e00c0b8004158008270010460020880040f80081b00102e00204c00e2f801c5b0038ae00714c00daf801b5b0036ae006d4c139a7803b4b04868e00ed0c0052f800a5b0014b400295c00d2b000a5300149e00292c00523800a4300147e0028ec0051b800a330012be00256c004ad0009570032ac00254c004a782214e00129600251c004a180094200127e0784f80049d8009370012660024c80049780092d0012560024a80049380092600124a00217c00c2f00085b0010b400215c00c2b0008530010a400213c0e02700084b00109400211c0b8230008430010840020fc01c1f00083d02c0780020ec0041d00083701a06c0020d40101a0008330010640020bc0041700082d00103e0020780040eff134ffa2697ec0d1fc79a1f8724fee8497cbc91f8a921eab23fd1a4778208def1119db714fb1829747c51e808a1caa13f8e4276eb84dd7b899ac812f53825663c49cb989195904f2800964f411c9402191303f21a0763e40dc780198a502f14805618809c2f81184301f05a0360a405c0080980001f 16 65535 7 127 11 2047 23 8388607
def cc_34_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa58a9d119c819c809c809c018ba18a828a0189817b9c7a827a807a01798179016b1c44cd418641013e0618cb17821388128212010c8b0b820213020001020002 0x4025c014a0fc170042c31054010a0ec131a8220383c5e06802d3805a68095a032ac0252404a08085a030ac0a1380426a304c7207c020c81c17008220102c0205405a200a4c038bc071480daf01b5a036ac06d4805a700b4d7849aec915991e83a397446a0e8c404a6809450127a024e4049a809310109402125c823008410107a020e8041c808387206c020d404188081e01024020e0141a0083801680071780e2d01c56038a406d780da900b4e0169adc9341d24b124507482d88f5a91a8095a032ac0253404a48094501282024f4049a8084d010920211404208083901062020e0141a0294c01468029000daf01b5a036ac06d4999a73234a6268cc0d080d2f01a5207494bc918051f00a3d012b406558049e809390126a024c40496809250107a020e4041a8083101052020840e2f81c5b038ae0714c0daf81b5b036ae06d4e09a783b4b7c68e0ed0c052f80a5b014b40295c0d2b00a530149e0292c052380a430147e028ec051b80a33012be0256c04ab809530129e0252c04a5009477a28c0250c049f8093b0126e024cc04978092e0125a0249c049280923012440217c0c2f0085b010b40215c0c2b00853010a40213dc0270084b010940211da0230084301084020fc1c1f0083b01074020dd701b00833010640209c0413008250103e02078040e82a4c014900a9100520008480508802560153600a68054c80298158b600960038beb116d522b81c53036be0ed6c1dab81b530769e0ed2c1da383b43014be06978052d80a5a014ae0a958052980a520149e0a938052580a4a0148e0a918052180a420147e0a8f8051d80a3a0146e0a8d8051980a32012be0256c04ab809530129e0252c04a3809430127e024ec049b809330125e024b804968085f010b60215c04298084f010960212804238284601086020fc041d8083701066020bc04170082d0103e02078040d808190102602048040880a38050680252014a21504c01090a011004200383c20068844b0481200a404c4b80294014ae009504027894170042c12054010a00e0f0701a0084a0308c06d680dab00b4e0169a0e8e415188095a032ac024f4049a8084a3408c0a0d8041aa30340105a02094040f0081d4229810110051c19034 16 65535 7 127 11 2047 19 524287
def cc_34_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa1029d089c819c01970a812c808180807d867d017b04692469006900690069006606660063064e2a4e004e0042184200420040042ea305530481008800010000 0x16b80a0f00cb6551649429802522f0a200940050980210278a200c50b84d802982d8b6009688a2c8025800cae54154050d8021800da781b4b0368e06d0c0d2781a4b0348e0690c1d1f83a3b0746e0e8cc04a78094b0128e0250c049f8093b0126e024cc04978092b0124e0248c04278084b010940211c0c23008430107e020ec041b808330105e0a0b80415808270104602088040f8081b0102e0204c062a00b54074715c8d00c9a008380506802d7006284f15c012a002140062f00c5db06bb28d6629aad63510369b54d26a1a281b41074ba0e9641d2a83a510349a0e9241d2281a41012ba0256404aa809510129a0252404a280941010ba02164042a808510109a021240422808410103202046812e03a509e2b802540142e0085007471348d0049c01934010700a0d291a7d134b9c68f30d0c1d2783a4b0748e0e90c1d1f83a3b0746e0e8cc04a78094b0128e0250c049f8093b0126e024cc04978092b0124e0248c04278084b0108e0210c041f8083b0106e020cc04178082b0104e0208c040f8081b010320205c040980811036bd28d6a49ab01b520169c02d341d2683a450747a0e8e41d1a83a310129202504049e809390126a024c40426808450107a020e4041a808318c4b80e94004a80285c038bd1d16a2a2b01c520169c02d341d2683a490748a0e9041d1e83a350129a0252404a28094101272024c4042d028560509c021341426008490108a0210804208283e0107a020d404190282e0104402068040b01c5fba8b76915c0e2981b5f076b60ed5c0da983b4f076960ed1c1da180a5f014b60295c052980a4f014960291c052180a3f01476028dc05198095f032bc02576c8ae0095b012b40255e98ab00955962a80254c04a90094f9029c0252c04a5009478828c0250c04a10093f0727c024ec049d009370726c024cc04990092f0125c024b4042f8085b010b40215c142b008530109e0a1380425808470108602108041f8283e01076020dc04198083201056020a80414808270104c0208c0410808170102c02054141a0094805288f0171b02a3304c0109108110042002844 16 65535 7 127 11 2047 19 524287
def cc_34_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xb10cb100b081ac88ab82a788a780a701a700a583a482a401a381a301a281949c94809382938093809105839b83018300818381017c0a6f1a46d135a2279c004f 0x2b6c7736802b64813608035801b507f26c03a607113c009306a1240085800a4002b4c7d34802b447234003a487c2447013c0093000a340082002b5c7435802b547a35003a586d2540285c0085000a3400a38008380283400828028240294c00a340195c0293403b4a7834601a5e7725a7625601a527524e7424a732467224200a3e00a3a00a3600a320095a711567014e009420093a0393602926009250082d0082900825008210081d0081501c5000a4001a5001a406b150009200084801b5e01b526e34a6d3466c24a02a4600a3e00a3900a3200a3100a300095a6a1560393e0093d0292e0092900922009210085a028560283e0083900832008310282e0082d0383c01c506704c6502c01b400194e019420393a651360092e009220084d008450081d0081501b5e01b526834a02b4601a5e01a5203a4a6624600a3e00a3d0095d0095500939009310092d0092501856008550283e0083d6403c0382e0082d0382c008250082201c5fa145b9e45701c5301b5f01b5e02b5b9935a02b5702b5601b5301b5202b4f02b4e02b4b9534a02b4702b4602b439034201a5f01a5e03a5b03a5701a5301a5203a4f03a4b03a4a03a478224603a4300a3f00a3e00a3d0195f0095b7e157009537b14f0094b79147009430293f6f13d0093b00939029370293500933009310392f0392d0092b0392769125009230185f0085b6305a0185702856008530284f0084b02847008430283f0283e0283d0282f0282e0082b008290082303822008210081f0081b008170081301c5a01c5601b5e01b5a01b5601b5200b4e00b4d03a4903a4103a3d02a3903a3502a3100949009410093d0093900935009310084a008490084803846008410083d0083a00839008380383600835008310081e0081201c5e01c5a01c5601c5201b5a01b5600b4e00b4d03a4d02a4903a4502a4103a3903a310094d00949009450094100939009310084d00849008450084100839008310082d0082501c5f01c5b01c5701c5301b5f01b5b01b5701b5303b4f03b4b03b4703b4300a5f00a5b00a5700a5300a4f00a4b00a4700a4300a3f00a3b00a3700a330095f0195e0095b0095700953009520094f0094b0094a0094703946009430093f0093d0093b0093a0093703936009350092f0092e0092b0092700923009220085f0185e0085b0085a008570185600853008520084f6104e0084b0084a008476004600843008420083f0283e0083d0082f0082e0082b0082a008270082600823008220081f0081e0081d 16 65535 7 127 11 2047 20 1048575
def cc_34_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x971e542920e4418f09ba16d05b406d0145c4f093814d052c22f70b422d00ac22b00a03270498126009802210880220084103780810104001 0x2b6c9836802b64a03609f26c03a608d2448c35402a4401a38008380283402c580282c008209d45901c5101b5e01b5d03b5501b5203b4a8b34601a5602a559c24e9824a9b2469424201a3e01a3d00a3a00a3601a3500a3401a320195d801557712d009299a125009210185d018550182d00829018250082100a3403b4d03b4501a5e9825a9725601a5202a4602a4503a3e00a3a00a3603a320393d6c1357412d0092996125009216805a028560284d028450283e038320282d0082902825008218834400a348723402b440282c0082003b4d03b4a8934603b458634401a5e9425a9325601a5202a4e02a4d03a3e03a3d00a3a00a369223500a3403a327212d0092991125009210284d028450282d0082902825008218c2588823001b508e25001c508c3588823002a3003a4c8824a8724603a3e03a3d8402c01c5e01c528f35a8d35603b4e03b4d8b25a02a5602a4e00a498a24200a4100a4002a3e02a398923202a31862308514d6d1457812d029256605a028560284e0084983042008410282e0282d6b13400a5c00a48 14 16383 6 63 11 2047 20 1048575
def cc_34_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa1009f04919b9180918091808f848e828e808d828d018a068a00898188038683858273a4720371817101649964016302561a2bd5064b06000581010900810001 0x1a5001a40008400082001b5e01b52c034abf34602a4abe24600a3e00a3d0095abd1560393e0093d00929009210285e008520084a028460283e0083900832008310083002826008250081e00812ba35cb935000a500285c00a38028340284c00840b2234b134401a5cb425400a340292400828b2244b12300282c0281c01a50039500285c02a400284c01b5ebb35ab835601b52b734eb634ab5346b334203a4ab024600a3d00a3900a3500a310095aaf1560094aae1460293e0093d0392e009220084a028460283e0083d0283c008390083500832008310081e0081d0281c008150081201c50ab0346502401b40ab23401b5e01b5203b4aac34601a5a01a5600a3e00a3d0095d009550093d009350185e0085d0084aaa0460083a0083903836008310282600825640240081e0081202a3000a380283401b5e01b5203b4aa834601a5a01a56a724e02a4200a3e00a3d0093d009350092d009250185e0085202846008450083a00839038360083102826008250081e0081201c5fed45bea45701c5301b5f01b5e03b5b03b5701b5301b5203b4f03b4b03b4a03b47e434603b4301a5f01a5e02a5b02a5a02a57dc25601a5301a5202a4fd524e02a4b02a4a02a47ce24602a4302a4200a3f00a3e00a3d0195f0095bca15700953c514f0094bc1147009430393f0393d0093b03937bc135009330292f0292d0092b0092902927ad12500923009210185f0285e0085b0185700853a90520284f0084ba604a0284702846008430083b0383a00839028370283600833008310282702826028250081f0281e0081b00817008131e01201c5f01c5b01c5701c5301b5f01b5b01b5701b5303b4f03b4b03b4703b4300a5f00a5b00a5700a5300a4f00a4b00a4700a4300a3f00a3b00a3700a330095f0095b0095a0095701956009530094f0094b00947009430093f0393e0093d009370093500933009320092f0092b00927009230085f0185e0085b0085a008570185600853008520084f0384e0084b0084a008470384600843008420083702836008350082f0082e0082b0082a008270082600823008220081f0081e0081d00a309d36801b6002b4ca334802b44943408f25403a48a22448e34400a58 16 65535 7 127 11 2047 20 1048575
def cc_34_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xad0eb0180b1fc17f01f427d01ec27a05526540150050114004d0d3403170c403100b831f3c7c01e047801e0050a12084410f080cc0204002 0x1b50df2440285c0085802c5e01c5de335dd9359d2355e135101b4de034501a5e01a5d00a5901a5501a5200a5100a5001a4e03a4901a4201a4103a3ade236dd15d00959b8155009510194dcb1450285e0185d0285c008590185501852008510184e0184d01845018420183a028360182a028260281e0181201b4400a380283400a4c0282400830db45ada45601b5ed935ad835601b5202b4e02b4d03a4a03a49d724603a4103a3d03a3a00a3900a38d723603a3500a31c814dc3145b713d00939d6135009310284da704a02846028450283da703a00839028360283502834008310281e1f01200a50d315c009500285c01b5003a500285c01c5ed445ad245601c52d135ad035602b4e02b4d03a4d00a4903a4500a4103a3903a31cf14d00949b514500941c713dc21350392dbe1250284d0084902845008410283d0283500c5003a4001810cd36c03b60cc26c02a68b826402a6001a5ccb254bd13400928af1240286c00860008500181000b4403b48c9344c825cc7254b724c02a48c624402a40008480284400a38008300284c00b400283c03b58bf354c425c02a58b525402a50c324cc224400928ae1240285c008500082001c5000840 14 16383 6 63 11 2047 20 1048575
def cc_34_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xcb83cb01c689c601ba97934f8f088d048d0084126e2c6d025c22482820cf208020801b0b1b001b00148d14801382130112811182039c03800380010500020000 0x16b80283c00418002930018b800c580062a003141fa298009400049800a170010a000a4c00e2f0071480169c00b4d01d2680a914012ba00955004a4802504030ac0085501427002135f607c0083201c170020b40705800825004110020680102c01c5f00e2f00b16e168b402c570162b00714c038a401b5f851adc20d5c036a600b4f005a7002d34034be03a5b01d2b80694c0549e03a4d0152580a9240548e02a450152180e9040747e03a3b01d1b80e8cc032be0095b818ab80254c0529eff14d004a58025240528e02945004a1802505fc27e0093b7e09b8024cc0725e0092b01c9380248c030be0085b7d02d00615c050ac008530142780a1380509a0283f0141f0020ec01072008337a8190020c40505e0282e0041580a09c01046038220040f80206c7a034008170140b00204c012900294401426002120050880084001c1e3cc0d0076800385c01c1e2280d00169c00b4d004a4802504010b40185601427002135ec0980283e0041e80e0b80105a0382c00412802088010340081600da7806d2c0368e01b4300d2780692c0348e01a4301d1f80e8ec0746e02a33004a780252c0128e009430049f8024ec0126e00933004978024ac0124e009230042780212c0108e008430041f8020ec010740083701c1b0020cc0105e0082b0041380208c0103e0081e0040d80205c01026008120051c00a0d0036bc01b5a00dab006d480569c03b4a01da300ad08034bc01a5a00d2b006949e649c03a4a4512300e9080147c00a3d0049e8024e40126a00931004968024a40124a009210041e8020e40106a00831004168020a40104a0082100da7806d2c0368e01b4300d2780692c0348e01a430151f80e8ed1446e92233004a780252c0128e009430049f8024ec0126e00933004978024ac0124e009230042780212c0108e008430041f8020ec0106e00833004178020ac0104e008230040f80206c0102e0081300e2f80716c038ae01c5300daf806d6c036ae01b537c1a780ed2dee68e03b430052f80296c014ae00a530052780292c0148e00a430051f8028ec0146e00a33004af80256c012ae00953004a7802534012960094a004a3bd45180128a0093f0049d8024dc012660092f004970024ac0124e009230049100217c030bc0085b0042d00215c030ac008530042900213c0509c0084d0041f80e0f80107af403c0041d8020e80106ef20360041abc40d00106600832004178020b8010560082a0041380209801046008220040f8020780103ae935401da43bcd11b64b8d12546c92600a921dc48802a400042400a111d86d803b60741a23ac9b0054d0d226401530006971c04a8da24c6812200a1b0010c001b506f92200a090420200383442012007178038a4e935a741ab00ed380769a02a5a6f12b39c9380549ad723e015193985357e28a0292d5809280a179580a4e504a0042480a11801082a803a0141b00a0980504a0281e1000900ad5003468009387109a0020e0058a0df234 16 65535 7 127 11 2047 21 2097151
def cc_34_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xb983b30daf08ad04ad00ad00ab04ab00aa02a981992173cb71846c0b6391630152a12b4f2a021d1a1b831b01170816811601158115010e0e0d810d800d01001a 0x18a11f34000c084891b2428c12036c015b4460d90056c001b5c8f1aa0024e22c2680286c004300060400169800b48005a2002d0001291151440041c00a0d0016b8009400142e002140016a11925c01d2800a170036a1172500052600717a348b51845600e29002d340169200b45005a080e9340749203a4501d2080256a2c2ac0294e004a6c544f8012640092a01c9300a1380109a0284c0042480211401084008410041d00a0d80103c0081d0040a802048038bf2745b9322b80714c036be01b5e015ad80ad68056af2335600da9806d480169e00b4e005a680697c074b603a5700d2980e93c0749603a4701d2180a8fc0547a02a3b01d1c80a8dc0746a02a330151880657c012b71d157004a9c7053c012971b147004a180a4fc0527a0093b0049c80a4de2826a009330049880e4bc01256039270049180617c010b6018570042980212e20094008490142380a11801086008410141b80a0d80506a0282f0041580a09c010460081f0140f00206c0102e008131100900e570012900294401c2200ed00052b80095001ca62a04f0050b8008580142a002140070790f03400dad006d580169c00b4d01d2680e9140747202a310049e8024d40508c008450141b0020d5ec0680081e00409002900036bc01b5a00dab006d480769c02b4a015a300ed08034bc01a5201d2543c9180147c00a3d0049e8024e40126a0093100496802494010b40185601c1f0020f40107200835004190020c4010600382e004148020880104201c5f00e2d80715c038a601b5f00dad806d5c036a71234f01da5c44d1c0768600a5f0052d80295c014a600a4f0052580291c0148600a3f0051d8028dc014660095f004ad802568012ae01956004a980253e2029c0094d004a380251401286009420049fa984f80127600937004998024c80125e0092b0049500249c0124c009230042f806178010b60085a0042b806158010a6008520042380a1180108a0083f01c1f0020ec01074008378701b0020cc010640082f004170020ac01054008270041300208c010440081f0040f002074050780083000e2ec25154036ac02b5500da7002d280168c01b4201d2c8069440747a03a3901d1a80e8c4032bb061558109e8024e61826a0093100c2e8061540307a0083900c1a8020c4036b80283c00418002d70038d800c6800e32003182128b001c50014360021800506800b5c005a40020e0058d9024680163241d1820c8b001c50829b6410d8200298009400043400a190010b001818005a2006970036bd0235a809ab006d480169c00b4a005a3002d080747a03a3901d1a80e8c4012b500156004a53f45180526c0093501c970024880107a008390041a8020c40103a00815 16 65535 7 127 11 2047 21 2097151
def cc_34_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xa3867c4f7b81778877807780710d708170807080639a63016281610351205002500050004e044d814d013ca1164d1208118111011081019e0180000300000000 0x1c6c0163400b190038c00284c0042000317c018bc00c5d00daf806d74036b602b5900dab80ad54036a601b5100da7806d2c0368e01b4300d2f806974034b602a5900d2b80a954034a601a5100d2780692c0348e01a4301d1f80e8ec0746e03a3300caf806574012b60095900cab80a554012a60095100ca780252c0328e009439f89f8024ee7c26e0093301c978024ac0724e0092300c2f806178030ba0184f00c2700212c010920084300c210021040307e0083b00c1d0060dc0506c0083300c178020ac03054018270141300208c0103e0281e0040d80205c01026018120141a002520052893705c9902a4bc130010913c044004204e95a003ac00295c004a82b04f2720b8008589602a0021426c0993104401c1e4a80d00168801c5e00e29006d78036b401b5600da9002d380169b3724d9b122cbc8f4074733523501d188025340128a0093d0049c8024d40126200849004208020f401072008350041880a0d00107001c50005a02ac0b0038bc01c5a00e2b007148036bc01b52005a7002d366649a03a499612280e9066447b31235004ae8025540129a00949004a28025040127a009350042d0061580109a0084900422802104010720083155017002088010700283400e284b453001280008400051a002900036bc01b5a00dab006d4a5e69d2e34a961a34acd08034bc01a5201d254a89180147c00a3d0049e8024e40126a0093100496802494010b40185601c1f0020f40107200835004190020c4010600382e004148020880104201c5f00e2d80715c038a601b5f00dad806d5c036a73b34f01da5ce0d1c0768600a5f0052e80296c014ae00a550052980293c0149600a47005218028fc0147600a370051980257c012ba0095b004ad00255c032ac00955004a780252c0128e009430049faa44f80127600937004998024c80125e0092b0049380248c010be0185e0042e80213e6809c0084b0042500211e6008c00843004210020fc0707c0083b0041d0020de5206c00833004190020bc0105c0082b0041500209c0104c008230041100207c0103c0081d00e364951900369800b48005a2006d00010700283400db6002d70010b002c5e00e2e806d74016b201b55005a8c94d240368203a5d01d2c80e954074a201a4d01d22c90574012b318155004a88065363c28a0185d0042c806154010a20184d00c228060e80506c0281e00c0947d1500168917144 16 65535 7 127 11 2047 21 2097151
def cc_34_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xcb02ca02ca00c883c4889d4f9c02980897819603908b9080811f8002731a5b305a0259815901580257025700558344a2438243804203420041812da803550006 0x4980020c0050b80085000da85709400106001c5caf22c575150038a000958ad8aa00a1300108000c5f0062f003174036be01b5b00dab806d4c0369e01b4d00da5dc4d240368f6f34500da1806d04034be01a5b00d2b80694c0349e01a4d00d2580e9240348e03a4500d218069040747e03a3b01d1b80e8cc032be0095b00cab80254c0329e0194d004a5806528012936e14800ca380651ad428b63144004a1802506be27e0093bad09b8024cc0725e0092b01c9380248c010b60185a0042c80615c030ac008530042880611c0308c0184500c1f8020ec0306e0083300c1780a0b80105601827004118060880103e0081b0040b80204c0147002834004a400a5129c09800848ac022002100070794a034014220029000109067024ab2b4007580012b0029543309a554170010b14c0540042800e0f29006801c5a00e2b006d78036b401b5600da9002d380169b4e23d01d1cd4c8d40746200949004a08024f401272009350049880212801092fb046004208020f401074008390041c3ec0d80106a008310040f002048010700283400e2f007168038ac01c5200dad006d580169c00b4da892680e9269848a03a41004ae8025540129a00949004a28025040127200931004268021240108a008410041c8020c40369e01b4b00da3806d0c0349e01a4b00d2380690c0747e03a3b01d1b80e8cc0129e0094b004a380250c0127e0093b0049b8024cc0125e0092b0049380248c0109e0184e0042580211c01086008420041f8020ec010740083701c1b0020cc0105e0082b0041500209c0704c008230040f80207801036008170040980204801070028340051a00b1629268800a340051c00a0d0038a000a40a4918006d78036b401b5600da9538d3a9a6954c346a59a1006978034b401a5600d29528938074954824601d210028f80147a0093d0049c8024d4012620092d00494802494012420083d0041c8020d4010620082d0041480209401042008380141a00b160038a143230a19a2006d3c0369601b4700da180693c0349601a4700d21d188fe8a47744237a111980253c0129600947004a18024fc0127600937004998024bc01256009270049180213c0109600847004218020fc0107600837004198020bc01056008270041180207c01036008170040980717c038b601c5700e29806d7c036b601b5700da9d5cd3c076975434701da180297c014ba00a5b0052b802954014a600a4f0052580291c0148600a3f0051d8028dc014660095f00caf002574012ae00955004a98025480129e0094b004a500251df428c009430049f8024ec01274009373189b0024cc0125e0092e0049580249c01246009220042b806158010aa0084fa902700212c0109400847a802300210c010840083f01c1f0020f69e0780083b0041d0020de8e06c00835a081a0020cc010640082f004170020ac01054008270041300208c010440081f0040f002074036d802b68015b2006d800107002834 16 65535 7 127 11 2047 21 2097151
def cc_34_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xa81ca781a780a780a7809a9a9a80988498809782899c65496402581858004a1c342c3381338030071e241e001e001c831c801c801907042a0400038103010006 0x62f003177046bb7b359bb9aae04d470069b7f34500d2e80e964034aa03a5101d2480e904012ba00959004aa80254401292009410049500e498010ba008590042a8021440109200841005a25f516af88ac01b5ebd9ad5e8d58036a400b4e005a680e9240748203a3d01d1c80e8d40746200949004a08024f4012720093500498802124010820083d0041c8020d40106203a50004a800a170010a000b50004a800717af08b57745600e295d8d6aea6ac00b4e005a680e9340749203a4501d2080e8e4074620094d004a48025140128200939004988024b40124a0084d00424802114010820083900418e3517f168b787457c1a2980ed7c076b603b5701da980ed3c0769603b4701da180297c014b600a570052980293c0149600a47005218028fc0147a00a3b0051d0028dc0746c00a35004af806578012b60095a004abdf8558012a600952004a7de4538012960094a004a3dd051801286009420049f80e4f80127a0092f004970024b4010be0085b0042b80214c0109e0084b0042380210c0107e0083b0041b8020cc0105e0082b0041380208c0103e0081d0040d8020640102e0081500409802044050780083000e2f007148016bc01b5a00dab002d480369c01b4d01d2680e9140747a03a3901d1a80e8c6c427a00939b909a8024c40309a0184500c1e8020e40306a0083100e2e803164038aa00c5100daf006d740369c01b4201d2e80e964074aa03a5101d1e80e8d6e02ba00959ae8aa802544030ba0085900c2a802144030940184600c1e8060d40505c0182200da7806d2c0368e01b4300d2780692c0348e01a4301d1f80e8ec0746e03a33004a780252c0128e009430049f8024ec0126e00933004978024ac0124e009230042780212c010940084700c2300210c0107e0083b0041b8020cc0105e0282e0041580209c01046008220040f80206c0102e0081300ca2002d50074716c234ae0a20064d001070028340062e803164018aa00c51b69aed88d66ba6ab6b35101d2e80e964074aa03a5100caf0025740329c0094a00ca300250ac027c0093aad89b0024c80725c0092a01c93002488010ba008590042a80214401092008410040e8020640102a00811b312000a170010a16635400d2600291007251651240041400a0900169e00b4b00da3806d0ed249f6824bb3923d9090c0347e01a3b00d1b8068cc0729e0394b01ca380e50c0327e0193b00c9b8064cc0725e0392b01c9380e48c0309e0084b00c2380210c0307e0083b0041c8060dc010660083100c178020ac0304e0082300c0f80206c0302e00813004ac006970036b962358b09aa006d40012b160154 16 65535 7 127 11 2047 21 2097151
def cc_34_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xd401a8034026702cd039a03281e500c7075c66b805602ac015409f9615d32b004a189400f861f003e007c0098c13002600441038a070002180400001 0x67916001c506485319d04c664d1000a3400a0f000a406648c00282c0069419724800690001b5e698d69a2356006d49a034e67cd299c34666cd099a24a66091800a3e0028f40095a6585580393e0024f40392e0024a4009220024840383e0020f40283c0020b4008250020e19403464853000940006d3c01b4b006d1c01b4300693c01a4b00691c01a4364c8fc03a3b6448dc03a3300253c0094b00252800947006518009430024fc0093b0024dc009330024bc0092b00249c0092300213c0084b00211c008430020fc0083b0020dc008330020bc0082d0020ac008270020940082300207c0081b00205c00813a6117e9445ba4515e8c453a2cd7c01b5ea24d6e8235a9fcd5e6835698cd4c01b52988d3e5834e954d2e4e34a92cd1e353468c0d0e2834289497c03a5b88895c03a5387893c03a4b85492a112477e891803a430028fc00a3e0028f5f715f00256def15a7a455dda15600254dd514f00252dce14700250c0393f00e4f80393d00e4bc0392e0024ac0092900248c039220024840385f00216c0385700214c0384f00212c0384700210c0383f6ec0f80283d69c0f00083b0020e40383700a0d4008336540c8008316400c00382f2f00b40082b00e09c6902500208c0081f00206c0081700204c0196c6005900195c0025618e1540025417d15c5d85517b14c0025218c1440025018a36c00ed818926c0029818816c0025a1771640025800195c5fc5517c14c5d451001a340064d003b48618d1000a486149100194c002521841440025000084800e11000b5400e8e001a340064d00083800a0d000c50 15 32767 7 127 11 2047 22 4194303
def cc_34_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xc60e3030071d98e047022070c18604302180f467a03d01c88e406e13701a84d4066133018061aa08104002001000218100002000 0x63c01e50dea400052ce6b5ee635ae4b56e4352e3b4ee334ae1b46e13420063e0063d0063c01d4adf9460053e0053d0052e01522df05ade05601c3e01c3d01c1e0041901c1200411d914401d38dc934d893401638db23401d38da93400438da034d924ad8a4601e3e01e3d01648d7a44d695c01d5001d38d5934d4a4c0164000430dd34fdc34bdbb47d9b430164f0164b01647016430163f0163b016370163301d4f01d4b01d4701d4301d3f01d3b01d3a01d37d813601d330052f0052b0152701523d704f0044bd604700443d503f0043bd4037004330142f0042b014270042301c1f0041b01c1700413cb95400520d2b5cd2350d185cd0834 13 8191 6 63 10 1023 20 1048575
def cc_34_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xb605b02d81642710b801b04d80661a9293849c0462220510084128693049804c02600f106842c212109004801830618300180003 0x774d43b848800c5e0062efa0d37cc68a01a5e01d2c806948074a201a5000d2779492403485e424100d207888ebc246de015e01cacf7c548072a3de13aed89b0024b80125a0084900420ef00b80105396022004108060817a03a6a015eb9a200291001481d7230d5816764d63b06a1d434c01da4748d100768003a48eb1226a80f001060008380141a74d160038a00284c0042000293001471d435c01dac748d50076a1d1348e81a073c970074a00094001c2e0021435007800830d192272cd73946a001a5cd68ae6f4150070299d234d589a70491007241c5458e2228684933804880392c0049200290382471c0230 13 8191 6 63 11 2047 21 2097151
def cc_34_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc0d44d40d4097f9609417ad7a07a07437407406e36e04554404403c43a13621ec1831801230e20a20a0062003000000 0x80492a002467fc8f9fe23d840d6a0e35600ed3803b4d83096a0925681c93800a4982090800a410029020723e8148e6032328088c5fd2307c8569db1567f0538009497ec5080094100e4b80392d00a134028456fc0b80282d6c00b00282566008800a507e4da001b60006d7003b587b0d5001b5000e961f82547c45500085800e151ae03c0020c001c507d45300084000694001a4000208001b5e006d49f634a7d0d19f324a7c891800a3e0028f5f1156002555f013e0024f40392e002489be03e0020e4008320020c4008300020b4008257b8d71ed35000a1700085000297000a486b40b001b6c00eda1ec364006d81eb358006d41ea26c00e980009580024a1ac03c0020c001a4078c8e00182079c941dc1340060800193c65c0c1bd03c0060c1e334c00650001b50006d0000830 12 4095 5 31 11 2047 22 4194303
def cc_34_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x84d8408408407e37a276270370047544144040228c2232201c31c01821801801231010a30a0062060041002000000000 0x442d62206a0ea34c003a43a4d1000e810ba44002a443e5100089001c4400e1e3260c21c6a10da5c00a2e4088d002869033440031a0019020646001c2c875ad434d5a1969d0c34285d230079161647c01e3d7ccad3bc55803a7c01d3d002948014840387c0143d00e1e0050d59a0640142d00a1280193000c90c9020751ae001d61d26a800750851a4426d0003c910915c002a80074b003878c88308352c4028c1b205907a50770a23620b20d6b100a3082da8414940028b9032300032640c8f0028490323c7041e408931c0078cc830 12 4095 5 31 10 1023 21 2097151
def cc_34_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xe60e03e00e00e00da3da0da0d249fa9e09e09a29a08a88a08a08628227e27a27813de3c036322a2011e106c060022001 0x23e450002d32370408ed1623a450002d32384580071423714c00a13001c5e92916a494599211624545600714a444510071424234e8c4d364024e8fc935f415a78455a3d14e8f05363904e00a1340284c002124028458d810800841002100bf02d1b4096344508cc9322a45c8c9152023548c493003a3c0028d1c204c66c1022e3447b4912013440028d1ed3508008d1d7344002912063448bd17a2d452880d361834a80cd1a133457f4d1001a5e8b096a2b256006949d424e8a893403a3e8608f400a3a0028da292350028d003a32760535d014500e4b40092900e4940092100a0b40082900a0940082100694000a4000608227368006d8001b5c002d61ec354002d40009588985500383c0060c000a5c00296001b6c002da1ec364002d8224358006d422316c0025800386c0021800383c0060c20634400291000a30 12 4095 5 31 11 2047 22 4194303
def cc_34_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xd00ce1ce0cc1cc0c82a149e19a28a886286086082282080149c4423c426b260203200200200146086080042040002000 0x28f0028340028f25a124006d7a6135a980d5801b52958d3a2a34d86492a0724697c8da5e2359744da5c13500a0f65b03a0020e4008389640d80283500a0d0008318cc912063440028d25745c9091520535495893000a3800e8c1c604c67c101ee24478c55253344948511ee35c95117a51452884d361434500697a5025a93c95801a5274891a4224500e8f800a3a0028d803a327d8569e2156764535d114500e4b40092900e494009213000f46e03500a0b40082900a094008217140f19e03090cd62343507100f0018309355a24c560750d72423488c8d01cf25c8485700385c002141c303c6700c001b5c8ec1723805074d171ee35c91c9724615c00a1700085090d171d335c9049723e15c8e81700185090d14000a4c90514000a4c 12 4095 5 31 11 2047 22 4194303
def cc_34_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x9629039009009008467e37e07a27a07437407407027007007007006846806806233383203202e22e01e80c9063060003 0x27a450002971ed35c9bc1726b0509e9171ee35c9d49727215c9b81726a0508709220a24482c8d21c23a9dc8d800b5c9d49426d05c003172722500031726f25c9b89426d15c9acd726a35000a1727e45e9911767d35e9f0d767b35c984d66453559e4d4a783519d8d427425e9cc9761a23a8248da7115e9c05766c05e00a1740285c002164028559a4148008510021426745099897001c6c9951926424c7905900092800e491c804c006102573588a8d41d23447589121f1440021200384471c0f1a00307b4d300083800a0d000a4c75c8f25a024 12 4095 5 31 11 2047 22 4194303
def cc_34_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xff35c27a5a5cb009307220a185c30083070209d85ba027204d42198231045c0cac191881e893c026820c81190032006008b02158111341e082c2000b 0x1c5ea8d16aa245600714800b4e002d363f24d00e925d224500e906a123da808d40095aa7c5580094d00252400945002504009390024c40092d0024940084d0021240084500210401b5e990d69ec356006d49d434e8c4d29d2346958d0803a4a85c91800a3e0028f40095a7c45580393e0024f40392e0024a4009220024840383e0020f40283c0020e4008350020c8008310020c00082d002096c545fb0d16ec0457af114eba35f00ed6eb835700ed4eb634f00ed2eb434700ed0c00a5f00296c00a5a00295eb025600294c00a4f00292c00a4700290c00a3f00e8f800a3d0028dc00a350028cc00a3200257c0195e00256c0095a00255ea915600254c0095200253ea414e00252c0094a00251e9e14600250c009420024de9d1360024d40092f0024b80092d00217c0085b00215c0085300213c0084b00211c008430020fc0083b0020dc008330020bc0082b00209c0082300207c0081d00206c0081900205c0081500204c008117b8d300284c00210001a4000608001b5ca6cd629a354006d42543488bcd01e8164002562991546e80f00183074cd600283c0020c000a306e40b288368006d826134ca5cd22963448b0d021025400e922952446e00f0018300021600285483cd11e7154a4cdb250368914d9292360838911e61546dc0f0018300068c00092000a0b000820006d41ed34000a0f000830a1c962532488b890000a306d40b001820a1896001a5094892001a306d00b001820a14da001b60944d622d350006d3290348a3cd1001b4000e9228e2440025228d144002120038446cc0f001830a28da001b607b0d51f82548985500085800e151cd03c0060c266254a291b27e464006931e516400e4b000920730131a6040834d51d3244a1cd12861440068e0009380020e00283474d16288459a151462735d890d561d34a830d19ec2569f89568424e94092a832468b090801a3e0028e800a360068c9f915d7ac5540392d0024a4039250024840282d0020a402825002085cb03c6940c27a35899cd41ca03c6900c28146ca0118001b6c9f8d62653507a89b22316c00e1b0008607240f1a2030 15 32767 7 127 11 2047 22 4194303
def cc_34_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x8103f89d54ea06d436818d4c605952c813d49e04f02780f647a03731b80d826c03318ce86403201808c000ac0400108080002000 0x1a380064d003b48afcd1000a48af89100194c002522bd1440025000084800e11000a58aec9500196caac5900195c00256273154002542b926c0029800196c0025a1ec1640025800195caa85500386c00218000a48adc912a615ca84551d414c0025223f1440025000084800e11003b40ad497000a509785700095874855000950a94532a014485c4d000c5e003176b334dac8d1403a5900e946b115e0025740194e0025080093aa7c4d9f1126002494008490021040081900204400b540068e20b2340064d00083800a0d000c500031400095000214000c5e003176af35daa0d66a2355ab8d46ad34dab0d167325d006965ec255006946ab24daa89140095d00256400955002544009490025040085d002164008550021440084900210400b44006d7aa835aa9cd5801b52002d3800b4da98936a52457508f403a399788d403a31002524009410024f4009390024d4009310020f4008390020d40083191c97000b40 13 8191 5 31 11 2047 22 4194303
def cc_34_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xd405a40abd1d780ae035c02b40c89c910122021c543808602f829f003d817b00e621cc039016f06ca286268c0018001e243c005840a0214000448001 0x2930038240028e002834b8916ae1456006d7ae035ab7cd5801b5200ed3803b4d00e92803a49b7891803a4100e8f403a3a0028e400a38b788d803a350028c6cf14db2c515d413d0024e65c1350024c40384d00e1140283db740e8008390020e00383600a0d4028340020c64615c006d4001c5eb6d16ada45600714ad935ab60d5803b4e00ed3403a4d00292403a4500290403a3900e8c63c14d002525d2145002506ce13db284d40284d002124028450021040383d00e0d40382d00e09403b58b58d5001a6cb5499001a5c00e962702540069400085800e15000c50b4cdb003b600069b003a687b099001a60006972d2254002541f1124002d1003b48b40d12cf25cb38951d424c00e9223c24400e9000384c002d0003a3000e0f2cc35c00ed425c25c00e961d225400e942cb24cb289100385c002142f545fbc916eef457bad14c03b5f00ed6c03b5700ed4c03b4f00ed2c03b4a00ed1ee734600ed0c03a5f00697803a5b00e96803a57b8c95803a5300694803a4fb7093803a4b00e92803a47b5c91803a4300e90800a3f0028f800a3db5057c0095bb4455c00953b3453c0094bb2451c009430024ec0393a0024e40393700e4d8009330024c40392700e49a9d12500e17c0085b00e15c0085300e13c0084b00e11c0084300e0fc0383d0020ec0383700e0d40083300e0bc0282d0020ac0082900e09c0282500208c0082100207c0081b00205c00813acc99000a58b1c9500196cab45900195c002562c6154002542a814c002522c414400250247154b08db003b60ac8952c116c0025a2a21640025800195cab05500193c 15 32767 7 127 11 2047 22 4194303
def cc_34_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xd901b2036406c80d901a61aad42b555600a4114802900491292012009f893f007a08f00990a32006400c80101220003c08780021a030206000018000 0x3a38bec8d000938be84d00083800a0d2fe34fbf4d2efc347be4d0c03a4f00e92c03a4700e90c03a3f00e8ec03a3700e8cc0094f00252c0094700250c0093f0024ec009370024cc0092f0024ac0092700248c0084f00212c0084700210c0083f0020ec008370020cc0082f0020ac0082700208c0081f00206c0081700204fac45fea516fa7457e8114f9e35fe70d6f95357e3cd4f8b34fe24d2f87347e0cd0c00a5f00296c00a5700294c00a4f00293400a4b00292800a47dd891800a450028fc00a3b0028dc00a3300257c0195e0025777015c00256c0095a00255f5f1560025573715400254c0095200253f3314e0025340093f00e4f80093dcb04f00093b0024e800937c7c4d800935c1c4d0009330024c80092f0024b80092d00217c0085b00215c0085300213c0084b00211c008430020fc0083b0020dc008330020bc0082b00209c0082300207c0081d00206c0081a002066ff01800205c00816002056f801400204c0081100697003a58bd895001a50ba8d5003b48bd0d12e225cb64952e024c00e922f324400e90246154ba4d12f126c00e9a2da26400e982e124cb60912f016c00258001a340024e00193c00ed22ee34400693003a48bb491001a40002522ec14400212003844ba8d6ae935600ed3803b4d00e96ae4256ba093803a4db788f803a320025240094100e49a1712500a1340284500a0b4028250068d00093800f17803c5db98d76e0359b68d56e535100697400a5900695400a5100e92403a4100e8eae42369c0574009597b055400951b54536d214500e4a80392600a1740085900a15400851006d1000a380020e002834 15 32767 7 127 11 2047 22 4194303
def cc_34_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xda06d03681b40da06d0338d9c0ce067033819c0ce0611b081840c206102d8d6c0b60580ec00c285c12e01682b015802b05406028 0x18da3882d1a0014e31a26800438c641a62ad73146a18995c002a8624170008a18824cc3d220014a30e24800428c34126164d00087185034c79a7e3ad2f1c68f8c343c5d27e2c92f1148f86243c251fe108ee0846f14a33002a780152c00a8e005430029f8014ec00a6e00533002978014ac00a4e005230022780112c0088e004430021f8010ec0086e00433002178010ac0084e004230020f80106c0082e004130021c0070d30346181124c091a606d1000a5180924007a7803d2c01e8e00f430072780392c01c8e00e43c191fe0a8ef0446f80233002a780152c00a8e005430029f8014ec00a6e00533002978014ac00a4e005230022780112c0088e004430021f8010ec0086e00433002178010ac0084e004230020f80106c0082e00413 13 8191 6 63 10 1023 21 2097151
def cc_34_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xb102bc2af02b81ae02b80a429eaa7a01e8079059546501940650194065017c637a0d813210c413100c402c14b002c0098626008842200022 0x19f924cf8126780934049d9ea420031f0018f73b25b9d125ce41f0010c80085a00425d79a7eb8d2f5b68fab343d5527ea892f4f48fa5243d1d1fe8c8ef4546fa0a33002a780152c00a8e005430029f8014ec00a7400537ce09b0014cc00a5e0052b0029380148c0089e0044b0022380110c0087e0043b0021b8010cc0085e0042b0021380108c0083e0041b0020b80104c00c9800f5ecd9ad66ad5801ea40074e003a6ba88f403c732f23500f1880152800a939a146002a0e684d800a6a0043d0021c8010d40086201e38cbd1a0014e32e2680043800e1a664d3f3169798347cb5a180793c03c9601e4700f218078fc03c7601e3700f1980153c00a9600547002a18014fc00a7600537002998014bc00a56005270029180113c0089600447002218010fc0087600437002198010bc00856004270021180107c0083600417002098018d1ed6a00055000a2e00114000c918ab5c00328626573270b800450c952661e91000a51871240021464809000c71859340021c6440d001ebd95b5aca9ab003d49d469c01f4a00fa34acd0b294bd9425ac992b64694b2149d8424a8212364090800c7c0063d0029e8014e400a6a00531002968014a400a4a005210021e8010e40086a00431002168010a40084a00421 14 16383 6 63 10 1023 21 2097151
def cc_34_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x8cc62231088426110167b2190c864321909e4c2613098371a0c23d1c0a842200c80c0000 0xd009a6ba4d33f2699f034d691c6b28d33d28800538d609a0010e357069a9b5cd49a86a257000aa1a805c0022869c9334d48800528d30920010a34b0499e034ceca20014e34926800438d201a6888c33a269a1924d0d1a688d1000a51a1124 9 511 3 7 10 1023 21 2097151
def cc_34_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f063428c062828a0220288021826e61b806c09b006c01b0044a0f473a0ce803a00e803418cc13300c813200b062c00b0026189802408024 0xcf01133b154df80d33a154de013000840de80f800832ce41537804ce08d7b7f352002d3800b4ddf48f77c2350025740095ad8055800955ce05537b14e0025377914ccd04f80093d0024b400925ddc138008420020f400835002068008160020e375034006d3c01b4b006d1c01b4300693c01a4b00691c01a43dd08ff7323bdc88df7123300253c0094b00251c009430024fc0093b0024dc009330024bc0092b00249c0092300213c0084b00211c008430020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c00813002d5003a3882c8d3611440064d00083800a0d000b5c0024e35d134db48e36c2340024e3581340020e36b03400315000a5c0031435335cd4457000950d9817000850d909334d2440024a34c1240020a363024d849434024c00317800c5d006d7736359006d576f351d78d376e349d6cd176a341da497403a59ca895403a51da093767249d9491762241002574009590025540095100253400949002514009410024eb6013600217400859002154008510021340084900211400841 14 16383 6 63 11 2047 22 4194303
def cc_34_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d54d8a4551e28e0c60a2091008233941b4ace66132d9954c8b04312180f0e5af2c0929c9023691720a8844808d03081800c0003 0x196cda05900195c0025639f1540025400393cca44d00181800e05000a5c0028d00196cd9c5900394cca05100393c0024e39d1340024c00181800e05353154c544d1ed144d445131312400314000a5000a1700085000a173970540061336604400e0b327024e6d1b39a460e649b000a60e605b000968ca8590009600065736515400e4f326134e581b00086000606003814d9055001944c944d00181800e0500195cd345500393cc3c4d00181800e0500195cd305500393cc384d00181800e05000a5400691000a340064900082800a0900185cd8c1500383cc900d00182c00a0939435ce4cd5000a38e488d00196cd885900394cc8c5100193c0024e3911340024c000838e400d00181800e05349154c2c4937e144dd417348054e340f00283400e0b322024df495000a48e389137416cd1c591d414c002520039440025000393cc844d000848e301130601800e05000a34dcc5b34616400e53308144e284d30501800e05000a40e18d037c244dc85b345164e205700393c8204d30401800e05385234d1055206134c0c06343144c0806385344d085500393cc04063864540028e384234dc45b34116400e5332014400e4f0009389584d000930c0006003814d0055381234d844d380034 13 8191 5 31 11 2047 22 4194303
def cc_34_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xec03d803a027400e801d0039027181e203965f2416480c9018e0b1c04dac4c9e96050c4218041046a30d0096872d004e189c010071a0c261c0888002 0x3bf02477a8b0007141d90a600384c0036a0ee8d2000da03b9250001498002d3000e2f3c545a7828ac007148005a7000b4d78049aef8925de122bbb2410012b4ee0559db8a700094d76e27c0024e40049900093176c09c0021340142600082d00104a0020e00c81a3b214c001280006d3c00da5801b4700368600693c00d25801a47003486ed08fdd991dbb123776046600253c004a580094a00128e006518004a180093f0012760024dc0049980092f00125600249c0049180084f00109600211c0042180083f0010760020dc0041980082f00105a0020ac0041380082500104600207c0040d8008170010271c117c00e2f46e45b8d88b51a115e2a22b44f4530038a5130d7e251adc473578846a6002d3c005a7000b4d87a4bf0e496e1a12bc2a25385249f0889360f925803a4983648e8d49160b921803a4182847f0448ee0711bc0c23380c2be00256e008ad3fc1577d22ac00254df40a7be514e66629afa04fdf289f00093b0012720024cdbb09900093159225e0024ace70938009232b40be00216c9f02b8008537c809ef5413801426bc704c001096002125e3023802845001086ed410800420baf04023607e0020ec7e01b80083318205e0020ac3c81380082300103e00206c0040b8008130018a8e0891000cb635e16475a2a8cc84f18f09a0018185fc028d74551d589e000a487544880065b1b70b233614c001290006510004a033113c63a2680060617e80a000c507502d8006571ad8aa33013c6382680060617e00a00195c6da2a800e4f1d309a001818007028e0491000cae36c15474827882c4d000c0c2fb0140032b8d605519709631a124003030be8051c00a200185c6d60a80060f00141a00382c632048e94d21d19a237f254001490e8891000cb636a164003298002521b78a200094065a278c604d0004243a1044003030be40500062a000a48 15 32767 7 127 11 2047 23 8388607
def cc_34_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xba05d02e81683b40580ac01543a80bf55f80fc07e03d09e80f406e33701a84d406a033099802e80a303081800c0060000c000000 0x3dd458f71143bf34c002d33da04cf3cd4000a3cf605400094cf8d17be245af8115bdf452002d3800b4d002d3000a4e002937de14d00e527db14500e507d905af5c15bd604ef20137d602e0020a777022002087d205c00214002a4c00291003928f4049000828f3c09002b48f34d13cb25cf2894002b4f00ad2c02b4700ad0fd424ff4c92fd1247f3890c00a3f0028ec02a3700a8cc0394f00e52c0394700e50c0293f00a4ec0293700a4cc0392f00e4ac0392700e48fcc04f00212fc904700210c0283f0020ec028370020cfc802f0020afb602700208c0381f00206c0381700204c00c5c002d70fd15ced81700284c002103ba1540024c3c425cf0c943c205c 13 8191 6 63 11 2047 22 4194303
def cc_34_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc2ca1b0daa3a81a61a41a409e39e09e09e09a29a098196182a8207c37637603dd3062c22c016b0e40c10c00c0025001 0x1690f2c0f1e5026001c6c66c8d100119000e303ff4580038a0ff8db1fe9b00009580012a00024e1e48260008406c2460f3c13000c203ba040003080d84d71f69ae000a54756498cfc511f880c3f112467c288fb49359e922bf523e7e847afcc4a9f90933d803e772064fc00a9f7813001b507da4a00060c000628001b400030600031780062e801b5e7ce6b2006d49fd9a8801b5000369cfe8d2400da13f93417f04bcf9c965fb9293f62517dc4a0fb0935f5922800a3e00147afa84f4f089a800849001082f5c0f80041cbb80320010620060c00062e000b4c001290002501e402e000850003498d848f0005a7000b4d7ce4b4f9895800527000a4d0014980028f80051ebd604e76e0840031700042c0028540010a0f08d1000dae3cb25c7c22b800e541e902e3cf024 12 4095 5 31 11 2047 23 8388607
def cc_34_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xde2d64d22bcbbc0bc0b82ae5aa2a4398698094280a7e17a264b6405e35e05a25a058152336e3603032e12c10b1024001 0x3dd05c77a0a09049720d1283dc05c0030a0002d20005a041e56883aac000f170e89ae24024c83048103c5720e02e0008507b6098ef01020d22841924c0076b1060d511f92e00385c7760a000a0b000410002a4c032480df80c20b1ae37d1400070b8ed01400041c41503400128000e132099ae003b500014b800e960e912a000a5000125104849001c2e3b3050001498002d21d9018003c5c0018b07491500062841024c00748103c570004a837c130007098ec41020692e00385c7600a000a0f000418000b50005690006d000041040b4680038c00071720522c4004540038a1024d62041aa4041540012600021620382a3cc04c001080006d41b09280008307b409800293000e2f001c5200169c002d36029269f42458082ac002556018a700094d80427c0024c9ec8270008490010840021040042024725c0074a000a17000428000b5c 12 4095 5 31 11 2047 23 8388607
def cc_34_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc3e8ae61e60e03d08cc2c82c80c42b48b02a84a049c29c09069008658226305855425215015005004c219a161122009 0x1b4087e4800060c000e2e4414588808a800714213126003a400012b10f855001c260018403a648874d16001426000840878ad00075821d92e003a588744a800e94001c2e00185000109000a1100141e00083086c6b000ad421c23642846848a8c90dd1821a8360008600070980061021792a42d1240036800024c00141e0008300038a000e90001426000840007098006102179ac000b4084a47800e8c001c1e00183085a8b109093000ca000384c00308000a53000ca0433568003ac108cd7001da843225c0034b10c495000d2843024c85c4880024a21609200385c0030a00020a215812003b5c8424b0900951ef02e3c005000107000a0d12392e24724484a48909049000daf42835a84e6ac006d4801da7000b4a00168c00ed0a1312f4232528264950409192011b1d223580a2b4fa8558ea09e8009394b826a0024c5660969cf12500507a0020e40141a800831832468002530004a042135c0076a0748951651224121240070b8ef814000414420024 12 4095 5 31 11 2047 23 8388607
def cc_34_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xca0c43c40c40c40c40ba5ba0ba0b4389688088084284074874070258c5614c54a146230b2a32622031a306a060003000 0xc5c8bc2a11641700062e45b25c8b42b800e5422c82e45725c8ac4a000a17233a2f45045d8cc6bd194d763212f46325d8c44b800e9652292ac5f2520074a200e9422e8af45c15d8b00bc00a1740142e0008590050ab154148004288008508a66b914894000eb64515648a06b8fe45900049c3fb1347be0b8006140005a000183089c8d000718000e2e000c588008a8003141f60b200095889a2a8e084c1ea02600184000326912cd71f389e0009307a60b8006140005ae000b587a40780071b0006344004640018c112516000e2844816c0012c0fac551e882600184000126000a0f00041800384c003080e044c1e8026001840005498006901c001844635c88a4711108d1bf8a00009387f6268f3817000c2800083888606891c9700142e000850 12 4095 5 31 11 2047 23 8388607
def cc_34_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xf301e407c806d18c0358002f41de01ba05700adc0cc9e4e9698090c4a1013a10720484c0f821b083208385860209061200181830006000c001800006 0x31400062f000c5d8ca6ba006d66001aa801b518fc69b1f4d163e12e803a598f04aa00e944004ae8009590012aa002544004a48009410010ba0021640042a80085100109200210400e2f45045a8008ac007148005a7000b4d47e49a00e924e9122803a410012b50105599a0a700094d66827c0024e40049900093176c09c0021340142600084900108a002108004208008403dc6b800a1700042800283c00148000a0b000d20000820001478006d7a3c9ad4783560036a400ed39189a51d23460076851dc92a3b123000a3e00147a00256a3a8ab00093d0012720024d4004988009290012431d00f80041e80283c0010720020d4004190008310010600020b400412ca845f94e8b729515e50229c9d35f9366b7258d5e481a9c8e34f918697228d1e441a1800a5f0014b60029680052bc832560014a600293e3f927000a4d00148e00291400521800a4200147e0028ec0051b800a330012be006578004ad80095a0012af1ec558004a980095200128f1e8518004a280093f00727c0024ec0049d0009378e626c0024cc0049900092f00125c0024b40042f80085b0010ae00214c0042780084b00108e00210c0041f80083b00106e0020cc0041780082b00104e00208c0040f80081d0010360020640040b800815001026002044005a4000b408de8d00071820022a40835489a2a80021623882a3e304c00308114cd5237ab64675640036b8fe8591f389e0009307c40b8f14140e99ac44e45d8928ab000d5a339aa801b4e001694002d1800da143c2598664a30a08f401d1cc6d23500746302c575ff8aab3613d0012730284d40049880283d00107200a0d400418be103c7880611851622922800384c786080002d60005a8001c6c8ce8b1145141ff1b646b26c8d44c11205b2348360008607c0098f04100005ae4612500016b91809422d82e003c5c8b40b915c14230a2e46035c48e4b917857001c2e456050 15 32767 7 127 11 2047 23 8388607
def cc_34_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xb60aa6a629e49c19c09c09c08c88c08a18a086286072a7206c36c05c85c04a94a04624034003e13c1154121120120009 0x29624f92a00195c0012b1278550004a800282c00104000e4f00049c49c1340012607b85124d2364994609302d80025a23c0b200096092e0d800218000ca6001a4c003249254d724a1aa000a389264680064f00049c4921340012600020e24881a40d14400109123c1100051c48d2340072991dc51001c9e0009384622680024c2449a048b25c0014a000e570004ac1d21540012a000e4f23b09a48945482c268002d51b08a20019340018a00020e00062f000c5d9046b321cd46431a6c853459082bc00257400ca70009490012840025060209b0009350012551d449800424800841001032002045d589a48235a9026ac002d38005a6b3414600128b2004d80049ab79134 12 4095 5 31 11 2047 23 8388607
def cc_34_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xa805500298152818b351602280c481840b06060c041808300f229e403b827602da25a02b2831c9238004c4880310000e241c0038007000e000038000 0xda84bf05c0014992f409102126001c5e9848b530515800e29003b4d00169200ed14005a0cc025a97c4ac97c938ea126cbc23e9764648f0534004a49d2145001282b404b4eb09280284d00109200a114004208c902d0f804b2e49300049c003b48970688b3c970ea1264b71240016892d51625a22a001b6c9666c8006d719b1ac45c3540036a00021625902a000b446c2288003142582364af4600036d8cd8da2001b2001b600036b92b8d520209a000b5c0016984544d00042400284400169800a0f00041850045f9fe8b73f915e7d229cf935f0036bd3d8d6e779ad4ee3579d06ad380d4c00da9000b4f00169c002d366e92fcda25b9aa4af33894e66127ccb24b99448f32490e6311fa5823d98847600e8e66191bcba23596c46600e8c6588af80095b95a2ae00254c004a5c7f14a001292fa051df28a3000943001282fa04ddf289b47a13559a25e0024acea8938009232be0be00216c9f82b80085323809e00212c7f02380084395807e00a0f40041d80083995606e00a0d40041980083118a05e0020ac3d81380082300103e00206c0040b80081390c4c80029625492a00196c8fc2c8006570004ac4651540012a12089300052044614494c4d80029824292a00196c0012d1000590004b000195c8fa2a9290d22519a2000a4894448912c510004244a1044 15 32767 7 127 11 2047 23 8388607
def cc_34_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0151289d1096d2c250c918e4f69e0bc0780e89c8b905f4b491d2033a6560a092216e2483183306000c00000 0x3d726fb589bcd5000f500038e0004380050d001f48980d126e24c0079226da4400790000e3448c95001d2897e4926cb6c4c2da260b649b0d8001e3897c8d26b96c0015826b06c00118000744003d10005480034e26a25c9a69526924c00392268a44003900005289a04900042899e09001d3897a4d001f4c001d20007443a8d0001e48978910005389904d00043899a0d10cb4c007d01c4244714d7103a3c0078c001f48976d10ea24c001920006440079000052896e490006380074e12d1343b0d7001f4c98a9212fa449904d00043898e0d25ca340070d262b4c007d012f244007d712fa3c9708c12315c00517000450 11 2047 4 15 10 1023 22 4194303
def cc_34_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xba3ba0ba0ba0a2c9c39a19818c68a18818428408408025d25445215015004c24c01d81c0182180180180123120009000 0x75a6d93d0d6000da8001c6c9d48c8cd8d30005a4000b440036813f48e27e11a0009389c42680020e27d81a4f83680036c0cd4d52739aa000a389f08d93b5192579ae001b4c7ce2893dc4d2759aa000b5c0016893c451278926000a3c9ea8bb3d11559a9ab4ed3556de69d3ccd353091e803a399e446a00e8c6410a53e71469e026d0284d40141e80083900506a0020c400db64ed3589cc6a0f984d0005ae000b5c9d66b938c4d276a2f33645d0036ba002d6400daa800b519d86933a8d067492e803a599824aa00e9462e0ae8009598002aa002546598a6cae145902274f984d80142e8008590050aa002146739ae4e31340036b938cd500051c001c6c9cc8c92d4d719b1a64e52389c84693884d00041c4e1034 12 4095 5 31 11 2047 23 8388607
def cc_34_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc01b40b4846900cc0d98032c0e580bf197e02ec25d80b9057202e404f9a9f013e02780ce817f3cfa09f403c847802ee05d413a01544017242018008 0xa26099434112890ae50c154a122980025228f0a200094000109147411001ca65051440072780024e28d89a0009303ea2894655a000eb051825c0014a145c570004ac5071540012a1444532858a200393ca0826800e4f00049c515134001260002d128981a001c5e0038a4006d7800dad001b560036a4002d38005a6d1224da2248b4248f401d1cd10235007462002524004a080093d0012720024d40049880084d00108a0020f40041c8008350010634340d0005a0001c5e0038b400715800e29001b5e0036a4002d38005a6d0e24d00749341c91401d20d0c23da1646a002574004ad0019560012aa002534004a48009450012820024e40049880084d0010920021140042080083d00106a0020e00141a001c5000128000a13000420000a3400507800290001416000a3c0036bc006d6800dab001b52a1269d420d2a839a35063420034bc00694a8292550424600147c0028f4004ad00195600127a0024e40049a8009310012520024868181f00083d0050780020e40041a8008320010620020c0004168008250038be00716c00e2b801c530036be006d6c00dab801b53a3869f468d2e8b1a3d143430014be0029740052d800a5a0014ae0069580052a800a4f00149600291c00521800a3f0014760028dc0051980095f0032bc002574004a7d0f14e001296002528004a3d0a1460012860025080049f80393e0012760024e80049bd021360012660024c80049780092e00125a00217c0042d8008570010a600213c004258008470010860020fc0041d8008370010660020bc0041580082700104600207c0040e80081b00103200205c0040a8008130010233d4da000db03a83540038d93b119000da6000b48001688cd8d000049c4f7134 15 32767 7 127 11 2047 23 8388607
def cc_34_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xad0b5806a815481a9014e0a686cc81990130065c0cb019405122e240448085090a020c13c8a7900ee09d80bb007208e205c4037036218b2254c30053 0x5aa20b2340032680020e00141a000c5048e4894e809000d2853a15c0072a1505152a01b6261368a7e6c94f8d8000dae53d354a784d800e9800049c53b1340010714e40d0f71225363440074907b8d7000ca8001940a6e8d94d518001db421a364a684d800e9a299932003a603bc2680024a29909252d4544164680064d0ee89252d3403b82494c11b297a34245464a5c8c14b0d5001d34209264001290784510ed8921ed244a4824886c910f69a8003a500050b8002140006285243500032a000204295236529460a506d800ed8293936003a68a4c4c800e98000d2e52525400125148c490006b6000c580018a800256000caa0008680050c800212000c0c000d6c0018d80065b00142e00085000302000317c0062f000c5db166bf624d76c39adcef359b066af150d56bd9a9d6d35100369f5a8d36b21a5d5f347ab068a006d0eab92fd5425daa44b600e966a712ba68255a944a600e94400d27d4724ba8448e00690e9c11fd3123ba5646f4888cc00caf80195e0032ba00653c00ca700094b00129200250c00ca100094195a27e0024ee4189d3fc1377d226c0024cd6889780092b5602547a449ced093000923a420be00a1740042d800859a400ae00a1540042980085100309e00212c004248018470010860021048e81f80083b20606e0020cc6501780082b0fc04e00208c0040f80081b00303200205c00409801811 15 32767 7 127 11 2047 23 8388607
def cc_34_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xec0ec0ea1e62e60e60b1ba46a40a216fa6c16256205e25a24894804804233663603222091c21a11a016202a020020001 0x2ae91a4eb35c0032693d11780062cb5b4520018a200314000daf001b5dabc69d3d0d26ae1a155b341a8247b4b08d6ad0af000959ab22a400254400ca700194d90a274fac4d9590951e61260010b200214400c0c8018110078d954c9a13a13200194c0012807804912392e001c5e0018b400315800e2953034daac693554d169f1a0d4925aa8c4ac9d0918f6122d3c23ea50464006534004a4801945001282b4c4b4f509280284d00109200a114004208cd02d0fe04b530912a99b6003b603d84c8b48952a409227525ca9a4a09b453001ca0003d6c3d68d9544db2a81b027425ca964a15145b2a7836000860a9a6a153097001c2e003b68a966c89cc9b0ef89a0009280032480025400040854936c0076c00029b001d341ec2640014c0006540004945481240016b95101700062c54414c00728000f5b0006b41ec564001ac151897001d2854516c0012c150c1b00043024725c 12 4095 5 31 11 2047 23 8388607
def cc_34_43 : Nat → List (Nat × Nat) := unpackCursorV4 0x9602541950220d8219f067a09d847601d806f1dbc06e05a066801a006218d6d3500c831e507801e006c31a045c30e243410d003010b0400b 0x2ae9a24f3468afe8c9571152329b6001b5c0016a95f88e2be91a3f71440012700064d00041c57c0346b46a882c8d1f98a2576134ae607000e0d1ac92a003a3c7e42895d4492b90145700243da6814d8922b41a5562346a6c4729dc8c5b09a2001a5c6b04a95d84a2ba892001828ade048fc44d0005aa573238ae4468fc051000c9a0028346ae4a80028f001c945701247de0895bc092b5a2ed6745aac28ad56d15400daf56b35d0016b4002d59ab1aa800b540036a4cd8d3a799a6d35249a524834f88f6bd11d003a390074715e48dabc11ad772340074632bc536438a53f61467fa28afb851000c9ec8713a0012735d04d800c9a8019340012624841348202280283dae20740020e40041c56e03600506a00a0d000418800b547da2880064d2b622f001c5d9ea6b35acd4400da35663450032bc00657400ca70009490032840025064309d3ec1365662547a049800424800841003032006044005a25682349e2288003142789a8000a500010415a51b2b3a30000b6c66c6d1000d90005b05663540012715944d0005ae5622340018b0cd95b0006b4400564001ac158cd72b09a8001b4cac02d800258000ca6001940 14 16383 6 63 11 2047 23 8388607
def cc_34_44 : Nat → List (Nat × Nat) := unpackCursorV4 0xe601cc032cde580c9058e0abcc5603ac015606a415480a9014e0a9c05380a5051668f27998930062c68540880510001c083010189030006000c00003 0x2cfa2d59e4560036bccd8d699a9ab001b5200169c002d36cb91e803a39b3a46a00e8c4004a500094980428c0025040049e80093a0012720024e20109b0009350012620020f40041c800835001062002d40004a800083800506800717a2822d4004560038a566cd6acd1ab000b4e00169b66493401d24d95245007482002574004aa80094d001292002514004a0800939001262002134004248008450010820024e00041c0028343a68b163cd100051a000a50b240b8002902c7918001b5e4c86b47b0d5800da959734eb2c695654d1aca1a159325ab224ad64092ac7123000a3e00147a0024f40049c8009350012620024a40049080083d0010720020d40041880082d00104a00717edaa2ddb34570038a6006d7ed89addae3570036a76a8d3ed39a5da4347b4268600297c00d2f000a5d0014ae00295400529800a5200149e00292c00525000a4780248c00290c0051f800a3b0014740028dcf791b000a330012af680558004aa80094fb3829c00252c004a5000947b3028c00250c004a100093f00727c0024ec0049d000937b1a26c0024cc0049900092f00125c0024b40042f80085b0010ae00214c0042780084b00108e00210c0041f80083b00106e0020cc0041780082b00105200209c0041180082100103e0020740040d80081900102e002054004098008116de8d800316000e285883688cc6c9578d5000ca60009407f02687b8d30014260008400038bc0031680062b001c52ad26b558cd5a331a3400345a6049a00e926c5122803a41a6e4734a88c400ca680094900328a0025065809ebfe13500509a0021240142280084124407a4140d6c11a258846c9e68c1000d92571aa5651348c06b9604d422d92658024066cad8ffd1b2331ae57f350b0c4d9614982b00b658406c0010c1608d72c092858005c 15 32767 7 127 11 2047 23 8388607
def cc_34_45 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b008b008a028a008902732c5e2a35d13501310831002c892c01280828002702220a2200220022001e081e001e00198919011881130b128112800f86009e0001 0x2de8a60009400034b96ec95000da7801b4b00368e006d0c00d27801a4b00348e00690edf91fdbe23bb7846f6e88cc004a780094b00129400251c00ca300094300127e0024ec0049b80093300125e0024ac0049380092300109e00212c0042380084300107e0020ec0041b80083300105e0020b40041580082700104a00208c0040f80081b00102e00204c005a7800b4b001692006d1c00da1801b4100349e00692c00d23801a4300347e0068ec00d1b801a3300329e00652c00ca380194300327e0064ec00c9b80193300725e00e4ac01c9380392300309e00212c00c2380084300307e0020ec00c1b80083396405e0020ae0381380082300703e00206c01c0b8008130018be0031780062e801b5f0036ba006d6c00dabde03550036a6006d3c00da6801b4bbba692006d1eed9a2801b4300368200697c00d2d801a570034a600693c00d26801a4b00749200691eec122801a4300348373c8fee611ddc4237b8246600256c00cad0009590032ae006558004a980095100328e00651ad00a2cb113f0012770184dc00499ad412f0012567dc49c0049180185f0010b600216400c2b8008530010a200613c00c2680084b003094002126dc82400184700308c006116dc0220008430010820060fc0041d8018370010660060bc0041580182700104600207c0040d8008170010260020c0005245b6244b3e2b966c5519b0a60009488a0288002502da136000a6066a2d80025a2000b2000960acc2a9678532cd0a20008200014716c88d001ca65931440072780024e13209a000930007059648092d8136000a600072d80025a0f60b20009600072796444d2d78360008600014916b4912cb8a6000948b58288002500004245ab0443e64880028e2d491a00394cb2028800e4f00049c5a813400126074c510004a45a6568003ac0002960fa12a1f2234b4a2b8002562ca8aa0009500072796384d000410000a38b4646800e4f00049c5a21340012600031780062ec6535d66c6b3000d55b79a8801b4dacc68a9cc97401d2c9ec2550074a2006578004ae80194e001292002508004a080093a80826c0024a8f889300085d0010b20021540042880084900108200206400408800b44 16 65535 7 127 11 2047 23 8388607
def cc_34_46 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e038f5bc4aba5502a04eb47403909c80e406c33411a00c844ad25012807503a01c08e007003611a08c082da1410a00120080002 0xe2f001c5dbbe8aa007148005af001b5d0016b8006d6800dab5df3550016a4006d3800da6dd624db9048b74c8f401d1cdde2350074632d4536048a2b3613d0012730284d40049880183d0010720060d4004188008580050a80071740062c801c550018a2006d7800dae801b4e00368577097401d2cdca2550074a37548f6e391ac5c15d0012b3000554004a880194a00328d2d04f60409a80185d0010b200615400428801a340038ba00316400e2a800c51bb46bb74cd66e51aadd93510034bc00697400d27001a42b9c4757188d9380ae8009593d82aa00254400ca50019465ac25a7e049400c2e8008590030aa00214400da2000b5c00107000a0d00042c002854ba249000a912eba325d6458baa8a8006db2ea1b2001b5cba66b1748d5000da85bf0580070a80020e2e801a003b58b9c6a800697001d2c5cd2540034a16f816001c2a24615c0036a0006d41231a25bd0480038b972d162e522a001c50b926c9720d62e39aa003a58b8c4a9714530004a05bc0580070a96ec12000d365c32640034b800e962e112a001a50b740b000e1500041c5c0034 13 8191 5 31 11 2047 23 8388607
def cc_34_47 : Nat → List (Nat × Nat) := unpackCursorV4 0xe505c60b5c66b01d601ac035806193c203800b0006000bd077a02f00de009e3d3a067404d829b01320a600bf1a7b06f601e80ad20119222000480001 0x6572fa0aa001a5cbe64a800ed23001a2001a6cbe44c800693001d245f62440034817fc522ff0a25fd0480070897c4952fd9ad5fa35600769c00ed3401d2d5f0256bf249c00e936fc1265e923e00747b2244e5c309880392dbcc24a00e0e401c1880282d00504a0068d0005ae5f12440074717d04d2f981c5f12480078bc00f17400daedeb3590036ab7d8d46fa9a4df23410034ba00e96400d2a803a5100749200e90401d1e803a3abe046c00e8d6f78ae800959a4c2aa002546e18a6d251450050ba0021640142a80085100709200e10400da200083800506800293001c12002834bda8b57b115800daf5eb35abd46ac006d4801da7003b4d00749400e926f4923003a41bd246c00e8d4ea09e8009394b826a0024c40141ede803a0010720020e001c1b0028350050680020c50311838513000505800a0b001da55e63460034bd79496a9312b001a523a849c0029280052325624200747c0028e80051b003a32b462b548c55a5b8a738414200727c00e4c801c9700392d00705c00a0b40141600082900504b7900880041080082000703200e0470322fe0345bc028af7f114c01daf803b5b0076ae00ed4c01da7803b4d00769600ed2801da3df734600768a00e97c00d2f003a5b0074b400e95ef712b003a530034a400e93ef3927003a4d00747e00e8f801d1edc115fb422b748855e8a0a9cc914f91029703051dc18a180393f00727600e4dc01c9980392f00725a00e4ac00494803927bc624a00e48c0049080385f0070b600e15c01c2980384f00709600e11c01c2180383f00707600e0dc01c1980382f00505a00e0ac0041480382700504a00e08c0041080381f00703600e05c01c09de145e0038ba006d7800daeddf34900368375c8f6e491a8009590012a200651ab30a28008590010a200612800c23000b5c 15 32767 7 127 11 2047 23 8388607
def cc_34_48 : Nat → List (Nat × Nat) := unpackCursorV4 0xc501840f040e080c1017a12ac95286a40310721c0c10582010009f813a897500ea01c81b606660cc0183e887800e021c00340818a0300000c0000000 0xa4c00747800a090014a661b24ac3448c00e8f801d1ee2335ac446ac00ed3801da6e2125ac3e4ac00e93801d26800a4c00747c00e8f503896e1e12500505b8740ab0e013002825c3204800317103926003a40c282b08f4550fe09224615c0038bd4bd16b0b22b001c5200769a002d2401da2800b413a849a0029252f122800a41b8a2bd4605491e8a31d214591627503c4d95a89521212600509a002124014228008411cc05a2140942000c826011c1a289850970005281d21545402891d84d11f0ae60e15046e298002503092b46115600018b8850d720812e23d14cc1828000e1730802860e450c1a2980021000052c60c2543f64688f057001c9e2081340072b80025407289e00285400708843c0d0004ac00395410626800a1700141e08a034d188be00717b4522de8845ad088af9c115b34229801c52cca6bf98cd6f2d9ad658357ca26ad92cd4c01da7803b4e00769b91897c01d2de3e25ac6e4af89895801d29e2424fc3049d79c9371211fe1823e00747600e8e401d19df723200746371057ed20add2b157a2c2a785c53f0a8a6e1314b00129383c51d1a8a2e0b1430012833284fe4509dc0e13770e26600e4bd73896ab412b42224e7e849401c9180385f2a80b600e15c9c02980384f00509b82812c0042480384700508b82410c0042080383f22207600e0dc7b81980382f1c805a00e0ac01c1388202500704600e07c1f00d80381704802781c9530291e5fb354007691810d1000d365f5264bda4b97ac93000d24001a440074817e8d13011365ec24c 15 32767 7 127 11 2047 23 8388607
def cc_34_49 : Nat → List (Nat × Nat) := unpackCursorV4 0xa729e49a298198098092378d7807807807617417216e26836806806236206015465404e31ba1810c6082061022020001 0x1c5e0038a5914d6b221ab003b4e00769b90c95801d2ae4224e00749b9048f801d1c803a3200746200e4b71f89280282d00504a918570004a800285c0010a0002d731c828000b48c728b000714001d18001c6cbd68d18f519000e3063c4580038a18ecdb31d1b0003a5800747000e8c001c36638060c5a0b98a014302926001b50c560b800694000d2062a04c0034b8006943168ae00194000347c0068cb1589d62a13600725c00e4b400da86282500050b800f17801e2e801b5ec426b2006d4b1b1a8801b5000369d8d4d2400da1634341c664bd88496719129631251c604958bc91801d1f003a3dc5c2ba8245571602f00285dc520b800a15713829003a300078b800ed3001d24003a40c4a07000e0d3101aa61b034c3404800693001412620248 12 4095 5 31 11 2047 23 8388607
def cc_34_50 : Nat → List (Nat × Nat) := unpackCursorV4 0xac3ac0a828528218016ab6a06a06a06816806803793413403403403402482402402402211091000e10a2081042040002 0x62025400349997c092f892a65d24c0038bc00714b311ab657355cc269d980d372292d630256c4649d7b49372f11f003a39cb846400e8c575096a101251d205a23c094005ae000b580038d800f1a31ea32001c60cb48b00071432b9ac65926c0074c18888f2fd118655134cae8bd93d17400daf003b590036a400ed4400da8001b4ecac692006d0b2a1a0e5325e0074b394894801d28e4424ac5e48d8888faf611edc914da5828aba44b5070928e802d11a04a0068c3281ae64f34c0074718d88d32709c64d134c9807000e0d0005a864a4680038c000717324a2c63d4540038a1920d63239aa6432540036a0006d400142e00283400349800a0932011800282c 12 4095 5 31 11 2047 23 8388607
def cc_34_51 : Nat → List (Nat × Nat) := unpackCursorV4 0x9239209209209209208668608608607e47e07e07644b64a04a044344044042142028d280242129101046021020001000 0x18b99d81733902867b45ccf46b99e4971230ae67505c0010a00031733b8ae67605ccea0a19cd173390ae0009500050b9a0d17b3622ee8235ed026bba0097b3f92ee7e15ecfa2bb9f0570004aca45155cf02a4002544004a867405e0050ba00a1700042c802855ce20a40021440042866f35ccdc2a00061432a9aa001d6ccdaac9951193361ae64f34c0076898d099001d1c636234cd62719a84d33481c00383400168000a13333a34001c600038b800f1631ea2a001c50cc46a800e9633312a001a34cae8c9990d73119265fb240c4247800e8c000da8001a34 12 4095 5 31 11 2047 23 8388607
def cc_34_52 : Nat → List (Nat × Nat) := unpackCursorV4 0x858085017c917b827b807a827a807a80798271907180710170026418561c5600481c20cf1e051d81190917830a9a0a8009820882040902830182018000030000 0xa17001e2f003c5dd366b3a80d474f92f003a5d00349c00690b2191b003a35d3c2ba86855401c2f00285d0070b800a1574e829605234005069a5c0a001c12697234005069a6cd6b4d1ab003b4e00769b7a491801d22e9923600746b7e08d10c89ee9813500507ba580e801c1b0028350070680031400042c0028540078bc00f177409ae801b59c7a6aa006d474a1a6e933450034ba00e96400d2a803a5100749200e90401d1e803a35d242ba002566998aa8009510050ba0021640142a8008510038bd9b116b1ea2b001c52c9e6b5988d5801da7003b4d0074b590c95af4927003a4dbd247c00e8e401d19003a3147829a002524e90a280094100725a85c4940142680084900508a00210401c168038250034bda3c96a9992b001a5200149c8c4928e9123000a4200747c0028e80051b003a32b522b54c855a468a541214600727c00e4c801c9700392d00707a00e0d40141680082900504a00208401c0e803815d528bfaa116f5322bea14530076be00ed6c01dad003b57d386ac00ed4c01da7e9534e00769a00ed1c01da2803b4300768400e97c00d2f003a5b0074b400e95f4892b003a530034a400e91f48123003a4500747e00e8f801d1edcc15fb4e2b74c455e8d0a9ccb14f91829704451dc48a180393f00727a00e4ec01c9ba1513500726600e4bc01c9680392b00125200e49f4709280392300124200e17c01c2d8038570070a600e13c01c2580384700708600e0fc01c1e80383b00706e00e0d401c1980382f00505a00e0ac0041480382700504a00e08c0041080381f00703600e05c01c09e8b4680038c18f5153239aa666254cde6a9a2d5b341ab26564640036b800ed23279a0635264c4247800e8c0e99ac00283c00106199d1772d22ae3d356d066aa006d3801da5003b460036859289771e12adeb23d0034739248d400d18da6159a322a34bc4f40049ce891350012625581649d02880283d00107200a0d400418e7b458cdc8a19cd16000e28001c6cd068b19b51431d9b665926cd0e2d9a1858001c366850600016b99ec54339828000b5ccf42a00031733c8a867705c 16 65535 7 127 11 2047 23 8388607
def cc_34_53 : Nat → List (Nat × Nat) := unpackCursorV4 0xc20584030806100c2018402f825416a8015002941d201a401480290052009e0ce8a9b830fcf1e022c2048209000912120024004800900041c0408001 0x14792f44935d82e6ba054d72078c8809363a2d6c6456d8a4bdb1096b6192b6bf25200749c00e93401d1f5e823d00147800e52801ca4e1c14600728387049801c92e19124d7c05baf40a75e012eb8021c3628800e4a35a89261a134d6447800a8d001c946b1124d60051abc0935b1a7eb434bd6668fab8d0c01527802a4b00548e00a90c0151f802a3b00546e00a8cc01ca780394b00728e00e50c01c9f80393b00727400e4df0c89b00393300525e00a4ac01493802923ba009f6ac12e9c823d1d04399a07f23c0ee0a81bb8c03300505e00a0ac0141380282300703e00e06c01c0b80381300129000e51001c2e00284c1e60697a00738a22ff1345be208b5c3d15f85a2b707453e0a6be006d7b809adefa35adf06afbc8d5b749a9801b5200769e00ed3801da6ee525f0074b7b7c95c01d29803a4bd2a49400e92712123e1824600748600e9071211be18236d2046b73c57ed50add38157a382a733053e470a5c14147716287b744fd2c09eedb13b001273b684df6c09aed113300126200e4bd5b095a1e12700724600e17cab82d8038572760a600e13c890258038471f008600e0fc0141eed003bd920740020e76401c003837d6e06c00a0d75681a6ac03300106200e0bc01c1580382700704600e07c2080d80381704e02600a13001dac6aa3540034d9a5099000d2e003a58d024a80069434d9a6003b40c9e4a9940913539b6003b600034d800e9a31e932001a600034b9a4c95331122003b48d4a689990913520a46a3144d4409000e11000d1a00385c 15 32767 7 127 11 2047 23 8388607
def cc_34_54 : Nat → List (Nat × Nat) := unpackCursorV4 0x940a28a89061057e19f806469900610d7c25f016c4590938b4a11241490120148011c14700c950aa02020704181040810004001000400004 0x41c0028344406b8002d31039224bc234db8290974513658246be044dbc07000e0d36b89a6dc24c001480970510004246bd0440016998788d12e89e6d6130d94071af00d000daf6d935aa7e6ac006d4801da7000b4a00168c00ed0b4c12561e24647e47a0028e4e911a800a31b5a2b54ec55a640a738e1424ba27c7504f55b89521f12600507a0020e40141a800831da82a9b5c4f185892000838d760680024e36a09a000838d740680020e00141a000a48dac489b545b3698b22a615c3a8298c844d0004246b8044da403000e05001ca600394400128000a11000da26c2034d72069b3d16b6722b001b5ed9a6b5b30d5800da9003b4e00769ba5892801d24e1d2460074838748db1291aecb13d001273b284d40049880383600706a00a0d000da7801b4b00368e006d0c00d27801a4b00348e00690ef411f803a3bc4a46e00e8cc004a780094b00128e00250c0049f80093b00126e0024cc0049780092b00124e00248c0042780084b00108e00210c0041f80083b00106e0020cc0041780082b00104e00208c0040f80081b00102e00204c01d1a61b134c3424800ed2000d1e6b5124d84479ac4493608146c0024 14 16383 6 63 11 2047 23 8388607
def cc_34_55 : Nat → List (Nat × Nat) := unpackCursorV4 0xf00ee1ee0ea2c34c01ae9ac1a82a80a42a026da6c06636605e45a25a05244e238b36136036022a2202011e11e01a200d 0x50680028f37e0925ea356dee6ab7d8d3b801a6e9b24ac4248dbfc8db2491aa6113d001273bf84d40049880283ddfa0740020e40041c6fb03600506a00a0d000418e202440078d17b11937ca2c001b6cdee6b1bc0d430f91a6cc038d86068002d70005ae620244dde469bd44d00042c002854dee8bd7ad17400dae803b590036aa00ed477b1a4ef4341cfe4ba0069671e92a801a51dcc49bb889174d11d61f236de62ba0025669f8aa800951ba829b4f45140142e8008590050aa002147789ae6ef234dd8269bbcd500051c001838d620680020e36081a001b5cdd86a80060e36001a0008380050680071b3782326e835cbd6699bb88d37689c6eb134003091afc1137501c003834001689ba116373a2a001b6cdcc6c8006d72f59ac67f3540036a00060e001c1a000b440018a00020e37081a6e446cdc68c0006db2f59b463d3640036c0006d73711aa6432340070d9b8018000c1c003834 12 4095 5 31 11 2047 23 8388607
def cc_34_56 : Nat → List (Nat × Nat) := unpackCursorV4 0xb586a3a4a380a380a0869d8688aa73aa5fa8345732042c0c2b812b8022131f851f801f801f80188e1782158414820d0f0d000908088107820682018a01010002 0xa540074780028d000c920008280050480069780052d000a560034a534893b8f925431246e3c48400e8f80051d000a3600746400657800cad0019560032a534053a498a542c14672428400e4f801c9d0039360072640064b800c9680183d00306a0060b40041480182500104200607400c0c8018150030230b516000e2842424c00748000e13000c2000195c6982a800e4f18709a001818007028006d3c00da5801b4700368600693c00d25801a4700348600e8fc01d1d803a3700746600653c00ca5801947003287c704ff8d89df1a137e3226600e4bc01c9580392700724600613c00c258018470030860060fc00c1d8018370030660060bc00c1680182b00304e00609400c1180181f00303600605c00c09801b4f003696006d1c00da1801a4f00349600691c00d21803a3f00747600e8dc01d1980094f00129600251c004a180093f0012760024dc0049980092f00125600249c0049180084f00109600211c0042180083f0010760020dc0041980082f00105a0020ac0041380082500104600207c0040d800817001026006d3c00da5801b4700368600693c00d25801a4700348600e8fc01d1d803a3700746600653c00ca58019470032860064fc00c9d8019370032660064bc00c9580192700324600613c00c2580184700308733c0fe4881dc2b03772006600e0bc01c1580382700704600607c00c0d80181700302600717c00e2d801c570038a6006d7c00dae801b5b0036b4006d5c00dab003b5500769e00ed2c01da3803b430034be00697800d2e801a4fe5a49c00693794126001a4b00349400691f93123001a45e4248800690c00d21001a3f00747c0068f400caf80195b0032ae00654e670a7c9014b85428ee3c50c01c9f80393b00726e00e4cc00c9780192d0032560064a800494f2012800324e00649b8e892f1812400324600248400c2f80185b0030ae00614c00c2780184b00308e00610c00c1f80183d0030760060dc00c1a80183300305e0060b400c1580182a001053c5c0a000c1380182600304bc5809000c1180082100303e00606c00c0b801813bd88a9808d5000c1c6b6034e1cac80071b37b232001b4c007690006d12f59a0623254007471c0c8d000c246b4044cba48800717b8322eef94550038a57b0d5b871aa801b4d00769400ed1800da2801b44c4648d93c9178911d003a39e2246c00e8c7678256c7046e1c8b181cdb311122001838d66069c3917af6a2ef0d35ee186ba006d3800da1003a590074a38888db3111add714da8228bb380eb6301b000838d60068006d737a9aa001838d5e0680020e001c1a001c6cde88c97b4d72f59a6001b48007688006d0001d1c6ee234e14271c244d000c246ae044e1007000e0d383234003c58bd88a9c10da000db05ea354003071b140d3789aa000a38d6a0680020e00141a70446cdee8c9b8cd7000da6621244e06469b3412362022702038007068002d100051e6fc024 16 65535 7 127 11 2047 23 8388607
def cc_34_57 : Nat → List (Nat × Nat) := unpackCursorV4 0xb9acb980b980b901b900b900b704b602b600b600b600b600b483aa1596286ecf6d035c225c005c005b0258064428438130a6308030802d862a8614ac00a80001 0xad3c00da5802b4700368600a93c01525802a470054860068ffa091df3f23700346600653c00ca58029470052860064fc00c9f00393b00726e0064cc00c9900392f00725600e4a801c93e2912600724600a13c014258028470050860060fed781dd430370030673580be4b815c3502772c04600e07c01c0d803817007027cf00d31ca2e73a15c0012a1ce417314122001a34e6a6b9cd0d439982e003c5e0038bbcf4d779d9acf38355e6e6a200697800d2e801a4e00749200690800d20e9d23ac4e46dcd8574004acf321550012a200e17800c2e80285c00369e006d2c00da3801b4300349e00692c00d23801a43dc047e00e8ef1c11b803a3300129e00252c004a380094300127e0024ec0049b80093300125e0024ac0049380092300109e00212c0042380084300107e0020ec0041b80083300105e0020ac0041380082300103e00206c0040b8008130078be00f17801e2ef7335fee26bbdbcd6f7d1acf6c357ce06abda0d4fb29a8801b4fec2697d74d1c00da1801a5f0034bc00697400d27801a4e00749600e92400d21801a42007483b7c8fc01d1de9c23ac6e46f8988d801d19f5c15feb22bbd5c56c004acf541574d02abd4054c004a880194fb5c29750851c00ca1cd513f92c2770d04ddca89980392f57025688849c01c9180385fe860bc00a1779f02e00185b0010b200e15c0142a801853e620a40021479802800184f00309600611c00c2180383f00307600e0dc00c1980382f00305600e09c00c1180381f00303600e05c00c09801b400050780020c000e2f001c5a0038ac00714800daf001b5a0036ac006d4800da7001b4d00749a00e92401d22803a4100747a00e8e401d1a803a319a829b254526180a2b941419a427a0024e79709a80093100309a00612400c2280184100307a0020e400c1a80083100709800610000cae364154007278c944d000c0c00381400369e006d2c00da3801b4300349e00692c00d23801a4300747e00e8ec01d1b803a3300329e00652c00ca3801943e5827fcac4ef9509bf2913300725e00e4ac01c9380392300309e00612c00c2380184300307e0060ec00c1b80183300305e0060ac00c1380182300303e00606c00c0b80181300368800717800e2d001c560038a4006d7800dad001b560036a4006d3800da6801a5a0034ac00e93401d24803a4500748200e8f401d1c803a35007463c9c534004a4c3114500128334c4f64a09cc2e135726262006134004248018450010820060f400c1c8018350030620060b400c12c2f4580038a109493001d2000384c003080006571a68aa00393c61e26800606001c0a001b4f003696006d1c00da1801a4f00349600692800d23801a4600348600e8fc01d1d803a3700746600653c00ca5801947003287c944ff9209df23137e4426600e4bc01c9580392700724600613c00c258018470030860060fc00c1d8018370030660060bc00c1680182b00304e00609400c1180181f00303600605c00c09801b4f003696006d1c00da1801a4f00349600691c00d21803a3f00747600e8dc01d1980094f00129600251c004a180093f0012760024dc0049980092f00125600249c0049180084f00109600211c0042180083f0010760020dc0041980082f00105600209c0041180081f00103600205c00409801924 16 65535 7 127 11 2047 23 8388607
def cc_34_58 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc2e6bdc5d44d219fa9c18a98627e468b6806806425a55435025005004844424404024004003843800d60c0063060003 0x18b1d00132f5ab6003d68c7aac800f583b01ae75f350ebc4d800e9831791a73f05c0030a00035b3ac0b4271164e920d9cd8180005ae000a3800107000a0d1230ae003c5d0018b200f15400628c3835deb66b3d68d566c1a8801a5d0014b200695400528e9e23ac5c46c9c4558f60aadb014aa8a28d35c4f9cc8992b912a44624c00a1740042c8028550010a3d48553ac136000a603d82c8aa8552c889a74806c0010c000606001c0a74705ce6a0a09c8573a98a874605ce680a00035b11223675636ceaa6c15189b1388ae7511500070d8006183a282e732050ea66a1d48570005347512644e02d9d101b00043000193c0072618b44939c92a742124e788b9d00573a682e74c0500072500064939982a5920240018b9d1c973a312854415c0038bc0071740062e003b5e0076bbd3c977a712cf4b255e944a200657800cae80195c00327c00e4e400c990039310072558b049ba482ef48059e8a0abd101471589a003928e84249d0057001ca862a124 12 4095 5 31 11 2047 23 8388607
def cc_34_59 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c027c9f7c807c017c00711671006f836f01611c3bcb378837012b182a812609250223041d8b1d801d801c82188818801703089d088007820682010b00810001 0xd1c002834f028b5e0115800daf5eb35abd46ac006d4801da7003b4d00749400e92720923003a4100747a00e8e800d1c801a38c8246c00e8d400d18cdc13d001273dfc4d40049880283defc0740020e40041c00383600506a00a0d000418800b500038bd9b116b1ea2b001c52ef86b5decd5801da7003b4d00749a00692401d22801a4100747200e8c7bd0a680094987428a0025040142680084900508a002107201a2000a5c00146800a0b001da563f3460014bc990968f612b000a529b849dde092a1d12377724200347c0028e80051b001a32b642b552055801c9f00393200725c00e4b401c1700282d0050580020a401412f7602200104200208000e2ff8545bf068ae00714c00daf801b5e0076ba00ed5c01daa801b530036a400ed3c01da5803b4a00768f8f8d1801da1803a57f044ac00e95401d27f7d24e00749600e92801d23f7924600748600e90800d1f801a3e00347a00657ed88add471570032a736853e4d8a5c3914773828600e4fc01c9d80393700726600e4bc01c9680392b00125200e49fba89280392300124200617c00c2d8018570030a600e13c00c2580384700308600e0fc00c1d80383700306600e0bc0141680182b00105200e09c0141280182300104200e07c00c0d8038170030277d91b3b81b468236400349800e9031991a74f06ce7a0c07b8d3000e2f003c5a0078ac00714bb21ad760356d0468d8f4d1400d26803a4900348a00e9077211ee3b23587029a002527b90a2800941934272e6c4c40142680084900508a002107b59a277046ce008c18f4d93711aa762234e9c0d9cec18000c1c003834e9a099ce81033d1ae76a350e980b8002142f5ab663c46cd046b9da4d43af13676e16ceda2c000e1b000c3074b05ce700a1dacd73b50a8700468ed28c9a04db319122003a38003469d281b39b8301ed3400050780020c3b1a2d75f4560036bc00ed6801dab001b52bd669dc00d3771926ea024ac6248d8e891400d1eea023a007473d9c8d800d1a801a34007463264525cd0a0cd813d001273d984d40049880283d00107200a0d400418800b44003468002943a102e76446cec68c000edb2f59b463d3640076c18c091001d1c762234e820d8006180005ae001a34 16 65535 7 127 11 2047 23 8388607
def cc_34_60 : Nat → List (Nat × Nat) := unpackCursorV4 0xe528e500e481d2a4d182d101d100d100d100d100ce06ce00b92aa528912866d565825a965a804d9a4d804a073c1c16cb1680120912000d89009a000100000000 0xda7801b4b00368e006d0c00d27801a4b00348e00690f8511fea423bc9c46f7fc8cc004a780094b00128e00250c0049f80093b00126e0024cc0049780092b00124e00248c0042780084b00108e00210c0041f80083b00106e0020cc0041780082b00104e00208c0040f80081b00102e00204c00c9a001c5df3a8aa006d78005ad000b560036a4cd8d38005a5000b466de685e708f401d1ca8f23500746200657800cad0019560032a538853a510a53fb1467442840064f800c9eaec12e57c254a34498c289100183d0010720060d40041880181d00303200605400c08801b4e00369b38cd51431ac001b504a4691e58d03ca81e00183000369e006d3400da5801b47f3468a006d0c00d27801a4b00348e00690fcc91fca223b7f646f5d08cc00ca780194b00328e00650f8489fea313bc9a26f7f84cfcc097f9712bf2824fe4c48c00c2780184b00308e00610c00c1f80183b00306e0060cc00c1780182b00304e00608c00c0f80181b00302e00604c00da7801b4b00368e006d0c00d27801a4b00348e00690f8411fea223bc9846f7f48cc004a780094b00128e00250c0049f80093b00126e0024cc0049780092b00124e00248c0042780084b00108e00210c0041f80083b00106e0020cc0041780082b00104e00208c0040f80081b00102e00204c00da7801b4b00368e006d0c00d27801a4b00348e00690c00d1f801a3b00346e0068cc00ca780194b00328e00650c01c9f80393b00726e00e4cc00c9780192b00324e00648c00c2780184b00308e00610e7d81fca103b88606ee840cc00c1780182b00304e00608c01c0f80381b00702e00e04c00e2f801c5d0038b600716800e2b801c56f5a8aa006d7c00daf001b5d00369feacd3800da6801a5f0034b600695c00d29f0724fd4249792c91efe121801a3f00347a0068ec00d1d003a39f544700068dc00d1b7a8235f3e4680068cc00d1880195f0032b600655c00ca9cfa14f94029710851dd00a180193f00327a0064ec00c9d000939f3c2700064dc00c9b79b135f242680064cc00498aeb12f578256a3049cc189180185f0030b600615c00c2980184f00309600611c00c2180183f00307a0060ec00c1d000839f220700060dc00c1b001835f200680060cc0041880182f00305600609c00c1180181f00303600605c00c0980283c00106000717800e29001b5e0036b4006d5800da9001b4e00369bba093724122deb23d0074739248d401d18cdf13d001273e384d40049880183d0010720060d400418801c5d0038b200715400e28801b5e0036ba006d3800da167f25d0074b38f495401d28801a4a00348db9c8f72391af8c15d0012b3100554004a880185d0010b20061540042880182d00304a002d500051c20b23487e2880064d00041c0028340038bc0031680062b001c52f1469b37cd26201a2f893414e649a002924f6122800a410032bc00654800ca700194d93e2750f84d95d89522612600309a00212400c2280084100305a00609400c0c8018110038be00717800e2e801b5f0036b6006d5c00da9801b4f00369a006d2fc69a4801b47f1668a006d0c00da0801a5b0034b400e96400d2b801a560034a600694400d23801a46f0448bb948fc01d1de4623700746600657c00cad8019570032a600653c00ca680194b00129200651fc40a28019430012833744fe4e89dc3d13773c26600e4bd5d095a2512700724600617c00c2d8018570030a600613c00c2680184b00109200611c00c228018430010820060fc00c1d8018370030660060bc00c1680182b00304e00609400c1180181f00303600605c00c09e45354007691e18d13c092e77c254bd649800e92336122003a40f086d800ed83221a25ea26c0074d18f499001d3078024cef648800f17800e2ee8135dbd66b38f4d56fb1a8801a5e0034ba00693801d24801a4200348200e8eb2191b27015d0012b27b0554004a880385e0030ba00a1700042c8018550030a400214400428000b44 16 65535 7 127 11 2047 23 8388607
def cc_34_61 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c1a8b818905890088028702828982808280828081037e067c837a0553cd538053804b904b0140162c282b8119a419801803180018001800180015061500002a 0x19b22e800c5966a8aa00314400dae800b590036aa002d454992e803a59f7e4aa00e9462e8ab400155b6829558051a5309d4481365e025c6244880142e8008590050aa0021442e00e82b015f6c2a9ef49b0005304001648fa2a96685122f0ae7b71508b2099ed4100006b644946cac66d9eec9b3dd13045d15cf682a1ee41b000c307b7250f6c2b9ed4170005347b4264ab24a91705b000cae35b154001ad80061a001432000d6c2128d8006db00142e001850fa08bff3917bd5a2e801b5f0036bc006d7400da7801b4efa0697f38d2400da1801b42f5a683f3497fe592efc925b0074b3f1495f3812afc12530074a200693fc1925f5d247003487c3c8ff8591eea623bcb046f9448d700919fc015ff7c2bbef056c004acfb81578a82abecc54c004a880194fbc029b6cc52eaf8a3d581450032873f84fe5289dc4713774e266bbc4bd60095a9112730e247ec817c0142e80185b0010b3ec415c0142a8018530010a200613c00c258018470030864980fc00c1d9080370030663a80bc00c1589e02700304616807c00c0d82a01700302600717800e2efaf35e0036bbeb8d73d61a7001b4d0034740068d800c9e80193a00326de744d7cd09a00183a00306c002d7000e2f001c5df588aa00714800dab7ac35500369c006d36f6926e4f245bd647a00e8e72491a803a3166c27a0024e60509a80093100307a0020e400c1a80083100369e006d2c00da3801b4300349e00692c00d23801a4300747e00e8ec01d1b803a3300329e00652c00ca38019439fa27f2904ee2289bba513300725e00e4ac01c9380392300309e00612c00c2380184300307e0060ec00c1b80183300305e0060ac00c1380182300303e00606c00c0b80181300346800716800e2b001b5e0036b4006d5800da95eb34e00769400ed1afb1a1001a5e0034b400695800d296ee24ed4a4958d891b00121001a3e00347bea44f40049ca8f135001262bb84b55f894a8e12530c2420060f40041c8018350010620060b400c14801825003043bbcd5000c1c7a703450e6b0006d41299a47a3340f440780060c000da7801b4b003694006d1c00da3001b4300349e00692c00d23801a43f4c47fa948ef1b11bf6723300329e00652c00ca38019439f827f28c4ee2209bba3133f4a25fe904afd0893fa012300309e00612c00c2380184300307e0060ec00c1b80183300305e0060ac00c1380182300303e00606c00c0b801813 16 65535 7 127 11 2047 23 8388607
def cc_34_62 : Nat → List (Nat × Nat) := unpackCursorV4 0xcf019e03380e681b1396202bc15780af015e02984d0859e06a72d3c2278044167c18f40919a22023a147400d821904202440008000d060e180430001 0x28f00141e7de45df9e8aa002d7a281ad4003560016a4006d38005a5000b46003685f748f401d1ca962350074636d856ab28ab4f714e7542853c04f99b09efdc03e00507a00a0f00041c802835fb60640020c40041835d154fb2278002923ec12236e164b3e2b8cd8533eb89e7d6134003031f54050929b2001b5c00169800612001422000b4c0050780060c000e2f801c5efde8bbf4115fe722a801c530038a5f40d5ff71ab7ce35500369e006d3800da6801a5ff0a4b7d8495c00d29f1324fe2049baa092f31923e5b245c06487fb08ff7d11efea23b007473fa48dff391afe423300746200657eda8add641570032a73fc53e538a5c4a147752287f8c4fe7789efe113b001273f7c4dfed09afd4133001262bc84bd61895a9412731624600617c00c2d8018570030a649c13c00c2590a047003087f4c0fc0141e80183b001073f480dc0141a8018330010623b40bc00c158a102700304617407c00c0d82c0170030260071b000e2e001c5000369800717800e2e801b5e0036ba002d7000da7001b4de1c49b95c9167a09efcf135007ad8006d72f61a87ca268d004c994c8d12392e5eb45d0038b37a915400e28801b5d0076b2006d5401da8e80256c7a4abe1092baf1236a723acb246ca4c574004acfcc1550012a2b084a4c509080285d0010b200a154004288ec02d13e04bf10953e51b6003b60c7a4c9a4c953bd92267925cf864a19dc53001ca0003d6ccb48d9d80db34012e7c2250f902d9f1c583e3036001860f884b9f0c54001c2e003b68f846c9948d133f9365ec24c0034880035b27a22e001c50f7a2d1174592ad0a224615c 15 32767 7 127 11 2047 23 8388607
def cc_34_63 : Nat → List (Nat × Nat) := unpackCursorV4 0xee01d80b40e6800b634d72dac031094a308e0cfc41e82370c6218c400b9a17002c04403050609020c0c1800006 0x5a600194c0038bc00716800e2b001c520036b4006d5b409a6803b49c7a68a00ed0400d2f001a5200349c0069375511d666236fec29a0025254d0a2800941fea09c0061340142600084900308a006108004208008400038bc0031680062b001c528ca69a002d26001a2800b41fe649a00e9254d122803a410032bc00654800ca700194d9522751344d96389529912600309a00212400c2280084100303200604400e2f801c5e0038ba006d6c00dad7ef3590036ae006d5800da9801b5100368e006d1bf71a2801a5f0034b600695c00d29801a4f00349a00692c01d24801a47fe848a00690c00d20f1423fd524779948df0311980195f0032ba00656c00cabd6a1550032a600653c00ca680194b00129200651ff90a28019430012834004fe5409dc4c137758266bd44bd62895a9812731a24600617c00c2d8018570030a600613c00c2680184b00109200611c00c228018430010820060fc00c1d8018370030660060bc00c1580182700304600607c00c0d80181700302600715bd622a801b56fe06abeb8d5000da7001b4d9ea27bf784d7d622f001c5d0036bc006d7400da77ac349003684006d073f92e803a59c7a4aa00e946f611ee622358b82ba002566000aa80095100329b59851400c2e8008590030aa0021472f8a2003938df8269bd8d93b19ae003b4ccbc4a9fac9237f922001838fda069f988d001c1a71235cfd669800ed0000d2e64f254c9248800717327a2a003b4ce224b9bfc8f3f2918001b5ecd86b58f4d5800da9001b4e00769400ed1800da178625aec44adc0c93b021216ff23ebd647bfa04f40049ca96135001262bd04b54a89280283d00107200a0d4004188ef02d14404bf988f32e1aa003b48fca6897d4993c092e5eb24c9e88c93b0d92b39ae000b4cfc42913c0513ec89a7e224c001481028513e79b2000b4c9e0279f604c3f0026001840 15 32767 7 127 11 2047 23 8388607
def cur_34 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_34_63 (Nat.sub p 2016)) (cc_34_62 (Nat.sub p 1984)) (Nat.blt p 2016)) (cc_34_61 (Nat.sub p 1952)) (Nat.blt p 1984)) (cc_34_60 (Nat.sub p 1920)) (Nat.blt p 1952)) (cc_34_59 (Nat.sub p 1888)) (Nat.blt p 1920)) (cc_34_58 (Nat.sub p 1856)) (Nat.blt p 1888)) (cc_34_57 (Nat.sub p 1824)) (Nat.blt p 1856)) (cc_34_56 (Nat.sub p 1792)) (Nat.blt p 1824)) (cc_34_55 (Nat.sub p 1760)) (Nat.blt p 1792)) (cc_34_54 (Nat.sub p 1728)) (Nat.blt p 1760)) (cc_34_53 (Nat.sub p 1696)) (Nat.blt p 1728)) (cc_34_52 (Nat.sub p 1664)) (Nat.blt p 1696)) (cc_34_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_34_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_34_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_34_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_34_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_34_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_34_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_34_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_34_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_34_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_34_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_34_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_34_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_34_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_34_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_34_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_34_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_34_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_34_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_34_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_34_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_34_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_34_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_34_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_34_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_34_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_34_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_34_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_34_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_34_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_34_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_34_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_34_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_34_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_34_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_34_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_34_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_34_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_34_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_34_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_34_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_34_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_34_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_34_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_34_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_34_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_34_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_34_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_34_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_34_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_34_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_34_0 p) (Nat.blt p 32)
def f_34 : Nat → Nat × Nat := unpackForestF 0x3fa94dfea13bf9245fe6937f9145002d3ff8355fa5177e9356fda0d3e923ffd6d33e923bfa48dff413dfa48d7f323cfcad13e9233fa44fff124cfa44eff004cfa44dfedc5dfb68f7ed83efb60cbe9135fb24f3eaa44faa4f3ea934faa053e9133fa40ffe9037002d2fd8b4bf9e4d7d8b49f6297fe6155f62977e536cf6296fe316cf8c583e306cf6295fe1a5cf86543e1364f6294fd895ff7e957d895df7a9b3d895bf729b3dca60f721b3d8957f6a943da95cf6a173da264f6254fd885ff6215c00b47f5cd7bd735cf21157d6355f20d3bc8238f524f7c8235f4e0d3d023ff404bfd012bf44d03d103cf4049fd0123f208d3c8138f39157ce23df204d7c9b45f268ffc992ff264afcab40f2a0f3c9927f2648fc8134f200e3c8034002d0fc7135f10d27c615df10d17c4b4df12d07c414500293fc3344eeb16fc236ceeb15fbaa56efd16bbf456efc4d7bf03aeea93bbd35aef4d5bbd14deea91bbb24aeec90bbb022eea49400a4be60d7fb9145e60d77b846ce60d6fb696ceda58398357ed4d73b5150ed319398353ecc8dbb3135e60d47b146cec5183b1234e60d2faf35cebcd43af26ce60d1f9815feb4d67ad355e60577ac26ce6056faab6ceaad8398157ea4d43a915cea299398153e88977a2259e98173a6050e88957a2251e88177a2059e8c973a3250e88157a2051e6017ba1124e7e8efa015ce7e8df9805ce64d779e034e64d679c95ce7217399355e64d479915de66d7399b50e6617399155e6014b9805000291f97135e2c93b9493fe524ef94937e524cf8b24ce4e5378b246e444ff9113be444df91133e2c9138b128e3c92b8f242e2c4978c93fe324ef8c937e324cf8b124e2c0a38b02400290f5645fd5916f88a3ae228db5645ad5915f8645ee18d7b8635dd5915b84138e104d384038d5914f83468d58d7f8146ce048d381038d58d6f7db4ddf68db7d935df60eb7e124df60db5635adf316356357de717b79b49dea4d379b41de657756356de2d7375464dded5375234dd44e376354dd44d375038d58d4f73458dcd15373364d5897f7046cdc118370354dc20d370060d5895f6f038d584ff6e24cd584ef56137db2d6b56135dae4f369244da45b36a134da459369018d584cf5603bd9516b65456d94d6b65356d944f765135d580eb56038d7116b5c456d7097b5c25ad7095b6023cd800a360024d7094b5c02dd700a75c025d721735c854d720f35c021d580db5734fd6a4935734bd5cd1f57a3cd5e49357828d5e09357343d580d3560330028ff55354d1d17f4745bd4edb347457d44d1351148d4451351048d1d14f4eb51d3a97b4e95dd3a14b47356d2cd6b4b356d2c8db4b135d2e8d34b03ad1cd3b4934dd24d174915dd1c95b47246d1e96b471250028ef04c5fd175b304c5bd124d704c5ad0a5b342960d0a18304c57ce317b38b5ece2d7738a5ece29773895ece25773895ccf31733cb5ccf297338952cea5733a85ccea1433885ece51733915cce214b04c56cdcd7337150cd359334b5ccd24e334934cd20e304c53ccd1a333254c12d7f3235cc12d6f2e356cb8d3b2e34dcbe0932e23ecba9332e232c12d6b2cc58cb29b304b57ca517b29349caa4d329341ca497b29252c12d5b2635cc98d3326138c984d326038c12d4f23c68c8f16323b58c8ed5304a5fc7ed6b1fb56c7e95b1fa4ec7e8fb20230c7e49704a5ac711931c458c70db31c360c731631c060c1295f13b51c4ed2713b41c4e97b13a52c4e94713a4ac4e91b1395dc5a5731385ec544eb15136c4e17314250c4e14b04a56c4a0e304a3fc32d6b0cb56c3296b10248c3295b0c925c320ab0c826c3492b0d246c3209304a3ec1253f0b456c125370a25cc1252f08568c2158308050c1251f06c50c1a53306254c1250f0484bc1210c00a37c0e952f1c5fc0a8f302344bc716f0126cbc715efeb44bfa522fe944bfa122f1c53bf0d6afc356bf093afc24cbc6d1af7b51bded26f9934be60e2f7b41be2922f7a36bde576f1a56bd116af4456bd0d6af4356bd08daf403abc693af2346bc896af2022bc649400a33bc317adc355bbcd56ef235b70d26ee25db70d16ecb5dbb2d46dc245ba1192e8458ba1152e8364ba0d62e8354ba2922e8034b708fee6b54b9a952dc23bb8b162e2c54b8ad92e2b58b8ad52e2a54b8a532dc237b84992e1254b708cee0034b748fedd23bb7a532dd237b76952dd233b70122dc04400253edb244b1b16eda26cb1b15ed9234b1ad6ed7a6cb5e1b2c6b57b56912d5944b56112c6b4fb508d2d4134b1ad2ed2d68b4a572c6b47b448d2d1134b1ad0ec6956b3b16acec56b3a8d6c694eb32d6accb56b32936c6946b1cd3ac734ab1cd1ac7342b1c96ac905cb1c95ac724ab1e8c2c7246b1a4d80094ba40d7ec5245a40d76c446ca40d6ec226cb08982c206ca40d5ec035cb00942c005caf9192be238af88d2be034a40d4eb723aadc8dab7235adc8d2ba928aea492b7136ae48e2b9234adc0eab7924ade092b7036a40d46b5c5ead6d469034dacb1b2b4234acb182b2b54aca4d29034bac0d72b1234ac0d42b016ca40d1eacb4eaba8d2acb42ab2d06ac95eab254a90345a4097eaab49aaad169025daa6db29025ba9edb2a7b60a9e1b290257a98d42a625ca96d9290253a90db2a4124a4092ea1a5ca865b2a214ca861b290247a731529cb6ca72d929cb60a72d529ca6ca724d29d15ca720d29023fa651b29b344a651829926ca6499299124a408ee9646ca591a296460a5ad0296354a408de91c6ca4718291b6ca469b291a64a4695292350a4649290233a4017e9005700251e8e944a3a1128134fa364d28134ba2f5a28ba5ca2e57281347a2a4d281343a260d28824da2091688235a0453a85a4da1a0d285a3da168d681146a06d3a81b4aa06d1a81b42a0692a81a46a060fa8113600250e55c5f95716e55c579f68e27da349f60d255c53956d7e7bc6c9ee4d255b5b9e1176784559e0d36782359e293278136956d6a55b579d317a74b499d6d7274b419d297655b569ced7270c649c28e270a349c6d52709349c20d255b539bcd626f35495697e6da4c9b691255a5b9acdb26b3609ac5b26b06c95695e67a5c99e95267a4c99e9126792499e09255a5399a0d255a4f95692e55a4795690e6393498e0d255a3f98ad3255a3b9568de5dc5a97715a5da5a97e1725da5697a0925da3e9768ca55a359729325bb4496e49255a3396516259454964d925905495657e5746c95d1825735495655e5583f9560dc0093f95295239c5f8e716e5326c8e715e50b48942d1250a4494211239c5393c9524f1548e6d7e4e1348e6d6e4bc6c92f1824b96c92e1b239b57922d7248b549228d2489349220d239b5391e11239b4f91a8d239b4b91697239b4791315239b43908d464234d908d164215e8e695a4035a900d5a401368e693a3e34d8f8d163e25d8e655a399468e8d6a3a3568e892a3a2468e855a3a03e8e64d80093b8e2151d7c5f8df5b1d7c5b8da8d5d7c5a8d29b234a608d21b1d7c578ab17a2ab5e8aad762aa5e8aa9762aa5c8c11723035c8aa94a2f1508aa57a2a95d8b29722c95c8b21722a85e8ac9722b2508aa149d7c568a4d72292508a15922835c75f14e26c6889a551d7b5f896d71d7b5b8911622416c75ed5e21b5c8868e221a348860d1d7b5387d1621f45487e9021f15475e97e1d5688749721d25475e96e1ac6c86b1821b35886a1b1d7a578575a215a5c85695215a4c85ed6215a4485b16215924856091d7a5375e93e11b5a846d5a11a5e84891212124846949d7a4d840d721002475e92e0e5688395820e05c75e91e0cc508329320c35475e90e0ab5c82a0d1d7a3f824d720912475e8ee07a4c81e571d7a3781a971d7a3380f1a203c5880ed6203b5480e151d795f8049360115680453a0113e75e569fec647fb161feb6c7fad81d79577d4d45f53497d4d05f525e7d4949f52517de8f9f7a3d7de4a9f79267e2491f782a7de099f52507da941f524d7d4915f513d75e559d793f7cc969f325675e4f9d784f7ad179eb45a7c2571eb4567ad149eb14d7b9161ee4507ac515ed04c7ac169ec1507ac159eb02e75e139e424f79092de905c79091de792479e091e424379ad11e404f794971e525079011de402f75e131d784776d169e125c784941e105c76d159db24d77e091db24977b161db24576c905dcb48772941db15676c4f9db04e75e109d823f7608edd914c7608ddd823375e1000093775a5517c45f7564f1d52445f116dd416c5f115dd3134742d21d213c742d11d0a447421117c45373e5517c35f73a4d17c35b72d1b1cb46072c9b1cb16c72e151cb06c5f0d5dc835c720d51c82347204d1c80345f0d4dc624471a0f1c60445f0d3dc51345f0d2dc415c5f0d1dc245470ad11c22345f0d0dbbb5e7008d1c00346eed49bf0346ee8f5bba356ee539bd03e6ee531bc04c6ee1397c2466ea0d1b8a3f6e28edb8a376e28cd7c15c6c0d45b03496d68e1b5a346d60d1b03416c0975b024d6c0925b305c6c0915b1a4c6c6091b02416c2941b01365f05599c34f6ba4d19c34b670d1daba386ae8d1ab9346ae0d19c34367093d9c24b6a0d71a83506a0571a805c67091da5a4c696911a59246960919c2436904d1a40346708fd9c23b6708dda13446868d1a11246708cd9ca4e67c4919f0246729099e0246724b59c9256720f99c1365f05519a35a668d599a1365f053996b4f65ad2d96b4765c8d19713465ad0d7c13c640d69903566409799025a64e171902566489319202464094991034640939902425f04d98434f610d2d843476328e18c9346320d18434361093d8424b624d71893506245718905c61091d86a4c61a9118692461a091842436144d1850346108fd8423b5f04d18023f6008ed80237602d1181234602491802335f00617cb4f5f2d2d7cb475f48d17d1345f2d0d7c0140024cd7b25459317d79b445e691164c5b5e09b17816c59315d763445d89117614459314d7435a5d0d597424e592d197235d5c8d45722365929596ec5a5bb1596eb5a5bad596ea365ba0e964a4e5b11696c4565b0d696c3565929196ab545aa9916495f5a4db16925459255d6734459c9716725459253d6535c5949316524459251c0092f58c9516315453b17d6214453b16d60b6c5825b14ec5757ad115ea4457a5114ec535769514eb5f5729b14eb5756e9114eb4f56a9714eb47562d3558b455625794ea56554d7555351554d35553455549355524553a55952b5a54ad5952a4d54a9154e94e53f1694fc5653e8f54fa3553e5594e94653a4d80092b532d614cb54532550c845f52ad214ab4452a910c845b524db14936032115d46b4851ad1146a4451a510c8453320d7d4546c320d6d41c5950cd114314450714541a4e506918c835a5011b140460320d5d34c5e4d2d7934b5d4d2d713d45c4d2d4934b514ee8d934b504ea94134a5e4d2975392504d25793495d4da97136a504da5713485e4d4d71353504d2148c83564cd1413325c4c91913224c320d4cc834f4b2d692cb564b28d92ca354b24d92c9354b20e92d1244b20d8c834e4ad1712b24c320d2d27c5e4a4d112914449f14927a5a49e958c834a4995a126560320d1d1b45a46d1651b45848c9712315c46d1591b4514871411b34e4831411b24e46c9351f45046c5391b14d4751611d45046c1391bc5846e5311b042320d1919c5046693118c54462930c83434531791734445314914a5a45295914a4d4528d4c834244cda11315432097d11b584465b0c825743ed610fb5043e510c824f42cd690db504369710b35642cd390b34242c9190b23e32092909348424d010915c32091cfdb5a41e940fdb5641ad60fda5a414d41052503f6958fda423f68f90323c3f68e50224c3f68c8fda313fc928ff2463fc8f8ff23d3f68c0fd94e3f6508c82463f0da0fc25432057cf834a3ea530f83463e0928f82463e0558f813e320568f6b5c3dad40f53643d4d60f526c32055cedb4d3ce940edb453b6924eda413c6d30eda3a3b68d8ed95e3b6548ed93a3b8d40ee2443b64d8c81563acd60eb3503ae8c0eb24432053ce7b5c3a7160e7b5439ed20e7b4039e970c8147378d78de35a394d70e5350378d58de352378d38de34a389160e2450378d18de3423808e0e0230378518de05a37a900de0563200f8d434f3724d0d434b350d1cda2343684d0da034350d0cd8a4a362918d413635e910d404f35a570d40473564d0d403f352930d40373200f0cb35a346d70d1b50346170cb3563420d0cb34e32cd28cec5833a130cb34632cd08cb24a3328c0cb24632e920cb1563200c8ca0343228fcc914c3228dcc803000249cc71542e917cc61442e916cc436c3109b0c416c2e915cc2344308910c21442e914cbfb5d2fed44bfb4d2fed14ba1562f5168bd4562f4d68bd3562e8538bac5a2eb158bab5a2ead58ba14600248cb91352b4d24b815d2b4d14ad1482d6d74b62342d6d44ad1452c893cb224b2c891cb2b542ca490b22432b4510b03582c0d50b01542b44fcadc582b7150ae2502b6550ad13700213cac044282d3caad682aa170a0b472a68d4a084e2a2934a08462820f0a434e290d28a4346290d08a424e2928c0a42462820d8a123f2848eca1237286d10a12332820d00084b27c4fc9f13700211c9e044252d3c9cd6827217094b4726a9349aa4526a8d49484e26293498a3d2628d494846254d389534a25a53095346254d08952462520d80084322916c8a457248d249215d228d588f46c23d1808f36c23ed008f35422855c8a14f22851c8ac5a2329708ac5622e9408a95622a4f88a1350020fc8734f21cd1c8714e21e918870360020ec861351f51687d35b2131607d35720918082458208db0823601f455c8035a200d58801561f45347d13f1fa5307d1371f60f87d05a0020dc78b4f1e2d1c7b04c1e25187883c1e6938788361e20d0008331dcd107724414d16c75b6c1d69b0534571cad6872b561ca9387294d1ca128533461bad74711341bad446eb451be9106ea361ba574532561ad1686b4561acd686b3561ac8d86b13514c93867c5a1a657067c5619ed6867b5619e53453246196db065a6c1969505315718cd106325c18c9506324414c53c6125c1849306124414c51c5eb4a17ad185ea4617a5585313515cd685cb5c172d405735615cd385734a15cd185a25415cd08592441628c05724615c5585714614c494553461568d05504614c14853b4614e9385304a0020bc0082b144d20512440c716c4fb6013e9b031c571351644d24e1349184d1250c6d684b25a12c9584b1250c6d2848a5a12295848a3512249431b42106d6847250106d584635810696841a421068c843a4a10e91841a301065344202c10610831a460fed803fb580fe9b0319570f8d203e2440c653c3d3500c651c383460e0968382560e09383824a0e0918382420e05583814e0c64f43534a0d4d183524a0d6540351560c64943234a0ce130322460ca4d83203c0c6168008270c01383004600208c2f14408916c2da6c0b65b0224570885702a35d0ae8d02a3510a8d242a3450885582634f098d2c27a5c09e5702634709a8d02634308855024b5a092d582214e08b1682325c08b1582214600207c2104405cd3c1fa5c07e1701734705c5181ca4d0729141ca350720d81704e06a9341aa3d06a8d41704605ed3817b4a05ed1817b4205e9181703600206c1545b0565b01545700205c14044004d3c12a5c04a170013470460d00114e0425300fb4603e9380113e03a8d40104e0309340c03e0325300c02e0041180103c01cd380734a0271600734601cd080724e01e8c0072460040d801a3f0068ec04c5801253001a3700ed1001a330088e8022360060b80103400204c0001f 11 11
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 2039 bds_34 (dagTraceF m_34 s_34 8 f_34) (cur_34 0) s_34 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_0 : treeBlockF 0 32 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_1 : treeBlockF 32 64 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_2 : treeBlockF 64 96 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_3 : treeBlockF 96 128 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_4 : treeBlockF 128 160 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_5 : treeBlockF 160 192 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_6 : treeBlockF 192 224 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_7 : treeBlockF 224 256 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_8 : treeBlockF 256 288 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_9 : treeBlockF 288 320 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_10 : treeBlockF 320 352 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_11 : treeBlockF 352 384 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_12 : treeBlockF 384 416 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_13 : treeBlockF 416 448 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_14 : treeBlockF 448 480 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_15 : treeBlockF 480 512 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_16 : treeBlockF 512 544 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_17 : treeBlockF 544 576 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_18 : treeBlockF 576 608 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_19 : treeBlockF 608 640 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_20 : treeBlockF 640 672 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_21 : treeBlockF 672 704 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_22 : treeBlockF 704 736 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_23 : treeBlockF 736 768 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_24 : treeBlockF 768 800 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_25 : treeBlockF 800 832 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_26 : treeBlockF 832 864 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_27 : treeBlockF 864 896 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_28 : treeBlockF 896 928 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_29 : treeBlockF 928 960 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_30 : treeBlockF 960 992 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_39 : treeBlockF 1248 1280 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_40 : treeBlockF 1280 1312 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_41 : treeBlockF 1312 1344 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_42 : treeBlockF 1344 1376 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_43 : treeBlockF 1376 1408 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_44 : treeBlockF 1408 1440 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_45 : treeBlockF 1440 1472 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_46 : treeBlockF 1472 1504 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_47 : treeBlockF 1504 1536 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_48 : treeBlockF 1536 1568 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_49 : treeBlockF 1568 1600 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_50 : treeBlockF 1600 1632 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_51 : treeBlockF 1632 1664 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_52 : treeBlockF 1664 1696 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_53 : treeBlockF 1696 1728 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_54 : treeBlockF 1728 1760 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_55 : treeBlockF 1760 1792 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_56 : treeBlockF 1792 1824 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_57 : treeBlockF 1824 1856 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_58 : treeBlockF 1856 1888 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_59 : treeBlockF 1888 1920 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_60 : treeBlockF 1920 1952 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_61 : treeBlockF 1952 1984 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_62 : treeBlockF 1984 2016 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_63 : treeBlockF 2016 2039 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) = true := by decide +kernel
theorem nj_34_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_34_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_34_1 h1 h2)
theorem nj_34_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_1 (fun _ h1 h2 => treeBlockF_at nb_34_2 h1 h2)
theorem nj_34_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_2 (fun _ h1 h2 => treeBlockF_at nb_34_3 h1 h2)
theorem nj_34_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_3 (fun _ h1 h2 => treeBlockF_at nb_34_4 h1 h2)
theorem nj_34_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_4 (fun _ h1 h2 => treeBlockF_at nb_34_5 h1 h2)
theorem nj_34_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_5 (fun _ h1 h2 => treeBlockF_at nb_34_6 h1 h2)
theorem nj_34_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_6 (fun _ h1 h2 => treeBlockF_at nb_34_7 h1 h2)
theorem nj_34_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_7 (fun _ h1 h2 => treeBlockF_at nb_34_8 h1 h2)
theorem nj_34_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_8 (fun _ h1 h2 => treeBlockF_at nb_34_9 h1 h2)
theorem nj_34_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_9 (fun _ h1 h2 => treeBlockF_at nb_34_10 h1 h2)
theorem nj_34_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_10 (fun _ h1 h2 => treeBlockF_at nb_34_11 h1 h2)
theorem nj_34_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_11 (fun _ h1 h2 => treeBlockF_at nb_34_12 h1 h2)
theorem nj_34_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_12 (fun _ h1 h2 => treeBlockF_at nb_34_13 h1 h2)
theorem nj_34_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_13 (fun _ h1 h2 => treeBlockF_at nb_34_14 h1 h2)
theorem nj_34_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_14 (fun _ h1 h2 => treeBlockF_at nb_34_15 h1 h2)
theorem nj_34_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_15 (fun _ h1 h2 => treeBlockF_at nb_34_16 h1 h2)
theorem nj_34_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_16 (fun _ h1 h2 => treeBlockF_at nb_34_17 h1 h2)
theorem nj_34_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_17 (fun _ h1 h2 => treeBlockF_at nb_34_18 h1 h2)
theorem nj_34_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_18 (fun _ h1 h2 => treeBlockF_at nb_34_19 h1 h2)
theorem nj_34_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_19 (fun _ h1 h2 => treeBlockF_at nb_34_20 h1 h2)
theorem nj_34_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_20 (fun _ h1 h2 => treeBlockF_at nb_34_21 h1 h2)
theorem nj_34_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_21 (fun _ h1 h2 => treeBlockF_at nb_34_22 h1 h2)
theorem nj_34_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_22 (fun _ h1 h2 => treeBlockF_at nb_34_23 h1 h2)
theorem nj_34_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_23 (fun _ h1 h2 => treeBlockF_at nb_34_24 h1 h2)
theorem nj_34_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_24 (fun _ h1 h2 => treeBlockF_at nb_34_25 h1 h2)
theorem nj_34_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_25 (fun _ h1 h2 => treeBlockF_at nb_34_26 h1 h2)
theorem nj_34_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_26 (fun _ h1 h2 => treeBlockF_at nb_34_27 h1 h2)
theorem nj_34_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_27 (fun _ h1 h2 => treeBlockF_at nb_34_28 h1 h2)
theorem nj_34_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_28 (fun _ h1 h2 => treeBlockF_at nb_34_29 h1 h2)
theorem nj_34_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_29 (fun _ h1 h2 => treeBlockF_at nb_34_30 h1 h2)
theorem nj_34_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_30 (fun _ h1 h2 => treeBlockF_at nb_34_31 h1 h2)
theorem nj_34_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_31 (fun _ h1 h2 => treeBlockF_at nb_34_32 h1 h2)
theorem nj_34_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_32 (fun _ h1 h2 => treeBlockF_at nb_34_33 h1 h2)
theorem nj_34_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_33 (fun _ h1 h2 => treeBlockF_at nb_34_34 h1 h2)
theorem nj_34_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_34 (fun _ h1 h2 => treeBlockF_at nb_34_35 h1 h2)
theorem nj_34_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_35 (fun _ h1 h2 => treeBlockF_at nb_34_36 h1 h2)
theorem nj_34_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_36 (fun _ h1 h2 => treeBlockF_at nb_34_37 h1 h2)
theorem nj_34_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_37 (fun _ h1 h2 => treeBlockF_at nb_34_38 h1 h2)
theorem nj_34_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_38 (fun _ h1 h2 => treeBlockF_at nb_34_39 h1 h2)
theorem nj_34_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_39 (fun _ h1 h2 => treeBlockF_at nb_34_40 h1 h2)
theorem nj_34_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_40 (fun _ h1 h2 => treeBlockF_at nb_34_41 h1 h2)
theorem nj_34_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_41 (fun _ h1 h2 => treeBlockF_at nb_34_42 h1 h2)
theorem nj_34_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_42 (fun _ h1 h2 => treeBlockF_at nb_34_43 h1 h2)
theorem nj_34_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_43 (fun _ h1 h2 => treeBlockF_at nb_34_44 h1 h2)
theorem nj_34_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_44 (fun _ h1 h2 => treeBlockF_at nb_34_45 h1 h2)
theorem nj_34_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_45 (fun _ h1 h2 => treeBlockF_at nb_34_46 h1 h2)
theorem nj_34_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_46 (fun _ h1 h2 => treeBlockF_at nb_34_47 h1 h2)
theorem nj_34_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_47 (fun _ h1 h2 => treeBlockF_at nb_34_48 h1 h2)
theorem nj_34_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_48 (fun _ h1 h2 => treeBlockF_at nb_34_49 h1 h2)
theorem nj_34_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_49 (fun _ h1 h2 => treeBlockF_at nb_34_50 h1 h2)
theorem nj_34_51 : ∀ i, 0 ≤ i → i < 1664 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_50 (fun _ h1 h2 => treeBlockF_at nb_34_51 h1 h2)
theorem nj_34_52 : ∀ i, 0 ≤ i → i < 1696 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_51 (fun _ h1 h2 => treeBlockF_at nb_34_52 h1 h2)
theorem nj_34_53 : ∀ i, 0 ≤ i → i < 1728 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_52 (fun _ h1 h2 => treeBlockF_at nb_34_53 h1 h2)
theorem nj_34_54 : ∀ i, 0 ≤ i → i < 1760 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_53 (fun _ h1 h2 => treeBlockF_at nb_34_54 h1 h2)
theorem nj_34_55 : ∀ i, 0 ≤ i → i < 1792 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_54 (fun _ h1 h2 => treeBlockF_at nb_34_55 h1 h2)
theorem nj_34_56 : ∀ i, 0 ≤ i → i < 1824 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_55 (fun _ h1 h2 => treeBlockF_at nb_34_56 h1 h2)
theorem nj_34_57 : ∀ i, 0 ≤ i → i < 1856 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_56 (fun _ h1 h2 => treeBlockF_at nb_34_57 h1 h2)
theorem nj_34_58 : ∀ i, 0 ≤ i → i < 1888 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_57 (fun _ h1 h2 => treeBlockF_at nb_34_58 h1 h2)
theorem nj_34_59 : ∀ i, 0 ≤ i → i < 1920 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_58 (fun _ h1 h2 => treeBlockF_at nb_34_59 h1 h2)
theorem nj_34_60 : ∀ i, 0 ≤ i → i < 1952 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_59 (fun _ h1 h2 => treeBlockF_at nb_34_60 h1 h2)
theorem nj_34_61 : ∀ i, 0 ≤ i → i < 1984 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_60 (fun _ h1 h2 => treeBlockF_at nb_34_61 h1 h2)
theorem nj_34_62 : ∀ i, 0 ≤ i → i < 2016 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_61 (fun _ h1 h2 => treeBlockF_at nb_34_62 h1 h2)
theorem nj_34_63 : ∀ i, 0 ≤ i → i < 2039 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := block_join nj_34_62 (fun _ h1 h2 => treeBlockF_at nb_34_63 h1 h2)
theorem nc_34 : ∀ i, 0 ≤ i → i < 2039 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 2039 (dagTraceF m_34 s_34 8 f_34) cur_34) i = true := nj_34_63
theorem lb_34 : LowerBin m_34 s_34 g_34 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def g_35 : Nat := 0x1517173f15ff77ff
def ep_35 : Nat := 0xe860c000000228000062000002002800ea00880406060c0400000010121230100022001514140015004400
theorem epk_35 : ep_35 = edgePack fullMask g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_22, s_22, 8, g_22), (m_29, s_29, 8, g_29), (m_25, s_25, 8, g_25), (m_34, s_34, 9, g_34), (m_27, s_27, 7, g_27), (m_32, s_32, 8, g_32), (m_30, s_30, 8, g_30), (m_33, s_33, 7, g_33), (m_24, s_24, 7, g_24), (m_28, s_28, 6, g_28), (m_31, s_31, 7, g_31), (m_26, s_26, 6, g_26), (m_23, s_23, 6, g_23)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_22
  · exact lb_29
  · exact lb_25
  · exact lb_34
  · exact lb_27
  · exact lb_32
  · exact lb_30
  · exact lb_33
  · exact lb_24
  · exact lb_28
  · exact lb_31
  · exact lb_26
  · exact lb_23
theorem sub_35 : ∀ b ∈ bds_35, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe698ae756691eef00bc0001 0xd6f0d6e0d6b0d6a0d670d660d630d620c6f0c6b0c670c634c5f4c5e4c5d0b6f0b6b0b670b632b5f2b5d2b5b2b592b572b552b532b512b4f2b4b2b472b430a6f0a6b0a6a0a670a660a634a5f6a5e4a5d4a4f6a4e4a4b4a494a434a424a412a3f2a3b2a372a33096f096b09670963a95f995d595b5959a9577955a9535951594f594b89478943293f293b29372933492f492b49274923086f086b08670863185f185d185b18591857185518531851184f184d184b184718451843183f183b18371833182f182b18271823181f181b181718130d6f0d6e0d6b0d6a0d670d660d630d620c6f0c6b0c670c635c5f5c5e5c5d0b6f0b6b0b670b632b5f2b5d2b5b2b592b572b552b532b512b4f2b4b2b472b430a6f0a6b0a670a639a5fba5d4a5b4a599a577a554a534a516a4f4a4b8a474a432a3f2a3b2a372a33096f096b096a096709660963595f595e595d594f594e594b5949594359425941293f293b29372933492f992b99274923086f086b08670863185f185d185b18591857185518531851184f184b18471843183f183b18371833182f182b18271823181f181b181718130d6f0d6b0d670d630c6f0c6b0c670c632c5f2c5b2c572c530b6f0b6b0b670b634b5f4b5b4b574b532b4f2b4b2b472b430a6f0a6b0a6a0a670a660a635a5f5a5b9a578a532a4f2a4b2a472a434a3f4a3e4a3d4a377a354a334a32096f096e096b096a0967096609630962895f695e595b595ab957595669536952294f294e294b294a2947294629432942493749367935492f492e492d086f086b08670863185f185b18571853184f184b18471843183f183b18371833182f182d182b182718251823181f181d181b181918171815181318110d6f0d6b0d670d630c6f0c6b0c670c632c5f2c5b2c572c530b6f0b6e0b6b0b6a0b670b660b630b625b5f5b5e7b5bcb5a7b577b567b535b522b4f2b4e2b4b2b4a2b472b462b432b420a6f0a6b0a6a0a670a660a634a5f4a5b4a574a532a4f2a4b2a472a434a3f7a3e4a3d096f096b096a096709660963595f595b99578953294f294b29472943493f493e493d492f492e492b7929492349224921086f086b08670863185f185b18571853184f184b18471843183f383e183d383c183b1839183718351833183218311830182f182b18271823181f181d181b1817181518130c5f0c5b0c570c530b5f0b5b0b570b532b4f2b4b2b472b430a5f0a5b0a570a536a4f4a4b42474a432a3f2a3b2a372a33095f095b09570953594f594b31478943293f293b29372933492f212b11274923085f085b08570853184f184b18471843183f183b18371833182f182b18271823181f181b18171813003f 16 65535 7 127 11 2047 16 65535
def f_35 : Nat → Nat × Nat := unpackForestF 0x647a8f4ae9383f 1 10
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 fullMask g_35 ep_35 5 bds_35 (dagTraceF fullMask rootStock 9 f_35) (cur_35 0) rootStock 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35 : treeBlockF 0 5 (dagCheckNodeV4 fullMask g_35 ep_35 bds_35 5 (dagTraceF fullMask rootStock 9 f_35) cur_35) = true := by decide +kernel
theorem nc_35 : ∀ i, 0 ≤ i → i < 5 → (dagCheckNodeV4 fullMask g_35 ep_35 bds_35 5 (dagTraceF fullMask rootStock 9 f_35) cur_35) i = true := fun _ h1 h2 => treeBlockF_at nb_35 h1 h2
theorem lb_35 : LowerBin fullMask rootStock g_35 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def wg : List Gate := [⟨GateOp.and, [0, 1]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [2, 1]⟩, ⟨GateOp.or, [6, 4]⟩, ⟨GateOp.and, [9, 3]⟩, ⟨GateOp.and, [8, 5]⟩, ⟨GateOp.and, [7, 0]⟩, ⟨GateOp.and, [1, 2]⟩, ⟨GateOp.or, [12, 13]⟩, ⟨GateOp.or, [11, 10]⟩, ⟨GateOp.and, [14, 15]⟩]
theorem wfits : Monotone2 ⟨wg, 16⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 16⟩ (List.ofFn x) = Nat.testBit (3941132480 * 2 ^ 32 + 3925903360) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (3941132480 * 2 ^ 32 + 3925903360)) (11 - 1) := by
  rw [show canon fullMask (3941132480 * 2 ^ 32 + 3925903360) = g_35 by decide]
  exact lb_35

end PEqualNP.Outside.L_meta_87547

theorem PEqualNP.Outside.L_meta_87547 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132480 * 2 ^ 32 + 3925903360) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132480 * 2 ^ 32 + 3925903360) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_87547.table2_from_lowerBin (3941132480 * 2 ^ 32 + 3925903360) 11 PEqualNP.Outside.L_meta_87547.root_lb PEqualNP.Outside.L_meta_87547.wg 16 rfl PEqualNP.Outside.L_meta_87547.wfits PEqualNP.Outside.L_meta_87547.weval
