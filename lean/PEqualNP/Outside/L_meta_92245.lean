import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_92245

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

def m_0 : Nat := 0x202020202020202
def s_0 : List Nat := [0x2000200020002, 0x20200000202, 0x2020202]
def g_0 : Nat := 0x200020202
def ep_0 : Nat := 0x2020000000002000002000000000200020000000000000000000000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x202020202020202 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x202020202020202 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0x88008800880088
def s_1 : List Nat := [0x8000800080008, 0x8800000088, 0x880088]
def g_1 : Nat := 0x800080088
def ep_1 : Nat := 0x8008000000008000000800000000000000000000000080008000000000000000000000000000000000000
theorem epk_1 : ep_1 = edgePack 0x88008800880088 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0x88008800880088 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0x44444444
def s_2 : List Nat := [0x4040404, 0x440044, 0x4444]
def g_2 : Nat := 0x40444
def ep_2 : Nat := 0x4400000000000040040000000000004040000000000000000000000000000000000
theorem epk_2 : ep_2 = edgePack 0x44444444 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0x44444444 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xa0a0a0a0
def s_3 : List Nat := [0x20202020, 0xa000a0, 0xa0a0]
def g_3 : Nat := 0x2020a0
def ep_3 : Nat := 0x20800000000000200080000000000000000000000000002020000000000000000000
theorem epk_3 : ep_3 = edgePack 0xa0a0a0a0 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xa0a0a0a0 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xc0c0c0c00000000
def s_4 : List Nat := [0x404040400000000, 0xc000c00000000, 0xc0c00000000]
def g_4 : Nat := 0x4040c00000000
def ep_4 : Nat := 0x408000000000004000800000000000000000000000000000000000000000004040000000000
theorem epk_4 : ep_4 = edgePack 0xc0c0c0c00000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xc0c0c0c00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xf000f00
def s_5 : List Nat := [0x5000500, 0x3000300, 0xf00]
def g_5 : Nat := 0x1000700
def ep_5 : Nat := 0x6000000000000000000000000000000000000000000010002000000000001000400
theorem epk_5 : ep_5 = edgePack 0xf000f00 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xf000f00 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0x2222222222222222
def s_6 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_6 : Nat := 0x200222222
def ep_6 : Nat := 0x22222000000002000022000000000200220000000000020000000000000000000000000000000000000000
theorem epk_6 : ep_6 = edgePack 0x2222222222222222 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_6 : KnownBin bds_6 := by
  intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_6 : ∀ b ∈ bds_6, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_6 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 m_6 g_6 ep_6 0 bds_6 (dagTraceF m_6 s_6 4 f_6) (cur_6 0) s_6 4 = true := by decide +kernel
theorem nc_6 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_6 g_6 ep_6 bds_6 0 (dagTraceF m_6 s_6 4 f_6) cur_6 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_6 : LowerBin m_6 s_6 g_6 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def m_7 : Nat := 0x4444444444444444
def s_7 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_7 : Nat := 0x4040400040444
def ep_7 : Nat := 0x4000000400000004400004000000040040000404040004040000000000000000000000000000000000
theorem epk_7 : ep_7 = edgePack 0x4444444444444444 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_7 : ∀ b ∈ bds_7, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_7 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 0 bds_7 (dagTraceF m_7 s_7 4 f_7) (cur_7 0) s_7 4 = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_7 g_7 ep_7 bds_7 0 (dagTraceF m_7 s_7 4 f_7) cur_7 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_7 : LowerBin m_7 s_7 g_7 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0x8888888888888888
def s_8 : List Nat := [0x808080808080808, 0x88008800880088, 0x888800008888, 0x88888888]
def g_8 : Nat := 0x800080088
def ep_8 : Nat := 0x8008000000008000000800000000800080088000000080008000000000000000000000000000000000000
theorem epk_8 : ep_8 = edgePack 0x8888888888888888 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_8 : ∀ b ∈ bds_8, 0x8888888888888888 &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xa0a0a0a0a0a0a0a
def s_9 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_9 : Nat := 0xa000a020a
def ep_9 : Nat := 0xa02000000000a000002000000000a000a0008000000000000000000000000000002000000000000000000
theorem epk_9 : ep_9 = edgePack 0xa0a0a0a0a0a0a0a g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_9 : ∀ b ∈ bds_9, 0xa0a0a0a0a0a0a0a &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xa0a0a0a0a0a0a0a0
def s_10 : List Nat := [0x2020202020202020, 0xa000a000a000a0, 0xa0a00000a0a0, 0xa0a0a0a0]
def g_10 : Nat := 0x2020a0
def ep_10 : Nat := 0x2020a000000000000020800000000000200080000000000000000000000000002020000000000000000000
theorem epk_10 : ep_10 = edgePack 0xa0a0a0a0a0a0a0a0 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_10 : ∀ b ∈ bds_10, 0xa0a0a0a0a0a0a0a0 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0x303030303030303
def s_11 : List Nat := [0x101010101010101, 0x3000300030003, 0x30300000303, 0x3030303]
def g_11 : Nat := 0x101010301030303
def ep_11 : Nat := 0x2020000000002000002000000000200020000000000000000000000000000000000000101010001000000
theorem epk_11 : ep_11 = edgePack 0x303030303030303 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_11 : ∀ b ∈ bds_11, 0x303030303030303 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xc0c0c0c0c0c0c0c
def s_12 : List Nat := [0x404040404040404, 0xc000c000c000c, 0xc0c00000c0c, 0xc0c0c0c]
def g_12 : Nat := 0x4040c000c040c
def ep_12 : Nat := 0x80000000004080000040000040008000c0008000000000000000000000000000000000004040000000400
theorem epk_12 : ep_12 = edgePack 0xc0c0c0c0c0c0c0c g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_12 : ∀ b ∈ bds_12, 0xc0c0c0c0c0c0c0c &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_13 : Nat := 0xa002a00aa
def ep_13 : Nat := 0x2a00a00000000a0000008000000000000000000000000a0008000000000000002000000000000000000000
theorem epk_13 : ep_13 = edgePack 0xaa00aa00aa00aa g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_13 : ∀ b ∈ bds_13, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xcc00cc00cc00cc
def s_14 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_14 : Nat := 0x4000c000c00cc
def ep_14 : Nat := 0x800c000000008000000c000000000000000000004000c000c000000000000000000000004000000000000
theorem epk_14 : ep_14 = edgePack 0xcc00cc00cc00cc g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_14 : ∀ b ∈ bds_14, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xf000f000f000f00
def s_15 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_15 : Nat := 0x100050001000700
def ep_15 : Nat := 0x20000000400000006000000000000000000000000000000000001000000010002000100050001000400
theorem epk_15 : ep_15 = edgePack 0xf000f000f000f00 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_15 : ∀ b ∈ bds_15, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0x55555555
def s_16 : List Nat := [0x11111111, 0x5050505, 0x550055, 0x5555]
def g_16 : Nat := 0x11151555
def ep_16 : Nat := 0x4400000000000040040000000000004040000000000111010000000000000000000
theorem epk_16 : ep_16 = edgePack 0x55555555 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_16 : ∀ b ∈ bds_16, 0x55555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xaaaaaaaa
def s_17 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_17 : Nat := 0x2a22aa
def ep_17 : Nat := 0x228000000000002a0088000000000008000000000000002022000000000000000000
theorem epk_17 : ep_17 = edgePack 0xaaaaaaaa g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_17 : ∀ b ∈ bds_17, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xcccccccc
def s_18 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_18 : Nat := 0xc04cc
def ep_18 : Nat := 0x4c000000000000c00c800000000000c040000000000000000000000000000000400
theorem epk_18 : ep_18 = edgePack 0xcccccccc g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_18 : ∀ b ∈ bds_18, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xcccccccc00000000
def s_19 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_19 : Nat := 0x4040c00000000
def ep_19 : Nat := 0x4080000000000040008000000000004040c0000000000000000000000000004040000000000
theorem epk_19 : ep_19 = edgePack 0xcccccccc00000000 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_19 : ∀ b ∈ bds_19, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xf0f0f0f
def s_20 : List Nat := [0x5050505, 0x3030303, 0xf000f, 0xf0f]
def g_20 : Nat := 0x10f070f
def ep_20 : Nat := 0x60000000000000e0008000000000000000000000000010002000000000001000400
theorem epk_20 : ep_20 = edgePack 0xf0f0f0f g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_20 : ∀ b ∈ bds_20, 0xf0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xf0f0f0f0
def s_21 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_21 : Nat := 0x103030f0
def ep_21 : Nat := 0x20c000000000002000c0000000000000000000000000103030000000000010000000
theorem epk_21 : ep_21 = edgePack 0xf0f0f0f0 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_21 : ∀ b ∈ bds_21, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xf0f0f0f00000000
def s_22 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_22 : Nat := 0x105050f00000000
def ep_22 : Nat := 0x40a000000000004000a00000000000000000000000001000000000000000105050000000000
theorem epk_22 : ep_22 = edgePack 0xf0f0f0f00000000 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_22 : ∀ b ∈ bds_22, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xff00ff00
def s_23 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_23 : Nat := 0x11003700
def ep_23 : Nat := 0x26000000000000000000000000000000040000000000110032000000000011000400
theorem epk_23 : ep_23 = edgePack 0xff00ff00 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_23 : ∀ b ∈ bds_23, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0x5555555555555555
def s_24 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_24 : Nat := 0x1115151511151555
def ep_24 : Nat := 0x4000000400000004400004000000040040000404040004040011101010111010000000000000000000
theorem epk_24 : ep_24 = edgePack 0x5555555555555555 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 5, g_7)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_24 : ∀ b ∈ bds_24, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 5 f_24) (cur_24 0) s_24 5 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 5 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xaaaaaaaaaaaaaaaa
def s_25 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_25 : Nat := 0xa002a22aa
def ep_25 : Nat := 0x2a22a00000000a000022800000000a002a00880000000a0008000000000000002022000000000000000000
theorem epk_25 : ep_25 = edgePack 0xaaaaaaaaaaaaaaaa g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 5, g_13), (m_8, s_8, 5, g_8), (m_6, s_6, 5, g_6), (m_10, s_10, 5, g_10), (m_17, s_17, 5, g_17), (m_9, s_9, 5, g_9), (m_1, s_1, 4, g_1), (m_3, s_3, 4, g_3), (m_0, s_0, 4, g_0)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_13
  · exact lb_8
  · exact lb_6
  · exact lb_10
  · exact lb_17
  · exact lb_9
  · exact lb_1
  · exact lb_3
  · exact lb_0
theorem sub_25 : ∀ b ∈ bds_25, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_25_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x92832406441402280010001fc13569545aa50d4a027c63ec47d00f809f003d047a00bce17802e045c00b4116802b865604a81140427822d880360001 0x1ab805340a2c031400e920741072f03949d47a063a031b018d41abc355d06ae055682aacf1550aaa035483a9c2d4a16a3075080a7ce93d0297014b580b23451021caa0c4f0524021120eb8064482a18110a14320900e9e2f4b23a481d1c3e863f410f278b92c5c8e1e43691f818ec0c6ec2330ea78952c4a8e1d43129f814ec0a6e25331297894ac4a4e25230a278512c288e14430a1f810ec086e14330a17850ac284e1423060f83078183a074f17a58dd240e8e1f431ba08793c5c962e470f218d8fc0c7606371b198753c4a9625470ea1894fc4a7c053b029b894cc6a64252f12958949c4a460c4f06268312c188e0c450621830fc087604370619830bc18560c2706118307c283c0c1d1aa80e4c04848165807280b9203c802630021001d380e921f4203a08fd000c72aa3106af095641aa425511aa8094f40a740536029a894b862440c5e0a2d0515818a41c4e16250b1183884043e121ea80b8d05498260c1101078083a0424072e0595116923f410f2707909047c7a3212ac895444a5c252d12928448818bc145a0a2b03148389c2c4a162307108e07c043a021b1a0c8484c2425120f04074587858341c98010907e803a30020a071305c901e40062e0515038982c44020a14d247e821e4e0f21128f88464255912a8894f86264252d0895094984a4a0c5e0a2d0515818a41c4e1e268713058942c4614228b1103884203e021d010d83064242e121689078203a0f4f0ba585d1c1e86064f0b258191c1c86063f171dc48e40c6e1e3385188353c2a96154706a1874fc5a762d370e99be4bc0a5605276c918313c2896b8490a238310d60821c3f161d890dc3866242f02158109d2046241f300d8905c1026001f 15 32767 6 63 10 1023 17 131071
def cc_25_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9749eb4e0401c 0x3a781d2c0e8e074307278592c2c8e0e43031f818f83c7a0d4f0aa58551c1a86053f029d814dc0a662d2f16958b49c5a460c4f0a2591124288e0c431a20810fc087604370219890bc5856242716118907d10362417280981d3c0e96074703a18393c3c9a164b0b23879141c86063f031f078f41a9e154b0aa38350c0a7e053b029b814cc3a5e1d2b0e938748c189e144b1e248511c18863441021f810ec0872043702198f0c4385e1c2b0e138708c483e3c1b120b8f04c38982c4403a481d041cbc165a0b2b039483c9c2e4a1723079080c7cea3d06af035480a740539029b3a4c40a4c0525682c8d144485b002912129a08500324811 13 8191 6 63 10 1023 17 131071
def cur_25 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_25_1 (Nat.sub p 32)) (cc_25_0 p) (Nat.blt p 32)
def f_25 : Nat → Nat × Nat := unpackForestF 0x63906318029052f7155713d70190523623f64246233044904414e314c2e4c2604233749363e3632343e3432041b2c340b490a3e0a321e3009320845083e0832081d0413001f 6 10
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 35 bds_25 (dagTraceF m_25 s_25 7 f_25) (cur_25 0) s_25 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_0 : treeBlockF 0 32 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 35 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_1 : treeBlockF 32 35 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 35 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
theorem nj_25_1 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 35 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_25_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_25_1 h1 h2)
theorem nc_25 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 35 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := nj_25_1
theorem lb_25 : LowerBin m_25 s_25 g_25 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0x3333333333333333
def s_26 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_26 : Nat := 0x1111111311333333
def ep_26 : Nat := 0x22222000000002000022000000000200220000000000020000000000000000000000001111111011000000
theorem epk_26 : ep_26 = edgePack 0x3333333333333333 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 5, g_6)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_26 : ∀ b ∈ bds_26, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 5 f_26) (cur_26 0) s_26 5 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 5 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xcccccccccccccccc
def s_27 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_27 : Nat := 0x4040c000c04cc
def ep_27 : Nat := 0x800c000000408000004c000040008000c00c80004040c000c040000000000000000000004040000000400
theorem epk_27 : ep_27 = edgePack 0xcccccccccccccccc g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_8, s_8, 5, g_8), (m_7, s_7, 5, g_7), (m_14, s_14, 5, g_14), (m_19, s_19, 5, g_19), (m_18, s_18, 5, g_18), (m_1, s_1, 4, g_1), (m_4, s_4, 4, g_4), (m_2, s_2, 4, g_2)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_12
  · exact lb_8
  · exact lb_7
  · exact lb_14
  · exact lb_19
  · exact lb_18
  · exact lb_1
  · exact lb_4
  · exact lb_2
theorem sub_27 : ∀ b ∈ bds_27, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_27_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e451a09fce3ec37d02f809ee0b5626a80d309a6034816900b6716c02d025886b1016202bc25702ac0950229c142c485010a020c22d522db40360001 0x31780c59071480c511b1403b4d02d280b4602d141a5e0a9682a56069480a4e0e9340a3e028f409496c5043939384c5412d804a5f12520484383e0e0e43832120c47830160b44829160944821069702a54031640c5106d782b5a0ad581b5202d39a34d0e8f5d2390e8d5423102528094902519a141024d809354c4b8d122160f44839160d44831140b878221206448113090039341e1000944160b04820120700c59031440b496cd05a24d029280a4602915223e2c8c8195e0a568295606548094e68535913e0e4e83936204c8092e024b4303e1e0c8482912084581d1e0684819120618016160545814120444838160d00934591646c51069782a5a0a9581a52549380a4a0291942420e8f8723d0657819524c53921420e4e839390e4d871310e49839250e0f83832160b448291609448210a53101441b140c240024d0c34002490195c0ad601b50065702954120605814024d0f4591b1443b4e38d081a5e06948d24e2c908723d0e8e83a360e8d4195e1a574195c0a568295628554295406548914e02528094620508393e1c4f4392e0e4b4383e0e0c8581d12064581512044582c100900b4f0ad2c8b4902d1c1b431ad041a4f0a92c2a470690c3a3f028ec0a370e8cc194f0a52c29470650c593f024ec0937164cc392f0e4b8492d0613c284b0a11c1843140fc083b020dc30330e0bc382b0e09c38231607c581b1605c581302d3c2b4b1ed240b4706d0c6b410693c2a4b0a91c1a430e8fc3a3e028ec0a370e8cc7a320653c294b0a51c19431e4fc093b024dc79330e4bc392b0e49c39230613c484d0a12c2847121141843120fc083b020dc48330e0bc382e120b4481f1206c48171204c0b4f0ad2e234902d1c1b4384d041a4f0a92c2a470690c3a3f028ec0a37788cc194f0a52c29470650dc13f024ec09375c4cd112f0e4ac39271848c184f0a12c28470610c583f020ec0837120cc582f080b8382b0e09c482304088581f1206c58171204c001f 15 32767 6 63 11 2047 18 262143
def cc_27_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xce91ad180006 0x74f074e0f4d064f064b06470643163f163b16371633054f054b05470543153f153b15371533b12f1d2b1d277923044f044b04470443143f143b143714332c2f442e1c2b1c2724233c222c1f241b2c172413074f074e0f4d064f064b06490647064336410e3f0e3b0e370e33054f054b054705430d3f0d3b0d370d33352f1d2b1d273523044f044b044704430c3f0c3b0c3a0c370c360c332c2f342e1c2b1c27242334222c1f241b2c17241316580e501e4006302c2c2420 12 4095 6 63 10 1023 16 65535
def cur_27 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_27_1 (Nat.sub p 32)) (cc_27_0 p) (Nat.blt p 32)
def f_27 : Nat → Nat × Nat := unpackForestF 0xb490b41f929f9250a33ea39093fc341c14dc13ec01609339459924e9242914e9142092f81443c593b423a4e63403a423955394e3942393d0923183f20241833082e0822001f 5 11
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 35 bds_27 (dagTraceF m_27 s_27 7 f_27) (cur_27 0) s_27 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_0 : treeBlockF 0 32 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 35 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_1 : treeBlockF 32 35 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 35 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
theorem nj_27_1 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 35 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_27_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_27_1 h1 h2)
theorem nc_27 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 35 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := nj_27_1
theorem lb_27 : LowerBin m_27 s_27 g_27 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xf0f0f0f0f0f0f0f
def s_28 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_28 : Nat := 0x105050f010f070f
def ep_28 : Nat := 0xa02000000040a000006000004000a000e0008000000000000000001000000010002000105050001000400
theorem epk_28 : ep_28 = edgePack 0xf0f0f0f0f0f0f0f g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_15, s_15, 5, g_15), (m_11, s_11, 5, g_11), (m_12, s_12, 5, g_12), (m_20, s_20, 5, g_20), (m_22, s_22, 5, g_22), (m_0, s_0, 4, g_0), (m_5, s_5, 4, g_5), (m_4, s_4, 4, g_4)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_9
  · exact lb_15
  · exact lb_11
  · exact lb_12
  · exact lb_20
  · exact lb_22
  · exact lb_0
  · exact lb_5
  · exact lb_4
theorem sub_28 : ∀ b ∈ bds_28, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_28_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e5b1c023413f9c7e82fb09f01be007b04f505a7134816900d201a012d1c5904ae11561aac05580a909500a9c142c485010a020c22d522db40360001 0xb4f0ad2c2b4702d0c0a4f0692c1a4a0691c6a460290c1a3f0a8f81a3d0253c694b1a51c09430a4fc293b0a4dc2933064bc192b0649c19230213c584b1a12848471a11808430a0fc283e0a0ec28370a0cc2832060bc182b0609c18231207c581b1205c5813120f0583074d346b45029780a5d549540a520a9282a464c8e8b2360255951550e538294a0a5183942064f9113a704d81932024b8092d0216808561207458191205458110ad702b4c0ed001c501a8d0a1245cd703b5002571545e031746b5e0ad742b5c0ed642b5568d483b510ed41925d06964d255069440a4d60915623d1a8d4095e02574094e54524094202504293a0a4d9212a24498485d16164485516144084a0211809240ad703b5006d341b454c9692256068f81a3d208d41a3202579115a4055809520e538294a0a5183942064d88135064b8192d141687856120b44825120745819120545811120b058200ad703b5012170585002940a1441e1100a5028510093c120f00b5e38d68d35602d483b4e0ad282b460ed081a5a309581a4d06914823e068f4b15a24558193e064f4192e204a4192206484305a1e158783e120f4483c160e448351c0c85831160c0481d12054403c160c00b4f02d2c0b4702d0c0a4f0292c0a470290c3a3f228f41a3b0a8dc6a35068cc094f0252c09470250c393f0a4ec29370e4cc192f144ac31270648c08470211848450e0fc283b0a0dc3833060bc582b1609c18231607c581b1605c581302d3c4b4e02d342a4f129383a4b0a91c3a43129080a3f028ec0a37028cc494f0652c49470650c093f024f4093b024dc7935024cc392f1e4b4192b0a49c69250648c484f1212c48471210c083f020ec0837020cc382f0a0ac28270e08c181f1e06c78170604c0b4f0ed2c2b4702d0c0a4f0692e02470290c3a3f7c8f41a3b0a8dde235068cc094f6c52d41470250c393f0a4ec29370e4cc192f3c4ac61270648c084f1612c204a1211c10460210c383f0a0ec28370e0cc182f160ac48270608c481f1606c48171604c001f 15 32767 6 63 11 2047 18 262143
def cc_28_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa204b194c4029 0x19540e5302944024d05818120501c5e031742b5d0ed642b550ed440a5e029740a4e069240a42029041a3d068e82a36068d46a34885751159345561151025358145064b4c12512174585912154585102134084a0211848451e1100b4f0ed2c3b4702d0c0a4f0692c1a470290c1a370a8d81a350253dd14b5851c09430e4fc393b0e4dc3933064bc192b0649c19230213c584b2212848471e11808430e0fc383b0e0dc3833060bc182b0609c18231207c581b1205c5813 13 8191 6 63 11 2047 18 262143
def cur_28 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_28_1 (Nat.sub p 32)) (cc_28_0 p) (Nat.blt p 32)
def f_28 : Nat → Nat × Nat := unpackForestF 0x855d85510647063d0635734d7136054b5752565d56455f5c563d55490547425a4256415a4156052b1f5a1f561e561d5a29441d561d291c3205270d2b103c0d27044a0446001f 6 10
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 35 bds_28 (dagTraceF m_28 s_28 7 f_28) (cur_28 0) s_28 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_0 : treeBlockF 0 32 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 35 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_1 : treeBlockF 32 35 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 35 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
theorem nj_28_1 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 35 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_28_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_28_1 h1 h2)
theorem nc_28 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 35 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := nj_28_1
theorem lb_28 : LowerBin m_28 s_28 g_28 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xf0f0f0f0f0f0f0f0
def s_29 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_29 : Nat := 0x10101010103030f0
def ep_29 : Nat := 0x2020e000000000000020c000000000002000c0000000000000000010101010103030001010101010000000
theorem epk_29 : ep_29 = edgePack 0xf0f0f0f0f0f0f0f0 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_21, s_21, 5, g_21)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_10
  · exact lb_21
theorem sub_29 : ∀ b ∈ bds_29, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_29_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x960490a481240920490218d0c086042060050008003e09f00f807c03e01c0ce007003705a84d406a03405886c40600af040dc001 0xa5c78951c45803141b14c68500184c6410160105c4a15124025712154411600c503c930e24006130d04028080b13c244d0312008480183c140c03020088d00b4f02d2e034902d1c0b4302d040a4f0292c0a470290df23f748ed8237508cc094f0252c09470250d313f444ecc137204cc712f184ac41270448c084f0212c08470210c183f060ec1837060cc182f060ac18290609c182306084181f0606c18190605c181306044001f 13 8191 6 63 11 2047 18 262143
def cc_29_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x30 0x74e74dc29c21c19c11 3 7 3 7 10 1023 12 4095
def cur_29 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_29_1 (Nat.sub p 32)) (cc_29_0 p) (Nat.blt p 32)
def f_29 : Nat → Nat × Nat := unpackForestF 0xb490a3ff2540a3bcc58c94cc940c8400a37a928b010a9240a33093f9154093b6c586a4c6a4068400937493c502049340933092f092b28300927182012340923001f 5 11
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 33 bds_29 (dagTraceF m_29 s_29 6 f_29) (cur_29 0) s_29 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_0 : treeBlockF 0 32 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 33 (dagTraceF m_29 s_29 6 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_1 : treeBlockF 32 33 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 33 (dagTraceF m_29 s_29 6 f_29) cur_29) = true := by decide +kernel
theorem nj_29_1 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 33 (dagTraceF m_29 s_29 6 f_29) cur_29) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_29_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_29_1 h1 h2)
theorem nc_29 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 33 (dagTraceF m_29 s_29 6 f_29) cur_29) i = true := nj_29_1
theorem lb_29 : LowerBin m_29 s_29 g_29 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xff00ff00ff00ff
def s_30 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_30 : Nat := 0x15001f003f00ff
def ep_30 : Nat := 0x2a00e00000000a000000c000000000000000000004000e000c000000100010003000000015001000000000
theorem epk_30 : ep_30 = edgePack 0xff00ff00ff00ff g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 5, g_13)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_13
theorem sub_30 : ∀ b ∈ bds_30, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 5 f_30) (cur_30 0) s_30 5 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 5 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xff00ff00ff00ff00
def s_31 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_31 : Nat := 0x1100150011003700
def ep_31 : Nat := 0x220000000400000026000000000000000000000004000000040011001000110032001100150011000400
theorem epk_31 : ep_31 = edgePack 0xff00ff00ff00ff00 g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 5, g_15)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_15
theorem sub_31 : ∀ b ∈ bds_31, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_31 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 0 bds_31 (dagTraceF m_31 s_31 5 f_31) (cur_31 0) s_31 5 = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_31 g_31 ep_31 bds_31 0 (dagTraceF m_31 s_31 5 f_31) cur_31 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_31 : LowerBin m_31 s_31 g_31 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xffff0000ffff
def s_32 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_32 : Nat := 0x151f000037ff
def ep_32 : Nat := 0x22e000000000000000000000000a000000c80000040e0000040000001010000032000000151000000400
theorem epk_32 : ep_32 = edgePack 0xffff0000ffff g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_32 : KnownBin bds_32 := by intro b hb; simp [bds_32] at hb
theorem sub_32 : ∀ b ∈ bds_32, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp [bds_32] at hb
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_32] at hb
def cc_32_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xec0ec0ec0ec0ec0ec0ec0ec0ec0d46d40d40cc2cc0cc0c42c40c40bc2bc0bc0bc0bc0bc0bc0bc0bc0bc0bc0a46068001 0xd85c34150c83c300d0b82c2c090a24c26910885c20150713c1a4c0385c0c150284c08110183c040d3234fc6d2f1347b6d0ed24fb292ec247a290e723f968ee42378e8ce214f8252df1477a50dd13f6e4eda137664cd912f624ad81275248d304f4612d00473e10cf03f3a0ece0372a0cc902f1e0ac60271608c501f1206c40170204c001f 12 4095 6 63 10 1023 18 262143
def cc_32_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9290909082808072707062606060606060606060603630302220201210100200 0x80971fa50788e1da3472571c1546c131a8405e57171545a53161445606150145052139444a0f1203444d710b50 8 255 3 7 10 1023 18 262143
def cc_32_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b08680808080808080808056505042404032303022202020121010020000 0x3091c60234be271784d2e81c5c034ae49958912a89454124a605148092809c4f1349a05130092522c494508c0911411218a642144 8 255 3 7 11 2047 19 524287
def cc_32_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_32 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (cc_32_3 (Nat.sub p 96)) (cc_32_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_32_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_32_0 p) (Nat.blt p 32)
def f_32 : Nat → Nat × Nat := unpackForestF 0xb4f02d2c0b47b88e2e234b84e2e134b80e2e03402d0c0a4f0292c0a47a49329244a44a29124a40a290240290e79389e4d00a3f980a26024028ee4c58931400a37028ce28488a110094f8453211440252dfa5c7e94009470250dda38768d0093f70571c154024eda84c6a1000937024cc092f024ac09275457151545453151445406150140248d39484e510084f480f120340212d0b5c42d4008470210c083f020ec08372c170b0542c0f0b0342c0b0b024020cc9a4c26910082f201708054020ac693c1a4c008270208c081f0206c0817041701054041301044040f010340204c001f 7 11
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 101 bds_32 (dagTraceF m_32 s_32 6 f_32) (cur_32 0) s_32 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_0 : treeBlockF 0 32 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 101 (dagTraceF m_32 s_32 6 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_1 : treeBlockF 32 64 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 101 (dagTraceF m_32 s_32 6 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_2 : treeBlockF 64 96 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 101 (dagTraceF m_32 s_32 6 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_3 : treeBlockF 96 101 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 101 (dagTraceF m_32 s_32 6 f_32) cur_32) = true := by decide +kernel
theorem nj_32_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 101 (dagTraceF m_32 s_32 6 f_32) cur_32) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_32_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_32_1 h1 h2)
theorem nj_32_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 101 (dagTraceF m_32 s_32 6 f_32) cur_32) i = true := block_join nj_32_1 (fun _ h1 h2 => treeBlockF_at nb_32_2 h1 h2)
theorem nj_32_3 : ∀ i, 0 ≤ i → i < 101 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 101 (dagTraceF m_32 s_32 6 f_32) cur_32) i = true := block_join nj_32_2 (fun _ h1 h2 => treeBlockF_at nb_32_3 h1 h2)
theorem nc_32 : ∀ i, 0 ≤ i → i < 101 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 101 (dagTraceF m_32 s_32 6 f_32) cur_32) i = true := nj_32_3
theorem lb_32 : LowerBin m_32 s_32 g_32 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xffffffff
def s_33 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_33 : Nat := 0x113f37ff
def ep_33 : Nat := 0x26c000000000002e00c800000000000c040000000000113032000000000011000400
theorem epk_33 : ep_33 = edgePack 0xffffffff g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 5, g_18), (m_16, s_16, 5, g_16), (m_17, s_17, 5, g_17), (m_20, s_20, 5, g_20), (m_23, s_23, 5, g_23), (m_21, s_21, 5, g_21), (m_2, s_2, 4, g_2), (m_5, s_5, 4, g_5), (m_3, s_3, 4, g_3)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_18
  · exact lb_16
  · exact lb_17
  · exact lb_20
  · exact lb_23
  · exact lb_21
  · exact lb_2
  · exact lb_5
  · exact lb_3
theorem sub_33 : ∀ b ∈ bds_33, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_33_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xee03a06c68b180c40aa1ca7069c0a50a8c2a00e7c17d89f407c05f007c01e825e717805c096825611541520d48052014024f04b6201b0001 0xa170185412110583c0e0d008240b1781c5a071582c5212d380b4d0e9345a490e9145a41028f40a3a028d83a351e8d0495d06568195612554695402538094d024f84939024c8093178134e04920115d041020f540351207460150e8e05a3002d280b466c9746a5506568195602538094d4c5140942404a851260a178185a061582852021193045160f8383a0e0d85832120b8e02a68098482202078081d06d7174580b1401b580ad404b401a5504014021302c5e071686c59071601c560b14984510b141334e02d343a4d169243a45169040a3a028d9615d1a555514d12524814512504093d504d4185a06158084e02134083e4c0e40832020c4f01a0c0580814071602c5044d287b46129744a5540528f1460e4e83936124b8492d0849449220a178185a06158285202138e04a341180842160f8383a0e0d8583212098202512078481d2c8e05a300e4e05930071602c500e9305a400e4f07a34025004034025004034020b0a34a1ed182a5e069681a560a9480a4e249288246029085a3e0e8e87a390e8e03a36168c87231168c0495d12554494a18518212e124b4504a0c118383a0e0d8482e120b4481e080644812120442b4f02d2c1b4702d0c2a4f0692c1a470a90c0a3f168ee223a0e8de1236028cc294f80534194b0651df1450a50c093f124edc137024cc592f0e4ac39271248c284f0612c18470a10c083f640ed2037020cc582f0e0ac38271608c481f3006c10171204c001f 14 16383 6 63 11 2047 18 262143
def cc_33_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x83a55ad2da402d 0x74f074b07470743164f0e4b0e471643063706361e35154f454d0d4b0d4735451543053f053b053705332d2f252b2d272523144f0c4b0c471443043f043b043704332c2f2c2b2c272c23241f881b50172413174f0f4b1f490f4717431f41064f064b06470643063f1e3e063d154f3d4d0d4b0d47354515431d3f1d3b1d371d33052f052d052b05273d250523144f0c4b0c4714431c3f1c3b1c371c33042f042b04270423241f3c1b3c172413174f074b17470743164f164b16471643063f2e3b463a1e373e3606330d470d460d45053f253b25370533252f1d2b1d272523144f144b14471443043fd83bb03704332c2f1c2b1c272c23241f241b241724130f4f074b0f4707430e4f0e4e0e4b0e470e430e42063f2e3b363a1e37363606330d4f0d4e154d053f253b253a253735360533252f1d2b1d2725230c4f0c4b0c470c43043f343b343704332c2f1c2b1c272c23241f241b24172413 14 16383 6 63 10 1023 16 65535
def cur_33 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_33_1 (Nat.sub p 32)) (cc_33_0 p) (Nat.blt p 32)
def f_33 : Nat → Nat × Nat := unpackForestF 0xa3a0a36094d0945e84de8410937d25dd026083b9c51bc58995d994d9935983908376b4a694a6946684a6846081b5a38134a124a124612311146104a2034104610190817001f 5 11
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 35 bds_33 (dagTraceF m_33 s_33 7 f_33) (cur_33 0) s_33 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_0 : treeBlockF 0 32 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 35 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_1 : treeBlockF 32 35 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 35 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
theorem nj_33_1 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 35 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_33_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_33_1 h1 h2)
theorem nc_33 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 35 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := nj_33_1
theorem lb_33 : LowerBin m_33 s_33 g_33 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0xffffffff00000000
def s_34 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_34 : Nat := 0x1115151f00000000
def ep_34 : Nat := 0x40a000000000004000a000000000004040e0000000011101010000000001115151000000000
theorem epk_34 : ep_34 = edgePack 0xffffffff00000000 g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 5, g_19), (m_22, s_22, 5, g_22)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_19
  · exact lb_22
theorem sub_34 : ∀ b ∈ bds_34, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_34_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x960490a481240920490218d0c086042060050008003e09f00f807c03e01c0ce007003705a84d406a03405886c40600af040dc001 0x1531e288e35c03a803971b4a0d05c64282c0817030a81402262411106b80750072e1e940e2b869502890160b090481820071c0a8c020201920089201d3e069c074b03a381d0c0e840e4f07258391c1c86063f031d818dc0c66f94f74a5b051d4286053f029d814dc0a660d2f0697034ac1a4e0d2306912613d109660472021810fc087604370219830bc185c0c2b06138308c1844381f180d8805c1026001f 13 8191 6 63 10 1023 17 131071
def cc_34_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x30 0x74e74dd2ed22c2ec22 3 7 3 7 10 1023 12 4095
def cur_34 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_34_1 (Nat.sub p 32)) (cc_34_0 p) (Nat.blt p 32)
def f_34 : Nat → Nat × Nat := unpackForestF 0x74e0a9fe5102a5e75ccca191732280547a8316082a0a0543089f2110225b75c6ca0d571aa804474858a4812120443083e106cb1804171a402490209801f 5 10
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 33 bds_34 (dagTraceF m_34 s_34 6 f_34) (cur_34 0) s_34 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_0 : treeBlockF 0 32 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 33 (dagTraceF m_34 s_34 6 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_1 : treeBlockF 32 33 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 33 (dagTraceF m_34 s_34 6 f_34) cur_34) = true := by decide +kernel
theorem nj_34_1 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 33 (dagTraceF m_34 s_34 6 f_34) cur_34) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_34_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_34_1 h1 h2)
theorem nc_34 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 33 (dagTraceF m_34 s_34 6 f_34) cur_34) i = true := nj_34_1
theorem lb_34 : LowerBin m_34 s_34 g_34 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0x6666666666666666
def s_35 : List Nat := [0x2222222222222222, 0x606060606060606, 0x66006600660066, 0x666600006666, 0x66666666]
def g_35 : Nat := 0x4040600262666
def ep_35 : Nat := 0x22226000000402000026400004000200260040000404060004040000000000000000000000000000000000
theorem epk_35 : ep_35 = edgePack 0x6666666666666666 g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_2, s_2, 4, g_2)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_2
theorem sub_35 : ∀ b ∈ bds_35, 0x6666666666666666 &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_35_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x891224088061c16d69b016c01b006a09a806a0194565019404f593c04e053414d013404d012444901240490120148011044304a5a01a0001 0xc5c008a8400b07c12030200082846d3889a100d5e01aa4034f46c9d00d3601a6a034b8349100c5e008b40115806291084e0089401118782100c3e0187a3a0b844150e02603044030786c0e80434018b801150062e004541409801110180e0ca4e18484034b8069680d250224403178022d00456018a42e138022500446160842a0f84c1d090361106403098061280c1e0203a01090180a00c5c008a8160f0281a03030018b801150102600444008281e938392100d5e01aa4034f8349900d2d0225403498069280c5e008b40115806290604e008940111824210403e070740a0d80c1900c2e0185a03078080e8074f00e9601d1c03a180e4f00c960191c0721c1a3f00c76018ddf91980d4f00a960151c06a1bd13f00a76014ddd099b812f682569c49cc09180c4f008960111c062180c3f00876010dcac1980c2f240560309c681180c1f100360305c04098001f 14 16383 6 63 10 1023 19 524287
def cc_35_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xaeaae0aa2aa0a62a60a609e49e09a29a09a09629606596406406406403583213203202e22e02e0036020001000000000 0x24a49909063a398a8c5e94d76516212e864b6102e7e089ea3401551da34035700d5c01551c018030519a34014d19a3401491aa3d648ea6236948d5f23403579e15d03570055a01559d155015500d5272538054a01519b9426c4f9a93d684b9912d03075881903054181103534054a015180545011780c5d03170045a011580455011500452011380c4d5e0f9383a5c0d8f0325a0b8b02a58098482201078041d010d00c5c01151534e52d080d3e034f40d35364c80c5e01168045603149404e0112804464e1080c36030d5302e260a928260e0880c1e360740434 12 4095 5 31 10 1023 18 262143
def cc_35_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x820bb19d80e426e13701b80dc06233005800c005e0a919480a4011088003821c00c0850420210008002081000800400200100002 0x230a05f458bc8a00293228985704ca4080024f198960093c6625964d600da858348ae680188f21008411308026154d62a1a853348a4680fc4800c1e01b5e016b59cd6405ac00b56036a598d440da86434e0169584d2405a400b46c068574d06e1a05a23e6847b6c4f9b09edb12eb42533048a5090be120ac07c060f40c1e130390306b440ca8018cf0309a2792c4f20818463408c681000c2092440230 13 8191 6 63 11 2047 19 524287
def cc_35_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xfdafc0fc0fc0d16ce1cc1cc0ca1ca097a9609609606f46c16a16a06a05c75635602f42261661600c50c00c0006000000 0xc5a00c568234d00b4a00b4600b4500a5e00a5a00a5600a5200a4e8224d00a3e00a3d00949791417212d81129801253712129039220310182d7f029018251e02100b5e00b5a00b5600b5200b4e7834d6423d7d2397c235722310094a00949009467814100936009350183d7b0390183516031190190f01162134009446234000c5a00c5600b49793417824d00a4a00a4600a450095e0095a00956009520094e7814d7713e6c13a76136371320092e0092d180290e0210181d75019018150901101a5e00a5a00a5601a527324e00a4a00a46722426a23e3523d6f13a6e1395b136351315b1266b1250182d7102901825110214d1244b13400b5801b5000b4862340331200183c06030332340195c009546f23e6e23d5a235322320195e0095a00956019526d14e0094a009466c1426b1365a1356a12e3212d0181d69019018150701100c585f45001a4c491305904c55040634585e45000a4c481300184c5404001b5c00b546234c650380183400c58634506224c471305804c53040 12 4095 5 31 11 2047 20 1048575
def cc_35_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0300c00560842000400 0xebc01d6803ab0075200e9d04d3403250064900c8d04904031b006356427b0c4e6149ab61310187b080e4061a938312a05246084032231240 10 1023 5 31 10 1023 19 524287
def cur_35 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_35_4 (Nat.sub p 128)) (cc_35_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_35_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_35_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_35_0 p) (Nat.blt p 32)
def f_35 : Nat → Nat × Nat := unpackForestF 0x1084e6109ac20390147efe935fc94bf9257f052028cded1cbda357b072024fdd5a0ba94d7527cea4d9d40c809337149ce2909c4148092f6947cd28f5a4a7349426926cd24b9a40c8092b4f6b29ed45941c27b4e628a0c49313da4a7b425e8b0bd1413da0a7b404f25c9e4a55dac2bb48576809e0f949ac2935052690a4d013c19278314f0600249d349e18a364b278628d4fd249fa413f4728cd00fd189f92e3f25a7e0b90124202303f044628d0f51a1895d3b46862554c4a71c01831284624f8c49e9892e33468624b4c40c809232c07c580d8b01716026010664ad3895a11284e250844a0b894130082b1b69c36d086c270f82c1f048361086c170d8261b03a0208c452708a421109c22108441f0a04c11074220d844190081b0249c0490808990104e0a078140d008210103e020740c0c0081b0204c020640407404098001f 8 11
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 135 bds_35 (dagTraceF m_35 s_35 7 f_35) (cur_35 0) s_35 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_0 : treeBlockF 0 32 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 135 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_1 : treeBlockF 32 64 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 135 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_2 : treeBlockF 64 96 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 135 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_3 : treeBlockF 96 128 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 135 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_4 : treeBlockF 128 135 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 135 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
theorem nj_35_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 135 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_35_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_35_1 h1 h2)
theorem nj_35_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 135 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_1 (fun _ h1 h2 => treeBlockF_at nb_35_2 h1 h2)
theorem nj_35_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 135 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_2 (fun _ h1 h2 => treeBlockF_at nb_35_3 h1 h2)
theorem nj_35_4 : ∀ i, 0 ≤ i → i < 135 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 135 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_3 (fun _ h1 h2 => treeBlockF_at nb_35_4 h1 h2)
theorem nc_35 : ∀ i, 0 ≤ i → i < 135 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 135 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := nj_35_4
theorem lb_35 : LowerBin m_35 s_35 g_35 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def m_36 : Nat := 0xff00ff00ff00ff0
def s_36 : List Nat := [0x550055005500550, 0x330033003300330, 0xf000f000f000f0, 0xff000000ff0, 0xff00ff0]
def g_36 : Nat := 0x1100510013007f0
def ep_36 : Nat := 0x2002e000000400000006c00000000000000000000000000000000001100010013002000110051001000400
theorem epk_36 : ep_36 = edgePack 0xff00ff00ff00ff0 g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 5, g_15), (m_5, s_5, 4, g_5)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_15
  · exact lb_5
theorem sub_36 : ∀ b ∈ bds_36, 0xff00ff00ff00ff0 &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_36_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xf207902fb57c0ba15c06d836c0b60580eb83581ac05506a81501a805402a014049e0cf027813819c04e02701284920a9800d0001 0x3025e179290b89285648c01a3a00d1b0064b80325a01925010910a8178520b4280561302908c1383e0941e0460e8210020f80307401836004190060980304a0181e0100e86c910032880182400c1205d1402c4980194c0900a020050240900195007026034110010780c03400c9c0201000c0b8050540041e0100d0010281a25e0c9290609282a48c01a3a00d1b050568032ac0194e098a10024f8012640192d010950064980324a1105e0802d03c158160a40a04e0482501c118060840083e00c1d0060d8010640182e00c168060780403b8334fbb9a5dc0d1e9c6874524f00525cec91c014873123f0051dc808dc014671214f828a5bf451ddc286e513f6b09dab04dd222660092f3e89597449c012460184f2a02580611c980860183f2081d8060dc640660082f00c1580609c010460181f0e00d80605c020260001f 13 8191 6 63 11 2047 21 2097151
def cc_36_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1b8360ec0d81b0360625c41882e1da14f498111220440881101a4340680c0980246480900a414028050005 0x6d40041e3b03474058e4091c00e352380146020080040a4045e7e8a40653598a5019460328a024f804990192e26244f8179e82d3c0566e0a4061380c268083e03074060d804193602e3a054d009818110181e6603ac49100c222d4505849806131201e0195c010789c0d0900e00a384a468905100c9a2205c420a8020f1001a0801c 11 2047 5 31 11 2047 19 524287
def cc_36_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc6c1ec00c00c00b65b60b60b60b037da7c07c07827427407407024183e13c13a1381380361360322320320038020001 0x1475888db089d60136be25202487d1af7935aea6add0d4b91a77134ad868dacd08052569246c847c028f740a5651460127c024f404976412901244024840c1f0183d03078060e40c1ae303203063780c00c0c8181101471708d2d89c5a13470071588e0051812020032bc065740caacd1529229406518049f009320325c504880c2b01855b209d1c12ac0233d0420107c060e80c1b00832ae05ca40aaa813100220303d340740c2e0083c0309a061140c1e00814032bb345680cab01955030bc0617698274404aa408cdc108041f0183d01078060e80c1b51035a0068020ca78172602a9c04c2c0880c0f4d01d0308806511c00a38048036b8020f2281a4b45e948a5245680cab0194e0329a0651598a14805e8e0b51815a2029018460308a020f80c1d01836010650c0b8f815420261204406079980e81844 12 4095 5 31 11 2047 19 524287
def cc_36_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xe82e79c0380646c8190320640a91502a04c4981302604c0980e29632c0488809002002102100200000000000 0x6a13400b5a903568f34e00b428e24a8c24600a3e00a3d6423500a328b15e8a15a89156851528414e8214a7f1467e14200936641350092e0092d018390083101829018210181d0181901815018117c2447b048018447835c773500185c760507303801834704586f4506e24c0184c6d0406a23467144009246a240620206103000a406723066040600200093c5f0305f23c0183c 11 2047 5 31 11 2047 20 1048575
def cc_36_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc390720602b85702e05c0a89502a0502a00860f09c1342680b1141280500a0140280310508a00c418030003 0x9446a1340183c9c0300093c9412c9413a991369802e9702294134009249e24d9324aaa246a8245a715ea515aa4156a01529f14e9e14d0093e9d13d0093c7e13a9b1369a13596134009329512e9312d0181d9201901815030117c15c6e1340092400a408d0407c2448814c87144860180181400938830180181481458804506e24c 11 2047 5 31 11 2047 20 1048575
def cc_36_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x82040060010007c13d05e02f007803c01b8adc06e03701b80c85640300854c28010108003821c00e005082801400a0050000a000 0xbe450bc350bb25000a4c0094cb7458b64500834cb514c01940b3458b2450b124cb02400184c8d12a66126d345ed245ad0459cf458cc456cb452c9451c7450b834e9534dc424ec324dc224c00a496c245bf24200a4100a40bd15aba156b914e9f14db913eb8139aa132a81318c12a65126b404e0184d0184c1f04901845af042ae041ad0402b01915011ab14c99124a914c0093ca61340093ca3134a212ca101801814 13 8191 6 63 11 2047 20 1048575
def cc_36_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x9059009009008468408028004da4c04c04254204203853803803802e52a22a02052001841801800e50e00a20a00a0005 0xa48e0244a2148df04801844ca458d14506e24c00a400184c080400093c6a134e425ae3256e224ee124db8245932428e23a68236de15edd15adc156db152da146b81450093e8213ad913600932d812e9312d2e029180210181dd70190181509011d145c00a48d5244d404801844d135cc625cc1250b705cb3050ca45cce25c00a500185ccd050be158bc134ca35cc525cc0250b605cb2050be13ac81362d01917011c6458c545000a4cb504cb10402c01916011c1458c04506e24c0184cb0040 12 4095 5 31 11 2047 20 1048575
def cc_36_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xa807d67c07a17a07817807616e46c16c06a16a06a06816803983803803803803802e52e02e0074041040021001000000 0x7fa2f3c5176086baec359661aac08d46024ba00a593a92a802946002bcf615d800a73fc525f2284f71417189d2e84d8030ba2905900c2abf8145a2288fa15c7c0ae002920f84881204800c22002551a28a0009247e22cbed145ea4baf025a7c92b3dc955ec2bcf515d7a0a736c529e628ca01420049f2144e9e426c00932788973c04b45e0521902100c0ebbc0640302a0b0110051c3a88d178268e903800c1a3b4d79d86b4eb356741a9360d393c69a7223d0051cb9c8d401462e214a708a4ae45193c282b91366d09a8060f5cc072018350e818a8849156268a9144 12 4095 5 31 11 2047 21 2097151
def cc_36_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xa409e39839809429409408e38e08e08e08834de4a14a04814614414404214014003c23c03c00d80c00c0044040021001 0xf84891904800c22002d7230071140341880c86c046324911824400c22048d30032711413483a2f3d5175a669b1f3498f1a2ba0d04f449b1d24a005248029223848d1b2458d1220029061c2b50d159800ab3d45460028d0c14500c26c5c12a2c093150488982300611403088260411800c86804594289102447d0a23e055144270ca45800c1e4240c2228b30f4518712f434975fe4aaf0252721252f491a182acff155858a737452a1428ca51420049f2284ea1026c00932838973c04b40303b0601900c0a84004401471032345d8a22f04d0016b80095c 12 4095 5 31 11 2047 21 2097151
def cc_36_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc2ca1ca08fe8e08e08e08e08e08e08458408215765605225205205205204a44814804804234014003e13c13c001e000 0x5ae0060d0f84a800c5e0062ed10d76726b32a355a09a8d00d267e6833e25e0052ecf89380149200a42005208028ea4c46d3d15d450ac9d4556782a29012900490806174030b20185500c288061340308a0082d00c12ca08d26e271361349a81c0060d0dc4793a35e9c9ad4e0d5a686a400b4e005a6802928014932524600520c948d80146a7213d9989ccc84d4fc2628f129004908060f4030720183500c18cc0120030892d15c960a8006172560a128234941a849c9400307800a4c3509a0061325e8bd2e45a9522b4a51480169c00b4d0052d49895a4a49c00a4d9291f0028e40146400a31920a6a08524d828b23141004969a44940309c0184d00c260061240308b2204200c20c841000305200821 12 4095 5 31 11 2047 21 2097151
def cc_36_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xca0650300b782b815c02e01700b805716b815c0ae05702b814855932c01504a80520a901480a014c108783821c00e00310102002 0xa223caf094574492ac05150024689a844056220492c8241ac91c5608d2ae2715613400c1a0e08f00325152124a8814540092d48bb6845ab722b5b1156d66bd6a35db49a75a0d36984bb3f2559a11ed9c8e80147200a38b311b5948d6c846800a31878acbec545d027b6113ab009cd7c4e2b826d5b135ad09a2804c4940923f04100c1ed540eaa807353038a781b0060d40306837031005aa0060d0018a00184400426806114018bc00c5da69acd30d465e69b4b349a51a2cd0d04014b400a599f12b0029467c48c00a453d0a6d245269028a8514100c2e8061540309b4704a00c24d181200308c0184500c2200610403052008210062a49c9125046943138a109a002d700147001834 13 8191 6 63 11 2047 21 2097151
def cc_36_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x9008c28c08c08c08258205385014e14e04e04e04e02742602412402212202012001e11450a50a00a00a00a0005000000 0xc1e5f80c1946b17b23c005180060f2f40618245ec0a2edd5156d08a580356ba9aadfcd3ad069b4d25da012ace48f4014737d23500518c44565f82a2ec13dbe09cde44d54a2620183dbc01c8060d47a06200b5c005ae5d517ad28bb7635eb59aedd8d3aea6936e342b61a0dd0974014b32a25500528dcc575ba2b2cc155b90a88061748e0b201855b8828dbcd72da6b800b54005a24a08d2c62715e134ac81c0060d00147962128ae8925600a2a404963238b111a2f04d2ae07151034 12 4095 5 31 11 2047 21 2097151
def cc_36_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x3c0f03c0f0116384c130006 0x2fe8bd6a45dc11ad604d66ec6ad6a351bb1a3600d165e49a00a49c3922802905a629b86149c28a2b6c5040309b8404900c229101049607240031b79a25b4d5001471282345109c2f04d07007001834 10 1023 5 31 11 2047 21 2097151
def cur_36 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_36_12 (Nat.sub p 384)) (cc_36_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_36_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_36_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_36_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_36_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_36_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_36_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_36_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_36_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_36_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_36_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_36_0 p) (Nat.blt p 32)
def f_36 : Nat → Nat × Nat := unpackForestF 0xc2245c2149c2145c204900b4fbc45ebc45dbc356bc34ebf030bc235bc139bd23cbd030bc135bc03900b4bb8b4eb8b49b8a5db895db8951b885100b47b7b5ca7c56b6b5ca7c55a7b5ea7b5da7b4ea7b4da7a3aa7a36a7a35a7a34b1238b1234a793aa7939a7938ae928ae924a7936a7935a7934ab238ab234ab138ab134a783aa7839a7838a8124a8028a8024a783600b43a3359a3351a3349a3345a3149a3145a304aa304800a4f9e35da1138a11349e3519e3499e3419e24e9e15d9e15100a479935e9935a993569a9389a9349a83899352991399913500a3f9804890c5e90c5a9595c959509585090c5690c5293b5093a5090a5690a3e9094d90941908429084000a3789b4989b4589a4a89a4689a4589a448c2488c2448984a89849898488a134898460094f8345988244834518325e8325d831568314e8314684830831368312e830190094b7f35d81a347f3517f25d7f14e7f1497f0510094777c5977c517d15c77a567c15c77a557795e7795d7794e77946779367792e7792d77819009437335e7335a7335674a34748387335273235730390093f6ba5a6ba566ba4e6ba4d6fa446f8486b95e6b95a6b9566b9526b9466b9366b92e6b8190093b6a2446a04856c5e56c5a68b5c56c5956c5866a5c6685056c5656c526535c56c516413656c5062c5862c5056a4e56a4d56a4c604586045056a425f4505695a5db505da50569565693e569395ac585ac505a94c5684e58458584505824c58240568425684156840009375594c492465494c492454915e531344915a49156509345092c50818491524914e4914d4913d4e03049136491354b9364b82e4b822491344912e4a1344912d49019009333f3563f34e3f24a468403f2463f15e3f15a3f1564314c43144430183f1523f14e418183f14a40458404503f1463f1420092b3da443d8482f35e2f35a3b35c3b3503b0502f3562f352398382f34e2f34a36c5836c5036a4c368402f3462f342352402f2462f14a33230330402f1462f1292f0322fa362f93a2f9362f9292f030009272d2342d1382d1342a84e2a8462a82e2b2382a8260084b2684e2684626835268342682e268262681d008432145e214522115a2105e2105a2105622834210522102e210260083b19c5e19c521985e1985a198561c0341c02c1c0241c01c198521982e1aa38198261981d0083318a440ea5e0ea520ea4a164501624c0ea460e85e0e85a0e856138340e85212234121440e84e1005c10054100340e84a0e8460e8420081b0da440125e012520124a0b4500b24c012460115a01142090480105e0105a010560604c0604406034010520104e0104a04040010460205c0205402034010420101d008130001f 9 11
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 m_36 g_36 ep_36 392 bds_36 (dagTraceF m_36 s_36 7 f_36) (cur_36 0) s_36 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_0 : treeBlockF 0 32 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 392 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_1 : treeBlockF 32 64 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 392 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_2 : treeBlockF 64 96 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 392 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_3 : treeBlockF 96 128 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 392 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_4 : treeBlockF 128 160 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 392 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_5 : treeBlockF 160 192 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 392 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_6 : treeBlockF 192 224 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 392 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_7 : treeBlockF 224 256 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 392 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_8 : treeBlockF 256 288 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 392 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_9 : treeBlockF 288 320 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 392 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_10 : treeBlockF 320 352 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 392 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_11 : treeBlockF 352 384 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 392 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_12 : treeBlockF 384 392 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 392 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
theorem nj_36_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 392 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_36_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_36_1 h1 h2)
theorem nj_36_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 392 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_1 (fun _ h1 h2 => treeBlockF_at nb_36_2 h1 h2)
theorem nj_36_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 392 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_2 (fun _ h1 h2 => treeBlockF_at nb_36_3 h1 h2)
theorem nj_36_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 392 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_3 (fun _ h1 h2 => treeBlockF_at nb_36_4 h1 h2)
theorem nj_36_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 392 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_4 (fun _ h1 h2 => treeBlockF_at nb_36_5 h1 h2)
theorem nj_36_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 392 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_5 (fun _ h1 h2 => treeBlockF_at nb_36_6 h1 h2)
theorem nj_36_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 392 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_6 (fun _ h1 h2 => treeBlockF_at nb_36_7 h1 h2)
theorem nj_36_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 392 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_7 (fun _ h1 h2 => treeBlockF_at nb_36_8 h1 h2)
theorem nj_36_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 392 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_8 (fun _ h1 h2 => treeBlockF_at nb_36_9 h1 h2)
theorem nj_36_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 392 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_9 (fun _ h1 h2 => treeBlockF_at nb_36_10 h1 h2)
theorem nj_36_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 392 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_10 (fun _ h1 h2 => treeBlockF_at nb_36_11 h1 h2)
theorem nj_36_12 : ∀ i, 0 ≤ i → i < 392 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 392 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_11 (fun _ h1 h2 => treeBlockF_at nb_36_12 h1 h2)
theorem nc_36 : ∀ i, 0 ≤ i → i < 392 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 392 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := nj_36_12
theorem lb_36 : LowerBin m_36 s_36 g_36 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def m_37 : Nat := 0xff00ffff00ff00
def s_37 : List Nat := [0x55005555005500, 0x33003333003300, 0xf000f0f000f00, 0xff00ff00, 0xff0000ff00]
def g_37 : Nat := 0x15001f11003700
def ep_37 : Nat := 0xa0000260000000000000000000004000e0000040000100010110032000015001011000400
theorem epk_37 : ep_37 = edgePack 0xff00ffff00ff00 g_37 := by decide +kernel
def bds_37 : List (Nat × List Nat × Nat × Nat) := [(m_23, s_23, 5, g_23), (m_5, s_5, 4, g_5)]
theorem kn_37 : KnownBin bds_37 := by
  intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_23
  · exact lb_5
theorem sub_37 : ∀ b ∈ bds_37, 0xff00ffff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_37 : ∀ b ∈ bds_37, canon b.1 g_37 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_37_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc07e03f01e06b4f5906c815c2ac0d506a03500a4152029014809e1cf027033809a0cd026813409a04d024892408e129780d0001 0xf14a0e9460e04a004460041e018121a25a1925600e3e00e321895a005560052e0052d00525011221785e1585a15056140521384e1184a110461004200c3e0f83d0d83c00c3a00c3600c3500c3400c3200426004250041e0101d004240c2500055c0781405814005480983c00c3408b5c08350078500681c058380385c030540283c00c340193c004140ca5a0ba5600e3e00e320055e0b1520a94a005460053e00d320052d0112a00526005250a05e0905a07056060520504e0484a040460204200c3e00c3a00c3600c320042e0042d0041e0101dc034fbbb4bb8347a734300e4fa3a4b00e479f24300e3f9923b00e3791a338f14f8994b7b147709436693f5d13b549374a1333f12f00d2b00d27319230044f2e04b004472b0430043f2303b004371a8330042f00c2b0042700c230041f0d01b00417008130001f 13 8191 6 63 10 1023 20 1048575
def cc_37_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8408408407a578174274074070235e3213202a42622602032002002001651601601221201201201200a40a00a0043002 0x1f81e018347c058f4091e00e018340147a068d40c1a008148a8bd111480da681b450129ad852804a3009450127c064ca182f4105a800acec14804270084d0307ce80f5c81e0183a0306c060d40c1a018327005c800a9b813040220103cd8074f01e33250010b8c0130e8161c13c1a028c055004a20d0485c098b4111601e018341e038a40f00c1a2605c4a0a8900f00c1a2103c030682c0700c1a0301c 12 4095 5 31 11 2047 19 524287
def cc_37_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xd21d2097e9609609609419216766416025a35a05a05a05245205205204a44814804804610be0a0062060060022001000 0x680c0095e012ba02556b8a95314a0128c024f80c993112a0124c02158042ae204e960958411a08210183ec007b7c0f00c1d018360306a060d00c195e02e560557409890110081eae03a3c080040a0095dae2b40255804aa8092e2c24402178042edb04e9209568119d8210183e03074060d80c195902e500556009860110081eae03a021100da200944a02b8060d1e00a52148a228940161e0244e03c03069340b2601200b5c160415517aa22901b4d0368b4c56804ab0094e0129a02515b0a10193a0126c024b8a8914f05e960b52815a4829008460108a060f80c1d0183603065200b91815470261204402079b00e81b4401089080f00c1a00b50 12 4095 5 31 11 2047 19 524287
def cc_37_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xe1adc1d81d41d40d40c83c80c02bc1b81b80b80b41b40b40b40a44a40a01a009c19c09c09c08c48810a0041040001000 0x2492f4725a8d4ad1894a2d274524a8948d0e908071f3223d862b50455a00a73f94201a74034e4069b3213101a4c03494021680c290084a03084060c80c1172268d84d006923d35001cb8f2140071a3b83801a4803521c9283814c6f288dc060020a3623801a80d05719caa3301800828014d007af3eb527c69403d19ed2d3c2567649cea909911e80e3a01c6c038d5d0af3995a712acda549aca73514a6928cca508069f3213d01a5c034b4021e804350185203084020e80c190082a03044f01c00c34 12 4095 6 63 10 1023 19 524287
def cc_37_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xd81b0360625b49606c0580ac35813c2603c8780f01e028a500a0140280484900c3180300600c008810001000 0x9e13c019349d12c9c018008146c23801a340b038008340094400924a845ea74529924d9624aa5246a32457f23e75232a215ea115a9f1569b1529a14e9914d9813e0193a01936651329712e9612d0081d950190081504011841540194493048008449124c902447223c8f028008240194c6c23c8802800824853500195c8414c830500193481038 11 2047 5 31 11 2047 20 1048575
def cc_37_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208208207e24f84e04e04e04e04e04454403c43c03c03c03c0382361341340096080061060041040021020020020001 0xbc03c01834cc45eca452c925ac7256c624ec524dab24596242c415ec315ac2156c0152bf146ab145be13e0193a019366a132bd12e9612d0081dbb0190081509011b735c01a5cb62500085cb5050ae154af134b303800834af350ae34000a4c0094cb945eb845ab4456b2452ab34e9734d01a4d8a24901a45b1241b015aad156ac14e9a14dac13eab139a5132a31310084d2304900845aa041a0144a614ca414ca0350 12 4095 5 31 11 2047 20 1048575
def cc_37_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8007657607607606c56636606606036006005a35a056256050315e1211201010e10e00c10a1081061060041040002000 0xa0699be8e0071a6f03800869b68e0071a57934da070010d0071a6a038cf068d89334c1400c24d4471a68d0021a4092e77244168f33c9400d24e06bdbad6b71ab6cb52bd69d32d34071eec23ad7473ac8e3551b00e3501c690e8c718a562949ac28d32506b09b5f9358025cec488021ee903ad1073a00e3381b0043500868400c6dca265a449d24990d42989a521449d2916ed73040c00414 12 4095 5 31 10 1023 19 524287
def cc_37_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xa82d402a01500a804f167813424f32701284940480a4011828c046023011808423e11f00e847403a01d00e806443008060000000 0xf45c8092e400940032b8ff1507e9ae3f0d41f64b8fa2500042e20c4b8f22450245e7622ec48d7a226bb1035c6e9acad0d561e6a50e351861a8424978034ba01a5c4712c8069560c4a5052518212840c579e22bb0314e810a4bd0509e4282c713a5689b2084b8f0244fe05e0042e802170560b2008557c8293e0145ee0a0320190b808bd4571cc030f315c004aa002491ce030e712c0040a3a40f003068e714a730a33940b5c804a0d01c7812ebac969e84acf2255788af3c0575de29cc014a770a326c509da27c0193a00c9b1b44c9d825ceb12d0040eba8069d0032e30187100b002054010280c011 13 8191 6 63 11 2047 21 2097151
def cc_37_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f48c18a17e67e07e07457407407027003da3253203202852422401c41c01c0125120120085080042021001000000000 0x455179e08bab934d911a4c84d15b268201a4d90124806915184831d15a8e0acc0c559e02a3031468d8a28021363e0920084514020bd4511e62a8b735c501a8006970e44a00085c078284688e0034689d1388c81c0020d01a030008148e92f470976044aaeb252649252c09190c47c7b2328d8ab4085563029cc314a8b8a328450a2c27c0193a00c9b1cc4ca2a25ceb12d1a0148640840103b140190040a848045406b90b25c84128404171fa0a0b735c8512e41c942000b8fc050640a42bc4d1902750d136428971e8488e46b90b25c85128006171f60a10835c839a8006971fe0b8fa0501980c860044016b80095c 12 4095 5 31 11 2047 21 2097151
def cc_37_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x91a8e18e08e08e08458408408408408407e34ba4a04a04624604604604604603c5382380380342302018000000000000 0x28c8b34545100daed08d68036ac01b5500d2f0069768849d3624aa19234a49080347d4223d00c9c9f44c51825b411299f8929b44840107a00835004168060a40104a018219691a4b4922782913b1449d024002110d84600082c9a0104f4d68036ac01b4e00da6806d16506853925e9c12d4dc95a6c4a401a4600d228068fa5047a019393e098a284b66a25333125350908020f40106a0082d00c148020940304330028004124b48f2582512b12495014002090014680182400d260020900347a01a3500da6ca0d280368c01b459892f4bc96a5c4ad2925200d270069340347d2823d43896c9c4a64c24a6512100416c940a8030532402800c130020940104801821 12 4095 5 31 11 2047 21 2097151
def cc_37_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xb605b02b0b502a415202901480a404d166813409a04d0268120545321050027c13c09e00f001980c005042801010608300180003 0x2748f2bc2515d124ab01454009140680cb1486591cc348c6b247158234ab89c5584d0010683c23ca9094006492a205150024b522eda116adc8ad6c455b59af5a8d76d269d6834da612cd149440347b6723ab311cd948e2c846c01a3500d1a4a48c594292a71416c89ed844eac02735f138ae09b56c4d6b42689b1312a0249101040107b5503aaa01cd4c0e29e06c008350041a0ec0c40348801b449691c0071629a8b34c45100daf006d74036ab423529e9a5006d18034ac01a55a59274e092a9448d2f24200d1f5088f51c25b49129a40929cc4840105a01829004128060840348801c500051a1c88c00105940020 13 8191 6 63 11 2047 21 2097151
def cc_37_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a18a07e67e07e07e07e05365014e14e04e04e04e02742602412402212202012001e11451401400a50a00a0005000000 0x2da6a92d23800d1a2744e15e2683c0380041a5fd17afc8bb75455b42295f4d5aea6ab7c34eb41a6d349668c4a201a3dbd91c8068d65e462dd13dbd09cde44d5422620083dbc01c8020d48206200b5c005ae5d517ad28bb7635eb59aedd8d3aea6936e342b61a0806976704b201a55ba128dcc575862b2b4155b90a8802174960b200855b8828dbcd72da6b800b54005a20068d2c62715e134ac81c5480d25a47962128ae8925600a00304963238b111a2bc4d2ae07151034 12 4095 5 31 11 2047 21 2097151
def cc_37_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x400801002003656c0c881c001 0x5b9a60069330a4800084cc20206080f0030697c45eb522edfcd6afc6b376356b51a8dd8d1afa68a01a4dc39248069166c482b914dc30a4e0c51580282cc139540988021370209200845248209540e48a0636f344 11 2047 5 31 11 2047 21 2097151
def cur_37 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_37_12 (Nat.sub p 384)) (cc_37_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_37_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_37_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_37_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_37_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_37_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_37_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_37_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_37_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_37_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_37_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_37_0 p) (Nat.blt p 32)
def f_37 : Nat → Nat × Nat := unpackForestF 0xc0a49c0949c2240c2040c0945c103cc084900b4fbc45ebc45dbc356bc34ebc239bc139bc135bc03900b4bb8b4eb8b49b8a51b895db8951b885100b47b7b5ca7c56b6b5ca7c55a7b5ea7b5da7b4ea7b4da7a3aa7a39a7a38a7a36b1238b1234a793aa7939a7938ae928ae924a7936a7935a7934ab238ab234ab138ab134a783aa7839a7838a8128a8028a8024a783600b43a4459a4451a424ea4246a4129a412500a4b9fc599fc519fa4e9fa469fa3d9f929a00209f92500a4399b5a9d1489d1449d04899a5e99a5a99a5699a52999299a0209992500a3b9225e980289225a922569523c951289512495028922529223d92129921259202a9202800a338fb498fb458fa498f8490094f8a25e8a25d8a1568ca388c8388a14e8a1468a13e8a12e8a0190094b7bb5e7bb5d7bb5c7bb527bb51869367bb508525c852507ba5e83b5c83b507ba527ba517ba507b94e7b9497fa5c7fa507f9507b85e7d35c7d3507d25c7d2507b8527b8517b850009477a95c712567995c712557115e7115d7114e711467113e7112e7112d7101a7483c710197214a721467202d720257101871016009436735e6f2386f0386735a673566d2386d038673526723a67239672386723669a3869a346703a670396703867928670360093f5dc5e65a445dc525da5a643505da565da4e5da4d5d95e5d95a5d956608185d9525d9465d93e5d92e5e03c5d8190093b5545e5545a5ab5c5aa505a850554565983855452552415515a5735057340551565513e5513955041009374ac5e4ac525314c4aa465214c4aa454a95e4a95a503504a9564e13c4e12c4e0184a9524a94e4a94d4a93e4a92e4a92d4a81900933498483fa5e47a4c47a44478283fa5a3fa563fa523fa4e3fa4a3fa46440283fa423f95a41b504194c418503f956408383f94e3f9420092f323523234a3225a3cb503c850322563b8383224e322423215e3215a39250321563714c371443701832152362383214e3214a321463315c3315433018321423213d009232e84e2e8462e83d2e83c2e82e2e8260084b2b84e2b8462b82e2b8262b81d0084323c5e23c522395a2814828144280582385e2603c2602c260242385a23856238522382e238260083b1b45e1b4521b05e2103c1b05a1b0561e03c1e02c1e0241e01c1b0521b03d1b03c1b02e1b0261b01d008330da5a19a500da560d95a181540d85e1604c160441603c0d85a0d8561483c0d8520d84e1205c120541203c0d84a0d8461083c0d8420d83d0e14a0e1460e04a0d83c0081b0125a0c25001256011520114a0105e0983c0105a07b5c07b5007850010560681c01052058380104e0104a010460285c028540283c010420193c0101d008130001f 9 11
set_option maxHeartbeats 0 in
theorem rc_37 : dagCheckRootsV4 m_37 g_37 ep_37 392 bds_37 (dagTraceF m_37 s_37 7 f_37) (cur_37 0) s_37 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_0 : treeBlockF 0 32 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 392 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_1 : treeBlockF 32 64 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 392 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_2 : treeBlockF 64 96 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 392 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_3 : treeBlockF 96 128 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 392 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_4 : treeBlockF 128 160 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 392 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_5 : treeBlockF 160 192 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 392 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_6 : treeBlockF 192 224 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 392 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_7 : treeBlockF 224 256 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 392 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_8 : treeBlockF 256 288 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 392 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_9 : treeBlockF 288 320 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 392 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_10 : treeBlockF 320 352 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 392 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_11 : treeBlockF 352 384 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 392 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_12 : treeBlockF 384 392 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 392 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
theorem nj_37_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 392 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_37_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_37_1 h1 h2)
theorem nj_37_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 392 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_1 (fun _ h1 h2 => treeBlockF_at nb_37_2 h1 h2)
theorem nj_37_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 392 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_2 (fun _ h1 h2 => treeBlockF_at nb_37_3 h1 h2)
theorem nj_37_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 392 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_3 (fun _ h1 h2 => treeBlockF_at nb_37_4 h1 h2)
theorem nj_37_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 392 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_4 (fun _ h1 h2 => treeBlockF_at nb_37_5 h1 h2)
theorem nj_37_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 392 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_5 (fun _ h1 h2 => treeBlockF_at nb_37_6 h1 h2)
theorem nj_37_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 392 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_6 (fun _ h1 h2 => treeBlockF_at nb_37_7 h1 h2)
theorem nj_37_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 392 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_7 (fun _ h1 h2 => treeBlockF_at nb_37_8 h1 h2)
theorem nj_37_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 392 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_8 (fun _ h1 h2 => treeBlockF_at nb_37_9 h1 h2)
theorem nj_37_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 392 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_9 (fun _ h1 h2 => treeBlockF_at nb_37_10 h1 h2)
theorem nj_37_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 392 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_10 (fun _ h1 h2 => treeBlockF_at nb_37_11 h1 h2)
theorem nj_37_12 : ∀ i, 0 ≤ i → i < 392 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 392 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_11 (fun _ h1 h2 => treeBlockF_at nb_37_12 h1 h2)
theorem nc_37 : ∀ i, 0 ≤ i → i < 392 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 392 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := nj_37_12
theorem lb_37 : LowerBin m_37 s_37 g_37 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_37 kn_37 sub_37 gl_37 rc_37 nc_37

def g_38 : Nat := 0x1115151f113f37ff
def ep_38 : Nat := 0x2a22e00000040a000026c00004000a002e00c80004040e000c040011101010113032001115151011000400
theorem epk_38 : ep_38 = edgePack fullMask g_38 := by decide +kernel
def bds_38 : List (Nat × List Nat × Nat × Nat) := [(m_25, s_25, 8, g_25), (m_27, s_27, 8, g_27), (m_28, s_28, 8, g_28), (m_33, s_33, 8, g_33), (m_32, s_32, 7, g_32), (m_31, s_31, 6, g_31), (m_29, s_29, 7, g_29), (m_34, s_34, 7, g_34), (m_30, s_30, 6, g_30), (m_24, s_24, 6, g_24), (m_26, s_26, 6, g_26), (m_36, s_36, 8, g_36), (m_37, s_37, 8, g_37), (m_35, s_35, 8, g_35), (m_13, s_13, 5, g_13), (m_14, s_14, 5, g_14), (m_11, s_11, 5, g_11), (m_16, s_16, 5, g_16), (m_15, s_15, 5, g_15), (m_6, s_6, 5, g_6), (m_3, s_3, 4, g_3), (m_7, s_7, 5, g_7), (m_23, s_23, 5, g_23), (m_0, s_0, 4, g_0), (m_4, s_4, 4, g_4), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_5, s_5, 4, g_5)]
theorem kn_38 : KnownBin bds_38 := by
  intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_25
  · exact lb_27
  · exact lb_28
  · exact lb_33
  · exact lb_32
  · exact lb_31
  · exact lb_29
  · exact lb_34
  · exact lb_30
  · exact lb_24
  · exact lb_26
  · exact lb_36
  · exact lb_37
  · exact lb_35
  · exact lb_13
  · exact lb_14
  · exact lb_11
  · exact lb_16
  · exact lb_15
  · exact lb_6
  · exact lb_3
  · exact lb_7
  · exact lb_23
  · exact lb_0
  · exact lb_4
  · exact lb_1
  · exact lb_2
  · exact lb_5
theorem sub_38 : ∀ b ∈ bds_38, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_38 : ∀ b ∈ bds_38, canon b.1 g_38 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_38_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe641f20278615c006cd26668032f0b9388b627dae06cf11630994f9c9a1a460eebef74c23a601be2adc856c4436005b000d800690626bbd2a168d102a3907bac01780001 0x28d00383400209006b5c00ad5002a3401e4e00393400e4900285400e0d00282401e4a0039240061b00a8640241300884400e0b00782800e0900382003e1b00586802a190078600200f008834078de804b76012d781d352012d3804b4d012d1416b420029f811a7a0469d800a720069b81c26a06c99801a6201a97802a5a00a95806a5201291804a450128f816a3d01e5e80397600e5380794200e4f40493a00e4d80393500e4b40792a00e4a40792800e4980392500e490039210021f80787a0501d8008720061b80786a0441980186201a1780285a00a158068520161380784d0181300384a022118078450221100584200e0f80383d00e0b80382d00e0b00582a01e0a40582800e0980382500e0900382200e0840382000e0780481d064d1001a3403e1100183400e0901a86c01e1a00a86401e1800185c02a1500583c03e0d000b7e002dc81836a012d9804b5e06ed4804b4d05ad2804b46012d1404b440029f811a7a0469d800a720069b816a6a05c99801a6201a97802a5a00a95806a5201293804a4d0128f816a3d01e5e80397600e5380594200e4f40493a00e4d80393500e4b40792a00e4a40792800e4980392500e490039210021f80787a04c1d8008720061b80786a0401980186201a1780285a00a158068520161380784d0161300784a0221180784500c1100384200e0f80383d00e0b80382d00e0b00782a01e0a40782800e0980382500e0900382200e0840382000e0780481d0175901517c00e5e00397400e5c0099680025800781800e05000a7000298004a3403a5f00397800e5d0039700025b0099640035bc07d6e0035b409c6f02b1b401c6b0071a409c6702719401c6300718400c5f00317400c5b00315c09c5500314c02b6f00adb409b6b01ada402b6700ad9409b6301ad8400b5f002d6c09b59002d5c00b53002d4401b4f052d2c02b47006d0c09a6f0229b409a6b0169a409a6702299409a6301698400a5f00297400a5b00295c09a5500294c01a4f05692c15a4700690c14a3f00a8ec02a370528cc0096f0025b40396b00e5a400967002594009630025840095f00256c0995900255c009530025440194f05652c0494700650c0493f00a4ec029370524cc0492f0504ac0492704c48c0086f0021b40386b00e1a400867002194008630021840085f00216c0385900215c008530021440184f00e12c0384700610c0383f00a0ec0283700e0cc0382f00e0b80382b00e09c0382301e0880381f00e06c0381700204c1896c00e5a00396400e5800a95800654004a3403e5b00396800e590039600065700a9540035bc00d6e02b5ac09d6a02b59c09d6600358c00d620031bc01c6b00719c00c6300717c07c5e00717400b6f042dac02b67002d8c02b5f00ad740ab5b01ad6402b5700ad540ab5301ad4401b4f006d2c01b47006d0c00a6f04e9ac13a6700298c0aa5f0229740aa5b0169640aa570229540aa5301694401a4f00693401a4b00691c0aa4500690c10a3f00a8ec02a370428cc0096f04e5ac0496700258c0195f0065740395b00e56401957006554019530065440194f00652c0a94900651c019430065040493f00a4ec029370424cc0492f0444ac0492704048c0086f00e1ac0786a00e19c0386600218c0185f0061740385b00e16401857006154018530061440184f00612c0384900611c018430061040383f00a0ec0283700e0cc0382f00e0ac0382700e08c0381f00e06c0381700604c19a7c0169e009a740169c005c5e00717401b4d00ad1405a6a02699818a5e01697401a4e01692401a42006904091590345440786a00e1980385e00e1640785200e1440785000e8e00393c00e4e00e93400e4c0091480165000393c00e4e00f93400e4c00781800e0500781800e8f404a35024568081560164d8071350124b80592d01e1a80386600e064038110035bc01d6b03959c00d630031bc12c6b00b19c00c6300717c12c5b00b15c01c53002dbc05b6b016d9c00b63006d7c05b5b016d6805b57030d5801b53016d3c02b4b00ad1c05b430029bc00a6e0169ac05a6a01699c09a6600298c00a6200697c01a5e01696c05a5a01695c0aa5600694c01a5201693c06a4e00a92c02a4a00a91c02a4601690c05a420168fc05a3e0168f40096f02c5ac0496700258c0195f02856c0495700654c0494f00a52c0294704a50c0393f0164ec061390124dc059330164c40392f00e4b40392b00e4a4049270124940392300e4840086f00e1ac0786a00e19c0386600218c0185f00e16c0385700614c0384f00a12c0284700e10c0383f00e0ec0383900e0dc0383300e0c40382f00e0b40382b00e0a40382700e0940382300e0840381f00e06c0381700e04c02c5801b14003a4006e8c00b94c00e5200394400e5000484001e0600381403e96804a560129381ba420128f403a3503e5680f9560224f81693d0124b80892d00e0f80483200e064038110035bc01d6b03b59c00d630031bc0ec6b00b19c00c6300717c0fc5b00b15c01c53002dbc00b6e022dac09b6a022d9c08b66002d8c00b62006d7c01b5e022d6c0ab5a022d5c08b56006d4c01b52022d3c06b4e00ad2c02b4a00ad1c02b46022d0c06b420029bc08a6b02299c00a6300697c08a5b03e96808a5702295801a5302293c02a4b00a91c08a4301e8fc07a3e01e8f40096f03a5ac0496700258c0195f03e56c0495700654c0494f00a52c0294701050c0493f0124f40393b00e4e40393700e4d40393300e4c40492f0224ac0892900e49c0892300c4840086f00e1ac0386700218c0185f00e16c0385700614c0384f00a12c0284700e10c0383f00e0f80383d00e0ec0383900e0dc0383500e0cc0783200e0c40483000e0bc0382e00e0ac0382900e09c0382301e0880382100e07c0381b00e05c038130035bc01d6b0f959c00d630031bc3a46b00b19c00c6300717c18c5b00b15c01c53002dbc3836b0ccd9c00b63006d7c3135b0b4d5c01b530b0d3c02b4b00ad1c273430029bc2526b01299c00a6300697c2325b01295c01a5301293c2224e00a92c02a4708090c1f2420128fc1a23b0128dc162330025bc0396b01e5a80396700e5980096300657c0395b00e55c0195300e53c0294b00a51c0394300e4fc0393e00e4ec0393700e4cc0793200e4bc0392d00e4ac0492a00e49c0392600e4940086f0021b80786b01e1a807867048198008630021880185f0061780785b01e1680785703c158018530061480784f01a1380284b00a1280284700a1180784301a1080783f0140f80783b01e0e8078370080d80783301e0c80382f00e0b80382d00e07c0381e01207400c5f00716e9e45700314c00b5fa5cd6c02b57002d4c01b4fa40d2c02b47006d0c00a5fa2c96e6425700294c01a4f97c92e3b24700690e3723f00a8ec02a378608cc0095f7e056de715700254c0194f72c52dbe14700650dac13f00a4ec029376344cd7f12f5684ad4c12746848c0085f3f416c0385700214c0184f37c12c0384700610c0383f00a0ec028372e40cc0382f2a00ac0382717408c0381f10806c0381700404c0003f 17 131071 7 127 11 2047 22 4194303
def cc_38_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0d1a83009fc227a899572a52868bb221da28622a0b9a7f671d25773625a9c869229a08863c8d66524ff353f804b88d2a0844eb4ebd039e20c0ce2ea3093ce19d64618b0cf700067 0x3cfc039f406bf00d7d01adc075a406b100d61058fa1b1e4163a86c71806fa36de46dba96b71094fa369e4253abf2712949c529081cbe83979072ea0e5c404b5009660727c1e4c81c968492a0724c0e4946c3f0787d330f81e1e83c3c87878130ec1e1d44c3a078720f0e21e1c004370086d010d8021a8043307865130c8021880c2f0185a030ac0614834270284a0508c1a108701f0783a1d06c1e0c81c170382d0703c120741ca607940010f8261d1e82607848110881e1001c9a0792807248021f04c3a0382c0d0500e0901c1001e7901ce2035f806be82d7501ae41b5a816b300c76058ea071b8363518c66038c403178062e86b4d2d692f0d1435a082a5e054a412935d92484a450d482025e804bb0394d072920e5141ca08393e0f2640e4b42495039260724a021f8043e8087c010f4021d83c3a89874010e4061b83c3510866030c40a178142d02856050a41a13834268684c0d0941e1243c24068460f08a5e1103421068410d0804a0f83c1d0e8360f0640e0b81c168381e0903a1e4a01c920382c0b0500e0901c1000c7e018fa471d4063916c6a358cc02dd88dba81b6e1b6d46ad980db106b5e056b40ad5835a900b4e0169a52978a52904a3d72472128d48d188097a012ec0e5382ca10393e0727a0e4f01c9c839350b2640e4c43c980392d092540e4981c928087e010f4021d804390186e0f0d44e1980c310685e050b40a15834290584e0f094221182c210583e0f07a160f03c1d078390f0703a0d83c1a8e8340b0641e0c42c180382e0705a0e078240e86a4e0d484025a804b30393e0f2640e4b42495039260724a021b804368086c010d4021983c3289864010c4061783c2d13856030a41a1383425068460d084160f83c1d088360b0640e0b81c168381e0903a124e01c9a0792807248021f04c3a0382c0f0500e0901c1006a4e0d484025a804b30393e0f2640e4b43c95039260724a021b40435008660f0ca261900c2f018520f074220d81c168782a0704c0e0941c120381e0903a035b406b480d6501ac22b1b40e348ac65038c20adb435b482b650d6c2029b42d3480a65014c26a928d5230396d072d2125941cb08386d070d20e1941c308085a010ac479f8073e9ad7d03af2375d40eb891c7e058fa0b1f0363c82c75238e41b1c5ba3800b7e016fa02db88db480b62016c26ad68d5ab11a7e094fa129f08d3c84a75234e4d89c5a93814a4e294840e5f81cbe8397c072f20e5d43cb9039710f2e0025b404b500966072ca0e5901c9f079320725a124a81c9303925230fc1e1f5a03e0787a0f0f21e1e0443b07875110e81e1c83c3887870010dc021b404360086a010cc1e1944c3200862030bc1e1689c2b018520d09c0a1281423068420b07c1e0e8441b058320705c0e0b41c0f0481d072681e4a01c920584c1f0880e0b02c1403824070405b1e8d63b01c6e038da5b1940e3100b7e1b6f446dd805b901b662d6ca1ad7815ad02b560d6a406d380da698a5e314a4128f5911c84a352d4621e5e81cbb0394e0b2840e4f41c9c83935072620e4b42495039260724a021f83c3d15876010e4061b80c3501866030c41a178142d028560d0a4161383c268584c0f094221183c228f8440b084160f83c1e8583c0f0741e0e43c1c0f8360f06a3e0d02c19078310b0600e0b81c168381e0903a1e4a01c920186c150c83413044220382c0f0500e0901c1007d6c0b8b8071400d2e01a50070d81e1801c2e00d6e13ad42759806b101c5d038b2071540e2882b5d0d6b20ad5435a881a5d0b4b2069540d288395d072b2125541ca89893e312641e1a81c330385e070ba0e1701c2c83855090a40e1441c1707822090340e058073f11e7a1bcec039c8b6b701d6d058da1b1a4163286c61038ba0b154d5bd1ab76036dc06db40daf16b59036a406d4425369c269094cac0984c52718a420f2f40e5d81cb70396d072d80e5a41cb287962072c21e5801c9f079320725a124a81c9303925010fc1e1e8ac3b008725e0dc1e1b570360786a0f0d21e1a0443307865110c81e1883c3087860030bc061740c2e0185a030ac1e154542a018520d09c0a1281423068420b07c1e0f4601e0783a1106c1e0d4441a058320705c0e0b41c0f0481d018fc1b1e88e3b00c72038dc1b1a8c63301c62058bc1b17415ad02b59056ac1ad4415a302b45054bc0a94825269ba490948a1a9043cbd039760729a1a5281ca4879480728c0e5141ca2039410727c0e4e43c99039310f2600e4b42495039260724a021f83c3d14876010e4061b83c3510866030c40a178342e8685c050b40a158142a82854050a41a13834268684c0d0941e1243c24068460f08a4a1103421068410d080160f83c1d088360b0640e0b81c168381e0903a0a938152482a420d4821a9003cb503966072bc1e5481c9f059320725a124a81c9303925010dc1e1a8a43300862560bc1e168542b078520509c0a1281423028420b07c1e0e8441b058320705c0e0b41c0f0481d072681e4a01c920383c07058160a01c1203820018dc03188362d02c560d69a0ad14053709a6a134cc029880d2f0aa5a154ac06948152702a4a0548c0a908151f07a3a0546c0a8c814a702949052841a50434a00492d072520e4941c908786a070cc0e0f81c1c85832070620e0b41c1483825070420e074240d038160702a035f806b906d6a05acc1b174162d02c56058aa02df835bd11b76016e406db835b681b6c0d6d462d9835b2aa364036c40ad7835ae82b4e0569a0a978152c82a520d4a21a940251ea92390946a1a8c43cbd039760729c0e5242ca1039410f2800e4f41c9c83935072620e4b42495039260724a021f83c3d14876010e4061b83c3510866030c40a178142d02856050a4161383c25088460b084160f8341e8583c0d0741e0e43c1c068360f06aa00d02c19068310b0600e0b81c168381e0903a0e5303ca00087c130e8321300424008440108002df805be84b75016e46ada825b304b5e296a478d2825a300a76094ea069b86d351aa66034c41a978152d02a560d4a45a9388d252624623484028f8051e8097a012ec0e5383ca10393d092740e4d81c9a8392d0f2540e4a43c94039260724a0e49004908087e010fa021f0043d008760f0ea261d004390186e0f0d44e1980c310685e050b40a15834290b04e0f0943a1183c210383e0707a0e0b81c168382c01054020a40414008260104a02090041100821010400e078240e82c580d8a006900c9180394c0f280061b054320c84c03090061100c201ab7a096ec06db80db684b65036c412d78c5a904b4e30684029f86d3d11a76014e406998253286a5e054b40a958352916a4e3849490918b52101a3e0347a1e5e81cbb0394e0f2840e4f4249d039360726a0e4b43c95039290f2500e4981c928392403242021f83c3d15876010e4061b80c368186c030d4061983c328a864030c41a178142d028560d0a4281383c250f8460f0840e0f81c1e8382e0705a0e0b00c150182903050060980c128182403044060840c100381e0903a035bc0eb594d6701ac6031bc163582c67018c60717c162d82c57038a602dbc25b584b67016c606d7c25ad84b57036a60ad3c15a704b4d014de529aca53380a63034be6296cc52b81a530549e0a92c152382a430947e128ec251b84a33012de0e5ac3cb503967072cc0258c0caf8395b072ae0654c14a78294b0528e0a50c1c9f8393d052760e4dc1c9a839330725e0e4b81c9583927072461e48804378786b0f0ce0218c0c2f8785b0f0ae0614c14278284b050940a11c1423028430906e120d83c1a8782f0f0561e09c3c118381f0703c12074262802a40374600e5303ca00685c050a832130142402844050801b5a816b302c590d8a202df8a5bd04b76016e406db8c5b504b66036c40ad7825ae84b5c056b40ad5815aa84b4e3a69412d18dda100a7e0d4f4469d8053901a6e0d4d4629980d3102a5e094ba5a9383525212460d4840a8f8151e8797a072ec0e5383ca10393d092740e4e4249c039360726a0e4b43495039290f2500e4981c928392405242021f83c3d14876010e4061b83c3510866030c40a178342e8685c050b40a158142a82854050a44a1383c25040460f0840e0f81c1e8382e0705a0e0b0141502829050500a098141282824050440a08414100381e0903a035bc0eb594d6701ac6031bc163582c67018c60717c162d86c5a058ae0b1580e2980b6f296d652d9c05b181b5f316b662d5c0da982b4f056960ad2415a382b430d682029bc353586a67014c60697c352d86a57034a60a93c152704a4d0d47e1a8ec351b86a33012de0e5ac3cb503967072cc0258c0caf8395b072ae0654c14a78294b0528e0a50c1c9f8393e072760e4dc1c99879320725e0e4b41c958692a0724e0e4981c9282923010de1e1ac3c3380863030be1e16c3c2b818530509e1a13414258284a0508e0a1181422828430f07e1e0ec3c1b878330705e0e0b414158282a0504e0a098141282824050460e07c1c0f0481d 18 262143 7 127 11 2047 19 524287
def cc_38_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xba3c6b071ac002ae04a3cfa8f00a34126c42931023e1c8dc3a2a1a80d39e34078411d19f6bb198ec063a017e215b88144d346164dff12a9aca8041c7b43c6b0239c0880012200009 0xd6f01d6b7456700d6300c6f7246b02c6700c6301c5f18c5b02c5701c5300b6f05b6b6f36700b6301b5f05b5b6d35701b5312b4f02b4b02b4705b4300a6f6c26b04a6700a6301a5f6b25b6a25a04a576925601a5304a4f02a4b02a4a02a4702a466824304a3f05a3e03a3b04a3705a3305a320096f0096e6616b0996a651670996600963009620195f0195e6315b0a95a611570a95601953019526014f0694e0294b0294a02947029465f143069420393f0393e0393b0393a049370493603933039320592f0592e0592d0086f0386b0786a0386703866008630185f0385b03857018530384f0284b02847038430383f0383b03837038330382f0382b038290382703823038210381f0381d0381b038190381703815038130381100d6f01d6ba756700d6300c6fa446b02c6700c6301c5f18c5b02c5701c5300b6f05b6ba136700b6301b5f05b5b9f35701b5312b4f9e34e02b4b02b4705b439d34200a6f9b26b9826700a6301a5f9525b9325701a539124f02a4b02a478f24305a3f8d23b8a23705a330096f0396b0796a0396703966009630195f0195e0395b0395701953019520394f0294b02947039430393f0393d0393b0793a0393703936039350392f0392e0392b0392703923079220086f0086e0786d0086c0586b0786a0786788066078657606400863008620185f0185e0585b0785a078577505601853018520784f0684e0284b0284a028470284605843068420383f0383e0383d0782f5e02e0582b0482a078270482605823078220381f0381e0781d0887c048785c0740487001e7e00e7d00d7e00d7d00d6e01d6900d6200d6102c7d06c7902c7506c715b37d0db790db7516b7104a7d04a7904a7504a7104a4e14a420397d0397903975039710392e0392d03925049220d87e0487d1987c0487a04879048780987604875098740487204871048700086e0086a00866008620185e0185a01856018520684e0284a02846048424503e0483a0e8360483203826038250381e0481d5904c04848088440484001e7900e7100d7e00d7d02d7500d7206d6a02d6600c7602c7501c6e06c6a18c6601c6200c5e00c5d06b4d16b495834506b4102a5e02a5204a4d04a4904a4504a410394d0394903945039410392e0392d03925049220087e0087a00876008720186e0486a10866018620285e0285a02856028520684e0484d0684c0484a04849048480684604845178440484204841048401283e0483a0e8360483203826038250381e0481d00c7e00c7d11c7500c7216c6a1ac6600b7611b7501b6e0db6a1ab6601b6206b5e02b5a02b5606b5200b4e00b4d04a5e14a5204a3d04a3904a3504a310393d0393903935039310392e0392d03925049220087e0087a00876008720186e0486a13866018620685e0285a02856048520584e0484a08846048420583e0483d0583c0483a04839048380e836048350e83404832048310483003826038250381e0481d04a4e06a420694a039460392e0392d03925049220086e0086a00866008620185e0485a13856018520684e0484a06846048420583e0483a088360483203826038250381e0481d06a4e06a420392d039250086a008660185e018520483a0883611826048250381e0481d00d6d00d6900d6500d610ac6d01c690ac6501c6102b6d06b6902b6506b6100a6d04a6900a6500a610396d0496903965039610386d0386903865038610381e0481211e7e00e7d1ad7d01d790dd7501d7111c7e02c7d02c7c06c7902c7511c7206c715547000b7e00b7d00b6e11b6900b6200b611ab5a1ab5604a7e04a7d04a7c04a7904a7511a7204a715427004a4e14a420397d0397903975039710096d039650392e0392d03925049221187e0487d5307c0487a04879048780887604875088740487204871048700086e0086d0086c0086a008660486509864008620185e0485a13856018520684e0284a02846048420583e0483a088360483203826038250381e0481d16c7a1ac7601c6e01c6d16c6501c6200b7e0db7a11b7600b7201b6616b6506b5e02b5a02b5606b5201b4e01b4d04a5e18a5204a3d04a3904a3504a310393d0393903935039310392e0392d03925049220087e0487a15876008720186e0186a01866018620685e0285a02856048520584e0484a08846048420583e0483d0583c0483a04839048380f836048350f83404832048310483003826038250381e0481d04d6c0386c078600385c00d6e09d6a09d6600d6201c5d01c5901c5501c5102b5d06b5902b5506b5101a5d04a5901a5501a510395d0495903955039510493e189320385e0385d0385c038590385507852038510381e0481200e7e11e7a0de7600e7216d6e01d6d02c6d06c6902c6506c6101c5d02c551ab7a1ab7601b6e01b6d01b5e16b5901b5201b5104a6d04a6904a6504a6104a4e18a420396e0396d0396c03969039650796203961079600392e0392d03925049220087e0487a15876008725006e0486d4f06c0486a04869048680886604865088640486204861048600185e0185a01856018520684e0284a02846048420583e0483a088360483203826038250381e0481d00c7e06c7a11c7600c7201c6e06c6a18c6601c6202c5e06c5d02b5a02b5902b5606b5102b4602b4502a5e02a5204a4d04a4904a4504a410394d03949039450394103939039310392e0392d03925049220087e0487a14876008720186e0486a10866018620285e0285a02856028520684e0484d0684c0484a04849048480684604845128440484204841048400583e0483a088360483203826038250381e0481d02a4e02a4902a4204a4106a400392e0392d03925049220086e0486a14866008624c05e0485a0a856048520284e0484d0684c0284a028460284502844028420583e0483a088360483203826038250381e0481d06c5a02c5600a6e09a6a09a6600a6201a5e0aa5a0aa5601a5202a4e02a4a02a4602a4202a3e04a3a02a3602a320294e029420392d03929039250492103839038310382d0382903825038210381d0381500d7e00d7206d6a02d6606c5d02c5a02c5602c5500b7e06b7a11b7600b7201b6e06b6d01b6c06b6a18b6606b654b36401b6202b5e06b5d02b4e02b4d02a5e02a5902a5204a5106a5004a3d04a3904a3504a3103949039410393d0693a0393907938039360393503934039310392e0392d03925049220087e0487a14876008720186e0486a10866018620285e0485d0685c0285a028560285502854028520584e0484a08846048420583e0483d0583c0483a048390483806836048354a03404832048310483003826038250381e0481d00d6f01d6b14d6700d6300c6f02c6b02c6700c6301c5f02c5b06c5a02c5702c5601c5300b6f14b6b14b6700b6301b5f18b5b18b5701b5302b4f02b4b02b4902b4702b4306b4100a6f06a6b06a6700a6301a5f06a5b06a5701a5302a4f02a4e04a4d06a3f06a3b06a3706a330096f0396b03967009630195f0395b03957019530294f0294b02947029430393f0393b03937039330392f0392d0292b0392703925039230086f0486b04867008630185f0485b04857018530284f0284b0284a0284702846028430483f0483b04837048330482706826048250381f0381e0481d00d6f04d6e00d6d09c6f0ac6d01c6b01c6909c6709c6501c6301c6100c5f00c5b01c5900c5700c5300c5102b6f02b6d09b6b06b6902b6702b6509b6306b6100b5f00b5b00b5700b5301b4f14b4b02b4701b4309a6f08a6d09a6b05a6909a6708a6509a6305a6100a5f00a5d00a5b00a5709a5500a5301a4f15a4b15a4701a4314a3f02a3b02a3714a330096f0096d0096b00969039670396500963009610095f0095d0095b0095704955009530194f0494b04947019430493f0293b02937049330492f0492b04927049230086f0086d0386b03869008670086500863008610085f0085b038590085700853008510184f0384b03847018430383f0283b02837038330382f0382b03827038230381f0381e0081b03817038130481200d6f00d6e0ad6b09d6a0ad6709d6600d6300d6200c6f01c6b01c6700c6301c5f04c5e01c5d00b6f10b6b02b6700b6302b5f02b5d0ab5b06b5902b5702b550ab5306b5101b4f01b4b01b4701b4300a6f13a6b13a6700a630aa5f08a5d0aa5b05a590aa5708a550aa5305a5101a4f01a4b01a4701a4310a3f02a3b02a3710a330096f0496b04967009630195f0195d0195b01959039570395501953019510194f0194d0194b0194704945019430493f0293b02937049330492f0492b04927049230086f0386b03867008630185f0185d0385b03859018570185501853018510184f0184b038490184701843018410383f0283b02837038330382f0382b03827038230381f0181b038170381319a7c05a7809a7405a7000d6f01d6b4556700d6300c6f12c6b02c6700c6301c5f12c5b02c5701c5300b6f05b6b05b6700b6301b5f05b5b05b5701b5305b4f02b4b02b4705b4300a6f00a6e05a6b05a6a05a6709a6600a6300a6201a5f01a5e05a5b05a5a05a570aa5601a5301a5205a4f06a4e02a4b02a4a02a4702a4605a4305a4204a3f04a3e04a3d0096f0496b04967009630195f0495b04957019530494f0294b02947049430493f0493d0493b0493704935039330392f0392d0492b04929039270392503923039210086f0386b03867008630185f0385b03857018530384f0284b02847038430383f0383b038390383703833038310382f0382d0382b03829038270382503823038210381f0381e0381b03817038130481200d6f01d6b0ed6700d6300c6f0ec6b02c6700c6301c5f0fc5b02c5701c5300b6f00b6e08b6b09b6a08b6708b6600b6300b6201b5f01b5e08b5b0ab5a08b5708b5601b5301b5208b4f06b4e02b4b02b4a02b4702b4608b4306b4200a6f08a6b08a6700a6301a5f08a5b08a5701a5308a4f02a4b02a4708a4304a3f04a3e04a3d0096f0496b04967009630195f0495b04957019530494f0294b02947049430393f0393d0393b03939039370393504933049310492f0492d0392b0492704925049230086f0386b03867008630185f0385b03857018530384f0284b02847038430383f0383d0383b03839038370383503833038310382f0382b038290382703823038210381f0381b038170381300d6f01d6b5a56700d6300c6f5746b02c6700c6301c5f18c5b02c5701c5300b6f5636b5236700b6301b5f5135b4e35701b534d34f02b4b02b474934300a6f04a6b04a6700a6301a5f04a5b04a5701a5304a4f04a4e02a4b02a4704a434824204a3f04a3b04a3704a330096f0396b03967009630195f0395b03957019530394f0294b02947039430393f0393b03937039330392f0392e0392d039270392503923049220086f0086e0486b0486a048674706600863008620185f0185e0485b0485a048574605601853018520484f0684e0284b0284a028470284604843048420483f4403e0483b0483a048374303604833048320382703826038250381f0381e0481d07978039740887c0787841074078700086c098640393407928039240087c098740382c078280382403820 18 262143 7 127 11 2047 20 1048575
def cc_38_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xcfa1cf80be23be00ae20ae00ac049aa37bbe40f63e843e013b063a813a01350a348130882d8629091d971492108810010e040c830c0108870880058602860005 0x7f36e04b6a09b6604b6201b5e04b5a18b5601b5202b4e04b4d04a3d05a3908a3504a310294a02949029460494102936029350383d0483a0383907838038360383503834038310381e0381904812038110781002c6e06c6206c5a02c5602b4905b4104a4d02a4a02a4602a457d16e0696a09966069620195e0695a18956019520294e0494d0593e0693a08936059320292e0292d0382e038290782203821078200381d03819038150381100b6e03b6205b5a08b5608b4e05b4205a3e04a3d04a3505a327b16e0896a09966009620195e0895a0f956019520694e0294a029460694204936049350592e0592d0382e078220381d03819038150381104939049310381e0481200b6e09b6a04b667936201b5e0fb5a04b5601b5204b4e02b4a04b4902b4802b4606b4204b417834004a3e05a3d0493e0493d0492e049290592204921059200383e0383d0383c03839038350483203831078300381e0481215c5f01c5b09c5701c5302b5f09b5b02b578635301b4f18b4b02b4701b4300a5f03a5b03a5703a5301a4f05a4b8424701a4312a3f02a3b02a3705a338315f0995b09957821530194f8114b80147019437e13f0293b029377c1330592f7a12b77127059230085f0385b03857038530184f0384b03847018430383f0283b02837038330382f0382b03827038230381f0381e0381b03817038130781200d6f00d6e0ad6b09d6a0ad6709d6600d6300d6200c6f01c6b01c6700c6301c5f05c5e01c5d00b6f10b6b02b6700b6302b5f02b5d0ab5b06b5902b5702b550ab5306b5101b4f01b4d01b4b01b4702b4501b4300a6f05a6b0fa6700a6301a5f01a5d03a5b03a5901a5701a5501a5301a5101a4f01a4b05a4901a4701a4301a410fa3f02a3b02a3705a330096f1396b13967009630a95f0495d0a95b0a9590a957049550a953189510194f0194d0194b019470a945019431093f0293b02937109330592f0f92b0f927059230086f0386b0786a0386703866008630185f0185e0185d0385b038590185701855018530185201851018500184f0184e0184b03849018470184301842018410383f0283b02837038330382f0382b03827018230381f0381b03817038131997c099780997419970059247324804a440694c1794817944069400393c0092402c7c7147004a7c702701497c0897804974149700393c038640092404a6c6e2601a96c08968049641a9600386c0186000a7c09a740092c05928009240092004b6401a6c0aa640192c059280192401920078180381409a6a09a6601a5e01a5d6225501a5201956049550294a029460593e059320192d0592a0192601925019240786a038660781a03819038160381104c5e01c5d02b5d02b5504a5905a510996a099660495e1895d0194e6414901942019410786a03866038590385102b5406a5c02a540293c0292c0592802924029200092400a7c09a746713c0092c0097c09968009600595c6436401a6c0aa641893c0192c078180381405a6801a64622580196c0a9580195002a5802a4802a4402958069500294402b5406a5c02a541293c0292c 16 65535 7 127 11 2047 20 1048575
def cc_38_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xb55769defa2a9a63ce9605e47a187b4a1c8483a71e5d275e71acd6672817353572b534d04849cfdc73a6a0d7252c928a39d195f464021449850020eca82c1e07c68101e000800000 0xd6f01d6b14d6700d6300c6f02c6b02c6700c6301c5f02c5b02c5701c5300b6f06b6b06b6700b6301b5f06b5b06b5701b5302b4f02b4e05b4d00a6f14a6b14a6700a6301a5f18a5b18a5701a5302a4f02a4b02a4702a4306a3f06a3b06a3706a330096f0396b0796a0396703966009630195f0195e0395b0395701953019520294f0294b02947029430393f0393d0293b0393703935039330392f0392e0392b0392703923079220086f0786d0586b0786707865008630185f0585b07857018530284f0284b0284a0284702846028430683706836078350782f0582b07827058230381f0381e0781d00d6f01d6b14d6700d6300c6f00c6e02c6b02c6700c6300c6201c5f02c5b06c5a02c5702c5601c5300b6f05b6b05b6700b6301b5f05b5d05b5b05b5705b5501b5302b4f02b4e05b4d00a6f14a6b14a6700a6301a5f18a5b18a5701a5302a4f02a4b02a4902a4702a4306a4105a3f05a3b05a3705a330096f0396b0796a0396703966009630195f0195e0395b0395701953019520294f0294b02947029430393f0393d0393b0593a039370393603935029330392f0392e0392b0392703923079220086f0586d0586b0586705865008630185f0585b05857018530284f0584d0284b0284a028470284602845028430383f0383d0283b0283a02837028360283502834028330582f0582b05827058230381f0381e0581d00a6d04a651aa5a1aa560096e0096d0096c0096a0096604965009620195e0a95a0a956019520694e0294a02946069420393e0893a03936039320092e0492a00926009220086a008660382e078220381e0381d038190381507812038110781014c5e14c5200b7e00b7d04b7500b721ab6a1ab6600a7604a7501a6e0da6a1aa6601a6206a5e02a5a02a5606a5205a4e08a4a08a4605a4200a3e00a3d0097a009760196e019620394d0794a03946039450393e079320392e0392d0392c03929039250792203921079200087e0087d0087c0087a008760787509874008720186e0786a13866018620685e0285a02856068520384e0384d6c03e0483a04836078320982e0782d0982c0782a058290582811826078259c0240782205821058200381e0781d06b5906b510096a009660395e0395d03955079520194e019420392e049220086d0086a00866078650986408856078550482a048260381e0781d11d6e00d6d00d6900d6500d6200d6100d600ac6d01c690ac6501c6102b6d06b6902b6506b6103a6d03a6904a6503a610096d04969009650096104959009511a94a049460386d0386903865038610085a0085604e7e00e7d1ad7d01d7904d7501d7102c7d04c7902c7506c7104b7e08b7d9a37c04b7904b7504b7205b7105b7014b4e14b4200a7e00a7d00a6e04a6900a6200a611aa5a04a560397e0397d0397c03979039750497203971079700096a009660195e019520393d0793a03936039350392e049220487e0787d9907c0487a04879048780487604875048740487205871058700086e0086d0086c0086a008660786509864008620185e0785a13856018520684e0284a02846068420383e0383d0482e0482a04826048220381e0781d01a3c01a34049640592c01a5d04a550096e0996a09966009620195e0195a01956019520694e0294a02946069420393e0893a03936039320192e0492a01926019220382e078220381d03819038150381118c5e18c521ab7a1ab7601b6e01b6d04b6501b6200a7e0da7a11a7600a7201a6604a6506a5e02a5a02a5606a5205a4e08a4a08a4605a4201a3e01a3d0797a039760196e019620394d0794a03946039450393e079320392d0792a0392907928039260392503924039210087e0787d0087c0787a158760787581074008720186e0186a01866018620685e0285a02856068520384e0384d6b03e0783d6a03c0483a048360783504834078320a82e0782d0a82c0782a05829058289702607825960240782205821058200381e0781d00d6e09d6a09d6600d6201c5d01c5901c5501c5102b5d06b5902b5506b5103a5d03a5904a5503a5118a3e18a320195d0495901955019510786a038660385d03859038550385100e7e11e7a04e7600e7204d6e01d6d02c6d04c6902c6506c6108b6d04b6904b6505b6118b4e18b421aa7a04a7601a6e01a6d01a5e04a5901a5201a510797a039760396e0396d0396c03969039650496203961079600195e019520393d0793a03936039350392e049220087e0787d0087c0787a158760787580074008720486e0786d9406c0486a04869048680486604865048640486205861058600185e0185d0185c0185a01856078550a854018520684e0284a02846068420383e0383d0482e0782d6902c0482a048260482504824048220381e0781d00b6e09b6a09b6600b6201b5e0ab5a0ab5601b5202b4e02b4a02b4602b4202a4e02a4204a3d03a3903a3503a310294a029460293d0293902935049310786a038660383d038390383503831038190381100c7e04c7a11c7600c7201c6e04c6a18c6601c6202c5e04c5d02b5e02b5204b4d05b4908b4504b4102a5a02a5902a5604a5102a4602a450797a039760196e019620394d0494a0394907948039460394503944039410393d0793a03936039350392e039290492203921079200087e0787d0087c0787a14876078757e074008720186e0786a10866018620285e0685d0685c0285a028560285502854028520484e0484d0484c0484a05849058480484607845920440484204841048400383e0383d0482e0482a04826048220381e0781d06c5a02c5602b4e02b4902b4205b4104a4d02a4a02a4602a450096e0996a09966009620195e0a95a0a956019520294e0294a02946029420393e0693a03936039320292e0492a02926029220786a038660185e018520783a038360382e038290782203821078200381d03819038150381106d6a02d6602c5e02c5902c5205c5106c5004b5d02b5a02b5602b5500a7e06a7a11a7600a7201a6e06a6a18a6601a6202a5e04a5d05a4e06a4a08a4605a4202a3e02a3d0797a039760196e019620394d0794a03946039450393e039390793203931079300392d0392903925039210087e0787d0087c0787a14876078757c074008720186e0786a10866018620285e0285a02856028520384e0384d6803e0483a04836078320682e0682d0682c0682a05829058280682607825900240682205821058200381e0781d05b5a08b5605a3e05a320096e0996a09966009620195e0a95a0a956019520694e0294a02946069420393e0393a03936039320392e0492a03926039220786a038660185e018520583a038360382e078220381e0381d038190381507812038110481000c7e00c7205c6a08c6608c5e05c5205b4e04b4d04b4505b4200a7e08a7a0ea7600a7201a6e08a6a0fa6601a6206a5e02a5a02a5606a5204a4604a4505a3e05a3d0797a039760196e019620394d0594a03946039450393e079320392e0392d0392c03929039250792203921079200087e0587d0087c0587a0e876058757a074008720186e0586a0f866018620685e0285a02856058520384e0384d0383e0483a048360583208826058258e0240381e0581d05c6a08c6606b4905b4104a4904a410796a039660195e019520394d0594a03946039450392e049220086e0586d0086c0586a0e8660586578064008620185e0585a0f856018520384e0384d0683e0283a06836058320482e0482a03826048220381e0581d00b6e09b6a09b6600b6201b5e0ab5a0ab5601b5206b4e02b4a02b4606b4203a3d03a3903a3503a310393d0493903935039310492e059220786a038660185e018520383e0383d0383c038390383507832038310582a038260381e0481200c7e0ec7a04c7600c7201c6e0fc6a04c6601c6204c5e02c5a04c5902c5802c5606c5204c518c45005b7a08b7608b5e05b5204b4e05b4d04a4e04a4d04a3e04a3905a3204a3105a300797a039760196e019620394e0394d0394c03949039450494203941079400393d0593a03936039350392e049220087e0587d0087c0587a0e8760587577074008720186e0586a0f866018620685e0285a02856058520484e0584d8b04c0383e0383d0482e0482a03826048220381e0581d00a6d00a6a00a6604a650096e0096d0096a009660796505964009620195e0a95a0a956019520694e0294a02946069420593e0093a00936009320992e0992d0081d03819008150081100d6f05d6e00d6d09c6f0ac6d01c6b01c6909c6709c6501c6301c6100c5f00c5d00c5b01c5900c5709c5500c5300c5102b6f02b6d09b6b06b6902b6702b6509b6306b6100b5f00b5d00b5b09b5900b5702b5500b5300b5101b4f14b4b02b4701b4300a6f00a6d03a6b03a6900a6700a6500a6300a6100a5f00a5d00a5b05a5900a5703a5500a5300a5101a4f05a4b0ea4701a430ea3f02a3b02a3705a330996f0496d0996b09969099670496509963891610095f0095d0095b09959009570995500953009510194f1594b15947019431493f0293b02937149330592f0e92b0e927059230086f0086d0386b03869008670086500863008610085f0085d0085b03859008570385500853008510184f0384b03847018430383f0283b02837038330382f0382b03827008230381f0381e0381b0381703813078120381c0781001d6901d6102c6d06c6a02c6602c6502b6e02b6d01b5e06b5a15b5601b5202b4e06b4d02a4905a4100a3d05a3900a3505a3102949069410493d8713904935069310384d028450083d0683a0383907838038360083500834038310381e078120381c0781000d6e09d6a08d6615d6215c6e01c6205c5e01c5d02b5d06b5902b5506b5101b4d02b4503a6a03a6601a5e01a5d01a4e05a4901a4201a4108a3e05a320495d08959049558515108929059210385e0385d0385c03859038550185201851018500382d038250381e0781209d6e04d6d04c5d01c5915c5501c5102b5d06b5902b5504b5100a5d05a5900a5504a510996a04969049660496104956049550085d0485a0385907858038560085500854038510381e0481204a6d09a6a09a6604a650496e0496d0195e1595a15956019520694e0294a02946069420593e0093a00936059320992e0992d0382e078220081d03819008150381115d6e01d6209a6a09a6601a5e01a5d04a5501a521596e0996a099661596201956049550694e0294a02946069420593e0893a08936059320192e0192d0382e078220381d03819038150381104d6e09d6a04d6615d6204c5e01c5d02b5d04b5902b5506b5108a5d04a5904a5505a510996a049660195e0195d0194e0494901942019410385e0385d0385c03859038550485203851078500381e04812 18 262143 7 127 11 2047 20 1048575
def cc_38_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xd5c075406d441b4e06c5fb6e565b881ac142a477e635d90d0221448820600c078301c0c06693563ed4b9ad2b064a018f1ed2f99c984c26000930a1b530572c1423429ce092280049 0x692404a7cbe2701997c09978099741997000a7c09a740092c06928009240092001a6c0aa640192c06928019240192000d6f01d6bbd56700d6300c6f02c6b02c6700c6301c5f02c5b02c5701c5300b6f1bb6b1bb6700b6301b5f1bb5b1bb5701b5302b4f02b4b02b4702b4300a6fbc26b04a6700a6301a5fbb25b04a5701a5302a4f02a4e02a4b02a4702a4302a4204a3f1ba3b1ba3a04a371ba361ba330096f0096e1b96b0996a1b9670996600963009620195f0195e1b95b0a95a1b9570a95601953019520294f0294e0294b0294a029470294602943029421b93f0593e1b93b0893a1b937089361b933059320692f0692e0692d0086f0386b03867008630185f0385b03857018530284f0284b02847028430383f0383b03837038330282f0382b038290382703823038210281f0281d0281b028190381703815028130281100d6f01d6bdc56700d6300c6f02c6b02c6700c6301c5f02c5b02c5701c5300b6f1bb6bda36700b6301b5f1bb5bd835701b5302b4f02b4b02b4702b4300a6fd626bd426700a6301a5fd225bd025701a5302a4f02a4b02a4702a431ba3fcf23bce2371ba330096f0396b03967009630195f0395b03957019530294f0394d0294b0294a0294702946029450393f0393b03937039330392f0392b03927039230086f0086e0686b0686a06867cd06600863008620185f0185e0685b0685a06857cc05601853018520284f0284e0384d0683fc103e0683b0683a06837bf03606833068320682fba02e0682b0482a068270482606823068220281f0281e0281d05a4c08a441682c07828168240782001e7900e7100d7e00d7d02d7500d7206d6a02d6600c7602c7501c6e06c6a18c6601c6200c5e00c5d02b5e02b5206b4d05b4908b4505b4104a4db824904a4506a410394d0394903945039410393e0393d03935079320087e0087a00876008720186e0786a10866018620285e0285a02856028520684e0684d0684c0684a078490784806846078451684406842068410684003836038351b82e0482a04826078220381e0781d00d6f01d6b0ed6700d6300c6f02c6b02c6700c6301c5f02c5b02c5701c5300b6f06b6b06b6700b6301b5f06b5b06b5701b5302b4f02b4e06b4d00a6f0ea6b0ea6700a6301a5f0fa5b0fa5701a5302a4f02a4b02a4702a4306a3f06a3b06a3706a330096f0396b03967009630195f0395b03957019530294f0294b02947029430393f0393d0393b0693a039370393603935029330392f0392b03927039230086f0786b07867008630185f0785b07857018530284f0684d0284b0284a028470284602845028430383f0383d0283b0283a02837028360283502834028330782f0782b07827078230381f0381e0781d00d6f01d6b14d6700d6300c6f00c6e02c6b02c6700c6300c6201c5f02c5b06c5a02c5702c5601c5300b6f05b6b06b6700b6301b5f06b5d05b5b06b5706b5501b5302b4f02b4e06b4d00a6f14a6b14a6700a6301a5f18a5b18a5701a5302a4f02a4b02a4902a4702a4306a4105a3f06a3b06a3705a330096f0396b03967009630195f0395b03957019530294f0294b02947029430393f0393d0293b0393703935039330392f0392b03927039230086f0786b07867008630185f0785b07857018530284f0284b0284a0284702846028430683706836078350782f0782b07827078230381f0381e0581d0ec5e14c5200b7e00b7d04b7500b7219b6a19b6600a7604a7501a6e0da6a19a6601a6206a5e02a5a02a5606a5205a4e08a4a08a4605a4200a3e00a3d0394e0394d03945079420392d0392903925039210087e0087a00876008720186e0786a13866018620685e0285a02856068520384603845ab03e0483a04836078320982e0782d0982c0782a07829078281182607825168240782207821078200381e0781d04e7e00e7d19d7d01d7904d7501d7102c7d04c7902c7506c7104b7e08b7d08b7c04b7904b7504b7205b7116b700eb4e14b4200a7e00a7d00a6e04a6900a6200a6119a5a04a560397d0397903975039710393e0393d03935079320487e0787d1687c0487a04879048780487604875048740487207871078700086e0086a00866008620185e0785a13856018520684e0284a028460684203836038350482e0482a04826048220381e0781d0792c0fc5e18c5219b7a19b7601b6e01b6d04b6501b6200a7e0da7a11a7600a7201a6604a6506a5e02a5a02a5606a5205a4e08a4a08a4605a4201a3e01a3d0394e0394d03945079420392d0392903925039210087e0787a15876008720186e0186a01866018620685e0285a02856068520384603845aa03e0483a04836078320a82e0782d0a82c0782a0782907828b202607825168240782207821078200381e0781d00e7e11e7a04e7600e7204d6e01d6d02c6d04c6902c6506c6108b6d04b6904b6505b610fb4e18b4219a7a04a7601a6e01a6d01a5e04a5901a5201a510396d0396903965039610393e0393d03935079320087e0787a15876008720486e0786d1686c0486a04869048680486604865048640486207861078600185e0185a01856018520684e0284a028460684203836038350482e0482a04826048220381e0781d00c7e04c7a11c7600c7201c6e04c6a18c6601c6202c5e04c5d02b5e02b5204b4d05b4908b4504b4102a5a02a5902a5604a5102a4602a450394d0394903945039410393e0393d039350793203929039210087e0787a14876008720186e0786a10866018620285e0285a02856028520484e0484d0484c0484a078490784804846078451684404842048410484003836038350482e0482a04826048220381e0781d06d6a02d6602c5e02c5902c5206c5106c5004b5d02b5a02b5602b5500a7e06a7a11a7600a7201a6e06a6a18a6601a6202a5e04a5d05a4e06a4a08a4605a4202a3e02a3d0394e0394d039450794203939039310392d0692a0392907928039260392503924039210087e0787a14876008720186e0786a10866018620285e0685d0685c0285a0285602855028540285203846038451b83e0483a04836078320682e0682d0682c0682a07829078280682607825168240682206821068200381e0781d00d6f07d6e00d6d09c6f0ac6d01c6b01c6909c6709c6501c6301c6100c5f00c5b00c5700c5302b6f02b6d09b6b06b6902b6702b6509b6306b6100b5f00b5b00b5700b5301b4f14b4b02b4701b4300a6f00a6d00a6b00a6903a6703a6500a6300a6100a5f00a5d00a5b00a5708a5500a5301a4f0ea4b08a4701a4308a3f02a3b02a370ea330996f0496d0996b099690996704965099630e9610095f0095b00957009530194f1594b15947019431493f0293b02937149330e92f0892b089270e9230086f0086d0386b03869008670086500863008610085f0085b038590085700853008510184f0384b03847018430383f0283b02837038330382f0382e0082b0382703823078220381f0381b038170381300d6f00d6e0ad6b09d6a0ad6709d6600d6300d6200c6f01c6b01c6700c6301c5f07c5e01c5d00b6f10b6b02b6700b6302b5f02b5d0ab5b06b5902b5702b550ab5306b5101b4f01b4b01b4701b4300a6f0ea6b08a6700a6301a5f01a5d01a5b01a5903a5703a5501a5301a5101a4f01a4d01a4b01a4708a4501a4308a3f02a3b02a370fa330096f1396b13967009630a95f0495d0a95b0a9590a957049550a9530f9510194f0194b01947019431093f0293b02937109330f92f0892b089270f9230086f0386b03867008630185f0185d0385b03859018570185501853018510184f0184b038490184701843018410383f0283b02837038330382f0182b03827038230381f0381b038170381300a7c09a740092c07928009240092001a6c0aa640192c07928019240192000d6f01d6b19d6700d6300c6f1bc6b02c6700c6301c5f18c5b02c5701c5300b6f0eb6b08b6700b6301b5f0fb5b08b5701b5308b4f02b4b02b4716b4300a6fab26b04a6700a6301a5faa25b04a5701a5304a4f02a4b02a471ba4304a3f08a3b08a3a04a3708a3603a330096f0096e1696b0996a169670996600963009620195f0195e1695b0a95a169570a95601953019521694f0694e0294b0294a029470294616943069420493f0493e0393b0393a039370393603933039320792f0792e0792d0086f0386b03867008630185f0385b03857018530384f0284b02847038430383f0383e0383b0383703833078320382f0382b038290382703823038210381f0381d0381b038190381703815038130381100d6f01d6b19d6700d6300c6fb746b02c6700c6301c5f18c5b02c5701c5300b6f0eb6b08b6700b6301b5f0fb5b08b5701b5308b4fb634e02b4b02b4716b43b534200a6fb426bb326700a6301a5fb125bb025701a53af24f02a4b02a47ae24316a3f08a3b08a3716a330096f0396b03967009630195f0395b03957019530394f0294b02947039430393f0393e0393d039370393503933079320392f0392b03927039230086f0086e0786b0786a07867ad06600863008620185f0185e0785b0785a07857ac05601853018520784f0684e0284b0284a028470284607843068420383703836038350782fa902e0782b0482a078270482607823078220381f0381e0781d01e7e00e7d00d7e00d7d00d6e01d6900d6200d6102c7d06c7902c7506c7108b7d05b7908b7505b7114b4e14b4204a7d0da7904a7519a710397e0397d0397c03979039750797203971079700096a009660195e019520393d0793a03936039350392e079220d87e0787d1987c0787a05879058780987607875098740787205871058700086e0086d0086c0086a008660786509864008620185e0185a01856018520684e0284a02846068420383e0383d7402e0482a04826078220381e0781d05a4c08a440087c098747303c048341782c05828a60240582001e7900e7100d7e00d7d02d7500d7206d6a02d6600c7602c7501c6e06c6a18c6601c6200c5e00c5d02b5e02b5206b4d05b4908b4505b4104a4da524904a4506a410097a009760196e019620394d0394903945039410393d0793a03936039350392e079220087e0087d0087c0087a008760787509874008720186e0786a10866018620285e0285a02856028520684e0684d0684c0684a05849058480684607845178440684205841058400383e0383d7202e0482a04826078220381e0781d00b6e00b6205b5a08b5600b4e00b4205a3d08a350096a009660195e019520694a039460393d0593a03936039350392e079220086e0086d0086c0086a008660386503864008620185e0585a0f856018520684e0284a06846058420383e0383d7102e0482a04826058220381e0581d08b4400a440793007928039240087c038747003c048341482c04828148240582005e7e00e7d0fd7d01d7908d7501d7108c7e02c7d02c7c06c7902c7508c7206c71a347000b7e00b7d00b6e05b6900b6200b6105b5a08b5608b4e05b4204a7d08a7904a75a227105a3d08a350397d0797a0397907978039760397503974009710096d0096a0096603965039640195e019520393d0593a03936039350392e079220887e0587d1487c0086e0086d0086c0086a008660386503864008620185e0585a0f856018520684e0284a02846058420383e0383d6f02e0482a04826058220381e0581d0392c079200087c850746e03c048341a82c048281a8240582000e7e0ee7a08e7600e7205d6e01d6d02c6d06c6902c6506c6101c5d02c5505b7a08b7601b6e01b6d01b5e05b5901b5201b5108b4e05b4204a6d08a6904a65a026108a3905a310797a039760396e0396d0396c03969039650196201961019600195e019520393d0593a03936039350392e079220087e0587d0087c0587a0e8760587584074008720886e0586d1a86c0185e0185a01856018520684e0284a02846058420383e0383d6d02e0482a04826058220381e0581d 18 262143 7 127 11 2047 20 1048575
def cc_38_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e8123706864f217047cd21f10473521ca066acf9a904621098506598f9640450d0923403fd20c7ef241bc8e04236048b8422e0088862200486042180083061dc6041eb0d660006b 0x887c068781b87406870be03c048341982c068281b8240682001e7e00e7d00d7e00d7d00d6e01d6900d6200d6102c7d02c7902c7502c71de37d0db790db7512b7104a7d0da7904a75dd2710397d0397903975039710394d0294a02946029450d87e0687d1987c0687a06879068780987606875098740687206871068700086e0086a00866008620185e0185a01856018520284e0384dcb03e0683a0e83606832bd02e0482a04826068220281e0281d1b82c068281b8240682011e7e00e7d10d7d01d790dd7501d7102c7e02c7d02c7c02c7902c7506c7202c7106c7000b7e00b7d00b6e11b6900b6200b6117b5a17b5604a7d11a7904a75db2710397d0397903975039710096d039650394d0294a02946029451187e0687d1b87c0687a06879068780887606875088740687206871068700086e0086d0086c0086a008660686509864008620185e0685a13856018520284e0384d0583e0683a08836058321b82e0482a04826068220281e0281d1b82c068281b8240682000e7e11e7a0de7600e7210d6e01d6d02c6d02c6902c6502c6101c5d02c5517b7a17b7601b6e01b6d01b5e10b5901b5201b5104a6d10a6904a65d92610396e0396d0396c03969039650796203961079600394d0294a02946029450087e0687a15876008721086e0686d1b86c0686a06869068680886606865088640686206861068600185e0185d0185c0185a01856068550a854018520284e0384d0583e0683a08836058321b82e0482a04826068220281e0281d0394c079401b84c06848088440684000b7e00b7d04b7500b7217b6a17b6600a7604a7501a6e0da6a10a6601a6202a5e02a5a02a5602a5212a4e11a4ad724611a4200a3e00a3d0395d0295a02956029550392d0392903925039210087e0087a00876008720186e0686a13866018620285e0385dc904e0684a0e84606842bc03e0483a04836068320982e0682d0982c0682a068290682811826068251b8240682206821068200281e0281d0886c068681b8640686004e7e00e7d10d7d01d7904d7501d7102c7e02c7d02c7c02c7902c7504c7202c7106c70d537d04b7904b7512b7100a7e00a7d00a6e04a6900a6200a6117a5a04a560397d0397903975039710394d0294a02946029450487e0687d1b87c0487a04879048780487604875048740487206871068700086e0086a00866008620185e0685a13856018520284e0384dc703e0683a0e836068320482e0482a04826048220281e0281d02c5806c501b84c06848088440684017b7a17b7601b6e01b6d04b6501b6200a7e0da7a11a7600a7201a6604a6502a5e02a5a02a5602a5212a4e10a4ad324610a4201a3e01a3d0395d0295a02956029550392d0392903925039210087e0687a15876008720186e0186a01866018620285e0385dc504e0684a0f84606842bb03e0483a04836068320a82e0682d0a82c0682a068290682810826068251b8240682206821068200281e0281d0885c068581b8540685000e7e11e7a04e7600e7204d6e01d6d02c6d02c6902c6502c61d136d04b6904b6512b6117a7a04a7601a6e01a6d01a5e04a5901a5201a510396e0396d0396c03969039650496203961079600394d0294a02946029450087e0687a15876008720486e0686d1b86c0486a04869048680486604865048640486206861068600185e0185a01856018520284e0384dc303e0683a0f836068320482e0482a04826048220281e0281d12b4e04b4d04b4512b4200a7e11a7a11a7600a7201a6e10a6a10a6601a6202a5e02a5a02a5602a5204a4604a4512a3e12a3d0395d0295a02956029550392d0392903925039210087e0687a1b876008720186e0686a1b866018620285e0385d0584e0684a08846058421b83e0683d1b83c0483a048360683504834068320882e0682d0882c0682a06829068281b826068251b8240682206821068200281e0281d00c7e11c7a04c7600c7201c6e10c6a04c6601c6202c5e02c5a02c5902c5802c5602c5204c5106c5004b4e1bb4d04a4e04a4d04a3e04a3912a3204a310395d0295a02956029550394e0394d0394c03949039450494203941079400087e0687a1b876008720186e0686a1b866018620285e0385d0484e0684d1b84c0484a04849048480484604845048440484206841068400583e0683a08836058320482e0682d1b82c0482a048260482504824048220281e0281d00d6f06d6e00d6d09c6f0ac6d01c6b01c6909c6709c6501c6301c6100c5f00c5b00c5700c5300b6f00b6d02b6b02b6900b6700b6500b6300b6100b5f00b5b02b5900b5700b5300b5101b4f02b4b02b4701b4309a6f08a6d09a6b05a6909a6708a6509a6305a6100a5f00a5d00a5b00a5709a5500a5301a4f15a4b15a4701a4302a3f02a3b02a3702a330996f0496d0996b09969099670496509963149610095f0095b00957009530194f1594b15947019430293f0293b02937029331b92f1b92b1b9271b9230086f0086d0286b02869008670086500863008610085f0085b038590085700853008510184f0384b03847018430283f0283b0283a0283702836008330382f0382b03827038230381f0381b038170381300d6f00d6e0ad6b09d6a0ad6709d6600d6300d6200c6f01c6b01c6700c6301c5f06c5e01c5d00b6f02b6b02b6700b6301b5f01b5d02b5b02b5901b5701b5501b5301b5101b4f01b4b02b4901b4701b4301b4100a6f13a6b13a6700a630aa5f08a5d0aa5b05a590aa5708a550aa5305a5101a4f01a4d01a4b01a470aa4501a4302a3f02a3b02a3702a330096f1396b13967009630a95f0495d0a95b0a9590a957049550a953189510194f0194b01947019430293f0293b02937029331b92f1b92b1b9271b9230086f0386b03867008630185f0185d0285b02859018570185501853018510184f0184b038490184701843018410283f0383d0283b0283702835018330382f0382b03827038230381f0381b038170381319a7c05a7809a7405a700383c0593c09938ca1340593002c7c06c70c827c04a7804a7405a7002b480593c0a938c613405930c426c04a6804a6405a600386c0786005a3e05a320096e0996a09966009620195e0a95a0a956019520294e0294a02946029420593e0493a04936059320592e0592d0381d03819038150381100d6f01d6bcb56700d6300c6f02c6b02c6700c6301c5f02c5b02c5701c5300b6f05b6b05b6700b6301b5f05b5b05b5701b5302b4f02b4e02b4b02b4702b4302b4200a6f00a6e05a6b05a6a05a6709a6600a6300a6201a5f01a5e05a5b05a5a05a570aa5601a5301a5202a4f02a4e02a4b02a4a02a4702a4602a4302a4205a3f05a3e05a3d0096fc916bc7167009630195fc515bc3157019530294f0294b02947029430593f0593b05937059330592f0492d0592bc2129059270492505923059210086f0386b03867008630185f0385b03857018530284f0284b02847028430283f0383b038390383703833038310282f0282d0282b02829038270382502823028210381f0381b038170381308a3a08a360096e0996a09966009620195e0a95a0a956019520294e0294a02946029420493e0693a06936049320892e0892d0381d03819038150381100d6f01d6b0ed6700d6300c6f02c6b02c6700c6301c5f02c5b02c5701c5300b6f00b6e08b6b09b6a08b6708b6600b6300b6201b5f01b5e08b5b0ab5a08b5708b5601b5301b5202b4f02b4e02b4b02b4a02b4702b4602b4302b4200a6f08a6b08a6700a6301a5f08a5b08a5701a5302a4f02a4e02a4b02a4702a4302a4206a3f06a3e06a3d0096f0e96b0e967009630195f0f95b0f957019530294f0294b02947029430893f0493d0893b08939089370493508933c01310892f0892b08927089230086f0386b03867008630185f0385b03857018530284f0284b02847028430383f0383d0283b02839028370283502833028310382f0382b038290282703823038210381f0381b0381703813 18 262143 7 127 11 2047 20 1048575
def cc_38_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa3b6726d9450a4e068a132074278929c24068901931e5bd214f4052e1d4807435d8fd20317bcc58030e10c3802fe20b3981f9ac7b061ea047a801d62871091b8186b060d3b40069 0x1ade00d6b006b380358c018de00c6b0063380318c038be14c5b0162b80714c016de00b6b005b3802d8c036bf0535b811ab806d4c2969e02b4b015a3852d0c014de00a6b0053500299c014cc00a6300d2fc0496c094ae01a530252780a92c0548e14a430251fc008ec0946eff233004b78025b8012d60096a004b3802598012c60096200caf806578292b60a95a0a4ab82a558032a6019520a4a781a538052960294a014a380a51829286069420a49f8164f8292760893a0a49b8224d8292660593203c9781e4b80f25a0086f0043580219c010c60185f01c2d80e15c030a60384f0142580a11c070860383f01c1f00e0ec0706e0383303c190020bc070560382901c1380e08c070420081f0040e80206c010320381701c0a80204c0102200d6f006b580359c01ac600c6f0063580319c018c601c5f0a62d80b15c038a600b6f005b5802d9c016c601b5f8c9adc5cd5c036a614b4f015a580ad1c2968600a6f0053580299c014c601a5f8b12dc5495c034a614a4f0152580a91c294871423f8991dc488de224660096f004b70025b4012ce03965004b1802588032be0395b03cad00e55c072ac0195301ca780a52c0529402947014a300e50c0727e0393e01c9d80e4dc072660793201c9780e4b8072560392701c9181e488010ce0086601c3280617c030bc0785b03c2d01e15e1c0ac0185300c2901e13c0d09c0284b0142500a11c0508c078430342101e0fe1007c0783b03c1d01e0de0c06c0783303c1901e0bdfc05c0782b0241501e09c0904c0782303c1100207c0103c0081d0073f0039c8018fc06c7a08e3b0031c8038dc01c6a00e33007188058bc06c5d015ad00ad64056ac06b51015a300ad140949a1ba490252281a9040f2f40397600cb70065b4072ca0196201ca680e5240728a0394101c9c80e4c4010fc0787a0a43b0021c8030cc038650142f00a168050ac028520342701a1340d0980684a03c2481e1200d08c078450942201a1080d0820684002c1f01e0e81106c05832738170120a80904c0782200c0f006075cc078048340d41601e0a035048078200073f0039c801afc00d7200eb50075980d8ba02c5a0162b00b154016fc06b7a08dbb002dc8036dc01b6d00db6006da8036cc06b65055b2006d88056bc06b5d015a700ad34054b206a510251ebec8e40946a06a3103cbd00e5d8032dc0196d01cb2806588072920394101c9e80e4e40726a039310043f01e1e8290ec0087200c3300e194050bc0285a0142b00a1480b09c0784a044230161080b07c0683d02c1e01a0e80f072078380341b01e0d43506805832034188160c1c805c0482a0241301e0880303c0181d0073f0039c8018fc04c7a08e3b0031c8038dc01c6a00e33007188058bc04c5d025a685ad241f68a04b410152d00a964054ac04a510152300a9140f2f40397600cb70065b4072ca0196201ca680e5240728a0394101c9480e484010fc0787a0a43b0021c8030cc038650142f00a168050ac0285202427012134090980484a03c2481e1200908c078450d42201210809082048400941f01e0e9d806c07832024170120a80904c0482200c0f00607401cfc00e7200eb5007598058b206c51025ae80ad68056ac02b550053f01a9e8234ec00a7200d370069b4034d801a6a00d3301a994154c801a620152f0129742d49c06a4a07d2301a9080547c02a3d03cbd00e5d8032dc0196d01cb2806588072720393101c9680e4a40724a039210043f01e1e8290ec0087200c3300e194050bc0285a0142b00a1482509c0784a7502301e109c607c0483a0241b01e0c80d05c0682d0341601a0a80f052078280341301e09435048068220341081a0800303c0181d0073f0039c8016fc04b7a08dbb002dc8036dc01b6a00db3006d880d6bc02b5a015ab012d482d69c04b4d07d250129240948c04a410251b0128d40f2f40397600cb70065b4072ca0196201c9e80e4e40726a039310043f01e1e9e40ec0087200c3300e1940d0bc0285a0142b01a1480b09c0784a044230161080907c0483d0241e0120e80f072078380241b01e0d43506804832024188120c00905c0482a024130120880303c0181d0073f0039c81f69c04b4d025a283ed08014fc0fa7a08d3b0029c8034dc01a6a00d330069880d4bc02a5a0152b01a9480948c04a450b51f03e8f40f2f40397600cb70065b4072ca0196201c9680e4a40724a039210043f01e1e8330ec0087200c3300e1940d0bc0285a0142b01a1480b09c0784a04423016109c407c0483a0241b01e0c81105c0782d0441601e0a80f0520782807c1301e094350480782203c1081e0800303c0181d006b7003588036ba06b5503cb500e598032bc0195d01caa806548010dc0786a0a433002188030ac0385502c2701e1281108c058420341f01a0e80d06c06832024170120a80904c0482200c0f00607401cfc00e720063f0471e8098ec00c7200e370071a8038cc01c620262f00b168098b202c580162b01b148098a2f5450025a703ed340949c04a4d0251f0128e41f46404a3103cbd00e5d8032dc0196d01cb28065880729c0394d01ca600e5240728a0494201ca081e500010fc0787a0cc3b0021c8030cc038650342f00a168050ac068520242701e134350980484a024248121200908c04845024220121080f0820784002c1f01e0e81106c05832024170120a80904c0482200c0f00607401cfc00e72025a683ed281f68c04b450053f0469e8234ec00a7200d370069a8034cc01a620352f00a968054ac06a52025270129341f47c0fa3d03cbd00e5d8032dc0196d01cb28065880725a0392901c9280e484010fc0787a7883b0021c8030cc038650342f00a168050ac0685202c2701e1281108c058427081f0120e80906c0783202c1701e0b40b0580782a03c1481e0a02d04c078250d4120160880f0420582000c0f00607401af813a7c0253c0269d0094e000a6c04d320035f0272f80597804cba0165c0012d809964006b781f5b801ada00c6f006370031b4018d800c6b0063480719c038ca00c6300631003184018be00c5e0062e80316c018ae01c5500629803148056de02b6d04db581ada4056ce02b6504db181ad84016be00b5b04dac802d5c016a600b5100da7806d2c0368e01b4304d378229b4134d605a6904d33822994134c605a610052f802974014b600a5704d2a80294c0349e01a4b00d2380690c2947e02a3b0151b8528cc132de0496d04cb58265a4132ce0496504cb184e584012be0095b04cac80255c012a60095100ca780652c0328e019430a49f80a4ec0526e14933790978664ac3324ef1123004378021b4030d60186900433802194010c6008610042f80216c070b200857004298021440309e0084b00c2380610c0707e0283b0141b80e0cc0705e0382b01c1380e08c0703e0381b01c0b80e04c354d41aa660952704a9080b47c05a32004b70265a8132cc0096200caf006568032ac01952034a700a5280528c0694202c9f0124e80926c0593202c970164b40f0d40386601c1680e0940703a0381901c0a80e04401ade01d6b00eb380358c018de12c6b0163380318c038be01c5b00e2b80714c016de05b6b02db3802d8c036be01b5b00dad006d5c036ac01b5302da780ad2c0568e05b43005378029b80b4d605a6a02d33826998014c600a6200d2f806978034b601a5a00d2b806958034a601a5202d2781a9380549602a4a0152380a9180b48605a4202d1f8168f80b47a0096f0d4b586a59c012c60195f00cad80655c032a61294f014a580a51c252860593f02c9d8164dc0b2660592f024968164adde252059270249281648c0b2420086f01c3581e1a8070ce038660043180617c030bc0185b00c2b80614c030a40384f0142580a11c070860183f01c1d80e0e40706e0383301c188060bc0305a0182b00c1480e09c0704a0182300c1080e07c070360381701c09812d31da69008b44025a000b1600d8a00196c054b23ac5300d29008944034a00228e81146c0096e04cb5026598012c40195e00cad006558032a40694e014a500a5180d2840493e03c9d01e4d8092640892e0449680e074070320381501c088035bc03ad601d67006b18031bc1d8d602c670063180717c038b601c5700e29802dbc016dc08b6b04db5022d9c116cc00b63005b1006d7c036bc01b5b00dad006d5c036ac01b5300da9022d3c0d69c02b4b015a500ad1c0568c08b43035a10029bc114d608a670053180697c034b601a5a00d2b806958034a608a4f0152580a91c1148607a3f03d1f01e8f4012de0e96b074b380258c032be0195b00cab80654dd829e0294b014a3ba850c1127e0493d0449d8224e41126e0493504499ba44c41125e0892b0449382248c010de0386b01c3380218c030be0185b00c2b80614c0709e0284b0142380e10c0707e0383d00c1d8060e40306e0183500c198060c40705e0382b01c1480609c070460382101c0f80e06c0702e03813034a604a520252880694002c9e0224d00b24801b6c055b23988e0094680594c044a20164f035270e513402c9800ad500d4b802a5400cb602a59005258069280149200a4800b49808a4402c9601e4a00b2480792002d26022910112580592803c9201648001ade01d6b00eb380358c018de17c6b0163380318c038be01c5b00e2b80714c016de1ab6b0d5b3802d8c036be01b5b00dab806d4dce69e02b4b015a3b90d0c014de1aa6b0253380298c034be01a5b00d2d00695c034ac01a530252780a92c0548ee32430251fb888ec0946ee1233004b78025b8352d60996a0d4b3826598012c60096200caf806578032b60195a00cab806558032a6019520d4a781a538052960294a014a380a51835286069420d49f8164f8352760893a0d49b8224d8352660593203c9781e4b80f25a0086f01c3581e1a8070ce038660043180617c030b60185700c2980e13c050960284701c2180e0fc070760383701c198060bc070560382901c1380e08c070420181f00c0e80606c030320381701c0a80604c0302200d6f006b70075ac03ace00d63006b10031bc2f8d602c670063180717c038b601c5700e29802dbc356d61ab67005b1806d7c036b601b5700da9bf0d3c0569602b477d1a18029bc354d61aa670053180697c034b601a5700d29be493c0549602a477c121bdc8fdec476f4237799198025bc072d60796a01cb380e598012c60195f00caf006574032ae0395500ca98065480729e0294b014a380e50c0727e0393b01c9b80e4cc0725e0392b01c9380e48c010de0086e03c3581e1a80f0cef006600431802188030ae0185601c2a81e13c0d09c0284b0142500a11c0508c078430342101e0fddc07c0783b03c1d01e0ddd006c0783303c1901e0bdc005c0782b0241501e09c0904c0782303c1100607c0303c0181d 18 262143 7 127 11 2047 21 2097151
def cc_38_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xacbc694bc98996395281b95e1ca77621b7cc64b296dca5272125c83ff30dbc836610d686285aca10027c109f00270189018167b449a0043c80e84038040e0002820070600c200006 0x1ade00d6e056b58275a815ace09d66006b1803588018de00c6e00e3580719c018c600c6200e2f817178038ba00b6f085b580ad9c016c602b5f015ae82ad6c0d6b202b57015aa82ad4c0d6a201b4f00da6806d2c0368e02b4500da18029bc0b4d60fa670053180697c034ba04a5b0252c80695c034aa01a5300d2880693c0349605a4900d2380690c034820fa3f0151d80a8dc0b4660096f09cb581259c012c60195f00cae82a56c112b20195700caa80654c032a20194f00ca582a5240328e0194300ca08124fc0527602937084998124bc1f2560492700c918021bc270d6038670043180e17c070ba0a85b03c2c80e15c070aa0a85303c2880613c0309a0184b00c2380e114030860383f0141d80a0dc210660382f07c1580e09c0b0460381f0240d80e05c2e02600b7e075bd012dd8016e401b6e07db5012d98036c404b5e015ad00ad58256a404b4e025a6812d300968c04b45025a20029f8114f40ea76005390069b8114d40fa6600d3101a978054b402a56035290129180948a04a44004bf0165e81d2ec0097200cb70165a81f2cc01962094af00a568052ac05952024a7012534092980383d0241c80e0d42d0620382d03c1480e0940f0420381d0b40c80e0540b02200d6f00eb583b59c01ac600c6f0763580b19c018c601c5f07e2d80b15c038a600b6f02db5822d9c016c601b5f02dad822d5c036a608b4f015a580ad1c0b68600a6f0253581299c014c601a5f0252d81295c034a604a4f0152580a91c0948604a3f0251f0128f40946e04a35025198168c8012de0096e044b58225a8112ce09966004b1802588032be0195e044ad822568112ae0a95600ca98065481129e0694e014a580a5280528e02946044a181a5080926e049360249a8124bc0925c0592d0043783a1ac070ce0086300c2f83e16c070ae0185301c2780a12c0508e1b84301c1f8220ec0706e0583301c178120ac0704e0482301c0f80e074110360781901c0b80e0541102607811006b78075ac1dace00d630063783b1ac058ce00c6300e2f83f16c058ae01c53005b7816dac0b6ce00b6300daf816d6c0b6ae01b5302da780ad2c0568e05b43005378229ac114ce00a6300d2f82296c114ae01a530452780a92c0548e08a430251b8128d80946a0096f02cb581659c012c60195f02cad81655c032a60594f014a580a51c0b2860493f0249f0124f40924e0492600492802490010de0e86b01c3380218c030be0f85b01c2b80614c0709e0284b0142384a10c0707e0583b01c1b8160cc0705e0882b01c1382208c0703e0581b01c0b81604c01ade01d6ba5ab380358c018df4846b0163380318c038bf4545b0162b80714c016de05b6ba11b3802d8c036be05b5b9f9ab806d4c2569e02b4b015a3816d0c014df3926b0253380298c034bf3225b0252b80694c0949e02a4b01523cb090c0947e04a3d8e91dc6c8e80946f2a2360251a8025bc012dc0596b948b549859e482cc00963004b100657c032bc0595b918ad47c55e3c2ac0195300ca904a53c0d29c0294b014a500a51c0528c05943034a10124fc0927c0493d8e897c704ba3625a0086f8883580e19c010c60185f7982d80e15c030a60384f0142580a11c370860383f0b41d80e0dc0b0660382f0241580e09c2c0460381f01c0e85a06c0f0320381701c0a81604c0f02200c7a0063b0071b8038da0ec6500e31002df8016f400b76005b9006d981d6ca06b5e015ad00ad580d6a401b4e00da68128f43347204a3509d188025f8012fa03975004b90065a8032cc0295a014ab00e5380b2840393e01c9e80e4f0072720393502c9900e4c40f2600392e03c910021d8070ea0186e00c35006198030c40685e0142d00a1580d0a40584e03c250221180b0840583e03c1e8160f00f0740783903c1c03e0d80f06a0f83402c1901e0c40b0610502e024150120980f0440081e0040e80e4b00f2410403c0241a0520b00f0501482403c100039f801cf400e760073903b5b803ada02c6d0363480b1940d8c201c5d0162a802de8016ec01b6e00db6806d781d6b201b5200da88129b41d4d204a658c1308025f8012fa03975004b900e5b8072da0396c01cb480e5940f2c40396103cb0006568032ac0294a014a300e4f80f2640392e03c910021d8070ea0e86e03c368521b00f0d40786903c340221980f0ca0886403c3101e1840f0c00185e00c2d006158030a40684e0142500a1180d0840583e03c1d0220d80b0650202e024150120980f0440081e0040e802de8016ec01b6e00db6812d94036c400a7e0053d0029d8014e401a660253281a978054b402a560352905a9381d4940ea4609d210068f80347a0097e004be80e5d4012e40196a00cb300a568052ac0394e03ca100e4f80f2640392e01c9680e4b0072520392503c9100e4840f2400087601c3a8061b8030d40186600c3101a178050b402856034294301380f0940f84603c214040f8090740483603c1902a0b80f05a0a82c03c1501e0a40f0501382603c128520900f0440782103c100020780103a00e7e0073d0039d801ce404d6e00eb680b1b4098d202c650363083adb4096d204b650b5b08029e8014ec01a6e00d36806978094b201a5200d288025f8012fa03975004b900e5b8072da0396c01cb480e594092c40396103cb0006568032ac0294a014a300e4f80f2640392e024910021d8070ea0486e03c368521b0090d40486902434012198090ca048640243101e1840f0c00185e00c2d006158030a40684e0142500a1180d0850a03e03c1d03e0d80f0640482e02415012098090440081e0040e802df8016f400b76005b9006db8096d413b6600db101ad78056b402b56025a905ad380969a0ea4a025248129180948204a360251a8025f8012fa03975004b901e5a8072cc0295a014ab00e5380b2840393d0249d00e4e40f2700393601c9a80e4d0072620392e024910021d8070ea0186e03c35440198030c40685e0142d00a1580d0a40584e03c250221180b0840483e0241e8120f0090740783903c1c0120d80f06a14834024190120c4090600482e02415012098090440081e0040e83ad380969a04b45075a10029f8014f400a76005390069b81d4d413a6600d3101a978054b402a56035290129180948a16a3e0751e8025f8012fa03975004b901e5a8072cc0295a014ab00e5380f2840393e03c9900e4b40f2540392903c9400e4980724a0392401c908021d8070ea0186e03c35066198030c40685e0142d00a1580d0a40584e03c250221180b0850003e0241d0120d80f0640882e03c168220b00f0540782903c1403a0980f04a1482403c1101e0840f0400081e0040e8031f8018f400c76006390071b8278d404c6600e31013178058b404c590162c00b1580d8a404c510a628012d381d69a04a4e025268128f8094720ea32025188025f8012fa03975004b901e5a8072cc0295a014ab00e5380729a0394c01ca480e514092840394103ca000e4f80f2640392e024910021d8070ea0186e03c35066198030c40685e0142d00a1580d0a40484e03c268521300909404849024240121180908a048440242101e1040f0800583e03c1d0220d80b0640482e02415012098090440081e0040e812d341d6940eb46025a28029f8014f400a76005390069b8274d413a6600d3101a978054b402a56035290129380949a0ea3e0751e8025f8012fa03975004b901e5a8072cc0295a014ab00e5380b2840393e03c9900e4b80725a0392c01c9480e4940b2440392103c900021d8070ea0186e03c3543c198030c40685e0142d00a1580d0a40584e03c250221180b084ff03e0241d0120d80f0640582e03c168160b00f0540782903c1405a0980f04a1482402c1101e0840b0400081e0040e8569b0094d00aa64025300565b00b2d00a96402cb0006570152a800d6f006b70035ac01ad400d67006b300358c01ac400c6f006358031a8018ce00c660063180717c0f8bc01c5d005b7802dac016ce00b63015af80ad74156b606b59015ab80ad54156a606b5100da7806d2c0368e01b43005378029ac014ce00a630552f822974154b605a590552b822954154a605a5100d2780692c0348e01a430851f80a8ec0546e10a33004b78025ac012ce00963054af812574152b60a959054ab812554152a61595100ca780652c0328e019430849f80a4ec0526e10933880978664ac3324f0f123004378021ac010ce0086300c2f806174010b6008590042b802154010a60085100c2780612c070920084700c218061040707e0283b0141b80e0cc0705e0382b01c1380e08c0703e0381b01c0b80e04c0b2780a9388689a0164c2164d804a6802532016980070d80786002d1f0168c8012dc0096a004b3002588032bc0a95a054ab0065480d29c0294a014a301a5080b27c0493a0249b0164c80b25c0592d01c0e80e0640702a03811006b78035ac01ace00d63006378031ac018ce00c6300e2f84b16c058ae01c53005b7802dac016d400b67005b3002d8c036be05b5b02dab806d4c0b69e02b4b015a3816d0c014de00a6e005358029a8014ce00a6600531802988034be01a5e02d2d8169680b4ae0aa5600d298069480b49e06a4e0152580a9280548e02a4602d218169080b47e05a3e02d1e8025bc012d600967004b180657e182b70a15700ca984a53c0529602947094a18164fc0b2760593702c998164bc0925a0592b8489481649c0924a0592302c908021bc010d6008670043180617c070b60385700c2980e13c050960284701c218020fc070760383901c1b80e0cc070620082f004168020ac010520382701c1280208c010420381f01c0f00e06c0702e0381303c090029b8014c40fa5a07d2b0529382948408a3a0451b0025b8012d400966004b1006578152b40a95600ca901a5380529402946034a10124f80f27407936024990224b81125a0383e03c1900e074070320381501c088035bc01ad600d67006b18031bc018d600c670063180717c1f8b602c5700e29802dbc016dc00b6b005b5002d9c016cc00b63005b1006d7c036bc08b5b055ad022d5c116ac01b5300da9022d3c0d69c02b4b015a500ad1c0568c08b43035a10029bc014d600a6a00533802998014c601a5f0452d82295c034a608a4f0152580a91c1148607a3f03d1f01e8f4012de0096b004b380258c032be0f95b07cab80654c2929e0294b014a385250c1127e0493d0449d8224e41126e0493504499c1c4c41125e0892b0449382248c010de0086d0043580219c070ca0086300c2f80e16c070ae0185301c2780a12c0508e0384301c1f80e0f80707a0083b0041c8020dc0106a00833004190020c4010600382f01c1700e0ac070520082701c1181e088070420381f01c0d80e05c070260593c07c9c03e4d00b2600792402536410982062d808968044b2052580070d80786000d3602a990032580792800c920064800b49808a4402c9601e4a00b2480792003c0c00e0500b49808a44044960164a00f24805920 18 262143 7 127 11 2047 21 2097151
def cc_38_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xee83f681baf0bd780e8476b127510fa507d10367e173f01988eba24dd002e30b6e07b4c4d8642749f1c3c76af2f385720eb6064b9f24c20b5e22a61134388e183e12003e 0x4a3407cb60025a0012c80096000cae02a5500968808a4404cba0025101325800920005a2016930132e80892c0049003e968094ac04a4e989210128f40146a0096a004b30224fa7627a0492e044968220f81106400b7e005be812dd4016e53836a025b3012d7a606a404b4d075a5012d180968a04b440053b0129d4034dc0da6a9f1330069880d4bc02a5a0152b01a9480b49d3d24d02d260229281148d3c2459d1220029080147c00a3d004bf0025f4012f80097a004bb49c5d4132e80097200cb704e5a8272cc01962034af00a568052ac06952024a70125340927c0e93d04c970224b4112580092a004948024a00124c0092500492002488012420092001c1681e0a40704a0782101c0e81e0640702a07811075a203e9100146809974054b20064d00124804a34074be0065e0032e801970004b60265900968808a44054b2002510152580192000da2016930152c80892c00c90022d24116820ea6a025330128f40346a0195a00cab0224fa6827a0492e044968120a4320433837a025bb006db8036da04b6500db1012d341f69404b46025a2812d10014fc0da7a9b93b0029c8034cc04a650352f00a968054ac06a5202d274d89340b49808a4a045234d49166648801a4200d1f0068f4012fc1597a0acbb0025c8032dc0196d00cb60065a8032cd21165054b20065880d2bc0295a014ab01a5480929c0494d0249f03e4f41525c0892d044960064a8032520192800c93006494032480192200c90806480090721803101c1681e0a40704a0782101c0e81e0640702a07811989a203a9100146800934014920128d01d2f802978014ba00a5c0012d80996400d30006940094680f96c014b400a590052c00195c054aa00ad24096820ea6a025330128f40546a0e96a074b300a538052840893e0949e8124b81125a048290dc1081b5a805acc02c5902e28cc0de8096ec01b6e00db1012d74056b402b56015aa812d342569404b46025a2812d10014fc06a7a9793b0029c8034dc06a6a97133006988054bc04a5d02d2701a9340b49806a4a0452301a9165a48802a420151f00a8f4012fc1297a928bb0025c8032dc1096a084b3006588052bc0695d034ae00a568052ac02955014aa00a5480929c0494d0249f04a4f40d25c0692d0349600a4a805252029280149300a49405248029220149080a480090721b83101c1681e0a40704a0682101c0e81e0640702a078110062f80716c1d8ae00c53005af83ad6c056ae00b5300da783ed2c0568e01b430052f83a96c1d4ae00a5300d2783e92c1f48e01a430951f80a8ec0546e12a33004af81656c0b2ae0095300ca781652c0b28e0194302c9f80a4ec0526e05933024978124ac0924e049230042f83a16c070ae0085300c2783e12c0708e0184301c1f80a0ec0506e1283301c1785a0ac0704e1682301c0f81606c0702e05813006b78075ac1dace00d630063783b1ac058ce00c6300e2f83f16c058ae01c53005b7812dac096ce00b6300daf812d6c096ae01b53025a780ad2c0969202b47025a1812d04014de05a6b02d3501699c114cc00a6300d2f81696c0b4b405a570452b00694c0b49e08a4e0152580a91c0b48605a420251f8128f80b47a0096f02cb581659c012c60195f02cad81655c032a60594f014a580a51c0b2860493f0249f0164f6562780492f024970124b4010de0e86b01c3380218c030be0f85b01c2b80614c0709e0284b0142384a10c0707e0483e0241d80e0dc090660483201c178160ac110520382702c118160840703e0581b01c0b81604c01ade00d6b006b380358c018de00c6b0063380318c038be12c5b0162b80714c016de00b6b005b3802d8c036be05b5b02dab806d4c0b69e02b4b015a3816d0c014de00a6b0053380298c034be15a5b0252b80694c0949e02a4b0152384a90c0947e05a3b0251b8028cc012ce0096602cb280657c032bc0595d00cae01656c0b2b405957054ab0165541b2a80195300ca901653c0d29c0294b014a500a51c0528c0594302ca10164fc0b27c0593d02c9783a4b80b25a0086f0043580219c010c60185f08c2d80e15c030a60384f0142580a11c230860383f02c1d80e0dc0b0660382f0241580e09c230460381f01c0e81606c0f0320381701c0a81604c0b02201e74004b60065a0012c80096000cae02a5500968800a7c02d260025f0012500092002f3f0039f650afa01d7906eba8075c403ad200d610163e81b1e4058ea06c710063680b194016fa04b79005ba802dc40b6d200b610053e8229e4014ea00a71939348029840947a05a3a02d1b0128d4012fc0097d004be0025b8012d40596902cb4002588012c20096000caf01656a402ac01952094a700a5280528c059420249f0124f41d25c0592d01c3e81e1e4070ea078710043680e1940703a1681901c0a8160442f2f80697804cba01a5c0012d80996402c9e03a4d001ade05d6e006b68271bc158da01c6b00e3482719c138ca01c6300e3080317c018b601c590062b80314c018a202b6f015b6826dac0d6d202b67015b2826d8c0d6c200b5f005ae802d6c016ae02b55005a9806d3c2b69602b4700da18029bc014da04a6b0253480299c014ca00a630053080297c014b605a590052b80294c014a201a4f02d2583a91c034860ea3f0151d80a8dc0b4660096f004b68265ac112d200967004b280258c012c20095f004ad826564012ae00953004a880653c2b2960494700ca18124fc0527602937928998124bc1d256049270049180e1bc070da0986b03c3480e19c070ca0986303c3080217c010ba0085b0042b80e154010a60184f08c2580e11c030860383f0141d80a0dc230660382f0741580e09c0b0460381f0240d80e05c2302600d6f00eb580759c01ac600c6f0863580b19c018c601c5f00e2d80715c038a600b6f02db5816d9c016c601b5f00dad806d5c036a605b4f015a580ad1c0b68600a6f09d3581299c014c601a5f00d2d80695c034a604a4f0152580a91c2148604a3f02d1d8128dc034660096f004b70165b4012d80596b02cb501659c132cc0596506cb200258c012c40195700cab0165540b29e0694e014a580a5280528e0294602ca18165080b27e0593e02c9e8164bc1f25c0592d0043784e1ac070ce0086300c2f80616c030ae0185301c2780a12c0508e1084301c1f8160ec0706e0583301c178120ac0704e1682301c0f80e0740b0360781901c0b80e0540b02605811006b20025f0132e80195c004ac002550012a004b4400536016930032d80192800c900035f003af000d74006b80275a001ac00ac7c00e3800318001cfd2267a06f3b0039c801afc00d7202eb70075b4058da06c690163281b184038ba02c5500db6812da4036ca01b6102dac806d44034da08a6900d32806986424b201a510251e8168e80b46c04a35004bf0165ea402ec0097200cb70065b4032d80195e00cad0165640b2b00195200ca88065402529c0294a014a30165080927c0493d07c970164b4070da0786901c3281e184030ba0385501c0e85a0640702a05811 17 131071 7 127 11 2047 21 2097151
def cc_38_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xc10f2d1e5b3622afbc9f59659488cd31fced719b5a83c6a00196a3610955f4a540794e044e8a11c3c397b4c5c03081cbf0627d009c062641875481a264599e0eaf82b9e07c64003e 0x6bf0035c80dad402d660063f01b1e81d8ec00c7200e3701b1a81f8cc01c620162f01b1740d6ba02b55025a680ad240568a02b410152c81a9440549a02a49015228169041147c04a3d0251a8228c8012fc0897a074bb0025c8032dc0896a07cb3006588052b402959014ac00a558052a406951034a800a5180528a029440249b0124d42525c0892d01c2681e1240708a0684101c0ed700640702a08811006b78075ac33ace00d630063784b1ac058ce00c6300e2f84b16c058ae01c53005b7816dac0b6ce00b6300daf816d6c0b6ae01b5302da780ad2c0568e05b43005378129ac094ce00a6300d2f81296c094ae01a530252780a92c0548e04a430251f8128f40947605a3a0251b8128d80946a0096f004b70165ac0b2d40596704cb300258c012c40195f00caf01656c0b2b405957054ab00654c032a40594f034a700a52c0529402947014a301650c0b2840493f0249f0124f40925e0492e02c968021bc2d0d6038670043180617c2d0b60385700c2980e13c05096028470942180e0fc0b0760383702c1980e0bc09056038270241180e07c0703a0581b03c0c80e05c0702a0581302c0881e520072880685c0142a00e130050900284401420022d380969a04b45045a10029f8114f40ea76005390069b8114d40fa6600d31570978054b402a56045290129180948a16a3e0451e81e5e8072ec0196e00cb101e5280728c0393e03c9900e4b80725a0392c01c9281e48807242079200043f01e1e81d0ec0087200c3701e1a81f0cc018620342f00a168050ac0685201c270121280708c0384201c1f00e0e80706c0583201c1300e094070480381e03c0e8035bc03ad619d67006b18031befa8d602c670063180717ef68b602c5700e29802dbc1d6d608b67005b1806d7c1f6b608b5700da9822d3c0569602b47bb9a18029bee84d604a670053180697ee24b604a5700d2981293c0549602a47b51218128fed247c04a3d0251b8128d63a4671b232004b78025b8112d76516a074b3d88598012c60096200caf806578112b76015a07cabd7c558032a601952af0a781a538052960294a014a380a51811286069420249b8124d80926b1d12fae89746c4b4010df1306b01c3380218c030bef605b01c2b80614c0709e0284b01423b3c10c0707e0883b01c1ba340cc0705e0482b01c1386808c0703e0381dad80d81e0640702e038150440981e04403cf200e71006bf0035f405aea00d72036b500b598018ec02c7500e3701b1a8338cc01c620062f003174016fc00b7a005bb002dc8036dc10b6a025b3006d88056bc02b5a015ac80ad60056ac02b52025a881ad400969c04b4d025a601ad280969217b48025a3012d140968806b42025a081ad000d49a05a49045228169040947c0ea3d024a68125240928a049410249f0124f40925c04929074910124840709a0784901c2281a1040907c0383d01c1e0120e40706a0483203c18d400c00daf402d7600eb70075b405aca01d620063f01b1e8338ec00c7200e3300b194038bc01c5d005bf056de8096ec00b7200db7006da8036cc01b62015af00ad68056b202b58015ab00ad48096a206b50025a7012d340969806b4a025a4862d200968c04b45025a201ad080968206b400152c81a9440d49a05a49045228169040947c0fa3d014ac8125440929a04949024a28125040927c0493d024970124a41f2440492101c2e80a1540709a0784901c2281a1040907c0383d01c1e0120e40706a0483203c188620c001ade00d6b00eb480359c01ac600d61006378031ac018ce00c6300e2f85716c058ae01c53005b7802db4016d600b67045b2802d8c036be0eb5b045ab806d4c1169e02b4b015a383ad0c014ce00a660253280697c034bc09a5b04d2d02695c154ac01a5300d2902693c0d49c02a4b0152500a91c0548c09a43035210028fc0147c08a3b0451d0028dc0146c00a33005190025bc012da0096b004b3812594012c60195f024ad81255c032a60494f014a580a51c092860493f0249d8024dc092660492f024968024ac01252009270049280248c012420086f0043580219c010c60185f08c2d80e15c030a60384f0142580a11c230860383f0441d80e0dc1d0660382f01c168260ac0f0520382701c1282608c0f0420381f0240d80e05c0902600d6f006b70075ac03ace00d63006b10031bc218d602c670063180717c038b601c5700e29802dbc1d6d608b67005b1806d7c036ba01b5b00dab822d54036a608b4f015a580ad1c1f68600a6f0053702a9ac134d40aa6704d3300298c014c401a5700d2b0129541549e06a4e0152580a9280548e02a460552181a9080347e01a3e0451d8228e80346e01a3600d198068c8012de0496b024b380258c032be0195d00cad80655c092aa01953024a780a52c0528e049430249f8124ec0326e04933024978124b4032560192900c9380649403246019210043784e1ac070ce0086300c2f80616c030ae0185301c2780a12c0508e1084301c1f8220ec0706e0f83301c1780e0b4150560782901c1380e094150460782101c0f81206c0702e048130062f80716c338ae00c53005af83ad6c116ae00b5300da783ed2c1168e01b430052f81a96c0d4ae00a5300d2781a92c0d48e01a430151f81a8ec0d46e06a33004af81256c092ae0095300ca781252c0928e019430249f8124ec0926e049330249780a4ac0924e049230042f85216c070ae0085300c27bd412c0708e0184301c1f8220ec0706e8c03301c1781a0ac0704e0682301c0f81206c0702e04813005b703ada8096cc00b6200daf02ad68096ad54352015a700ad280569202b48015a300ad080968206b400251f0168f405292049410249f0124f40925c0492902c910124840b2400483e01c1e80e0f009072038350241901e0c69e06000c6e0063101b168058ac05b4d015a28029b8134d409a6600531006978154b40aa5600d2900a9380549402a490152400a9180548406a410151f00a8e80546c02a32014a48125040927c05932014968124a40524a0292101c1681e0a40704a07821006bf0035c80dad402d660063f03b1e8098ec00c7200e3703f1a8098cc01c620162f00b168058b202c580162b00b148098a206c5002db5022d980b6ba02b5a015ab00ad540969c05b4d0053f0169e81d4ec00a7200d370169b4034d805a6a07d33016996a64c801a620152f0169740949c05a4da912600a8f80547a02959024a88125380929a0493e0249c8164c80926205930024968124a40524a049210242700e134070980484901c228121080f0834e0400441c8160c40705a0782901c1281608403ad200d61006370031b4058ca00c620362d00b158016cc02b6500daf01ad68316ac01b52005a7002d340d47a05a390451a8168c40927a049390249a8124c4010da078650341e81e0e40f06a068310149c8124c40925204921006370031880d8b402c5602dad022d580b69a02b4a015a300ad14014dc05a6a07533002988034bc05a5d00d2e0169681f4ac05a55a792a0069480549c05a4d0151f00a8f405292049410249c8124c40925a04929014928124840f0720583101c1681e0a40f04a058210062f80716c338ae00c53005afd40d6c056ae00b5300da7862d2c0568e01b430052f83a96c114ae00a5300d2783e92c1148e01a430451f80a8ec0546f4e233004af81256c092ae0095300ca781252c0928e019430249f80a4ec0526e04933024978124ac0924e049230042f81e16c0f0ae0085300c2781e12c0f08e0184303c1f80a0ec0506e0783301c1781e0ac0f04e0782301c0f81206c0902e04813006b78075ac33ace00d6300637d651ac058ce00c6300e2fd6116c058ae01c53005b7802db8096d75736a025b3812d98016c600b6200daf806d78096b75635a025ab812d58036a601b52025a7812d380569602b4a025a480ad200568e02b46025a181ad0809683553400053783a9ac114ce00a6300d2f83e96c114ae01a530452780a92c0548f512430251f8128fa3847a0096f024b581259c012c60195f024ad81255c032a60494f014a580a51c092860493f0249f0124f40925e0492e024958124a4092472a122024908021be240d6038670043180617de80b60385700c2980e13c05096028476702180e0fc0907c0383d01c1e0120ec090720383701c1a8120cc0906407831a681800e0bc11056038274501180e07c0903603817024098079f801cfa00d7e006be8035b803ad200d62006b080b1f40d8f202c7503638822df40b6f208b7502db88369f8094fa04a7c06d3c8129d41b4e419a710cd380128f41d4740ea360251a8365f8332fa1997c04cbd0165e40b2f00997606cba8265d01b2e40597102cb80025b8012d400966004b1006578032b40195600ca901a5380529402946034a10124f80927a0e92e0749680e1f40f0f20387503c3880e0740f0320381503c088079e02b2d805968054b2016580032b80a95402d2602291011258059280349201648003cf200e71006bf0035f405aea00d72036b500b598018ec02c7500e3701b1aa948cc01c620062f0031740d69a05b49045a2816d040949b492490252281a9040947a0ea3a0751b0128d4012fc0097a004bb0025c8032dc1096a084b3006588052bc0295a014ab00a5480d29c0694d034a601a5280b29205948034a304a5142f2880694202ca08165000927c0493d0749703a4b40709a0784901c2281a1040703a0781901c0a81e044272f80597804cba0165c0012d80996402d260229101125805928034920164800daf402d7600eb70075b405aca01d620063f01b1ea8e8ec00c7200e3300b194038bc01c5d015ac816d440d69a05b49045a2816d04054b206a5102526d189240948a06a410251e83e8e81f46c04a35004bf04a5e82b2ec0097200cb70065a8032cc01962014af00a568052b202958014ab00a5480b2a206950034a701a5340d2980694a02ca48165200d28c129450c4a201a5080b282059400249f0124f41f25c0f92d01c2e80a1540709a0784901c2281a1040703a0781901c0a81e0440947a05a3a02d1b0128d4114680096e004b5002598012c40195e02cad03e558032a40694e014a501a5180b2840493e0249e8224b80b25a0381d03c0c80e0540b02200d6d006b480359401ac20ac6d00e3482b194038c202b6d035b480ad940d6c200a6d00534802994014c205a59005288025b4012d204965004b08164a80b24c0386d03c3480e1940f0c20085d01c2a8179f801cfa0fd7d00ebc8235d403ae208c7e0163e80b1f00d8f202c750463901b1c6888e000b7e005be802db80b6d200b62005b0816d68116ac08b4e02da10129f4114f204a75005388128f40b47405a360251a8228d0112fc0597da18be0025b8012d400966004b10065780b2b40f95600ca901a538052940294602ca10124f80927a0892e02c9680e1f40f0f20387503c388021b4070ca0381d03c0c80e0540b02200d6e04eb502759801ac401c5d00e2c807154038a202b5d035ac80ad540d6a201b4d015a2806974034b201a5500d28816924034820195d00cac812554032a20592a02c9300e1740f0b20385503c288128f40b47405a360251a8228d0012dc0596a074b3002588032bc0195a00cab0065480d29c0294a014a30165080927c0493d044970164b40703a0781903c0a81604401cfc0ee7a0473b0039c80badc01d6d0163681b1a4058ca06c6100e2e80b1540b6f408b7600db7006db4036bc05b5900da9006d44094da08a69025328069840947a05a3a02d1b0128d4114680097e02cbd03a5d8012e40896e02cb6d045b0032bc0195a00cab0065480d29c0294a014a30165080927c0493d044970164b4110dc0386d01c3601e1a4070ca0886203c30d00180110720583101c0e81e0640702a05811 18 262143 7 127 11 2047 21 2097151
def cc_38_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d61a15c084621edc87b601dda07289da6c769211a0885ef2979845d62150ca53c0d4c0652e05478851e01418c46f30f2d23c804ed0a37878ade12b600aa861d5ac661e0d784006b 0x594c044a201a4b00b25005924034900079e401ce200d7e006be80b5d401ae406d6a016b30031d8058ea01c6e03635067198038c400c5e0062e81ad340b69208b4502da0812936fc49204a450352083a8f80947a04a35075190025f8012f400976004b90065b81d2d41096600cb100a578052b402956014a901a5380d29a0694c034a50225241129006946074a285e5100d28406941034a00124d80926a1292e0749680e1340f092038450342080e0740f0320381503c0881a970054a80594c044a201a4b00b250059240349001b5e805aec01d6e00eb680b59403ac400c7e0363d0671d8018e401c6601632807178038ba02b59035a881ad340b69208b4502da080a9640d4a204a4dbe1248129140d4820fa3e0251e8128d41f4640097e07cbd0565d8012e40196e00cb5006598032c40295e034ae81a570052b402956014aa80a550052a40694e034a681a5300d29408949044a401a5181f28a18944034a101a5040d280049360249a84a4b81f25a0385d0142a80e1340f092038450342080e0740f0320381503c08816da8116cc01b5e015a900a9240d48205a3e0251e8128d40b4640096e044b503a598012c57a15e044ad02a558032a40294e014a500a51805284049360249a8164b80b25a0883902c1880e0740f0320381503c088031b8018c406c5a0162b016da8116cc05b4d015a28029b8134d409a6600531006978154b40aa5600d2900a9380549402a490152300a9080d48204a400151f00a8e80546c02a32014a481a5040b27c059320249680a4a40524a0292101c1681e0a40704a07821006bf0035c80dad402d6602e3d0231d8038dc01c6202e2e80b168058ac02c55005bf016de81d6ec00b7200db7016db4036d805b6a07db3016d96f26c801b62015af016d740569c02b4d0152c81a9440b49c04a4d025228169080947a02a390251a8168c4012fc0897a074bb0025c8032dc0896a07cb3006588052bc0295a014ac80a560052ac02952034a881a5400928c0494502c9b0224d6f02680592e02c968221240b0820383d03c1c80e0d40b0620381d03c0c80e0540f02209a74044a20164a00124000a3d0251a8025a8012cc059360749a8124b80b25a00b7e005be812dd4016e419b6a025b300ad68056ac04b4e025a6812d141d68400a7e0053e8029f0014f400a760753a8269d0014e401a6e0753504e998034c406a5e0152d00a9580d4a404a46025228128f81d47a00976024ba8065b81b2d41996600cb101a578052b402956034a901653aec29b7514c004a50225181d28a0894402ca10024f80127a0092e004968024b00b2540992902c940024980124a009240049100248401240048390f01880e0b40f0520382503c1080e0740f0320381503c0882a990112880592800c900068f40946a0195a00cab0164d81f26a0492e02c96866de8096ec01b6e00db6812d94036c404b5eb81a9012d380969a04b4507da10029f81f4f415a76005390069b8034da01a6c00d350069981f4ca0aa6400d3101a978054b402a56035290129180948a04a3e07d1e8025f81b2f419976004b9006598092ca0695e014ad00a5580d2a40594eb98a6dc8530032940894607ca28225100b2840193e00c9e8064b80325a0192c02c9502a4a40b2500192600c92806490032440192100c9000e0f40706a0382d03c1480e0940f0420381d03c0c80e0540f02201a340149a006490292f802978014ba00a5c0132d00096002e2a5b85b0052d002964014b002a560032a00694c014a201b168058ac02a3d0251ada05aac82cc0294e014a10164dad826a0492e02c9681b5a805acc02c5903628dc0da8096cc04b5d015ad00ad58056aa04b4e025a6812d142568400a7eb393d58c9d8014e401a6e08535042998034c402a5e0352e81a970054b402a560152a80a950054a404a46025228128f82547a0097e034bd5bc5d8012e40196e034b55b4598032c40295e024ae8165380d29b6b14c014a50225180d28a0894402ca100a4f80527a0292e0149680a4b00b2540692902c9400a4980524a029240149100a48405240048390e81880e0b40f0520382503c1080e0740f03203815034088035bc03ad60ed67006b18031bc1d8d602c670063180717c1f8b602c5700e29802dbc0b6d605b67005b1806d7c0b6b605b5700da9816d3c0569602b4702da18029bc094d604a670053180697c094b604a5700d2981293c0549602a47025218128fc0b47c04a3d004b78225ac112ce0096300caf82256c112ae01953044a780a52c0528e089430249b8124d80926a0492702493022496562480086f0743580e19c010c60185f07c2d80e15c030a60384f0142580a11c250860383f02c1d80e0dc0b0660382f0241580e09c090460381f0440d80e05c110260694c0352e00a950012f809974b40a602251005258069280149200a480014d400a6600d2f0069480147404a36004b70025a8012cc0096200caf02a568152ac01952034a700a5280528c069420249f0024e80126c00932004970024b4090521182101c0e81e0640702a07811006b78035ac01ace00d63006378031ac018ce00c6300e2f83f16c058ae01c53005b7802dac016ce00b6300daf822d6c116ae01b53045a780ad2c0568e08b43005378029ac014ce00a6300d2f83e96c094ae01a530252780a92c0548f672430251f8028ec0946e08a33004b3802598112ca0195f00caf02256c112b408957054ab00654c032a40894f034a70225340d2980294b014a500a51c0528c08945014a202250c0d284089370449b0224d41125f6612e044968021bc010d6008670043180617c1f0b60385700c2980e13c050960284708c2180e0fc11076038370441980e0bc090560382708c1180e07c0703a0881b03c0c80e05c0702a0881303c0883a5f00b2f009974034b85904f01126800d6f046b70035b4138de0ac6d00e358071a4138ce09c6500e31807184018be00c5b0062b80314c056de02b6d04db581ada4056ce02b6504db181ad84016be00b5b005ab802d4c0369e15b4b015a3806d0c014de00a6d005358029a4094ce04a6500531802984014be00a5d0052d80295c114aa00a5300d2783a92c1148e01a430451f80a8ec0546e0ea33004b78025b4132d605969004b3802594012c600961004af80256c132b200957004a98025440329e1594b024a380650c0927e0293b0149bd8c4cc0925e0092b0249383a48c070de0386d04c3581e1a4070ce0386504c3181e184010be0085b0042b80214c0309e1184b01c2380610c0707e0283b0141b8460cc0705e0882b01c1383a08c0703e0481b01c0b84604c014dc00a6200d2d0069580949c10a4200d1d0128d8012dc0996a04cb3002588032bc0195a00cab0065480d29c0294a014a301a5080927c0193a00c9b0064c80325c0192d01c0e81e0640702a07811006b78075ac03ace00d630063783b1ac058ce00c6300e2f80716c038ae01c53005b7822dac116ce00b6300daf806d6c036ae01b53045a780ad2c0568e08b430053783a9ac094ce00a6300d2f80696c034ae01a530252780a92c0548e10a430251f8068ec0946e08a33004b78025b8112d60896a044b3826598012c60096200cab806558112aa0894f034a700a52c0529402947014a302250c0d284089370449b0224d41125f6112e044968021bc1d0d6038670043180617c030b60185700c2980e13c05096028470842180e0fc11076038370441980e0bc09056038270e01180e07c0703a0881b0440d01e0640f030038170440b00e054070280881303c088035bc01adc0ad6b04eb502b59c13acc00d63006b10031bc038d601c670063180717c118bc01c5d005b7842dac056ce00b63015af80ad74156b606b59015ab80ad54156a606b5100da7806d2c0368e01b430053783a9ac114ce00a6300d2f806974034b601a590252b812954034a601a5100d278069340349601a470452280690c1147e02a3b0151b83e8cc012de1396b024b380258c032be0195d054ad816564032ae0195500ca98065440329e0194b054a480651c03286019410249f80a4ec0526e10933024978064ac0924e0f9230043784e1ac070ce0086301c2f80e174150b60785901c2b80e154150a60785100c2780612c0308e0184301c1f80a0ec0506e1083301c178220ac0704e0f82301c0f81206c0702e1b013 18 262143 7 127 11 2047 21 2097151
def cc_38_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xd4a6b449ccce8b0857c0832db4eb5c22b04e9e3be3f738f4123d008ca562e888b015f4ef6efc9866b59901628750b014084473210d9e3f680de3f33880bf1e27efc696d0cbb40065 0x7168038ac02b49035a081a9340549402a46015228025b8012c40195d00cad0065580d2aa0a954014a70125340d274089360149681a4a80524c029250149201e0a40f04200d6e04eb502759801ac401c5d00e2c807154038a202b5d015ac80ad54056a201b4a00da305e9a82f4cc01a5d02d2c806954034a20295d014ac812554052a20385d03c2c80e1540f0a201c5a00e2b00ad240d68204a4d0152500a9180548a0096e034b5056598012c40195e00cae806570032b401956034aa82a550032a40294e024a68164f80d2740893602c9900a4b80525a0782903c1081a0740f03207815034088039f82fcf40de76007390435b803ada02c6e0163680b1b0058d202c650363100b1840d8c001c5d00e2d007158058aa02c540bdbd05edd8036dc01b6d00daf042d64036a401b51015a481ad04214dc04a6d025360429a4094ca10a62cf930e789800949a02a4a0152300a914012fc0697a0acbb0025c8212dc0696dce8b601a5a80d2d206968044b301a594112c806962034b081a580032bc0195d00cae006568032ac06955054aa0065480529c0494d02c9f01a4e81126c059320149700a4b4210dc0386d01c3601e1a4070ca1086203c30e70180310521882101c0e81e0640702a068110162c01b1400148131230004be0265d01729800948004a20025000709807840036b500b598058b206c51005bf002df4096ea00b720bdb5012d98096ba02b5a015ab00ad540969d303420053b0129d4034dc0da6a08533006988054bc06a5d0352e00a968054ac02a550152a0029482549d6724acd12304a9080147c00a3d004bf0025f4012f80097a004bb01a5d4132e80097200cb701a5a8272cc01962014af0125772229c0694a074a301a5080527c0293d0149700a4b4052580092a004948024a00124c009250049200248801242009200241c8520c40705a0782901c1281e0840703a0781901c0a81a044058b006c5000cb602a590172980194800ca200650003ad401d660162c81b1442f6f404b7600db7006db4096ca01b62025ae80ad68056ac02b55b81a5012d18014fc0da7a0bd3b0029c8034cc04a650152f01a9740d4b802a5a0152b00a954054a801a520952704292b3048c10a4200d1f0068f4012fc0697a0acbb0025c8032dc0196d00cb60065a8032cc06965054b2006588052bc0495dc80a701a5281f28c069420149f00a4f40525c0292d014960064a8032520192800c93006494032480192200c90806480090721883101c1681e0a40704a0782101c0e81e0640702a06811006b781b5b801ada09c6f056368071ac038d209c6704e3280718c038c200c5f0062d80315c018a600b6f005b680adac056d200b67005b2802d8c016c200b5f005ad80ad64016ae00b53005a8806d3c0569606b4a015a380ad180368609a6f045368269ac0b4d209a670453282698c0b4c200a5f0052e80296c014ae09a550052980693c2b49615a4700d2180a8fc0547602a37015198025bc012da0296b014b480259c012ca00963004b080257c012b609959004ab80254c012a20194f0aca581251c032860293f0149d80a4dc012660492fb789581249e5e2460386f01c368261ac0f0d20386701c3282618c0f0c20085f0042d80215c010a60184f08c2580e11c030860283f0141d80a0dc050660382f08c1580e09c230460381f0240d80e05c2302600d6f006b702b5ac13ad40ad6704eb300358c01ac400c6f00e358071a8038ce0ac660063180717c0d8bc01c5d005b780adac056ce00b6300daf806d74056b602b5900dab806d54036a601b5100da7806d2c0569201b4700da1806d04014de13a6b09d3380298c154be08a5d0552d816964154ae08a55055298169440349e01a4d00d2580691c1548a01a430151f80a8ec0547202a370151981a8c4012de1396b024b380258c032be0195d014ad80a564032ae0195500ca98065440329e0194b054a480651c03286019410149f80a4ec0526e0193302497db44ac0924f2e1230043784e1ac070ce0086301c2f80e174150b60785901c2b80e154150a60785100c2780612c150920184700c218061040507e0283b0141b80a0cc0705e1882b01c1386208c0703e0481b01c0b86204c334f805a7804d3a0169c00badc00d6d015b700ada40d6c402b61035b001ad280568c14a6e02d368029780b4b200a52005288169281548d68169c98b0802174070aa0695c014aa5a05200b2800293c0149c03a4d00526002a380149e00a4e01f26802930006b78075af28ace00d630063780b1ac058ce00c6300e2f80b16c0d8b402c570162b00714c016de05b6b02db5016d9f246cc00b6300daf816d6c0b6ae01b53015a780ad380569602b47015a180ad08014de00a6e02d358169a80b4ce09a6600531802988034be01a5e02d2d8169680b4ae0aa5600d298069480549e02a4e0152580a9280548e02a460152180a9080b47e05a3e02d1e8025bf222d604967004b180657f202b60495700ca980a53c0529602947014a180a4fc0b2776b1390249b8164cc0b2620292f0149680a4ac05252049270249280a48c052420086f0a43580e19c010c60185f0b42d80e15c030a60284f0142580a11c050860383f02c1d80e0dc0b0660382f01c168160ac0f0520382701c1281608c0b0420381f0240d80e05c2d02600d6f00eb583b59c01ac600c6f0163580b19c018c601c5f0162d80b15c038a600b6f005b7022dac136d408b67045b3002d8c016c401b5f00daf022d6c156b408b57045ab006d4c036a402b4f015a700ad2c0569402b49015a380ad180568602b42035a0812d00014de08a6b0753502299c114cc00a6300d2f82296c114ae01a530152780a9380549602a490152380a90c0548406a410351f81a8f80d47a0096f074b581259c012c60195f07cad81255c032a60294f014a580a51c052860493f0249e80a4ec05272029370149a80a4cc052620492f044958224a40524e08923968908021bc1d0d6038670043180617c1f0b60385700c2980a13c05096028470142180e0fc0707a0883b03c1c80e0dc0706a0883303c1880e0bc11056038270441180e07c0903603817108098035bc03ad7a8567006b18031bc058d602c670063180717c058b606c5a0162b80b158038a600b6fd31b5e88d9c016c601b5fd01ade6cd5c036a602b4f015a580ad240568e02b43035a08029bf324d604a670053180697f2e4b604a5700d2980a93c0949a02a4b0152500a91c0548c02a450251fda88ec0946f2c233004b78025b80d2d60696a034b3e58598012c60096200caf8065780d2b60695a034abe54558032a601952014a780a5380929a0693fc789f01a4ec0d27406937c709b01a4cc0d2640292f0149700a4b4010de1486b01c3380218c030bef805b01c2b80614c0509e0284b0142380a10c0707eae03b01c1ba3c0cc0705e0482b2401480e09c400461f02101c0f80e0740d0360781901c0b80e0540d0260681100f3f0039f401afc00d7d006b70075a401ac400d610163e81b1e4058ea06c71045be816de4116ea05b7106d3f0129f4334f804a7a0253c8129e0134ec04a7504d3a0129c8094e204a70005370029a8014cc00a6200d2f006968034ac01a520352700a9280548c04a420cd1f0128f4092fc0497d024be0125e4092ea0d972024b88665c01d274049390249b0124c40924c0492501c3e81e1e4070ea0787101c1681e0a40704a0482100f3c0569b0094d00aa6402530006970154a801e79007388035f801afa02d75006b901b5a805acc00c760163a8071b80d8d58b46600e31003178018ba06b4d02da4822d140b68200a7e0053d0029d8014e401a6e02535042998034c402a5e0152d00a958054a406a4e0252681a9300949404a490252401a9180948a17a44025210129040948012a3e0251e8125340929204945024a083a4e80927204936024988124980924a0384d03c2480e1140d0820382d03c1480e0940904213a7c0253c0269d0094e006d7a016bb0075b803ada02d6500eb10031f80d8f58947600639007198058ca01c5e00e2e80ad640b6a206b4d02da4822d140b68200a7e0253d0569d8014e401a6e00d35006998034c402a5e0252e81a970054b402a560152a80a950054a406a4e0252681a9300949404a490252401a9180948a18a44025210129040948012a3e0251e80a564092a20494d024a4812514092820f93a0249c8124d809262049260249280e174050aa0384d03c2480e1140d0820382d03c1480e0940904205b5a045ab00ad280168c00a6e00535002998014c401a5e0252d03e958034a406a4e0152501a9180948405a3e0251e8164e80927204936024988124980924a0883902c1880e0b40f05203825024108035b801ad400d66006b102b174038b20ac5500e2880ad740d6b202b55035a88169a4014c200a5d0052c802954014a20095d024ac802554012a20592a024930021b4070ca0385d03c2c80e1540f0a20882902c108179f801cfa0fd7d00ebc8235d403ae208c7e0163e80b1f00d8f202c750463901b1c70e8e000b7e005be802db80b6d200b62005b0816d68116ac02b4a015a30229f8094fb8627c005370029a8014cc00a6200d2f0129681f4ac01a520352700a9280548c04a4202d1f0128f4012fa04979024ba8125c40b274049390249b0124c40924c0492501c3e81e1e4070ea078710043680e194110720583101c1681e0a40704a04821006370271a8138cc00c6200e2f007168038ac01c5200dae80ad540569a06b49015a281ad040b4b201a5100d268069240348a01a410451f0168c80329a0494900ca28065040b2540492601c2681e1240708a0784102db5022d981169c05b42005370129a81d4cc00a6200d2f006968034ac01a520352700a9280548c04a4202d1f0128f40b274049390249b0124c40924c0492501c1e8060d40705a0782903c1281208401cfc0ee7a0473b0039c80badc01d6d0163681b1a4058ca06c6100e2e80b1540b6f408b7600db7006db4036bc05b5900da9006d441169c05b420053f0129e81d4ec00a72045370129b7084d801a5e00d2d006958034a406a4e0152500a9180948405a3e0251e8065b4092d204965024b08164e80927204936024988124980924a0886e01c3680e1b00f0d2038650443101e187060c00383d01c1a80e0b40f05203825024108035bc09adc00d6d04e3782b1b4038d601c6904e33827194038c601c610062f80316c018ae00c53015b780adb4136d606b69015b380ad94136c606b61005af802d6c016ae00b5300da7856d2c0568e01b43005378029b40b4d605a6900533802994014c600a610052f80296c0b4b200a57005298029440349e05a4b0752380690c1d47e02a3b0151b8168cc012de0096d004b58025a4092ce04965004b1802584012be0095d004ad80255c092aa0095300ca781252c0928e019430249f80a4ec0526e04933004978124ac0924e0492301c3780e1b4130d60786901c3380e194130c6078610042f802174010b60085701c2a80214c0309e1184b01c2380610c0707e0283b0141b8460cc0705e0e82b01c1381608c0703e0481b01c0b81204c01ade00d6e056b58275a815ace09d66006b1803588018de01c6b00e3380318c038be04c5e00e2e802dbc216d602b67005b180ad7c056ba0ab5b035ac80ad5c056aa0ab53035a8806d3c0369a01b4b00da380ad140368600a6f02d3583e99c014c601a5f00d2e81696c0b4b201a5700d2a80694c034a201a4f00d258169240348e01a4300d2083e8fc0547602a3702d198025bc092d604967004b180657c032ba0195b00cac81255c092aa0195300ca880653c0329a0194b00ca3812514032860493f0149d80a4dc092660192f0249581249c092460086f09c3580e19c010c60385f01c2e82a16c0f0b20385701c2a82a14c0f0a20184f00c2580611c030860383f0141d80a0dc210660382f07c1580e09c0b0460381f0240d80e05c0902600d6f00eb5e3159c01ac600c6fc523580b19c018c601c5fc422d80b15c038a600b6f02db5e14d9c016c601b5f02dade08d5c036a612b4f015a580ad1c0b68600a6f005370129ac094d404a67c093300298c014c401a5f00d2f01296c094b404a57c012b00694c034a404a4f0352700a92c0549402a470152301290c0948404a3fae91f0128f4012de0496b024b380258c032be0495b024ab80654c0929e0294b014a381250c092776913a0249c8124dc0926c049330249881249c0924c0492500437c501ac070ce0086300c2fbdc16c070ae0185301c2780a12c0508e1b84301c1f85a0ec0706e0583301c1780e0b4090560782901c1380e094090460482101c0f81206c0702e04813 18 262143 7 127 11 2047 21 2097151
def cc_38_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xac79eb180abe1290be96dae22f180b0200847c47dce466b901a11a668398c1c5953963044b3b4f76b30f9cc3802fe20bb092611893891bf206a8a19a2055230b148290601520000a 0x1ade00d6e026b5f295a809ace04d66006b1803588018de01c6b00e3380318c038be04c5e00e2e802dbc2f6d602b67005b180ad7c056ba04b5b025ac80ad5c056aa04b53035a8806d3c0369601b4700da18029bf924d7c62670053181297f8a4ba04a5b0252c81295c094aa04a53e212880693c0349601a4700d21f0c8fc0547602a37e01198025bc092d7bf16a024b3812598012c60195f00caf0065740329e0194e00ca5812524032860194200ca08124fc0527602937024998124bc0925604927024918021be2a0d6038670043180e17c070ba0485b0242c80e15c070aa0485303c2880613c030960184700c2180e0fc05076028376801980e0bd60056038274981180e07c090360381702409822df0096f1bd374025b80079f801cfa00d7e006be8035b803ad200d62006b080b1f4058f202c7501638836df8096fa19b7c025bd012de4096f009b76025ba826dd0096e404b71025b8002db8016d400b66005b1006d78036b401b5600da900ad380969bbc27d06d3c8369d4254e204a3dd791c83a8d4094620497d024bc8125d4092e20294a014a480a51809282029360149a80e1f40f0f20387503c3880e0f40f07203835024188120642902200d6f026b70035b4138de0ac6d00e358071a4138ce09c6500e31807184018be00c5b0062b80314c016de00b6d015b580ada4016ce00b65005b1802d84016be00b5b015ac802d5c016a600b5100da780ad2c0568e01b4304d378229b4134d605a6904d33822994134c605a610052f80296c014ae00a5300d2785692c2b48e01a430151f80a8ec0546e02a33004b78025b4012d600969014b380a594012c600961004af802574012b600957024aa80254c0329e0494b024a380650c0127e0293b0149b80a4cc0925e0492b0249381248c070de0386d04c3581e1a4070ce0386504c3181e184010be0085b0042b80214c0309e1184b01c2380610c0507e0283b0141b80a0cc0705e1182b01c1384608c0703e0481b01c0b81204c01ade00d6e056b58275a815ace09d66006b1803588018de00c6e00e3580719c018c600c6200e2f813178038ba00b6f015b580ad9c016c601b5f00dae80ad6c056b201b5700daa806d4c036a201b4f00da580ad240368e01b4300da08029bc274d613a670053182a97c114ba0aa5b02d2c82a95c114aa0aa5302d2880693c0349a01a4b00d2382a9140348602a3f0151d80a8dc054660096f024b581259c012c60195f00cae80656c032b202957014aa80654c032a20194f00ca680652c0328e0494500ca18064fc05276029390149b80a4cc092620492f0249581249c092460086f09c3580e19c010c60385f01c2e82a16c0f0b20385701c2a82a14c0f0a20184f00c2580611c030860283f0141d80a0dc050660382f0c41580e09c310460381f0240d80e05c0902600c7e0063d0031d8018e401c6e0263504f198038c402c5e0262e802df8016fa12b75005b904ada82f6cc04b4d02da4822d140968200a760953a8069b81b4d410a6600d3100a978054b402a56015290129380949a04a4c025250169240b49004a460752283a9100948404a41025200028f80147a0295a014ac80a558092a202946014a28124b409252049250249080e1340f092038450242080e0b40f0520382503c108120642902204d7c015be01adc0056b800d6e006b500359801ac40ac5d00e2c82b154038a202b5e015ae80ad70056b202b55035a900ad44014ba04a590052a802944052ba04959014aa80a544052720493101c2e81e164070aa078510240c85204425cfc00e7d086be8075e41baea01d710163f00b1f4058f802c790163a81b1c8058e206c70db9bf012df76c6f804b7a025bc812de0116ec04b75045ba012dc8096e204b70005b7002da8016cc00b6200daf012d68276ac01b52015a7012d34014fc00a7d0053704a9a4014c400a610bd2d05e9580947a05a390451a8128c4092fa04979024ba8125c40529402949014a30125040526c0293501c3e81e1e4070ea078710043680e1940707a0783901c1a8120c409032148110063f0131e82b8ec00c7200e370071a8038cc01c620162f013174256f417b7600db7006db4216ca01b62025a6816d241168a04b410053f0369e82f4ec00a7200d33042994054bc02a5a0152b00a9480949c04a4d025260129280b49205a480252303e9141f48804a42025208129000347c01a3d014ad00a564052ac04951014a300a5140925a04929024928124840709a0784901c228121040705a0782901c1281e0840903218811006370271a8138cc00c6200e2f007168038ac01c52015a680ad240568a02b4100d268129240348a01a41014a68125240528a029410149c8124c40709a0784901c2281e104016dc00b6200dad006d580569c04b4d0251e8228d405294029460249b0424d40f03207811005b7012da82b6cc00b6200daf006d68036ac01b52015a7012d340947a05a390451a8128c40529402949014a30125040526c029350342680a1140907a0783903c1a8120c409032078110073f05f9e81bcec00e72086b70075b4058da02c690163280b184038ba02c55005bf012de82b6ec00b72085b7012db7666d804b6a025b4812da0116cc04b65045b2012d88096c204b6000daf006d74036b801b5a00dab012d54156a801b52015a7012d342f4f417a7600d370069b4034bc10a5900d290069440947a05a390451a8128c4092dc0496d024b60125a4092ca10962024b0ec85800529402949014a30125040526c029350843700e1b4070d80786901c328421880f0c3b106001c1e81e0e40706a048310240c862044334f805a7804d3a0169c001ade01d6bd7ab380358c018de02c6b0163380318c038be02c5b0162b80714c016de05b6b02db3802d8c036be05b5b02dab806d4c0569e02b4e015a580ad1c0568602b42005378029b80b4d605a6a02d33826998014c600a6200d2f8069780b4b605a5a02d2b82a958034a601a520152780a9380549602a4a0152380a9180548602a420251f8128f80947a0096f024b581259c012c60195f024ad81255c032a60294f014a580a5240528e02943024a08124fc0927a0493b0249b8124d4052660292f014968124ac09252029270149280a48c052420086f0a43580e19c010c60185f0b42d80e15c030a60284f0142580a11c050860383f02c1d80e0dc0b0660382f01c168160ac0f0520382701c1281608c0b0420381f0240d80e05c0902600d6f00eb583b59c01ac600c6f006370231ac138d408c670463300318c018c401c5f00e2f02316c158b408c570462b00714c038a400b6f015b580ad9c016c601b5f015ad80ad5c036a602b4f015a680ad2c0569202b47015a280ad0c0568200a6f0453582299c014c601a5f0452d82295c034a604a4f025270129340547e02a3e0151d80a8dc0546602a32004b78125ac092ce0096300caf81256c092ae01953014a780a5340529602949014a380a51409286049410149f80a4ec0526e02933024978124b405256049270249281248c010de0e86b01c3380218c030be0f85b01c2b80614c0709e0384d0442581e1240708e038450442181e1040507e0283b0141b80a0cc0705e0882b01c1382208c0703e0481b01c0b81204c01ade01d6bddab380358c018de02c6b0163380318c038be02c5b0162b80714c016de00b6e025b5812da8096cfba366005b1802d88036be01b5e025ad812d68096afb935600da9806d480569e02b4e025a68029bf704d7b52670053180697f684b7b025700d2980a93c0549602a47015218128fc0947a04a3bd711c8128df5a46a04a33025188025bc092d604967004b180657c092b60495700ca980a52c0529402949014a380a51805286049410149b80a4d80526a0492f0249581249c092460086f0a43580e19c010c60185f7c82d80e15c030a60284f0142580a11c050860383f01c1e8120ec0f0720383701c1a8120cc090620382f5781580e09d220460381f0240d8120640702e048131100881b1e0058e80897c034bc6ac5d00d2e00195c054aa00ad500d4b802a5400cb602a59005258069280149200a48003cfc00e7d006bf0035f401adc01d69006b1003584058fa02c790163a80b1c4038b401c56d51be836de41b6ea12b71015a481ad04094fa0da790253aea49c40949a02a4a0152300a9141b2fc0697d0ccbe01a5e80d2f20697804cbb01a5d4132e806972034b881a5c0012dc0096a004b3002588032bc0195d00cae006568032ac06955054aa0065480529c0494dca09f01a4e81d26c069320149700a4b4070fa0787901c3a81e1c4290521482101c0e81e0640702a06811015aa01a970054a80594c074a200a4b00b250029240149001b5a805acc00c7e0063e84b1d4018e412c6a0be3300b1640b8a200b76095ba806db81b6d410b6600db100ad78056b402b56015a9002d380169a04a5d0152d00a958054aa04a3dd391c8128d4254620097e004bd0025d8012e40196e034b504e598032c40295e024ae8165380d29a0594c034a50225180d28a0e94402ca10164f80d27a0593c0349d01a4e40d2700e9360349a83a4d00b2640693102c9800a4b80525a0383d03c1c80e0d40f062148290a41080e0740f032038150340881a970054a80097c04cba64c530112880292c0349400a4900524006e7c02eb6003580056f806b70015b60029b0014c000d6d006b480359401ac20ac6d00e3482b194038c202b6e015b680adb0056d202b65025b100ad840d69402b46005368169a4014ca00a610151c81a8c4052da02969024b280a5840927a0293501c3681e1a4070ca078610a40c85204425cfc00e7d086be8075e41baea01d710163f00b1f4058f802c790163a81b1c8058e206c700362d00b158016fc00b7d005b704ada4016c400b610bdad05ed580569206b410253ed9c9e4094eba52710252680a9280548c02a45d20bf01a5f7462f80697a034bc81a5e0112ec06975044ba01a5c80d2e206970004b70025b4012d80096a004b301a594132c80096200caf01a568272ac01952014a70125340b27c0693dc909e01a4e81126c069350449a0164c80525c0292d01c3e81e1e4070ea078710043680e194290521482101c0e81e0640702a068110352e00a95005258059280149200a48003ad401d660963d05f1d8038dc01c6d08632807188058b205c51005bf036de82f6ec00b7200db3042d94056bc02b5a015ac80ad60056ac02b5202da881ad400369c01b4d0252e80a968054ac02a550251ee848e40946a10a31004bf01a5e82b2ec0097200cb70065a8032cc01962014af0125740b29c0694a044a30165080b27c0693d02c9e01a4e80d2720693807c9b01a4d41f26805932034988164c00525c0292d01c1e81e0e40706a078310c4148620840703a0781901c0a81a044096b802b540352e00a950032d80a9640149601a4a00524802920 18 262143 7 127 11 2047 21 2097151
def cc_38_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xe6c9b744edc61747d4c617eedd5ad9be993aa5a16616b94c72343e7f3bdf8887e201f38a7ce01f086746f99e67597c541c84be91219c3fb18c86d247b46fc41905c53a10ab480055 0xe2d007158014dc09a6a04d33002988034bc01a5d00d2e006968034ac04a5500d2900a9380549402a490152300a9080d48206a400151f0228e80546c02a320bcb505e598032ba04955014a481a5040925a0192900c928064840705a0782901c1281e08401afc00d7200eb50075980d8ba02c5a0162b00b154016fc06b7a0adbb002dc8036dc01b6d00db6006da8036cc06b65055b2006d88056bc06b5d015a700ad342f4f417a7600d370069b4094ca01a620152c81a9440947bdf2390251a81a8c4012fc0d97a0bcbb0025c8032cc04965014af00a568052b202958014ab00a5480d2a20695002ca70225281128c0594202c9f01a4f40b2780693a0549c82a4e00d26c10935ef09a0164c80d2620593000c970064b4310921884101c1e81e0e40706a0683101c0e81e0640702a078110051c0024f0012700f93400498002df8016fa00b76025ba812dd0016e401b6e00db6806d98096ca04b6400db1012d78056b402b560bda9012d383369404b469c1a10029f8014fa00a7c0053d0029d8274ea09a7400539006998094ca06a5e0152d00a9580d4a5d624e0752503a9182748401a3e00d1e8025d8092ea0196e00cb68065b0012d40196609cb282a590032c40695e014ad00a5580d2a5dc14e07ca503e5182b2840093e0049e8024b80125a0092c00c950064a403250009260049280249001244009210049000e0f409072038350d41880e0b40f0520382503c1080e0740f0320381503c088035bc01ad600d67006b18031bc018d600c670063180717c038b601c5700e29802dbc016d600b67005b1806d7c036b601b5700da985ed3c0569602b470bda18029bc014dc00a6d0053580299c274ca00a630053100695c034ac04a550852780a92c0548e0aa4309d1f82a8ec2746e0aa33004b3802598092ca0195f00caf006574012b60195709caa80654c032a41594f014a580a51c132861593f04c9d8564dc132660092f004968064ac0325400927004930024940124800923004378021ac010ce0086300c2f80616c030ae0185301c2780a12c0508e1784301c1f8660ec0706e1a83301c1784e0ac0704e0a82301c0f84606c0702e09813006b78135b801ada00c6f00e358071a4038ce01c6300e3080317c018b600c570062980adbc096d602b67025b1802d7c016b600b57005a9806d3c0369601b4700da18129bc094d604a670253180297c014b600a570052980693c0349601a4700d2185e8fc0547602a370bd198125bc092dc1396d004af802578012b600957004a98025480328e01946024a28424fc05276029370549984e4bc15256139270549180e1bc090d6038670243180217c010b6008570042980613c030960184700c2180e0fc05076028370bc1980e0bc33056038270d41180e07c2703603817054098035bc13adc00d6d006378031b4018d600c6900e33807194018c600c610062f803174018b600c5700e2a80314c056de02b6d04db581ada4056ce02b6504db181ad84016be00b5b04dac802d5c016a600b5100da7806d2c0368e01b4304d378229b4134d605a6904d33822994134c605a610052f802974014b600a5704d2a80294c0349e01a4b00d2380690c2f47e02a3b0151b85e8cc012de0096d00cb58065a4012ce00965004b1802584012be0095b04cac80255c012a60095100ca780252c0328e019430249f80a4ec0526e17933024978664ac0924f3712301c3780e1b4130d60786901c3380e194130c6078610042f80216c010ae0085300c2780612c0308e0184301c1f80a0ec0506e1183301c178460ac0704e1182301c0f81206c0702e1181300e35007198016fc13b7a09dbb002dc8036dc01b6a00db3006d880d6bc02b5a015ab01ad481569c0ab4d09d3d04e9d8034dc01a6d0253280698ae64933624100d1e8068e40946a01a31004bf02a5e8272ec0097200cb3012594212bc0295a014ab02a548152940a949054a403e5180b2840a94102ca003e4d81526a0893400c970064b40707a0783901c1a81e0c40703bd101901c0a82a044034700193c00c9c03a4d00326000d6f00eb580759c01ac600c6f0963580b19c018c601c5f00e2d80715c038a600b6f02db5816d9c016c601b5f00dad806d68036ae01b5600da9816d3c0569602b4702da18029bc014dc05a6b02d3501699c134cc00a630053100697c034bc01a5b00d2d00695c034ac01a5300d2901693c0d49c02a4b0152500a91c0548c05a4302d210168fc0b47c05a3d004b7f585ac092ce0096300caf80656c032ae01953024a780a52c0528e1294300c9f8164eee42720493702c998164c40325e0192d00c958064a40924e0492500c91806484010de1686b01c3380218c030be0185b00c2b80614c0709e0284b0142384a10c0707e0583b01c1b8160cc0705e0382d02c1581e0a40704e0382502c118160840703e0481b01c0b85a04c036ba06b5509d3504e998034bc01a5d0252a806948012dc0a96a09cb3002588032ac0495507ca70225280328c0a9420349f00a4e80d26c0693200c970064b40703bd001901c0a82a044018fc13c7a07e3b0031c8038dc01c6a00e330071880d8bc02c5a07e2c80b160058ac06c5207e28f51140036d401b66055a702ad34274f413a7600d370069b4094ca01a62025268069240348a01a4107d1ccd48c4012fc0a97a09cbb0025c8032cc04965084af00a568052ac0a95207ca702a5340b2980f93e0449d02a4e4112700a9320549882a4c00325c0192d01c2681e1240708a0784101c0ef3c0640702a0a811006b78075ac03ace00d630063783b1ac058ce00c6300e2f80716c038ae01c53005b7802db8116d609b6a045b3822d98016c600b6200daf806d78036b601b5a00dab806d58036a601b52045a781ad380569602b4a045a480ad200568e02b46045a181ad081168206b40005378229ac114ce00a6300d2f80696c034b401a5700d2b00694c1149e02a4b0152382290c1147e08a3e0451e8025bc1d2d604967004b180657c032b60195700ca981253c0529602947cc0a18124fc0927a0193b00c9c8064dc0326a0193300c988124bc112560892900c9382248e662420086f0743580e19c010c60185f00c2d80615c030a60384f0142580a11da60860383f01c1e8220ec0f0720383701c1a8220cc0f0620382f0441580e09c110460381f0240d80e05c480260793801c9a0161301f0880383c03c1c00e0d00706002c58e822800e5300f2800384c01c2400e1100b081ce03c0441a0165339c2880393c0449c00e4d00726013b7a09dbb006db8036da04b6500db10029f8154f413a7600539006998094ca10a5e0152d00a958154a5d124e0552573c9181548401a3e00d1e8065a8032cc0295a014ab00e5380f2840393e03c9900e4b80725a0392c01c9281e48807242079200043f01e1e8270ec0087200c370061a8030cc018620342f00a168050ac06852e682701e1281f08c0784200c1f0060e80706c0183201c1300e094070480381e03c0e8035bc03ad601d67006b18031bc2f8d602c670063180717c038b601c5700e29802dbfcc6d7e2367005b1806d7c036b601b5700da9f80d3c0569602b47ee9a18029bfb64d7da26a02533f64998014c601a5f00d2f006974034ae04a5500d298069480949e02a4b01523e5c90c0947f7123b0251bcc88cc012de0096e054b58365a8272cfd8166004b1802588032ae01956024aa84253c0d29c0294b014a500a51c0528c0a943034a175c4ffaa27c0a93bb009d74c4dfa426c0a933918990064bc0325c0192d00437c581ac070ce0086300c2f80616c030ae0185301c2780a12c0508ed204301c1fac40ec0706e9503301c178120ac0704e2302301c0f80e077980360781901c0b80e0541502607811006b78035b401ad600d6700eb280358c018ce00c660263280317c018bc01c5b00e2d00315c018ac00c5300629002dbc016d609b69005b3802d8c016c201b5f00dad806d5c036a602b4f015a6826d2c0d69202b47015a2826d0c0d68200a6f005358269a4014ce00a630053080697c034b601a5700d2982693c1149a09a4b02d2482691c1148a09a4302d2085e8fc0547602a370bd198025bc012da0096b004b3812594012c60195f00cad80255c032a60194f00ca680252c0129200947004a280250c012820493f0149d80a4dc092660492f0249581249c092460086f004368021ac010ce038650043180617c030b60185700c2980e13c0709a0984b03c2480e11c0708a0984303c2080e0fc050760283708c1980e0bc230560382708c1180e07c0903603817024098039f801cf404e7904f3c0039d801ce400e71007380135b803ada02c6d0263480b1940d8c200b7e005be83edd4016e408b6d025b4812d940b6c201b5a00dab0029d81f4ea04a6e0753683a9b0094d404a6902534012998094ca04a64025310169840b4c001a5e00d2e806970034b401a560752a82a950034a406a4e0152500a9180d48400a3e0051e8025e8012ec0196e00cb6806578092b20195200ca88124b409252049250249080e1b4090d20386503c3080e0b40f0520382503c108031b8018d400c6600631007178038b401c5600e2900ad340d69202b45035a083e9a4014c201a5a00d2b0029340949200a45005208025a8012cc0195e024ac806548032a20194d024a4806514032820086d01c3280e1340f0920384503c208035b801ad400d66006b1013178038ba06b5d025ac812d540d6a201b4d035a2822974094b204a5502d288025a8012cc0195e00cae806538092920194200ca080e174090b20385503c2883f9f801cfa04d7e026be8135f011af404d79046bc0135d809aea04d7407eb90135c790ae000d6e006b500359801ac401c7d00e3c8071d4038e204c5e00e2e83edf8056fa02b7c035bc80add41f6e406b71e39b800ad74096b202b55035a88029f8014fa00a6e07d34802988014c208a5d0252c8129540b4a201a4a00d230125f4092f204975024b88025a8012cc0195e00cae806538092920194200ca080e1f40f0f20387503c388021b4070ca0385d0242c80e1540f0a200d6f00eb580759c01ac600c6f006370231ac118d408c6704e3300318c018c401c5f00e2f00716c038b401c5700e2b00714c038a400b6f075b580ad9c016c601b5f00dad806d5c036a602b4f015a6822d2c0d69202b47015a2822d0c0d68200a6f0453582299c014c601a5f00d2d806968034ae01a5600d2981291c0948c04a450451f8228f80547602a3704519f088c8012de0496b024b380258c032be0195b00cab80654c0329e0194d024a58125240328e0194500ca18065040927e0293b0149b8124cc0925e0492d00c9581249c0924a049230043783a1ac070ce0086300c2f80616c030ae0185301c2780e134110960784901c2380e114110860784101c1f80a0ec0506ed103301c178220ac0704e0882301c0f81206c0702e04813006b78075ac03ace00d630063784b1ac058ce00c6300e2f80716c038ae01c53005b7816dac0b6ce00b6300daf806d6c036b401b5700dab006d4c0b69e12b4e015a580ad1c0b68605b42005378029b80b4d605a6a02d33826998014c600a6200d2f806978034b601a5a00d2b806958034a601a5202d2781a9380549602a4a0152380a9180b48605a420251f8128f80947a0096f024b581259c012c60195f00cad80655c032a60494f014a580a51c092860493f0249e8124ec0926e0493500c998064bc0325a0492b0249480649c0324a0192300c908021bc2d0d6038670043180617c030b60185700c2980e13c05096028470942180e0fc0b0760383702c1980e0bc0705a0582b03c1480e09c0704a0582302c1080e07c0903603817024098039f82fcf404e76007390135b803ada02c6d0163480b194058c200b7e035bd056dd8016e404b6e035b684adb0096d404b69025b4012d98096ca04b64025b101ad840d6c001b5e00dad006d58036a402b4e035a68129b8114da08a6c02534812994094c405a610953000a9280549202a460352080a8d80546a1797a024bb0065b8032da0195e024ac806548032a20493d0249c8124d4092620386d0243480e1940f0c20383d03c1c80e0d40d0620f8290c410802db8016c401b5a00dab00ad380569a02b45035a1006974034b401a560352a82a9501148c06a450151f01a8f40527204931024968124940f09207841006370271a8138cc00c6200e2f007168218b201c5600e29007144038a001b5a00dab00ad340569202b45015a080a9340549204a450152085e5a8092cc0495900ca8806534092920194500ca080e1340f0920384503c208039f82fcf404e76007390135b803ada00c7e0063900b1b8058da02c6c0163480b194098c402c6103630007168038ac04b6e045b6f08db0096d204b65025b1016d840b6c006b4d015a500ad180568a00a7e0353d0569d8014e404a6e03536f049b0094d404a6902534012998094ca04a64025310169840b4c001a5e00d2e806970034b401a560352a82a950034a402a4e0352680a8f80547a1797a024bb0065b8032da0195e024ac806548032a202949024a08124b409252049250249080e1b4090d20386503c308620e4310620382d03c1480e0940d04200d6f006b70035ac01ace00d63006b10031bc018d600c670063180717c098bc01c5d005b7802dac016ce00b63015af812d6c056ae04b5300da7806d2c0368e01b43005378029ac014ce00a630252f81296c094ae04a5300d2780692c0348e01a430bd1f80a8ec0546e17a33004b3802598092ca0495f024af0565740329e0194e00ca580251c03286019420ac9f80a4ec0526e099330ac978264ac2b24e09923004378021ac010ce0086301c2f81216c070ae0485300c2780612c0308e0184301c1f80a0ec0506e1783301c178660ac0704e1a82301c0f84606c0702e09813 18 262143 7 127 11 2047 21 2097151
def cc_38_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xc1c03020ac0802f41cb54fa9def9a99e31f18c6022e8682729d36d673b578c859a91589c4d71915c041e70f7a03dc04ee1230d588fe71bf00609e170244d1e09938230600d000006 0xad6006b5000ad3002b4800ad1005b407f892008a4400e0f1fc0300029b800a6d01299400a6205696815a56002598049650065780995a056558019527f05380294a00a5180994203a4f80893a0024d8099320024b80092d0021b40786500e0740781901e054078110031f800c7a0031d800c720071b813c6a03b19801c6201b17802c5a00b15806c52002de800b76026d3809b4d0029f800a7d0129d400a720569a815a6601293400a4900291400a4103a8e53c2310025d8049750065b80996a056598019627f45780295a00a5580995203a5380994d0165300e93e0224e8099390224e0099320264c4099300024b80092d03a1380384d00e1300784900e1140e84201e105fb04000e0741181900e054098110035bc00d6b00359c00d630031bc00c6b00319c00c6300717c0fc5b00b15c01c53002dbc00b6e002dac00b6a002d9c00b66002d8c00b62006d7c01b5e022d6c0ab5a022d5c08b56006d4c01b52022d3c06b4e00ad2c02b4a00ad1c02b46022d0c06b420029bc00a6b0029a800a6700299800a6300697c08a5b02295c01a5302293c02a4b00a91c08a430228fc08a3e0228f40096f0025ac0096700258c0195f03e56c0495700654c0494f00a52c0294766850c0493f0124f40093b0024e4009370024d4009330024c40492f0224ac0892900249c089234e84840086f0021ac0086700218c0185f03e16c0385700614c0384f00a12c0284735c10c0383f0220f80383d00e0f00883b01e0e40383700e0d4088330220c80783101e0c00382f0220ac0382702208c0381f01206c0381709804c00d6f0035ac00d6700358c00c6f0031ac00c6700318c01c5f85116c02c5700714c00b6f002dac00b67002d8c01b5f84cd6e0f357006d4e0c34f00ad2c02b47814d0c00a6f0029b800a6d00299c04a6500298c00a6200697ddb25b76896804a576fc95801a5301293c02a4b00a91d992430128fd7423b0128dd3923300259c009660125940195f0065780995b036568159578105580195300654a0214f01a5380294b00a5280294700a5180994301a50a0013f7fc4f80993b5944e9fa1377e44d8099334a44c80092f0024b80092d0021bc0086b00219c0086300617c1a85b00e15c0185300e13c0284b00a11cd604300e0fcb403b00e0dc9b03300e0bc0482b00e09c2502300e07c0381d04606c0781900e05c0381502604c078110035bc00d6e0035ac00d6a00359c00d6600358c00d620031bc00c6b0031a800c6700319800c6300715c04c5600715400b6f002dac00b67002d8c02b5f00ad740ab5b01ad6402b5700ad540ab5301ad4401b4f006d3401b4b006d1c02b45006d0c00a6f0029ac00a6700298c0aa5f0229740aa5b0169640aa570229540aa5301694401a4f00692c0aa4900691c01a4300690410a3f00a8ec02a370428cc0096f0025ac0096700258c0095f0025740195b00656400957002554009530025440194f0065340094b00651c0494500650c0493f00a4ec029370124cc0492f0124ac0492701248c0086f0021ac0086700218c0385f00e1740a85b01e1640385700e1540a85301e1440184f00612c0a84900611c018430061040383f00a0ec028370420cc0382f0660ac0382706a08c0381f01206c0381701204c02c7c01b1c1f627c0129e004a740169c004e7e0039f401d7d0075e401d750075c402c7e00b1f402c7c00b1e402c750131c802c7101b1c000c6a00319801c5e00717402c5500714804b7e01adf418b7c012de804b79012de004b76012dd404b74012dc806b7101adc000b6e002da800b66002d8801b5600ad5401b4e006d340fa7d0129e404a7504a9c402a4901a90406a3d7d48e40ea3501a8c40097e0025f40096e0125a4009620025840195a006558029490125040493d0124e4049350124c40387d0121e40387501e1c40384d00a1140383d01e0e40383501a0c400d6f0035b800d6b0035a800d6700359800d6300358800c6f0031ac00c6700318c08c5f02317401c5b00716408c5702b15401c5300714400b6f002dac00b67002d8c02b5f00ad7408b5b01ad6402b5700ad5408b5301ad4401b4f03ed2c02b47006d0c00a6f0029ac00a6a00299c00a6600298c04a5701295804a5500693c08a4b02291c01a430228fc02a3b00a8dc08a330025bc0096b00259c0096300257c0095d01256c0495900255c0095500254c0095100653c0494b01251c019430124fc0293b00a4dc049330124bc0492d0024ac04927012494049230021bc0086b00219c0086300e17c0385d02216c0785900e15c0385502214c0785100613c0f84b00e11c0184300e0fc0283b00a0dcd503300e0bc0882b0220a40382702208c9a02100e07c0481b00e05c048130035bc00d6b00359c00d630031bc00c6b00319c00c6300717c12c5b00b15c01c53002dbc00b6b002da800b67002d9800b63006d7c05b5b016d5c01b53016d3c02b4b00ad1c05b430029bc00a6e0029ac00a6a00299c00a6600298c00a6200697c01a5e01696c05a5a01695c0aa5600694c01a5201693c06a4e00a92c02a4a00a91c02a4601690c05a420128fc04a3e0128f40096f0025ac0096700258c0195f01256c0495700654c0494f00a52c0294701250c0493f0124f40493b0124dc049350024cc0092f0024b40492b0124a400927002494009230024840086f0021ac0086700218c0185f05a16c0385700614c0384f00a12c0284704a10c0383f0160ec1683900e0dc058330160c40382f00e0b40582b01e0a40382700e094058230160840381f01206c0381701204c04e7e0039f404d7e0075f40ad7c0075e401d750075c801d710075c002c7d0131e402c7501b1c408b7d012de404b75016dc400b6a002d9801b5e006d740eb55006d4804a7e03e9f40fa7c0129e804a790129e004a760129d404a740129c805a710169c000a6e0029b400a6c0029a800a6603e99409a6400298801a5603a95406a4e00a92802a4601a90801a3e0068f40097e0025f40096e0125a4009620025840195a0065580492d0124a4049250124840387d0121e40387501e1c40382d01e0a40382501e08400c6e0031a800c6600318801c5e00716801c5600714801b5d00ad5402b4d01ad2402b4501ad0400a6a0029980ea5900694401a4d01292401a450069040096e0125a4009620025840195a0065580094d012524009450025040384d01e1240384501e10404d6e0035b401c6d0071a401c6500718402b6d012da402b6501ad8408a6d0129a404a650169840096e0025b40095e012564009520025440194a0065180786d0121a40486501e1840085d01e15404e7e0039f404d7e0235f408d7c0135e804d790135e004d760135d404d740135c80ed717c15c000d6e0035a800d6600358801c7d0071e401c750071c40ec5e00717402b7d012de402b7501adc402b5d01ad6402b5501ad4401b4d00ad1408a7d0129e404a750169c400a6a00299801a5e00697401a4e03a92401a420069040097e0025f40096e0125a4009620025840495d012564049550125440194a0065180387d0121e40387501e1c40e85e00e1740385c01e1640385503a148078517bc14004e7e0039f410d7d0075e404d750075c402c7d00b1e402c7500b1c404b7e01adf412b7c012de804b79012de004b76012dd404b74012dc806b7101adc000b6e002da800b66002d8801b5e01ad6813b56006d4802b4e01ad3408a7d0129e404a750169c402a4a00a92402a4601a90402a3600a8d40097e0025f40096e0125a4009620025841795a0125580493d0124e4049350124c40387d0121e40387501e1c40383d01e0e40383501a0c40e82905208400d6e0035a800d660035880ac5d0071640ac5500714402b5d00ad6402b5500ad4406b4a00ad1802a5d00a96404a5500a9440095d012564009550025440385d01e1640385501e1441482905208404d6e0035b40ac6d0131a404c6504f18402b6e00adb402b6c00ada402b65012d8802b6101ad8008a6d0129a404a650169840096e0025b40095e012564009520025440a94a012518029390124c40386d0121a40386501e1840596c0135b800d6d00ada402b6101ad2802b460129a405a610125b81496d002579ea1590025480095102a5280a94600e1b4038650139f800e7d0435f401d790135d401d7100b1f802c7d00b1f002c7900b1d404c7200b1c406c700031b800c6201b16802c56022df404b79012dd405b7101ad3402b4a00ad1802b450129f806a7d7b09f004a7a0129e404a780129d804a750129d004a720169c405a700029b800a6d0029b000a6a00299806a6502699000a6200697806a5d00697006a5a04e95806a557ac95001a5200a93806a4d00a8f802a3d0025f80097d0025b8049690025880096105e5680495600a524049410124b40692a0124a5e9128012498049250124900492100e1f40487900e1d4078710520e41483100e0b40782900e094068210035bc04d6e0035b404c6f7dd1b401c6b0071a404c6701319401c6300718400c5f00316c00c5700314c02b6f00adb404b6b012da402b6700ad9404b6301ad8400b5f002d6c00b57002d4c01b4f7d0d2c02b47006d0c04a6f7cc9b404a6b0129a404a6701299404a637c898400a5f00296c00a5700294c01a4f7c492dee24700690ded23f00a8ec02a377a08cc0096f0025b80096d00257c0095e00256c0495900254c009520025440194f01252dd914a01251c0494600650c0493f00a4ec029370124cc0492f0124ac0492701248c0386f00e1b40486b0121a40386700e1940486301e1840085f00216c0085700214c0184f06a12c0384700610c0383f00a0ec028373500cc0382f2cc0ac0382726008c0381f01206c0381701204c00c7e0031f40fc750031c801c6a00719800b7603edd401b6e006da801b66006d8806b5e00ad6802b5601ad4800b4e002d3400a7a0029d801a6e0069b404a6500698804a3d0668e404a350568c40097e0025e8009760025c8019660125940695e00a5680295601a5480594e022528089460165080593e04e4f40593c03a4e80a93902a4e00e93604e4d40e9340164c80a9310164c00192e0064b40383d01e0e40383501e0c40381d01e0640381501e04400a6a00299801a5e00697404a550069480096e0025b40096c0025a80096604e59409964002588019560125540694e01a5280694601a5080593e0224e8089360164c80192e0064b40381d01e0640381501e04400a7c0269d001a3c0065b00a9640224b001928006490019200035b400d6900359400d610071b401c6900719401c6100adb406b6900ad9406b610029b405a6900299400a6100692801a460065b40196901259401961002568009560065380194200e1b40786900e1940786103f9f800e7d03f5f801d7d02b5f001d790075d401d720075c401d7003f1f802c7d00b1f006c7900b1d40fc7201b1c5e5470002df800b7d002db80fb69002d8800b61006d6801b560129f40fa790129d5e42710029a800a6600697801a5d01295401a5203e5f81397d78c5f00897a02a5e4089780225d80f9750225d00f97202a5c40a9700025b80096d0025b00096a00259813965026590009620065580495501a5380294a00a518069420164f80893a0224d8059320064b80192d00e1f40787900e1d4078710021b40386500e0740781900e054078110069b00aa640064b006928006490019200031f806c7a0571d800c720071b801c6a00719801c6200b17806c5d00ad6802b5900ad5806b5100ad1802b4505e9e817a760069b801a6d01299401a62012935e124901291406a410025f80d97a05e5d8009720065980496500a5780295a00a5580295201a5380694d01a5300694a02a5240a94801a5181094504a5100694201a504069400164f80893a0224d8059320064b80192d00e1340784900e1140684103e0e41883100e0740781900e054078110069b00aa640064b00592800649001920 18 262143 7 127 11 2047 22 4194303
def cc_38_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e40637048d60e32868c015f7f16fdc5bf006f411ba066552975405c225619e54a792bce4a219280142100f91e3d224f4803a45ce70436470b0521e3bc758615af852880d6e8006b 0x9240069b00aa648784f00192c0065b00a9580065400393c00e4b00792000e0f00383400e0900393401e4a0039240520f00382c0035bc01d6b89959c00d630031bc02c6b00b19c00c6300717c02c5b01b16802c5700b15801c53002dbc05b6b890d9c00b63006d7c05b5b884d5c01b5300ad3c02b4b00ad1c02b430029be0a26b8209a804a677a499800a6300697ddf25b01295c01a5300a93c02a4e00a92c02a4700a90c02a420128fc05a3e00a8ec04a370168cc05a320025bc0096e8805ac0996a87c59c0996600258c0096200657c0195e87456c0a95a87055c0a95600654c0195200a53c0294e00a52c0294a00a51c0294600a50c0294200a4fc0293e00a4ec0293a0124dc0493600a4cc029320164bc0592e0164b40086f0521ac0386700218c0185f3ec16c0385700614c0284f00a12c0284700a10c0383f05a0ec038370160cc0382f00e0b40482b00e09c038250a408c0381f00e0761b01b01e0640381700e0561a01301e04400d6f0075ae3656700358c00c6f0031b802c6b00b19c00c6300318801c5f00b16c06c5a00b15c02c5600714c00b6f016dae34367002d8c01b5f016d6e31357006d4c02b4f01ad3402b4b00ad2802b4700ad1802b450029bc00a6e0169ac06a6a01a99e3026600298c00a6200697c01a5e01a97401a5c01696c06a5a01a95e2e25601a9562725400694c01a5200a93c02a4e01a93402a3f00a8f802a3d0025be0516b7a059c0096300657ddd15b70055c0195300a53c0294b00a5240294700a50c069410164fd7713b5444dc059330164bc0492d01a4ae1912901a49c0492501648c069210021bc1486b00e19c0086300617cfa05b00e15c0185300a13c0284b00a11c0284300e0fc1683b2d40e4038370160cc9d03100e0bc0382d01a0ac0782900e09c0382501608c0682100e07c4901b00e05c270130164f00993885c4d0059300029f009a740024b006928002490009200035e800d760075b801d6d00b59401d620031f800c7a0031d800c7200719802c6500717801c5d00ad6406b5101ad361634903ad1406b410029f800a7d0129d400a720069a801a6600a96406a510129361524901291406a410025d8049750065b80196a0065980196200a5780295a00a5640295800a5580295201a5440695001a5380694d01a5300694a0265240994801a518159450625100694201a5040694004a4f80f93a03e4d8129320024b80092d00e1740285500e1340784900e1140684100e0740781900e054078110031e800c760071b801c6d03b19401c62002df800b7a002dd800b72006d980eb6501ad7802b5a00ad5806b52006d3801b4d0029f800a7d0129d400a720069a801a660128f419a390128d413a310025d8049750065b80196a0065980196201a5780295a00a558069520165380894a022518059420164f81393d0164f00f93a0264e40993803e4d81593503e4d0059320264c4059300024b80092d00e0f40783900e0d40783100e0740781900e054078110069b00aa640028f00097c0265d00892c0024a00092400248000d6e0035a800d6600358801c5d00716401c5500714402b5d01ad6402b5501ad4400a6a00299801a5d01696401a550069440096e0025880095d002564049550025440194a0065180385d01e1640385501e14400a6e0029b404a6500298801a5a006958009660125940195e0065740195c0065680195604e5540a9540065480694e00a5280294601a5080593e0224e8089360164c80092e0024b40781d01e0640781501e04400e7e0039e80ee790279e000e760039c800e710039c00ed6e0075b402c6d01b1a402c6501b18401c5d00b15400b7a002dd801b6e006db401b5e03ad6401b52006d4400a7e0029f404a750029c804a6d03a9a404a6584898401a5a006958009760125d40e96e0565b61116c0225a8099690225a00896603a5940896403a588099610265800195e0065740195c0065680195604e5540a9540065480694e00a5280294601a5080593e0224e8089360164c80092e0024b40e86e00e1b40386c01e1a40386503a188078618401800381d01e0640381501e04400a7c0269d00092c01a4a0009240024800694c0031f800c7a0031d800c720071b806c6a04f19801c6200b17806c5d00ad6802b5900ad5806b5100ad1802b450029f800a7d0129d400a7205e9a817a660129360e24901291406a410025d8049750065b80d96a0425980196200a5780295a00a5580295201a5380694d01a5300694a0265240994801a51a0d14504a5100694201a504069400164f80893a0224d8059320024b80092d00e1340784900e1140684103a0e41483100e0740781900e0540781104f5a400d610029b800a6d01299400a6202a9680aa5600a92406a410025980496504e5780a95a02a5581395200a5380294a00a518029420164f80893a0224d8059320024b80092d00e0740781900e05407811012dd000a7c0269d00695c00a5500092c0164a00092400248006c5a00b15800a6e0029b6092650029880aa5a02a958009660125940294e01a5340294500a5080593e0164c80092d0164a8009260024940092400e074038150028e000a340125d00593c0029b800a6a00299800a620069780aa5a02a95801a5200a93802a4a00a91802a4200a8f808a3a00a8d802a320025b40496500a524069410124b4009290024940092100e0b40782900e094078210035f800d7201b5a802d6601b17402c5a00b15802c55002df800b7a002dd800b72006db806b6d006db006b6a04ed9806b6582cd9001b6200ad7806b5d00ad3802b4d0029f800a7d0129d400a7205e9a817a6600a96406a510128f406a3a8288e60823801a8d804a350128d006a310025d8049750065b80d96a0425980196200a5780695d01a5700295a00a5580295500a550029520165380894a022518059420164f80693d0164f00693a0264e40993801a4da071358184d00593201a4c4059300024b80092d0521241484100e0f40783900e0d40683100e0740781900e054078110035bc00d6e0035ac00d6a00359c00d6600358c00d620031bc00c6b0031a800c6700319800c6300717c09c5e00717400b6f002dac00b67002d8c02b5f00ad740ab5b01ad6402b5700ad540ab5301ad4401b4f006d2c01b47006d0c00a6f0029ac00a6700298c0aa5f0229740aa5b0169640aa570229540aa5301694401a4f00693401a4b00691c0aa4500690c10a3f00a8ec02a370428cc0096f0025ac0096700258c0195f0065740095b00256400957002554009530025440194f00652c0a94900251c019430065040493f00a4ec029370424cc0492f0664ac049274f848c0086f0021ac0086700218c0385f00e1740a85b01e1640385700e1540a85301e1440184f00612c0a84900611c018430061040383f00a0ec028370420cc0382f0660ac0382706a08c0381f01206c0381706a04c0594c7f85100293c0224e00293400a4c000d7a0035d800c7e0031e800c760031c801c6e01b1a813c6600718802c5e01b17402b5901ad4406b4d80cd240eb4501ad0400a7e0029f404a750029c815a6a05699802a5901a94400a4d00292402a45002904009760125d40196e0265a8159660065880295a00a5640295800a5580295201a5440695000a5180294500a5120113e0264e9fd1360264c80092e0024b40385d00a1540384d01e1240384501a1040381d0460640381502604405b4803ad1006a5c00a95006a4c00a92002a4400a90000c7a0031d800b7e002de800b76002dc801b6e04eda813b66006d8806b5e00ad6802b5601ad4809b4e026d3400a7e0029f404a750029c815a6a056999762494f490400a3d0028e404a350028c4009760125d40196e0265a81596600658a0115e00a568029560265480994a0265240994803a518059420265040594003a4d8099350224d00092e0024b40383d01e0e40383501e0c40381d0460640381502604400d6f0035ac00d6700358c00c6f0031ac00c6700318c01c5f04b16c02c5700714c00b6f002dac00b6a002d9c00b66002d8c01b5f016d6c05b57006d4c05b4f00ad2c02b47016d0c00a6f0029b800a6b0029a800a6700299800a6300298801a5f00697805a5b01696805a5702a95801a5300694805a4f01a93802a4b00a92802a4700a91805a4301690805a3f0168f805a3d0025bc0096b00259c0096300657ddc15b01255c0195301253c0294b00a51c129430024fc0593b5d44e4049370164cc059310024bc0092d0024ac0092901249c0492500248c009210021bc0086b00219c0086300617c1685b00e15c0185300e13c0284b00a11c1284300e0fc0583b00e0dc0583300e0bc0382d0160ac0782900e09c0382501608c0582100e07c0481b00e05c16813 18 262143 7 127 11 2047 22 4194303
def cc_38_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc026bde5a7ef2696d8cfadfd6d71bb593675b531680a50f253d0d49cb1004e315d8b69d1e1f47702188a8531e1186845020c898133e044101081032200c0102e04068a00c1c0006 0x3a6c0229a004a6490098008a3800e8c00496c8fc5800386c0035bc00d6e0235ac0ed6a02359c08d6600358c00d620031bc01c6b00719c00c6300717c08c5e00717400b6f03adac02b67002d8c02b5f00ad7408b5b022d6402b5700ad5408b53042d4401b4f006d3401b4b006d1c02b45006d0c00a6f0229ac0ea6a02299c08a6600298c01a5f00697801a5d00693c01a4e00692c08a4900690c01a4200690408a3f00a8ec02a370228cc0096f03a5ac0e96700258c0895f9185740895b02256408957022554089539145440194f00652c0194700650c1093f00a4ec029370424cc0892f0224ac0892702248c0086f01e1ac0e86700218c0385f00e1780385d00e1700184f00612c0184700610c1083f00a0ec0283701e0cc0382f0060ac0182700608e4101f01e06e3e01701e04c00c5f00716c01c5700314c00b5f05ed6c02b57002d4c01b4f006d2c01b47006d0c00a5f03a96c08a5700294c01a4f00692c01a4700690c08a3f00a8ec02a378c88cc0095f84056def15700254c0194f00652c0194700650db113f00a4ec029376704cd8312f0224ac0892750048c0085f01e16c0785700214c0184f00612c0184700610c0783f00a0ec0283701e0cc0382f0060ac0182700608c0781f01e06c0781701e04c00d6f0035b80ed6b9795a808d6703759800d6300358800c6f0071ac01c6700318c01c5f96d17801c5d002dbc17b6b00ad9c00b6300ad7c02b5d022d6c06b5900ad5c02b55042d4c06b51006d3c01b4d006d2c01b4700ad1401b430029bc0ea6b9749a808a6797099800a6300697c01a5e00697401a4f00693801a4b96c92401a4300690801a410228fc02a3b00a8de312330025be0f16b7b859c0096396857c0495d02256d6015902255c0495596454e5015100653c0194b00651c019436c04fc0293b00a4dd9b1336084bc0892b02249d3f1230021bd1706b00e19c0086300e17e4d05e00e1740385c02216c0785900e15c0385591c14e3d05201e1463c05000613c0184b00611c0184300e0fc0283b00a0dcd803300e0bc0882b00e09c9f02300e07c4e01b00e05c2d0130035bc06d6e0035b409c6f02b1b401c6b0071a409c6702719401c6300718400c5f00316c00c5700314c00b6f002db402b6b00ada400b67002d9400b63002d8400b5f002d6c02b59002d5c00b53002d4401b4f00ad2c02b47006d0c00a6f0029b400a6b0029a402a6700a99400a6300298400a5f00297400a5b00295c08a5500294c01a4f03a92c08a4700690c00a3f00a8ec02a3700a8cc0996f0125b40996b0265a4099670125940996303a5840095f00256c0095700254c0194f05652c1594700650c0293f00a4ec0293700a4cc0e92f0224ac0892703a48c0386f00e1b40986b01e1a40386700e1940986301e1840085f00216c0085700214c0184f04612c0384700610c0283f00a0ec0283700a0cc0382f0220ac0382703a08c0381f04606c0381704604c00d6f0035b80ad6b0275a80ad6702759800d6300358800c6f0071ac01c6700318c01c5f01b17801c5d002dbc02b6b00ad9c00b63006d7c01b5d00ad6c02b59006d5c01b55006d4c01b51006d3c01b4b00ad2401b47006d0c01b410029bc0ea6b02299c00a6300697c01a5d00696c01a5900a95c02a5500694c01a5100693c01a4d00692c01a4702291401a430068fc02a3b00a8e402a3700a8cc06a310025bc1396b04e59c0096302a57c0495d02a56c0a95902a55c0495502a54c0f95100653c0194b00651c0194300a4fc0293b00a4dc0293303e4bc0892b02249c0f9230021bc1386b00e19c0086300e17c0385d02a16c0785900e15c0385502a14c0785100613c0184b00611c0184300a0fc0283b00a0dc0283300e0bc0882b00e09c0f82300e07c1881b00e05c188130035bc01d6b06759c00d630031bc02c6b00b19c00c6300717c02c5b00b15c01c53002dbc0eb6b022d9c00b63006d7c0fb5b022d5c01b5300ad3c02b4b00ad2402b4700ad0c06b410029be0e26b01299c00a6300697de125b01295c01a5300a93c02a4e00a92c02a4700a90c02a420128fc08a3b0228e804a370228d802a330025bc0096e04a5ac0996a04a59c0996600258c0096200657c0195e04a56c0a95a04a55c0a95600654c0195200a53c0294e00a52c0294a00a51c0294600a50c029420124fc0493e00a4ec0293a00a4dc0293600a4cc0293201a4bc0692e01a4b40086f0521ac0386700218c0185f06e16c0385700614c0284f00a12c0284700a10c0383f0220ec0383704a0cc0382f0120ac0382706e08c0381f00e0741281b01e0640381700e0541281301e04400d6f0075ac19d6700358c00c6f00b1ac02c6700318c01c5f00b16c02c5700714c00b6f002db806b6b01ada806b678e8d9800b63002d8801b5f006d7806b5b01ad6806b578e4d5801b53006d4802b4f00ad3806b4d0029bc0ea6b02299c00a6300697c0fa5b02295c01a5300a92c02a4a00a92402a4700a91802a4301a90402a3700a8d802a350025be0c16b7b459c0096300657de015b70c55c0195300a53c0294b00a51c0294301a4fc0493d01a4ee3813901a4dc0493501a4cc0693104a4bc0892b02249c129230021bc1486b00e19c0086300617cfc05b00e15c0185300a13c0284b00a11c0284300e0fc0383d01a0ec0783900e0dc0383501a0cc0683100e0bc0882b2d80a40382704a08c9e02100e07c4d01b00e05c2c0130079f800e7d0035f800d7d0035b801d6900358800d6100b1f802c7d00b1f002c7900b1d406c7200b1c406c700031b800c6200716801c56022df405b79022dd405b7101ad3402b4a00ad1802b450369f806a7d0669f006a7a0169e405a780269d806a750269d006a720169c405a700029b800a6a00299800a6200697801a5d00697001a5a00695806a5502a95001a5200a93806a4d00a8f802a3d0125f40d9790125d41997100a524069410124b6261290124940692100e1f40787900e1d4078710520e41483100e0b40782900e09406821006db22d3648948e004a3400a560069500124f01793805e4d0059300179f800e7d03f5f401d790235d401d7100b1f802c7d00b1f002c7900b1d400c720031c400c700031b800c6201b16802c56002df800b7d002db805b69002d8800b61016d6808b56016d3402b4a00ad1802b450229f805a7d05e9f000a6e0029a800a6600298801a5e01697401a5c0169680fa560169562c25400694802a4e01693402a3e00a8f40497d0225e4049758d45c40294901a504089390164c40492d8904a4049250164840387d01e1e40387501e1c40086d00e194088390160c40382d01e0a40382501608401b6c00ad9006a50022912232380128d00695c00a550019440124f0189380624d0059300031b800c6200716801c56016da808b66006d7801b52016d3402b4a00ad1802b450029b805a6a03a99800a6200697801a5d00697001a5a00695802a5500a95001a5200a93805a4d00a8f802a3d00a524069410164f4089350124b6221290124940592101a134028450060e40183100e0b40782901e094058210039f80ee7a0239d800e720175b801d6d0031f800c7200b1b406c6a00b1a406c6800b19802c6500b19001c6100717401c5a00715802c5500b15005b7a022dd801b6e006db401b5e016d6401b52006d4405b4d00ad2802b4600ad1400a7e0169e80ea760029c808a6e0169b418a6c00697801a5d00697001a5a00695802a5500a95001a5200a93805a4d00a8f802a3d0125b4089690125963316100a524069410164f4089350124b621129012494059210221b80386d00e1b00786900e1940886201e186320600220e40583100e0b40782900e094058210035bc05d6e0035b409c6f02b1b401c6b0071a409c6702719401c6300718400c5f00316c00c5700314c00b6f002db800b6d00adac02b69002d9c00b65002d8c00b62002d8400b60002d7c00b5e002d6c02b59002d5c00b53002d4800b51006d3c02b4b01ad2802b4700ad1801b430029bc00a6d00a9ac02a6900299c00a6500298c00a6100297c00a5b01696400a5700294c00a5100693c05a4b03a91c01a4300a8fc02a3b00a8dc00a330265bc0496d0265ac0996902659c0496502658c1496100257c0095d00256c009570265540095300653c1594b05651c0194300a4fc0293b00a4dc029330164bc0e92b03a49c0592300e1bc0386d0261ac0786900e19c0386502618c0786100217c0085d00216c0085700e1540085300613c1184b00e11c0184300a0fc0283b00a0dc0283300e0bc0e82b00e09c0582300e07c1181b00e05c1181300697401a5a00695804a550025b80996a026598009620065780195d0065680195601a554059540065480294e006528019460065080593e0064e8019360064c80a92e02a4b40381d01e0640381501e04400d6f0035b80ad6b0275a80ad6702759800d6300358800c6f0031b801c6b0071a801c6702b19800c6300318801c5f01717801c5d002dbc02b6b00ad9c00b63006d7c01b5d00ad6c02b59006d5c01b55006d4c01b51006d3c01b4d006d2c02b49006d1c02b45006d0c01b410029bc05a6b03e99c00a6300697c01a5d00a96c02a5900695c01a5500694c01a5100693c01a4d00692c05a4900691c02a4500690c01a4100a8fc02a3b00a8dc01a330025bc1396b04e59c0096302a57c0495d02a56c0a95902a55c0495502a54e2f15100653c0194d00652c0a94900651c0a94500650c0194100a4fc0293b00a4e40293700a4cc069310164bc0f92b03e49c059230021bc1386b00e19c0086300e17c0385d02a16c0785900e15c0385502a14c0785100613c0184d00612c0a84900611c0384500610c0184100a0fc0283b00a0dc0283300e0bc0f82b00e09c0582300e07c1881b00e05c1881300a520069400175b800d6d02b1b401c6902319413c6104f16400c5100adb802b6d00adb002b6900ad9400b62002d8400b600029b800a6d00297805a5900294800a5100a92802a4600a8e802a360125b4089690125962d16100a4e4069310224a40592100e1b40786900e19407861002174038550220a4058210031b804c6a04f19800c6202b17804c5d006d3404b4a00ad2406b4800ad1801b45006d1002b4100693405a4900691404a4102a56804959012558049510125180494500a4e40493100e1340784900e114048410129740aa5a02a95804a5500a92406a410025b81396a04e598009620125780495d00a5380194a006518029420164f80193a0064d80593202a4b80a92d00e0740781900e0540781100a520069400035b800d6200a92406a4100e5740795a00e5580395500a5280294600e4f80593200e4b8079220021b80786a04e1980086200e1780385d00a1380684d01a1300184a00611802845006110028420160f80183a0060d8058328a40b80482a0120980782200e0780781d00317c13c5b02b15c00c53002d7c02b5b00ad5c00b53006d3c02b4b00ad1c02b4300297c05a5b8b095c00a5300693c02a4b00a91c02a4300a8fc02a3b00a8dc02a3300257e0b15b7ac55c009538ac53c0a94b02a51e2a14300a4fc0293b00a4e40293700a4cc069310164bd7912b54c49c0592300217c1485b00e15c0085300e13c0a84b00e11e2804300a0fc0283b00a0dc0283300e0bc1682b00e09c0582300e07c4b01b00e05c2a0130665f0099780265d01997000249002c7c0031c004a7c8949c01797c0225e00497405e5c00092400a4f002c540129b2232600625b0089680125901896000a4f00386c888181ea3740029f009a7401a570029540524f00092c0169e000a748249a00097c0265a000960 18 262143 7 127 11 2047 22 4194303
def cc_38_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4f7e7566d3cf3dd88de23e711ed0cf38678433b619d806ec007600398315dde9ea0475017194ae14520a2900146049a12264e0a12010800800038101c00001c00000000 0x35bc00d6d0035ac00d6700759400d6300319c00c6602319400c5f00317801c5b00716800c5700315800c5300314800b6f002dac09b69002d9c00b63002d8401b5f006d6c01b57006d4c02b4f00ad3409b4b01ad2402b4700ad1409b4301ad0400a6f0029b400a6b00299c08a6500298c01a5f00696c00a5700694c01a4f00693400a4b00292400a4700291400a4300290408a3f00a8ec02a3703a8cc0096f0025ac0996900259c009630025840195f00656c0195700654c0994f0125340994b03a52409947012514099430265041793f00a4ec0293705e4cc0e92f0224ac0892703a48c0086f0021ac0086700218c0185f00616c0185700614c0384f00e1340984b01e1240384700e1140984301e1040383f00a0ec028370460cc0382f0220ac0382703a08c0381f04606c0381704604c00d6f0035b800d6b00359c00d6300358800c6f0031ac00c6700318c01c5f01717801c5d002dbc00b6b002d9c00b6300ad7c08b5b00ad5c0eb53006d3c01b4d006d2c01b4700ad1401b4300299c00a660229940ea5f03a9780ea5d00693c01a4e00692c00a4700690c01a4203a8fc02a3b00a8dc05a330025bc0096b00259c0096303a57c0895b02255c0e95300653c0194b00651c0194305e4fc0293b00a4dc179330164bc0e92b03a49c059230021bc0086b00219c0086300e17c0e85e02216c0385703a14c0e85200613c0184b00611c0184300e0fc0283b00a0dc1783300e0bc0e82b00e09c0582300e07c1a81b00e05c1a8130035bc08d6e0035b400c6f0031b801c6b0071a400c6700318c00c6200318400c6000317c00c5e00316c08c5900315c00c5300314800c51006dbc08b6e006dac01b69002d9c01b63006d8801b61002d7c00b5b002d5c00b53006d3c08b4e006d3402a6f0229b808a6b00a99c08a6302298800a5f00296c00a5700294c02a4f02292c02a4702290c01a3f0068f401a3b0068dc02a350068cc0896f0225ac0896702258c0095f00256c0095700254c0894f02252c0894702250c0193f0064ec019370064cc1792f00a4ac0292705e48c0386f0221ac0386702218c0085f0021740085b00215c0385500214c0384f0221380884b00e11c088430221080183f0060ec018370060cc0382f00a0ac0282705e08c0381f06a06c0381706a04c00d6f0235ac08d6700358c00c6f03b1ac02c6700318c02c5f02316c02c5702314c00b6f016dac05b6a016d9c08b66002d8c01b5f006d7801b5d016d3c02b4b00ad1c05b430029bc05a6b01699c00a6300697c00a5e00297400a5c01693c02a4b00a92802a4700a91805a430068fc01a3e0068f40096f03a5ac0e96700258c0895f02256c0895702254c1094f00a52c0294704250c0593f0164ec059370164cc0592f0164ac0592701648c0086f03a1ac0386700218c0385f0221780885b00e15c088530221480384f00a12c0284704210c0383f0160ec038370160cc0382f0160ac0382701608c0381f05a06c0381705a04c00e7e03b9e808e760039c800d7e0135e80ed760035c808d6e0135b56156c0231b801c6d00717401c5900715401c5100adb408b6900ad9410b6100ad7406b5900ad5404b51006d3402b4503a9e808a760069b801a6d00697405a5900695401a5100693808a4900690801a410025f8009720225a8049690225a00496601259404964012584049560125540194a0065180493e0424c80892a0124980886e00e1b64f06c0221a40386502218a4c0619181800385d01e1640385501214400e7e03b9e808e760039c808d6e0075b402c6d0231a402c6504318401c5d00b1540eb7a022dd801b6e006db401b5e022d6401b52006d4400a7e0029c804a6d0229a808a690229a008a6601299408a6400696801a5604293810a420228e808a360025f80e97a03a5d8009720125b80496d0125b00195e006568019560065480694e00a5280294601a5080493e0064e8019360064c80892e0224b40886e00e1b64e06c0221a40386502218a4b0619141800381d01e0640381501e04400a7c0269d00196c02a5900e93c0024b000a7c0029c000a600025f00996800258006a5000a93006a4000a5600695000a51006a5c00a9500196c02a5901093c00a4b00392c01e4800382401e4a0039240021f2530740061b00a86494817002854034130018449240f00382c0035bc01d6b00759c00d630031bc17c6b00b19c00c6300717c01c5b00715c01c53002dbc0eb6b022d9c00b63006d7c01b5b006d5c01b53022d3c02b4b00ad1e333430029bc00a6e8489ac04a6700298c00a6200697c01a5b00696801a5700695801a5301293db224e00a92c02a4767c90d9e2420128fc08a3b0228e804a370228d801a330025bc0096e9605ac0996a95c59c0996600258c0096200657c0195e00656c0195a00655c0195600654c0195295853c0694e00a52c0294a00a51c0294695450c069420124fc0493e0064ec0193a0064dc019360064cc019320224bc0892e0224b40086f4601ac0386700218c0185f00616c0185700614c0384f00a12c0284736410c0383f0220ec038372800cc0382f0120ac038270c008c0381f00e0765401b01e0640381700e0565101301e04400c6e0131a80ec6600318803c5e00f16803c5600f14801b4d006d2401b45006d0402a4d01a92402a450129040194d016524019450065040086e0021880385a00e158048460121140183a0060d80482e0420880881a0120580096e0025880395a00e5580194a0065181093e0424c80892a0224980086e03a1a80e8660021880385e00e1680385600e1480184e006128018460061080683e00a0e80283601a0c80482e0060a8018260060880881e02207400d6f0035b808d6b03b5a808d6702359800d6300358800c6f00f1ac03c6700318c03c5f02317803c5d01f17000b6f006dac01b67002d8c01b5f022d7801b5d006d3c01b4b006d1c01b430029bc0ea6b00a99c00a6300a97c02a5d02296c08a5900a95c02a5502294c10a5100a93c03a4b00a91c03a430068fc01a3d0068ec01a3700a8d401a330025bc0896b03a5a8089670225980096300657c0195e0065740194f00e52c0194700650c0193f0064f80193b0224e4019330064c8019310224bc0292b00a49c089230021bc0e86b03a19c0086302217e4f05d02216c0885902215c0885502214e4e05100e13c0384b00e11c038430060fc0183b0060dc018330420bc0282b00a09c1082302207c0881b02205c0881300e5b00796800e5900496000e1b00786800e190038609280b00482400e4b00792800e490079209240f00483400e0b00482800e090038200024924a26c9249800396c00e5a00496400e5800386c006180078180039f80ee7a0239d800e720235b801d6d00b1b408c6900b19410c6100717402c5503ade808b76006db801b6d006d7808b59006d4801b519309b408a690229964b2610025f80797a00e5d80097200e5b80396d00e5b00796a00e5a40796800e5980396500e5900195e006568019560065480394e00a5280294601e5080393e01e4e8039360064c80392e01e4a80392601e4880087e01e1e80e8760021c80386e00e1b40386c0061780185a0061580185201a1380284a00a1180684200e0f80183a0060d8018329200b80482a0120980782200e0780781d0035b804d6a03b59800d6200717401c5900715401c5100ad7406b5900ad5404b51006d3402b4503a9a808a6600697405a5900695401a510025b80096201255804955006528019460124f8109320224a80492600e1740785990815404851910074048150029b800a6200696801a5604293810a420228e808a360025b80e96a03a598009620065780195a0065580195201a5380294a00a518069420124f80193a0064d8019320224b80892d90c0b63f02500e07404819900054078110024924426c90c9824216c0225a00496400e5800386c 17 131071 7 127 11 2047 22 4194303
def cc_38_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x8128204807fe29ff807fe01eda472f11bba06da29b6016d801b60069881844460e057f885f21979865e00d78005de0577805c6316e865ae19346f3f7b4ce5f2876469710cfac0067 0xd6d0035a400d6500358402c6d00b1a402c6500b18404b6d006da40fb65006d8400a6d0169a400a65002984049660125940095a0025580294a00a5180193e0064c80892a0124980386d01e1a4038650121840481904604402c7c01b1e002c740131c002b7c01ade002b7400adc27d1380124d000d6d0035a400d6500358404c6d0071a40fc6500718402b6d01ada67b365012d8400a6d0169a400a650029840fa4a022918049660125940095a0025580194e00650a7a13a0124d80892a0124980386d01e1a4038650121840085d00e1540481904604408e7e0139f56667c0235f800d7d0035b400d6900359400d6103f1f401c790231d401c710131b401c6903f19401c61022df802b7d9f8df008b7900add408b729f0dc67937000adb406b6900ad9404b610029f800a7d0029b405a6900299400a6100297808a5900294800a5103e92808a460225e8049790225e0049760125d4049740125c4049660125940095a0025580194e0065080892a0124980387d0221e4038750461c40386d01e1a4038650121840085d00e1540481904604400a6a00299802a5a00a95801a4e00690808a3a0228d80096e0025a8009660025880295e00a5680295600a5480194e03e5280f9460065080493e0024e8009360024c80892e0224b4118290460840381d01e0640381501e0466a2480129100695c00a5600295401a5400494c00a5200294400a500009240029a800a6600697801a529d492a742460228e808a360025b80096a002598009620065780f95a03e558019520125380294a9cc518069420124f80093a0024d8009320224b80892d0460a41182100e0740781900e054078110239f800e7d03f5f401d790235d401d710231f802c7d9dd1f008c7900b1d408c729d91c672470002df800b7d002db808b69002d8800b6103ed6808b560129f408a7a0229e408a780229d804a750229d000a6a00299801a5e00694808a3a0228d80497e0125f40497c0025b80096a002598009620065780f95a03e5580195201a5380294a00a518069420124f80093a0024d8009320224b80892d00e1f40887900e1d4118710021b4038650460a41182100e0740781900e0540781101a492702480129100295801a5400694c0625201894401a50001a6c02a9900097c0265d00f93c0064b001a6c00698001a500065b00a9580065400295801a5400294400249006a5c00a9500097c0265d00196c9ac5919314c0025126a13c00a4b26901800e0500793000e4b00792000e0e00783000e0900792800e4900087c0261d01183c00e0b000d6f0035ac00d6700358c00c6f0031ac00c6700318c01c5f9bd16c02c5700714c00b6f002dac00b67002d8c01b5f03ed6c08b57006d4c08b4f00ad2c02b478d4d0c00a6f0029ac00a6a00299c00a6600298c01a5f006979e425b01295c01a5300694804a4f00a92c02a4769490c04a3f0228ec08a3a0128dc08a360028cc0096f0025b80096b0025a800967002598009630025880195f00657a6e15b02a56a6d15702a5580195300654a6c14f01a5380294b00a5280294700a51a6814301a5080493f0124f80093b0024e8009370024d8009330024c80892f0224b80892d0021bc0086b00219c0086300617c1a85b00e15c0185300e13c0284b00a11cdb04300e0fc0883b00e0dca203300e0bc0482b1500a4038270d808c3502100e07c0381d99c06c0781900e05c0381599804c078110035be7f56e0035b40fc6fa291b401c6b0071a408c6703719401c6300718400c5f00316c00c5700314c02b6fa24db802b6d00adb008b6b01ada402b6700ad9687363a10d8806b61a0cd8000b5f002d6c00b57002d4c01b4fa00d2c02b47006d0c00a6f0029b800a6d00297c00a5e00296e7f25900294c00a5200294401a4f03e92e6224a02291e5c24600690c08a3f00a8ec02a378d08ce7816f0125b40896b5945a408967012596711639945840095f00256c0095700254c0194f78852dc614700650db513f00a4ec029376884cd8512f0224ac0892750848c0386f00e1b40886b01e1a40386700e1941186301e1840085f0021740085b00215c0385500214c0184f06a12c0384700610c0383f00a0ec028373680cc0382f0220ac0382728408c0381f14806c038170cc04c00d6f0035ac00d6700358c00c6f0031ac00c6700318c01c5f00716c01c5700714c00b6f002db800b6d002dac00b67016d9400b63002d8801b57006d5805b55016d3c02b4b00ad1c05b4300299c00a6601699401a5f00697801a5d00296c01a5701695401a5300694805a4f00a92c02a4701690c00a3f0028f401a3b0068e800a370028d800a350028d000a330025bc0096b00259c0096300657c0195b00655c0195304a53c0294b00a51c129430164fc0593b0164dc059330164bc0592b01649c059230021bc0086b00219c0086300617c0185b00615c0185300e13c0284b00a11c1284300e0fc0583b00e0dc0583300e0bc0582b00e09c0582300e07c1681b00e05c168130035bc05d6e0035b400c6f0071ac01c6900719c01c6300718400c5f00316c00c5700314c02b6f03edb808b6b00ad9c0fb6303ed8800b5f002d6c00b57002d4c01b4f006d2c01b47006d0c0fa6f03e9b80fa6d00297c00a5e00296c00a5700294c00a5200691c01a460229140fa3f00a8ec02a370168cc0f96f0225ac0896703e58c0095f00256c0095700254c0194f00652c0194700650c1793f00a4ec0293705e4cc0592f03e4ac0f92701648c0386f0221ac0386703e18c0085f0021740085b00215c0385500214c0184f00612c0184700610c0383f00a0ec0283705e0cc0382f03e0ac0382701608c0381f06a06c0381706a04c00d6f0175b800d6d0031bc00c6d0031ac00c6900719c01c6500318c00c6100317c00c5d00316c00c5700715400c5300adbc02b6d026dac06b6900ad9c02b65026d8c06b61002d7c00b5b026d6400b57002d4c00b51006d3c01b4b006d1c01b430029bc00a6d0069ac01a6900299c00a6500298c00a6100297c00a5b01696400a5700294c00a5100693c00a4b00691c01a4303a8fc02a3b00a8dc05a330265bc0496d0265ac0996902659c0496502658c1396100257c0095d00256c009570265540095300653c0194b00651c0194305e4fc0293b00a4dc179330164bc0e92b03a49c0592300e1bc0386d0261ac0786900e19c0386502618c0786100217c0085d00216c0085700e1540085300613c0184b00611c0184300e0fc0283b00a0dc1183300e0bc0e82b00e09c0582300e07c1181b00e05c118130035bc01d6b00759c00d630031bc17c6b00b19c00c6300717c01c5b00715c01c53002dbc05b6b03ed9c00b63006d7c01b5b006d5c01b5303ed3c02b4b00ad1c05b430029bc19a6b01299c00a6300697c01a5b00696801a5700695801a5301293c02a4b00a91da12430128fc05a3e0068ec04a370168cc05a320025bc0096e03e5ac0996a03e59c0996600258c0096200657c0195e00656c0195a00655c0195600654c0195203e53c0694e00a52c0294a00a51c0294603e50c069420064fc0193e0064ec0193a0124dc049360064cc019320164bc0592e0164b40086f0661ac0386700218c0185f00616c0185700614c0384f00a12c0284706e10c0383f03e0ec038370160cc0382f0120ac038270c808c0381f00e0740f81b01e0640381700e0540f81301e04400d6f0075ac01d6700358c00c6f05f1ac02c6700318c01c5f00716c01c5700714c00b6f016dae6336a03ed9e62366002d8c01b5f006d7801b5d006d5e5b355006d4c01b5203ed3c02b4b00ad1c05b430029bc00a6e0169ac0da6a03e99e6126600298c00a6200695c01a5696c9540fa4f01a93802a4b00a92802a4700a91805a4301a90801a3f0068f801a3d0025be1316b7c459c0096300657c0195b00655c019536d053c0294b00a51da01430164fc0f93b03e4dc059330164bc0492d03e4ae6012903e49c0492501648d231210021bd1906b00e19c0086300617c0185b00615c0185300e13c0284b00a11c1b84300e0fc0f83b00e0dc0583300e0bc0382d03e0ac0782900e09c0382501608c0782100e07c5101b00e05c31013 18 262143 7 127 11 2047 22 4194303
def cc_38_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d3cb0bbda0f503e76f7b630e97adb7b6b3ae960ad6be4616176ab2a04f3e490db50676a0a843cb946b5c4bbf594467219de369946ac48aece1560e29a243a328563c0ac0014820162600058 0x35bc01d6e0035b400c6f0031b800c6d00317c00c5e00316c01c5900314c00c5200314402b6f00adb409b6b01ada402b6700ad940db6301ad8400b5f002d6c00b57002d4c01b4f006d2c01b47006d0c0da6fa889b409a6b0369a409a670369940da63a8098400a5f00296c00a5700294c01a4f00692c01a4700690c19a3f00a8ec02a378d88cc0d96f0125b40996b0365a4099670125940d963a7c5840095f00256c0095700254c0194f00652c0194700650dbb13f00a4ec029376a04cd8c12f0664ac1992752c48c0386f00e1b40986b01e1a40386700e1940d86301e1840085f00216c0085700214c0184f00612c0184700610c0383f00a0ec028373700cc0382f0660ac0382729c08c0381f16806c038170f804c00d6f0035b800d6b0035a801d690075a000d6700359800d6300358800d610031bc00c6b0031a801c6900319c00c6600318c00c6100717c06c5e00717400b6f002dac00b67002d8c01b5f006d7400b5b002d6400b57002d5400b53002d4401b4f006d2c02b49002d1c01b43006d0400a6f0029ac00a6700298c0aa5f0229740aa5b0169640aa570229540aa5301694401a4f00693401a4b00691c0aa4500690c02a3f00a8ec02a3700a8cc0096f0025ac0096700258c0a95f0125740a95b02a5640a9570125540a9530565440194f00652c0a94900651c019430065040293f00a4ec0293700a4cd8b12f0664ac1992752848c0086f0021ac0086700218c0385f00e1740a85b01e1640385700e1540a85301e1440184f00612c0a84900611c018430061040283f00a0ec0283700a0cc0382f0620ac0382706208c0381f06206c0381706204c06c5a00b15817a5a05e95802a4a00a91805a3e0168c80096e0025a8009660025880195e02a5680a9560065480294e00a5280294600a5080593e0124e8049360164c80592e0164b41682905a0840381d01e0640381501e04400d6f0035ac00d6700358c00c6f0031b800c6b00319c00c6300318801c5f00b16c06c5a00b15c02c5600714c00b6f002dac00b6a002d9c00b66002d8c01b5f016d6c05b57006d4c02b4f00ad3800b4b00ad1c02b4300ad0800a6f0029b800a6b0029a800a6700299800a6300298801a5f00697805a5b01696805a5702a95801a5300694800a4f00293800a4b00292802a4700a91800a4300290805a3f0168f805a3d0025bc0096b00259c0096300657c1795b05e55c0195300a53c0294b00a51c029430164fc0593b0164dc059330164bc0492d0164ae9c12901649c0492501648c059210021bc0086b00219c0086300617c1685b00e15c0185300a13c0284b00a11c0284300e0fc0583b00e0dc0583300e0bc0382d0160ac0782900e09c0382501608c0582100e07c1681b00e05c168130228e808a360025b80096a002598009620065780a95a02a5580195200a5380294a00a518029420124f80693a01a4d8049320224b80892d00e0740781900e054078110035bc00d6b00359c00d630031bc00c6b00319c00c6300717c02c5b00b15c01c53002dbc00b6e002dac00b6a002d9c00b66002d8c00b62006d7c01b5e022d6c0ab5a022d5c08b56006d4c01b52002d3c00b4e00ad2c02b4a002d1c00b46002d0c00b420029bc00a6b0029a800a6700299800a6300697c08a5b02295c01a5300a93c02a4e00a92c00a4700a90c02a4201a8fc06a3e01a8f40096f0025ac0096700258c0195f03e56c0f95700654c0294f00a52c0294700a50c0893f0124f40893b0224e4089370124d408933a684c40892f0224ac0892702248c0086f0021ac0086700218c0185f03e16c0385700614c0284f00a12c0284700a10c0383f00e0f40883b01e0e40383700e0d40883301e0c40382f0220ac0382702208c0381f16006c038170f004c00d6f0035ac00d6700358c00c6f0031ac00c6700318c01c5f00b16c06c5a00b15c02c5600714c00b6f002dac00b67002d8c01b5f05ed6c17b57006d4c02b4f00ad2c02b4700ad0c00a6f0029ac00a6a00299c00a6600298c01a5f05e96c04a5700694c02a4f00a93800a4b00a91c02a4300a90804a3f5f88ec04a375248cc0096f0025b80096b0025a800967002598009630025880195f0065781795b02a5681795702a558019530065480094f0025380094b0025280294700a518009430025081793f0164f81793b0224e8179370224d8179330164c80692f01a4b80692d0021bc0086b00219c0086300617c1785b00e15c0185300a13c0284b00a11c0284300e0fcb803b00e0dca503300e0bc0482b00e09c3b02300e07c0381d05e06c0781900e05c0381505e04c078110035bc00d6b0075a400d6700358c00d610031bc00c6e0031b400c6700b19400c6300318801c5f00b16c06c5a00b15c02c5600714c00b67002d9802b65006d7c01b5e01ad6c06b5a01ad5e9d356006d4c01b52002d3c00b4e002d3400a6f0029ac00a6700298c01a5f05e96c17a5700694c02a4f00a92c02a4700a90c06a3f01a8f406a3ba6c8e406a37a648d406a3301a8c40096f0025ac0096700258c0195f05e56c1795700654c0294f00a52c0294700a50c0693f0124f40693ba604e4069370124d40693301a4c58a12f5f44ad5912752048c0086f0021ac0086700218c0185f05e16c0385700614c0284f00a12c0284700a10c0383f00e0f40683b01e0e40383700e0d40683301a0c40382f2dc0ac0382729008c0381f15c06c038170e804c00d6f01b5b800d6d0031bc00c6d0031ac00c6900719c01c6500318c00c6100317c00c5d00316c00c5700715400c53002dbc00b6d006dac01b69002d9c00b65002d8c00b61002d7c00b5b00ad6400b57002d4c00b51006d3c00b4b006d1c01b430269bc08a6d0269ac05a6902699c08a6502698c05a6100297c00a5b00295c00a5300693c01a4b00691c01a4300a8fc02a3b00a8dc02a330265bc0496d0265ac0996902659c0496502658c1396100257c0095b00255c0095300653c0194b00651c0194300a4fc0293b00a4dc029336244bc1992b06649d4712300e1bc0386d0261ac0786900e19c0386502618c0786100217c0085b00215c0085300613c0184b00611c0184300a0fc0283b00a0dc0283300e0bc1182b00e09c1182300e07c1181b00e05c118130168f805a320025b80996a026598009620065780195a0065580195200a5380294a00a518029420164f80493a0124d8059320164b80592d00e0740781900e054078110035bc01d6b00759c00d630031bc02c6b00b19c00c6300717c01c5b00715c01c53002dbc05b6b016d9c00b63006d7c01b5b006d6801b57006d5801b5300ad3c02b4e006d2c02b4700ad0c02b420029bc00a6e0169ac05a6a01699c09a6600298c00a6200697c01a5e00696c01a5a00695c01a5600694c01a5200693c01a4e00692c01a4a00a91c02a4600690c01a420168fc05a3e0168f40096f8585adf516700258c0195f00656c0195700654c0294f00a52c0294900a51c0294301a5040593f0164ec059370164cc0592f0124b40592ba544a405927012494059230164840086f0521ac0386700218c0185f00616c0185700614c0284f00a12c0284700a10c0383f0160ec038370160cc0382f00e0b40582b01e0a40382700e094058230160840381f05a06c0381705a04c02b4901ad040ea6a03a99801a5e00694808a3a0228d80096e0265a8099660025880195e006568019560065480294e00a5280294600a5080493e01a4e8069360124c80892e0224b4188290620840381d01e0640381501e04400d6f0075ac01d6700358c00c6f00b1ac02c6700318c01c5f00717401c5b00715c02c5500714c00b6f002db808b6b026da808b67022d9800b63002d8801b5f006d7801b5b006d6801b57006d5801b53006d4801b4f006d3802b4b00ad2802b49006d1c01b46006d0c01b42006d0401b400029bc08a6b02299c00a6300697c01a5b00696801a5700695801a5300a93c02a4e00a92c02a4900691c02a4300a90806a4101a8fc06a3e01a8f40096f03a5ac0e96700258c0195f00656c0195700654c0294f00a52c0294700a50c0893f0124f40893b0224e4089370124d408933a4c4c40892f0224ac0892702248c0086f03a1ac0386700218c0185f00616c0185700614c0284f00a12c0284700a10c0383f00e0f40883b01e0e40383700e0d40883301e0c40382f0220ac0382702208c0381f06206c0381706204c00d6f0075ac01d6700358c00c6f00b1ac02c6700318c01c5f00716c01c5700714c00b6fa3cdae81367002d8c01b5f006d6c01b57006d4c02b4f00ad2c02b4900ad1c02b4301ad0400a6f8549ac04a6700298c01a5f00696c01a5a00695c01a5600694c02a4f00a93801a4b00a91c02a4300a90804a3f5f08ec04a375188cc0096f0025b81896b0265a818967026598009630025880195f0065780195b00656801957006558019530065480194f0065380194b0065280294700a518019430065081893f0164f81893b0224e8189370224d8189330164c80692f01a4b80692d0021bc1486b00e19c0086300617c0185b00615c0185300a13c0284b00a11c0284300e0fc1883b00e0dc1883300e0bc0482b00e09c1882300e07c0381d06206c0781900e05c0381506204c078110035bc01d6b00759c00d630031bc02c6b01b1a802c6700b19800c6300717c01c5e00717401c5700b15401c5300714800b6f002db806b6b01ada806b67a58d9800b63002d8801b57006d5802b55006d3c01b4e006d3400a6fa389ae8026700298c01a5f00696c01a5700694c02a4f00a92c02a4900a91c02a4301a90406a3f01a8f406a3ba508e406a37a488d406a3301a8c40096f8505adf416700258c0195f00656c0195700654c0294f00a52c0294900a51c0294301a5040693f0124f40693ba444e4069370124d40693301a4c58812f5ec4ad5812751448c0086f0521ac0386700218c0185f00616c0185700614c0284f00e1340284b00a11c0284500a10c0383f00e0f40683b01e0e40383700e0d40683301a0c40382f0620ac0382706208c0381f06206c0381706204c0593c03a4e00e9340164c000d7a0035d801d6e0075b402d6500758800c7e0031e800c760031c801c6600b19401c5e00717400b7e002df40fb75002dc801b6a006d9802b59016d4406b4d016d2408b45016d0400a7603e9d401a6e0069a801a6600698802a5e00a96802a5900a96002a5600a94805a5101a94006a4e01a93406a4c01a92805a4901692006a4603a9140ea4401a90805a4101690000a3e0028f40295901a5440494da3c5240494501a5040492d0664a40492504a4840385d00a1540384d01e1240384501a1040382d01e0a40382501e08400d6f0035b800d6b0035a800d6700359800d6300358800c6f0031ac00c6a00319c00c6600318c01c5f01717801c5d002dbc00b6b002d9c00b6300ad7c02b5d02ad6c06b5900ad5c02b5502ad4c06b51006d3c01b4d006d2c01b4700ad1401b430029bc00a6b00299c00a6300697c01a5d00296c00a5900295c00a5500294c00a5100693c01a4b01692400a4700690c01a4103a8fc02a3b00a8dc05a330025bc0096b00259c0096302a57c0495d02a56c0a95902a55c0495502a54c1595100653c0194d00652c0194702a514019430424fc0293b00a4dc109330164bc0e92b03a49c059230021bc0086b00219c0086300e17c0385d02a16c0785900e15c0385502a14c0785100613c0184b02a1240184700610c0184100e0fc0283b00a0dc1083300e0bc0e82b00e09c0582300e07c1a81b00e05c1a8130035bc00d6b00359c00d630031bc00c6b00319c00c6300717c19c5b00b15c01c53002dbc00b6b002d9c00b63006d7c05b5b03ad5c01b5303ad3c02b4b00ad1c05b430029bc00a6b0029a800a6700299800a6300697c19a5b01295c01a5301293c02a4b00a91da72430128fc05a3e0028ec04a370168cc05a320025bc0096e0025ac0096a00259c0096600258c0096200657c0195e03a56c0a95a03a55c0a95600654c0195203a53c0694e00a52c0294a00a51c0294603a50c069420024fc0093e0024ec0093a0124dc049360024cc009320164bc0592e0164b40086f0021ac0086700218c0185f06616c0385700614c0384f00a12c0284706e10c0383f03a0ec038370160cc0382f0120ac038270e408c0381f00e0740e81b01e0640381700e0540e81301e04400d6f0035ac00d6700358c00c6f0031ac00c6700318c01c5fa3916c02c5700714c00b6f002db800b6d002d9e7f365002d8c00b62006d7c05b5b98cd680eb57974d5801b5303ad3c02b4b00ad1c05b4300299c00a669fc99401a5f00697805a5b0369680ea57a3495801a530069480ea4f01a93802a4b00a92802a4700a91805a4301a90800a3f0028f800a3d0025bc0096b00259c0096300657de615b72455c019536e053c0294b00a51da61430164fc0e93b03a4dc059330164bc0492d03a4ae8c12903a49c0492501648d291210021bc0086b00219c0086300617c1a85b00e15c0185300e13c0284b00a11c1b84300e0fc0e83b00e0dc0583300e0bc0382d03a0ac0782900e09c0382501608c0782100e07c5601b00e05c380130035bc00d6e0035ac00d6a00359c00d6600358c00d620031bc00c6b0031a800c6700319800c6300715c08c5600715400b6f002dac00b67002d8c02b5f00ad740ab5b01ad6402b5700ad540ab5301ad4401b4f006d2c01b47006d0c00a6f0029ac00a6700298c00a5f00297401a5b00696400a5700295400a5300294401a4f00693400a4b00691c08a4500690c08a3f00a8ec02a3703e8cc0096f0025ac0096700258c0a95f0125740a95b03e5640a9570125540a95302a5440194f00652c0a94900651c019430065041093f00a4ec029370424cc0f92f0224ac0892703e48c0086f0021ac0086700218c0385f00e1740a85b01e1640385700e1540a85301e1440184f00612c0a84900611c018430061040383f00a0ec028370420cc0382f0220ac0382703e08c0381f06a06c0381706a04c00d6f0235b800d6d00b1bc08c6e00b1b406c6c00317c00c5b00315c00c53022dbc0fb6d006dac01b69022d9c08b65006d8c01b61002d7c00b5b002d5c00b5300ad3c01b4b00ad1c01b430029bc00a6e0029b400a5f00297800a5b02296400a5300294800a5100293c02a4b00291c00a430068fc08a3b03e8e808a370228d801a330225be7e16d0225ac0896902259c0896502258e7716100257c0095b00255c0095300a53c0294b00a51c029430064fc0f93b03e4dc019330224bc0892b02249c0892300e1bc0386d0221ac0886900e19c0386502218c1186100217c0085d00216c0085700e1540085300a13c0284b00a11c028430060fc0f83b00e0dc0183300e0bc0882b00e09c0882300e07c1181b00e05c1181300b1f000c709f49f26a27000a5f0029780125d00297001a53008e7e0039f40fd7d0075e408d750075c402c7e00b1f402c7c01b1e802c7901b1e002c7600b1d402c740031b800c6a00319800c6200717806c5a00b15801c5200adf802b7d00adf000b6e002da800b66002d8801b5e01ad680fb56006d4802b4e01ad3400a7e0029f400a6e0229a400a620029840fa5a02295806a4d00a92402a4500290400a3d00a8e400a350028c67c17d0225e4089759d85c40694d00a5240294501a5040493da204e40493501a4c40387d0221e4038750461c40086d00e1940384d00a1240284501a1040383d01e0e40383501a0c402c7c9e89f2752709ec5f0089780125d00297000b1f008c780131d27347000adf008a4c00a9000497c9d05c000d6f0235b800d6d0231bc0fc6d0071ac01c6902319c08c6500718c01c6100317c00c5b00315c00c5300adbc02b6e00adb402b6c002d7c00b5b002d5c00b53006d3c06b4b03ed1c01b430029bc00a6e0029b400a5f00297800a5b02296400a5300294800a5100693c08a4b03e92808a4702291801a430028fc02a3b0028dc00a330225be7916d0225ac0896902259c0896502258e7216100257c0095b00255c0095300653c0f94b03e51c0194301a4fe8613ba144dc069330224bc0892b02249c0892300e1bc0386d0221ac0886900e19c0386502218c1186100217c0085d00216c0085700e1540085300613c0f84b00e11c0184300e0fc1183b00e0dc0683300e0bc0882b00e09c0882300e07c1181b00e05c1181300317c00c5b00315c00c53002d7c00b5b002d5c00b53006d3c06b4b01ad1c01b4300297c00a5b00295c00a5300693c0fa4b02291c01a430028fc02a3b0028dc00a3300257c0095b00255c0095300653de514b71c51c0194301a4fc0693b01a4dc0693361c4bc0892b02249d4412300217c0085b00215c0085300613c1a84b00e11c0184300e0fc0683b00e0dc0683300e0bc0882b00e09ca302300e07c5501b00e05c3701300b1f006c700129f270270a085f0089780225d01897003f9f800e7d0075f401d790075d401d7100b1f802c7d00b1f002c7900b1d406c7200b1c406c700031a800c6600717801c5d00b15401c5203edf806b7d062df006b7a01ade406b78022dd806b75022dd006b7201adc406b70002db800b6a002d9800b62006d5802b55006d3801b4d0029f800a7d0029b80fa6900298800a6100696801a5600a92406a4101a8f405a390228d405a310125f40f9790125d66f17100a524069410124f6811390124d40693100e1f40787900e1d4078710021b40386500e1340284500e0f40783900e0d4068310235bc01d6b02359c01d6300b1bc08c6e0231ac02c6702318c08c6200717c0fc5b00b15c01c53002dbc00b6e002db401b5f016d6c05b5a016d5c08b56006d4c05b4f00ad2c02b47016d0c00a6f0029b800a6d0029b001a5f01696c05a5700694c05a4f00a92c02a4701690c00a3f0028f800a3d0225bc0896b02259c0896300657c0f95b03e55c0195304a53c0294b00a51c129430164fc0593b0164dc059330164bc0592b01649c0592300e1bc0886b00e19c0886300617c0f85b00e15c0185300e13c0284b00a11c1184300e0fc0583b00e0dc0583300e0bc0382d0160ac0382700e0940582300e07c1181b00e05c11813 19 524287 7 127 11 2047 22 4194303
def cc_38_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xad98786b6c1836eb006d 0x8a3a0228d80096e0025a8009660025880195e006568019560065480694e00a5280294601a5080493e0224e8089360124c80892e0224b40381d01e0640381501e04400d6f0035b400d6b0035a400d6700359400d6300358400c6f0031b401c6b0071a400c6700319400c6300318400c5f00316c00c5700314c02b6f00adb408b6b01ada402b6700ad9408b6301ad8400b5f002d6c00b57002d4c01b4f006d2c01b47006d0c08a6702299808a6500297c00a5b00296800a5700295800a5300293c01a4b00692801a4700691801a430228fc02a3b00a8dc08a330225bc0496d0225aea316902259c0496502258c0896100257c0095b00255c0095300653c0194b00651c019436f04fc0293b00a4ddaa1330224bc0892b02249c0892300e1bc0386d0221ac0786900e19c0386502218c0786100217c0085b00215c0085300613c0184b00611c0184300e0fc0283b00a0dcde03300e0bc0882b00e09c0882300e07c5b01b00e05c400130168f805a320025b80096a002598009620065780195a0065580195201a5380294a00a518069420164f80493a0124d8059320164b80592d00e0740781900e054078110035bc00d6b00359c00d630031bc00c6b00319c00c6300717c01c5b00715c01c53002dbc00b6b002da800b67002d9800b63006d7c01b5b006d6801b57006d5800b53016d3c02b4b00ad1c05b430029bc00a6e0029ac00a6a00299c00a6600298c00a6200697c01a5e00296c00a5a00295c00a5600294c00a5201693c06a4e00a92c02a4a00a91c02a4601690c05a420168fc05a3e0168f40096f0025ac0096700258c0195f00656c0195700654c1294f00a52c0294704a50c0593f0164ec059370164cc0592f0124b40592ba844a405927012494059230164840086f0021ac0086700218c0185f00616c0185700614c0384f00a12c0284704a10c0383f0160ec038370160cc0382f00e0b40582b01e0a40382700e094058230160840381f05a06c0381705a04c00d6f0035ac00d6700358c00c6f0031ac00c6700318c01c5f00716c01c5700714c00b6f002dac00b67002d8c01b5f006d6c01b57006d4c19b4f00ad2c02b47066d0c00a6f0029ac00a6a00299c00a6600298c01a5f00696c01a5a00695c01a5600294c04a4f00a92c02a476a490c04a3f0668f819a3b0128dc19a330668c80096f0025b80096b0025a800967002598009630025880195f0065780095b00256800957002558009530025481994f01a5380294b00a5280294700a5181994301a5081993f0164f81993b0224e8199370224d8199330164c80992f0264b80992d0021bc0086b00219c0086300617c0185b00615c0185300e13c0284b00a11cdd04300e0fc1983b00e0dc1983300e0bc0482b00e09c3f02300e07c0381d06606c0781900e05c0381506604c07811 16 65535 7 127 11 2047 22 4194303
def cur_38 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_38_21 (Nat.sub p 672)) (cc_38_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_38_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_38_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_38_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_38_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_38_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_38_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_38_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_38_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_38_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_38_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_38_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_38_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_38_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_38_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_38_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_38_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_38_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_38_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_38_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_38_0 p) (Nat.blt p 32)
def f_38 : Nat → Nat × Nat := unpackForestF 0xa8cb4d3e9b6a12534fa61a7cb080315e986ad4e129a611cd344c69846b4c139005add22d9a9525348a39a4c98d228d69127200b4ba3ca4d1916e8c4ad461290052dccb1b6656dd44139995b1d0a4ee8526f32b62995b05045f28127332b4b9952ccf2df27d2713cb719e9b2cf44ea796e13296f9ca3e4e51c67349539a469cca34e51c2652c73824899a2dccc56e662af3314f9a4b24d24f269031331439980dccc04e652c200a57981b54c0d9a604cd3012900525c795aa3c4d51e2668f124c7857e3c2a72896b944b3ca253e512872881b9483a4a4172510271e1519382ec9c1463c0bd2426d92130c929b2494c12402e8f029c7c5763e2a32126c909304845b23e03f1fa608fcb047c05e3c0a51e05000523c70d9a386ad1c1390051fc3359e352e30cb678c8b0c64182196af0ca668bca8c3295a2d2c3142578a0a7c5050e2905d140438652a43559e254e10d367889304441821a6af0d16b868b3c3c4f21a2b70d1578680dc3404e1925200a3385c9a42ad2615492fcc5b7e5adc20986102d9080607e5abc1a9260d28afcb4f819b240c8e6094cb032388189ac0c4d1f9686fc95680da4bf253e012bcfc93f7e49f3fc921fb2bcfe14e7ec203f24ddf926c0095b7a236bec9f1f5472f434b7a136bd0985e8496f7d707bc283d091de847ef4a7c7a52a3d4565e9250f4233004abb98dade38e0f1a7178cbe398d9de1492e634f7791cbbc4d1cc686ee14e73135b989a9cc4cce61667309fbac5adcc27cea4507309bb984d9cd49ce84507352339c511cd09ce601b004a5b7f5a9bf4d6e3d7071db837e99dbf4badfa516fd1fb82db1c14d8dfa336fcb500251dbd6e8de27d6b6b3b5ad99ad6acd6a6b6d9bf36cdf1ad4ced6a5b6c5b6362581b10c0d6a576beb3b5a8e5ad46a0093f6acba352df5a94e2c756769d1cb1cdada34e2d197e68cbe31cd9da1472c735b67130b389819c2d8ce060639abb349198e4d6cc2466392db1c5998e2acc856764cb0b20d99902d6c815b6389f31c4d801266c056762e333011ad898ecc045b61a3830c9f1806cec1a6c60c30300d5d804ccc025600497afc9255b8d6be24956e2daf4579786c8bc13456da1aea53575298ada6b5c8a6ae45315b4b6b5b6a5acbb2dc5b16b2ccb61355aca62b690d5b47cb414c59921acc4b95b2d4b213c58c99ab65996125cad95a56cab2b653d5b25cae25e56c0d8024ad4d8d6a6c5b535b529ad694d680aa352549322a49314d486a735b53d2a29c8cd4d0600092746eb3a93199494928dc6b51a3b28c9251b8b6a1c7050cbe236d9d402d8a006046daba749993a49a9d2454ec9ea749111b4d699b7a4cd3b2669353348a9a13d4cd2223696d3168896b7a4b53b25a9992d4888da434ac9e2368d91b2d493d7d49d34a3659d252668d96646cad2419e9204b29017646caba365591b25e8d92e46c9680248cfe6b68c2613f9ab9fc96cfe4ae7f23f3f91d9fc8dcfe4668792f43c919fc1590d2688495b42d3621255d092527f03e41c989fc0d8ff6b681a6040cb61fed5cff4b67fa3b3fd199fc0b8010b67034f3ed1c9c0d0ce049e702433811f9c08ecf58a070237381199e24bcf1246700663bc949c00f8ed6907494f3aca61d250ce926270036385a79ca8e0e526870b43385219c28ece14667002e004259badf4dd4e25d56736d38974d9cd94c25d35735d231749acd56fa5d26734d2317496cd16da5d2572e91d9748dcba0cc5d05630ab39944d0c22d66427c308b398c4d0c22b66226c308ab9844a4ba07c601312e81b17c9c0bbace5da6b2ed2d9740b8010665c2492a635952d38a968454a6b2a533964098a94b654a572a52795290ca90cc548562a93595496ca905c0082b17ab394c090a54922f46b28a381449c45e6ce50261179ab8bcd385e6844e02417935932df0990f82f2672581312c0905e4b64a06c1792b9241105e49e480241792191c0905e47645c5022c260bc8dc892c22f06621c9c8eed4c852a23ba471dcaf8ee54c772963b9471fdb70ee4fc7d2dc3b9331ecb70ee4ac786c43c3401dc938bc1905e0ac2fd671cd240bf1ac708e03827017db38dc9805f6ae2fa6b17d2d8be9685f4ac2fa4319c9e0be5ac5f2ce3236417cad8c49605f2ae2f94f17ca18bc0b8010462e07416dbe88759c590982c34510e35886dac538e029a7014c3e086d9c436b62786e13c36086d5c4369e2605e129b20940d04368621a4210c3308615845ace2183e10c1b00206c410e81fb7d0fd3880559c3d0981db450ed248051ac394720136b0d2380689c4344e01a07c009b38648e4026b6172610b83705c1b0026ae0134f0ac2f050d902847214034009a184c918024d6122460092d8049382148c0124300921036de81b6a40da6a06d330048ec196880bb6a05d330048cc152f80992b04c9180419810256081230082b00d59c0d2a203356018b580c56c072b40395601c9a80c4e40207c0194300c908040d8010260003f 10 11
set_option maxHeartbeats 0 in
theorem rc_38 : dagCheckRootsV4 fullMask g_38 ep_38 676 bds_38 (dagTraceF fullMask rootStock 10 f_38) (cur_38 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_21 : treeBlockF 672 676 (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) = true := by decide +kernel
theorem nj_38_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_38_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_38_1 h1 h2)
theorem nj_38_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) i = true := block_join nj_38_1 (fun _ h1 h2 => treeBlockF_at nb_38_2 h1 h2)
theorem nj_38_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) i = true := block_join nj_38_2 (fun _ h1 h2 => treeBlockF_at nb_38_3 h1 h2)
theorem nj_38_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) i = true := block_join nj_38_3 (fun _ h1 h2 => treeBlockF_at nb_38_4 h1 h2)
theorem nj_38_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) i = true := block_join nj_38_4 (fun _ h1 h2 => treeBlockF_at nb_38_5 h1 h2)
theorem nj_38_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) i = true := block_join nj_38_5 (fun _ h1 h2 => treeBlockF_at nb_38_6 h1 h2)
theorem nj_38_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) i = true := block_join nj_38_6 (fun _ h1 h2 => treeBlockF_at nb_38_7 h1 h2)
theorem nj_38_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) i = true := block_join nj_38_7 (fun _ h1 h2 => treeBlockF_at nb_38_8 h1 h2)
theorem nj_38_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) i = true := block_join nj_38_8 (fun _ h1 h2 => treeBlockF_at nb_38_9 h1 h2)
theorem nj_38_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) i = true := block_join nj_38_9 (fun _ h1 h2 => treeBlockF_at nb_38_10 h1 h2)
theorem nj_38_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) i = true := block_join nj_38_10 (fun _ h1 h2 => treeBlockF_at nb_38_11 h1 h2)
theorem nj_38_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) i = true := block_join nj_38_11 (fun _ h1 h2 => treeBlockF_at nb_38_12 h1 h2)
theorem nj_38_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) i = true := block_join nj_38_12 (fun _ h1 h2 => treeBlockF_at nb_38_13 h1 h2)
theorem nj_38_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) i = true := block_join nj_38_13 (fun _ h1 h2 => treeBlockF_at nb_38_14 h1 h2)
theorem nj_38_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) i = true := block_join nj_38_14 (fun _ h1 h2 => treeBlockF_at nb_38_15 h1 h2)
theorem nj_38_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) i = true := block_join nj_38_15 (fun _ h1 h2 => treeBlockF_at nb_38_16 h1 h2)
theorem nj_38_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) i = true := block_join nj_38_16 (fun _ h1 h2 => treeBlockF_at nb_38_17 h1 h2)
theorem nj_38_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) i = true := block_join nj_38_17 (fun _ h1 h2 => treeBlockF_at nb_38_18 h1 h2)
theorem nj_38_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) i = true := block_join nj_38_18 (fun _ h1 h2 => treeBlockF_at nb_38_19 h1 h2)
theorem nj_38_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) i = true := block_join nj_38_19 (fun _ h1 h2 => treeBlockF_at nb_38_20 h1 h2)
theorem nj_38_21 : ∀ i, 0 ≤ i → i < 676 → (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) i = true := block_join nj_38_20 (fun _ h1 h2 => treeBlockF_at nb_38_21 h1 h2)
theorem nc_38 : ∀ i, 0 ≤ i → i < 676 → (dagCheckNodeV4 fullMask g_38 ep_38 bds_38 676 (dagTraceF fullMask rootStock 10 f_38) cur_38) i = true := nj_38_21
theorem lb_38 : LowerBin fullMask rootStock g_38 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_38 kn_38 sub_38 gl_38 rc_38 nc_38

def wg : List Gate := [⟨GateOp.and, [1, 3]⟩, ⟨GateOp.and, [6, 4]⟩, ⟨GateOp.or, [3, 2]⟩, ⟨GateOp.and, [8, 5]⟩, ⟨GateOp.or, [9, 6]⟩, ⟨GateOp.or, [5, 3]⟩, ⟨GateOp.and, [1, 2]⟩, ⟨GateOp.or, [12, 7]⟩, ⟨GateOp.and, [0, 11]⟩, ⟨GateOp.or, [14, 13]⟩, ⟨GateOp.or, [4, 10]⟩, ⟨GateOp.and, [16, 15]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4008372960 * 2 ^ 32 + 4005611520) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4008372960 * 2 ^ 32 + 4005611520)) (12 - 1) := by
  rw [show canon fullMask (4008372960 * 2 ^ 32 + 4005611520) = g_38 by decide]
  exact lb_38

end PEqualNP.Outside.L_meta_92245

theorem PEqualNP.Outside.L_meta_92245 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008372960 * 2 ^ 32 + 4005611520) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008372960 * 2 ^ 32 + 4005611520) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_92245.table2_from_lowerBin (4008372960 * 2 ^ 32 + 4005611520) 12 PEqualNP.Outside.L_meta_92245.root_lb PEqualNP.Outside.L_meta_92245.wg 17 rfl PEqualNP.Outside.L_meta_92245.wfits PEqualNP.Outside.L_meta_92245.weval
