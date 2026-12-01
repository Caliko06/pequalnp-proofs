import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123280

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

def m_0 : Nat := 0xaaaa
def s_0 : List Nat := [0x2222, 0xa0a, 0xaa]
def g_0 : Nat := 0x22a
def ep_0 : Nat := 0x28000000000000020800000000000002200000000000000000
theorem epk_0 : ep_0 = edgePack 0xaaaa g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0xaaaa &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xaaaa0000aaaa
def s_1 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_1 : Nat := 0x2a0000022a
def ep_1 : Nat := 0x20000000000000000000000002a00000028000000080000020800000020000002200000000000000000
theorem epk_1 : ep_1 = edgePack 0xaaaa0000aaaa g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_1 : KnownBin bds_1 := by
  intro b hb; simp only [bds_1, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_1 : ∀ b ∈ bds_1, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_1, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_1 : ∀ b ∈ bds_1, canon b.1 g_1 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_1, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_1 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_1 : dagCheckRootsV4 m_1 g_1 ep_1 0 bds_1 (dagTraceF m_1 s_1 4 f_1) (cur_1 0) s_1 4 = true := by decide +kernel
theorem nc_1 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_1 g_1 ep_1 bds_1 0 (dagTraceF m_1 s_1 4 f_1) cur_1 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_1 : LowerBin m_1 s_1 g_1 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_1 kn_1 sub_1 gl_1 rc_1 nc_1

def m_2 : Nat := 0xff000000ff00
def s_2 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_2 : Nat := 0x150000005700
def ep_2 : Nat := 0x420000000000000000000000000000000000000004000000020000001000000002000000150000005400
theorem epk_2 : ep_2 = edgePack 0xff000000ff00 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
theorem gl_2 : ∀ b ∈ bds_2, canon b.1 g_2 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_2] at hb
def cc_2_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_2_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_2_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_2 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_2_2 (Nat.sub p 64)) (cc_2_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_2_0 p) (Nat.blt p 32)
def f_2 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_2 : dagCheckRootsV4 m_2 g_2 ep_2 64 bds_2 (dagTraceF m_2 s_2 5 f_2) (cur_2 0) s_2 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_0 : treeBlockF 0 32 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 64 (dagTraceF m_2 s_2 5 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_1 : treeBlockF 32 64 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 64 (dagTraceF m_2 s_2 5 f_2) cur_2) = true := by decide +kernel
theorem nj_2_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 64 (dagTraceF m_2 s_2 5 f_2) cur_2) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_2_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_2_1 h1 h2)
theorem nc_2 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 64 (dagTraceF m_2 s_2 5 f_2) cur_2) i = true := nj_2_1
theorem lb_2 : LowerBin m_2 s_2 g_2 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_2 kn_2 sub_2 gl_2 rc_2 nc_2

def m_3 : Nat := 0xaaaaaaaa
def s_3 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_3 : Nat := 0x20a022a
def ep_3 : Nat := 0x20000000000008002800000000020a020800000000020002200000000000000000
theorem epk_3 : ep_3 = edgePack 0xaaaaaaaa g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_3 : KnownBin bds_3 := by
  intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_3 : ∀ b ∈ bds_3, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_3 : ∀ b ∈ bds_3, canon b.1 g_3 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_3 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_3 : dagCheckRootsV4 m_3 g_3 ep_3 0 bds_3 (dagTraceF m_3 s_3 4 f_3) (cur_3 0) s_3 4 = true := by decide +kernel
theorem nc_3 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_3 g_3 ep_3 bds_3 0 (dagTraceF m_3 s_3 4 f_3) cur_3 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_3 : LowerBin m_3 s_3 g_3 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_3 kn_3 sub_3 gl_3 rc_3 nc_3

def m_4 : Nat := 0xf0f0f0f0
def s_4 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_4 : Nat := 0x10505070
def ep_4 : Nat := 0x40200000000000400020000000000000000000000000100000200000000010505040
theorem epk_4 : ep_4 = edgePack 0xf0f0f0f0 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
theorem gl_4 : ∀ b ∈ bds_4, canon b.1 g_4 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_4] at hb
def cc_4_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_4_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_4_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_4 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_4_2 (Nat.sub p 64)) (cc_4_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_4_0 p) (Nat.blt p 32)
def f_4 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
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

def m_5 : Nat := 0xaaaaaaaaaaaaaaaa
def s_5 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_5 : Nat := 0xa002a020a022a
def ep_5 : Nat := 0x20002000000002000000020000a002a00080028000a0008020a020800000020020002200000000000000000
theorem epk_5 : ep_5 = edgePack 0xaaaaaaaaaaaaaaaa g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 5, g_1)]
theorem kn_5 : KnownBin bds_5 := by
  intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_5 : ∀ b ∈ bds_5, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_5 : ∀ b ∈ bds_5, canon b.1 g_5 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_5 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_5 : dagCheckRootsV4 m_5 g_5 ep_5 0 bds_5 (dagTraceF m_5 s_5 5 f_5) (cur_5 0) s_5 5 = true := by decide +kernel
theorem nc_5 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_5 g_5 ep_5 bds_5 0 (dagTraceF m_5 s_5 5 f_5) cur_5 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_5 : LowerBin m_5 s_5 g_5 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_5 kn_5 sub_5 gl_5 rc_5 nc_5

def m_6 : Nat := 0xf0f0f0f0f0f0f0f0
def s_6 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_6 : Nat := 0x1010103010505070
def ep_6 : Nat := 0x40404000000020000040200000002000400020000000000000000010101030100000201010100010505040
theorem epk_6 : ep_6 = edgePack 0xf0f0f0f0f0f0f0f0 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 6, g_4)]
theorem kn_6 : KnownBin bds_6 := by
  intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_6 : ∀ b ∈ bds_6, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_6 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 m_6 g_6 ep_6 0 bds_6 (dagTraceF m_6 s_6 6 f_6) (cur_6 0) s_6 6 = true := by decide +kernel
theorem nc_6 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_6 g_6 ep_6 bds_6 0 (dagTraceF m_6 s_6 6 f_6) cur_6 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_6 : LowerBin m_6 s_6 g_6 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def m_7 : Nat := 0xff00ff00ff00ff00
def s_7 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_7 : Nat := 0x1100150013005700
def ep_7 : Nat := 0x200420000000400000044000000000000000000000004000200020011001000130002001100150010005400
theorem epk_7 : ep_7 = edgePack 0xff00ff00ff00ff00 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 6, g_2)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_7 : ∀ b ∈ bds_7, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_7 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 0 bds_7 (dagTraceF m_7 s_7 6 f_7) (cur_7 0) s_7 6 = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_7 g_7 ep_7 bds_7 0 (dagTraceF m_7 s_7 6 f_7) cur_7 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_7 : LowerBin m_7 s_7 g_7 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xffff0000ffff
def s_8 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_8 : Nat := 0x153f0000577f
def ep_8 : Nat := 0x424000000000000000000000002a000000280000040c0000020800001030000002200000150000005440
theorem epk_8 : ep_8 = edgePack 0xffff0000ffff g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 6, g_2)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_8 : ∀ b ∈ bds_8, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 6 f_8) (cur_8 0) s_8 6 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 6 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xffff0000ffff0000
def s_9 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_9 : Nat := 0x111f0000135f0000
def ep_9 : Nat := 0x24000000000000000000000000e0000004c0000000e0000020a000011100000130000001110000010500000
theorem epk_9 : ep_9 = edgePack 0xffff0000ffff0000 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_9] at hb
def cc_9_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe40e40dc2dc0dc0d42d40d40d40d40cc2cc0cc0c42c40c40c40c40bc2bc0bc0b42b40b40b40b40ac2ac0ac0a42068001 0x1e35c3a6a06c0f0d01a164582a8a04c0b090120e13c1a2602c170502a062380a4600c13010226834fce69790d1ee9a1dc24fb64975091e8921cc23f8e477188de2919c014f76296e851dc8a1b813f6e276c04dd6899ac12f56256a049d0891a004f3e0967011cc8219803f2e076500dc88199002f1e0563009c48118801f0e0361005c08098001f 12 4095 6 63 11 2047 19 524287
def cc_9_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0a0a08480808080808080808080565050424040404032303030303030060000 0xfc533e144f4063c014d91635450d09333240c81331040bc062e014a80f290309c57261549453241448c0622014 8 255 3 7 11 2047 18 262143
def cc_9_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0a6a0a0a0a0a0a0a0a076707062606060604440404040242020202020200400 0xc68e31234c24e30134be0e2f034b4d72cb50b0572b950ac172a850a60a29024a04e279349c0e26834969725254920a24024889221a44841220844 8 255 3 7 10 1023 18 262143
def cc_9_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8888200000 0x332e6550 4 15 2 3 7 127 15 32767
def cur_9 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (cc_9_3 (Nat.sub p 96)) (cc_9_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_9_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_9_0 p) (Nat.blt p 32)
def f_9 : Nat → Nat × Nat := unpackForestF 0xb4f02d2f285cca1400b47bc8e2f234bc4e2f134bc0e2f03402d0c0a4f0292eab5caad42a95caa542a85caa1400a47a40a290240290e69389a4d268389a0d00a3f909724254900a24024028ec0a37028ce0a4882912084882110094f78531e14478061e0140252c09470250c093f024ed8c58631418a4c62901884c6210009375c0617014024cc092f024ad483c520c009274457111544453111444406110140248c084f0212ceb5c3ad400847340f0d0340210c083f020ecac582b1400837240b09024020cc082f020ac693c1a4c008271417050540208c081f0206c2a380a8c008170413010440204c001f 7 11
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 105 bds_9 (dagTraceF m_9 s_9 6 f_9) (cur_9 0) s_9 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_0 : treeBlockF 0 32 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 105 (dagTraceF m_9 s_9 6 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_1 : treeBlockF 32 64 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 105 (dagTraceF m_9 s_9 6 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_2 : treeBlockF 64 96 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 105 (dagTraceF m_9 s_9 6 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_3 : treeBlockF 96 105 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 105 (dagTraceF m_9 s_9 6 f_9) cur_9) = true := by decide +kernel
theorem nj_9_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 105 (dagTraceF m_9 s_9 6 f_9) cur_9) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_9_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_9_1 h1 h2)
theorem nj_9_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 105 (dagTraceF m_9 s_9 6 f_9) cur_9) i = true := block_join nj_9_1 (fun _ h1 h2 => treeBlockF_at nb_9_2 h1 h2)
theorem nj_9_3 : ∀ i, 0 ≤ i → i < 105 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 105 (dagTraceF m_9 s_9 6 f_9) cur_9) i = true := block_join nj_9_2 (fun _ h1 h2 => treeBlockF_at nb_9_3 h1 h2)
theorem nc_9 : ∀ i, 0 ≤ i → i < 105 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 105 (dagTraceF m_9 s_9 6 f_9) cur_9) i = true := nj_9_3
theorem lb_9 : LowerBin m_9 s_9 g_9 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xffffffff
def s_10 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_10 : Nat := 0x135f577f
def ep_10 : Nat := 0x442000000000004c002800000000020a020800000000130002200000000010505440
theorem epk_10 : ep_10 = edgePack 0xffffffff g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 6, g_4)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_10 : ∀ b ∈ bds_10, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 6 f_10) (cur_10 0) s_10 6 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 6 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xffffffff00000000
def s_11 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_11 : Nat := 0x111f153f00000000
def ep_11 : Nat := 0x42000000000000e002a00000000000e040c0000000011101030000000001110150000000000
theorem epk_11 : ep_11 = edgePack 0xffffffff00000000 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_11 : KnownBin bds_11 := by intro b hb; simp [bds_11] at hb
theorem sub_11 : ∀ b ∈ bds_11, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_11] at hb
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_11] at hb
def cc_11_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe40e40dc2dc0dc0d42d40d40d40d40cc2cc0cc0c42c40c40c40c40bc2bc0bc0b42b40b40b40b40ac2ac0ac0a42068001 0x1e35c3a6a06c0b0d012164582a8a04c0f0901a0e13c1a2602c1305022062380a4600c170102a6834fce69790d1ee9a1d824fa64974891e8921d023f9e477208de2919c414f86296f051dc8a1b413f5e276b84dd6899ac12f56256a049d0891a004f3e0967011cc8219803f2e076500dc88199002f1e0563009c48118801f0e0361005c08098001f 12 4095 6 63 11 2047 19 524287
def cc_11_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0c0969090828080808064606060604440404040404032303030303030060000 0x84d720b5080971fa507c171e85076061d014708e1ba346c0e1a834665719154620618014540f148304e57131544a5312144460611014 8 255 3 7 10 1023 18 262143
def cc_11_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xb086808080806460606060444040404040404040404016101002000000000000 0x3191c62234c2271804d2f81c5e034b82916c512d02459044ae49958912a814540249c8b13514260a64b1409409924102381446024 8 255 3 7 11 2047 19 524287
def cc_11_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8888200000 0x332e6550 4 15 2 3 7 127 15 32767
def cur_11 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (cc_11_3 (Nat.sub p 96)) (cc_11_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_11_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_11_0 p) (Nat.blt p 32)
def f_11 : Nat → Nat × Nat := unpackForestF 0xb4f02d2f285cca1400b47bc8e2f234bc4e2f134bc0e2f03402d0ec948b2512c848b21100a4fa8932a244a80a2a0240292c0a470290c0a3f028ee4c5893142494c92502484c921000a378c0a23024028cc094f0252deb5c7ad41ea5c7a941e85c7a140094774061d0140250daa386a8d1a8386a0d0093f605718154600618014024ec0937024cc092f024ad483c520c009274457111544453111444406110140248c084f0212ceb5c3ad400847340b0d0240210c083f020ecac582b1400837240f09034020cc082f020ac693c1a4c008271413050440208c081f0206c2a380a8c008170417010540204c001f 7 11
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

def m_12 : Nat := 0x6666666666666666
def s_12 : List Nat := [0x2222222222222222, 0x606060606060606, 0x66006600660066, 0x666600006666, 0x66666666]
def g_12 : Nat := 0x6042602464666
def ep_12 : Nat := 0x240424000000420000044200006002200440020000604040202020000000000000000000000000000000000
theorem epk_12 : ep_12 = edgePack 0x6666666666666666 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_12 : KnownBin bds_12 := by intro b hb; simp [bds_12] at hb
theorem sub_12 : ∀ b ∈ bds_12, 0x6666666666666666 &&& b.1 = b.1 := by intro b hb; simp [bds_12] at hb
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_12] at hb
def cc_12_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9604b025812c096047123811c08e047023811c08e047023810c486043021810c08604302180fc47e03e05f00f807a0a9500d0001 0x3a1301c0880d83c0681a026170120a80883c0401a0161700a0a80484c02022006090030280292d008950424981f24a0f05e0642d030158170a40b04e054250281180f0840703e0341d0180d8070640302e014168080780203b87b4fbfda5de8d1ee068768a4fb0525d6891ea048748a3f9f91dcde8de3c4671a94f890a5c3651e0b2870013f7b09dbb24ddc3266d612f66495af049d55246a704f4ec25a6411d200868783f4001d9d20dccd0665e02f2901590e09c6a0462c81f1100d84605c010260001f 13 8191 6 63 10 1023 21 2097151
def cc_12_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4348290501a01402804c2981302604c09811122044088100a0040080100200384700d85a085808008410001 0x1e22e3c13c726b8e0d51aa2c3445066498c8901792e2e254566b0a8d4149a428340060580c0b2192f4225a804b2fc961f12b3d252764a2e8941b9273624a6248cc0909691f2c23a4e46c988c920970412d4a05c180b5280f24019420247c04510162002c 11 2047 5 31 11 2047 19 524287
def cc_12_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8190320640c80f51d0b81700e01c0342680d01a0302600c0180300600c0180300584b002a02104008000800 0x348af6615aca2ad8854b08a76014abe28d7850ae89f5c13ab626d684ca28970512db00555c0a52813050214a02d18055100a20024aa09950112881e50034784b104942c0975712d4824a0848ab02f5305aa40ad3c14a70274d04a9808d2c10a501f4903a9006d1c0ca3013240258a03c080760a2e4113c 11 2047 5 31 11 2047 19 524287
def cc_12_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x901012004007c2f81f03e07c0f81f03e07c0d15a0321640c8190301128200400800841002004000400000000 0x8113200447f0b1f8247b071d85c75151d02c73091c81c030d00c146f4f5ad3a854da0d3582179f45a7c159e85279139e04a77119c442700f9bc3d6e0b91c2a6d0981c226c079ac1d684f19d34645318d44 11 2047 5 31 9 511 18 262143
def cc_12_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c138260cc0981302604c098111201400801001f0be0782f01e03c0704d85a08580800841000100000000000 0x8f02499458984509714c961408b0448c024910448f2508c2408b2300313c0303c9f35e9e35a9d3569c3529b34e9a34a95346943428823e6c23d9313d5c13927135921319005a8e0568d04a8a0468903e7003d8902e8802985022830218603c8403c 11 2047 5 31 11 2047 20 1048575
def cc_12_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xec1d827a4e094528240c808c310610c20840f89f03e07c0e89c0b80700e01c0380700e004c08010020040004 0x19897b252d64256c74a58c93b152562246bf4854a8f9bd1e9692dbe2537a4956890db03ab5073120d9bc18c4826a804b76111ec0a3901486049080d1ec245984cb20895e0b2b81239038ba2b57255ae0a55b946b627d6a4f6209ab5932b40bd6216ac02b56852ac09d5612aa82354842a806d100d69c172482aa604c1a08a940f3581da369144d1284a450144 11 2047 5 31 10 1023 19 524287
def cc_12_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x9813024148090120240480809001f0be07c0f81f03e078245880100200308600a1140280500a014028050005 0x378266e81cda079b20d360166b82403088060539cad72956d429b9c52b8ca370945df0bdb816b6c2b6b052d509da81374c1f5483ad206ce20cb44172582ad004c1e08b3c0f6701dcb251944923c1261a5cc24a9824a3009246024 11 2047 5 31 10 1023 19 524287
def cc_12_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0350aa0540a81502624c0981286504a0903202404808c318220c21802368600821001843004108008410001 0xff044f6344ef034fc25cfb250fa15cf9150f63488c024ef348ed04c0324c0304cfe45efd45af8456f7452f535ef4352ea34ecf34df324dc524995245f2241f114d6014931145f0141ee05eec052eb04ed504deb03eea039e3032e1031b702a8a026e8144e0014e605ce404ce204ce0048 11 2047 5 31 11 2047 20 1048575
def cc_12_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8218017e17c17a17a07a07627607607607607607227014183e13c13a1381380361341321320301300300300300018000 0x23e090de3447f8223bc0d1bc6a1191388c09a448111da068ff25c8f22f47514a386bd1b35a8d1ab45cd4a0269cd434d4d91ec588e62a46abf2311b89ec504e62626a5e1318882d44015a180950b04975823350105d606d0603573022374051c8068e20447b022374141c003872028870af43454a1829d0b14d750a2b38509702748d1368502f42416a100ad07052830233a81160a07cab03a8201b1e00ca0605c4d02a8101305408a0203cce01d 12 4095 5 31 11 2047 21 2097151
def cc_12_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xba0b81b807de7a17a07a07817807807617414584404214204014003e13e03c13a13a03a03a03a0381342340302018000 0x3c258a692cd30946962bd4a15d998aac8454a2229ce71425d09d2404da920ad33055a402751c1368c0990904aa282351011682088dc042a001f2c40ea7e06c7d0329f01714c0aa7a04c190229e00f484075fe0888f024019ae00c172668bd2345d9d1aec6cd65f06ab393519c12eb249653a4ab372519b0ae9985647c2ab351519a02f4ac1766809d33049970214b01062007ce50325c815238098820492f05c9682e00c151ba070412506f0263d811244288030149892ccc0946542bb2115a970ab4b05561a294ec1469582f4a81765209d0704a9402335810a4e07cad03a9301b1e80ca4a05c4f02a9201305c08a4603d2101d 12 4095 5 31 11 2047 21 2097151
def cc_12_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a08a08058007e17e07c17c07c05164e14e04e04e04e04e02362012001c21a11a01a01811801230e20e00e0026001000 0x16115cb00aa57c4b2bc0315d0140189a00c492ec4b574256ad11ed608eae446d70235b70af5ac56ad42ad65152b20a758c52ac428d5c142ad89f5684f6b225d5812d2d00ed5c066ac02a070117781a4f117a548bafe34daa1a4d4cd162e6829f24da9124d449158e4824314da80a4d3c514c42834b05aa502ccd015a540a334046a4822c380e9dc06c3c0249782250c0d25a0a8f6044700204480f1d0060de04c9100e50c13a440851203ea10192ec0a92204c7b028 12 4095 5 31 11 2047 21 2097151
def cc_12_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8140a70cc1981300cd18028450090920202400708e018230060082100200400801000100000000000000000 0xbfa40bf1400193c0193ccbb5ecb35ac8b56c8352c7b4ec734ac4b46c4342c325ec2a52bda3eaca3dc195ec0952c014abe946be13ead93dbe12ebd929b9122b8121bd03d2483913835bc831bba34b7924ba95cb993cb893cb7948b693cb612cb494cb4144b3818b3014 11 2047 5 31 10 1023 20 1048575
def cc_12_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c1382704e09c07e0f01c1304600c01803004108010020040080100200210308600821002002104000400000 0x6ac97b544a5a924ad412369c8fb4c47b7b235ac11969457b482b5a3156d10a968453b402959f146cf0a16744daf626b9c12eac096970077360339a01506808e605130e46984124ca9ae650d43260b992050c6a2c631143160998a040bf89261c923084918213c 11 2047 5 31 11 2047 21 2097151
def cc_12_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xb03586b0560a4548290520a414829052090b202214218410809c1011c2304600a11022003084104200400000 0xc2124b6a50de028dd824db25cdaa54bf924da028d9824d8934c1124cc15ce0b5ee0352dfa5edf25adea56dd252dca4edc24adba46d9242ce23ead23dd815ad7956d393ad3139be136ad131be126ce9251682dd7029d682523821ba944b6124af924b9924b8934c3934b6150b792caf938 11 2047 5 31 10 1023 20 1048575
def cc_12_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xe83c8780f00e01062003e17c0f05e03c0780f01e0344680d0190b20602c01803005c2b81700740c010410801 0x77cd40064980314cf3a2f79916bca8ade4452ee1a771cd37c649bb8249c4922f88907c02b5de156ee8a772c537ba27ddc139eb8997544c7502557d126ed8269341246208bda041ec0a6758533a6279d2134e880c7400539a25803144018927289378c495d7246ea922f5057b9e2b5ce156e60a972c53b9429bc913ecf09d7204dab8265c712ee30969780778a033c401507808f08522da46998144 11 2047 5 31 11 2047 21 2097151
def cc_12_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0540270cc1943282504628c118230422841006004008010008c100200400800841002003086004408000800 0xff934e6924ec134eb144e6948fc93cfc134fa818fa014af928ff25afea56fe24efda4dee245e3242d4a3ac0236fd15efb95afb156f9952f9146ee145f893ed013af8136b1932f792ee312d3001df7019f68150a811f5a48f5244f4848f4044ef934bf134bf924f0924 11 2047 5 31 10 1023 20 1048575
def cc_12_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xa01a00a007187006e16e06c16c06a16a06a06816806426406026005e12f82e02e02e02a22a0281280280280280014000 0x315c87917a1045d88cd7607359794d5622351884975be2596449562025187c57a1615d87c53a1e14986450a171417f44e9de1366bc4b974122874174530590f81561c0518685721815c00c5516c1285b44f18713483c8d0031241045421525d83896a1925685c955aa23a6048da1615e8545761414e7cc52a1314673050a1213e6884ea111365944ca1012e8384b54c0594c01446201d8340660c01505c046090388200d1df134828d7a0735a818d5a053527bcd39ca34d63c8f60423980c8d5b22317f0529fb149774519ca1417744d9f21350dc0f6020398040d44b031 12 4095 5 31 11 2047 22 4194303
def cc_12_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xd2069024c124092048064012009003259804bc15e02e05700b805a0ad01506a02500280110c88044021041bc0c00408104080001 0x25734d954d2a6d3469acd166a25e9a49766825c98896a612569809565f25496494a5824e95c9365623e9548f5b212d9484aa511299404a24d1269304964b124570484bf02d9180aa450299100a23f0268f80963d0241c40858412489d17a1545d79cd363b3498e8d160534165c936392498e0915ba2418d056a3315987c55a1515187c51a321456ac4a98312610c136370498d81144f0418685122a124860551cd13861c4d16f1306c44b1771205b44f20f12c8a853a0f1427fc4e9e11366c44ba291220f05623425e8cc9761e255838949fe24a780919b023e5d88ca321568785563114e7dc52a3014673c50a2f13e8b84f62d13c6904ea2c1368ac4d6281345ac4ca2712e8384b54d0594c41446601d89806625015064045df1346605100335c 13 8191 6 63 11 2047 22 4194303
def cc_12_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xd8d8d8d8d8b5b0a9a8a1a0a07d78787878555050505050502d28282828282805 0x4bc9725d2512e12496c144b40900348801a349512e4a69517f249240289041249e5724e2a8af92c91c0c4800524a4b924a549209448e4908c0492195c908aa0e44b24103120014 8 255 3 7 10 1023 21 2097151
def cc_12_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xae9582b0560ac1392704e09c130650ca094128250234440805001e13c0514a0140280500a014014a28002800 0x29034ea3cd3674345954d0a8c25ea2496a88256a1494a842469d09168323e9548f5b812da084a68112558c484c502da000a67f0251e00867d1489f05127b0489e81100324c00c9327945e9e116a774569d914a7434e958d367524e9609367523e9d08e66d2329ac8c67314d680525891459c85067104d2ac124950459c01066e24c9b0932672549504a24f1249280a24302499c952661289944926402898c0925e25c94c4a24e1249240a242024 11 2047 5 31 11 2047 22 4194303
def cc_12_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0130a604c09052024048088510220440880750d0981300600a1140280408801002003086000600000000000 0xa7c2453c1129c0714d834a609c52e4d29d6bd4d35aa65ab52cd4a8369d2bb4da412551e9267548d2ba419d51b5088d58f27b4a939a509ab3c4c49b07b49839a481a9520c66e46936244a38a451a5128b25145124a1c1450c0925e4b933a5457c942fe4907205046024 11 2047 5 31 10 1023 21 2097151
def cc_12_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x8407e37e07c17a17817807807807804d64c04a14a04814424214204203e23e03a238138036136036034134034001a000 0x99cd52bf138af84d26745000cd700325cae517aab45db00d769a3599dcd56bd351af0d36bb345ae897aaf25dae893ab9249ac890ab0241ae0575a4159644556b7151ad8174b1059274156b5051acc972b125c5bc5219814400c9516c12861049003234aa84d16d13c23c0907b12cab8d76a935aac8d5ab0355abc97aae25dab493a8524aab091a59242aac8faa923d7004f5851356e84b6a8129a9c4956512131c0b6a602aa940a6a4028a8c09aa2025a840907a021 12 4095 5 31 11 2047 22 4194303
def cc_12_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e08e08e08838808618227e27c17c07c07c07c045c4023e13e03e03e03a2381380380342340340302300300018000000 0x25e35cb740e2dc034660511c223c61c4d1c212d8a44956f34cb2d17aae45db7cd76de3559e4d36db349b68d1696341b4096acf259ae895aae251ae891ace24565c536d914ab60526d7148b5851ad5145b50511a21417044b58612527c136d3049b48114ad041acc912c5124ac49507b02823c09184124aa84f16c12cb1493aaa242b40d7acf35dae4d56a9352b3895ab9255b3493a8924ab3091a62242b2c8faa923d6f84b6ca12ab244a6c8128b1c49ac6125b104916b1213240b6c3029b080947d021 12 4095 5 31 11 2047 22 4194303
def cc_12_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x8218018008008007a37a07a07a07a04f64e04c14c04a14624414024003c23c03c03a13a03a038138038036136003a001 0xcd700335c99c952fb028be8092fd45ebb5176fe35ebbcd76fe34ebf4d26f2342bc0d06fc25da2496677255be4946de24daec916f815d7dc565e5155bdc546f605d424164f8055bd4146f335cbc4d70e00483fc110033543740e0ef03400cd12ec04477c4d1cd23c378132ee45dbad16af2456bc1156ef35ebb8d76ed34ebacd369623dba88e6e92359648c60513dba04eae7139b984e2e5136b904d6e31347304c51d04d3d01151703db880e6e10353580c65e454 12 4095 5 31 11 2047 22 4194303
def cc_12_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e08e08838808808808618227e27c17c07c045c4023e13e03a23a03a03a03a0381380380342340340302018 0x25e25cc6c4a31a1243fc1111f14c3d81111f03d5080d4e034cc2d17aee45dc38d6b0d359bf8d5aee351bf8d1b0c345b7c976bc2559e493719249c609168524179c53717149c58515f31413f81371504ac5012713048c4811b11045c40111070414780f4f5035bccd1301034bc4d51cd13877c4d0ef034bb0930dd23cc04d3aec342c3917b0d45dbf5156eb452c30d5afd355c2cd3aeb34da688f70a239c248d66223181c4f708139c1c4d5cf13146c0f70603ac140e704038c0c0db02035c000d0dc031 12 4095 5 31 11 2047 22 4194303
def cur_12 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_12_24 (Nat.sub p 768)) (cc_12_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_12_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_12_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_12_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_12_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_12_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_12_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_12_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_12_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_12_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_12_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_12_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_12_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_12_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_12_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_12_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_12_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_12_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_12_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_12_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_12_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_12_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_12_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_12_0 p) (Nat.blt p 32)
def f_12 : Nat → Nat × Nat := unpackForestF 0xc68946344931049388245c40a4e205171009588049c402462011b1008b88044005a7e0117b008bb80356c01a76008e70046b80139c009ae000eb0007380038c001b6000d70169d80034005a5dead3af56937aa5dbe8145f4092f54a37a95dbd4a8dea176f50a200b47bcdae5c315af16b970c55b85af5c2d76e169d76044b85a6dc28e6e146b7093ab849cdc24e2e126d70935b849a5c20e6e106a00b43b49aeda4d56dc0716e034b49a4da4d16d229569149b48a45a451ad228b69144b4824da41140149f6135eb09aed8495ac249d61246b091f5844aac225361128b0893584496c549d61124b0814d84094014975ab5daf89c57c4d2b56a35ab4dad5a2d6a93ab54935a95dad4a8d6a176b50a200a47acd2e542d5ab14b950b55a852f542976a149d50a46a851f5544d2a147b50929a8492d420aaa105350828a8413542096a104800a43a782453c112926bd4d838a6c1a524d6a926ad4b938a5c9a524d4a9227349135a481cd240d40147f3fb4e9fda6d1a5228d2893fa5ea28945144927f4b53fa56a181450c0927f4a53fa469fd1f4fe4a67f24b3f8299fc128028ee7a2913d1449e8244f4112708bd3845a9c22b4e114a7047d382399c0a6ce05067009b380410051bcdc9323d68d3624c8f5a2c7a97a3d4bb1ea5c98d2a4c64a2632493182898c1247a96a3d4ad1ea558f52a4b49725a2512d124968144b40923d4a51ea4e8f526c7a8fa3d47b29a5c94d2a47a4aa3d2531e928938ae49c5523d24d1e9258f49248e972474a92392891c9247a0aa3d0531e828900ae48055240031200148f41347a0963d04800a338d9a4c6cd16364931b2458d824c6c1140129f12a5e8952ec4a55a2529d129468949f44a4f625279129368949ac5253a29245129348949744a0662502a0094b871aec38d461c4bb0e251870a74385261c0bb0e051004a3c345720c4ad0c15c8312ac1857a0c2bb0614e830a34184fa0c26d0612e83d1a4184b60c03306015004a1c02d7a0807104034805ad402d5a016a500a398051ac020e60106a0093f7fc9a3da969ed4acf6a4e7b526bda579f8278fc1347b4ad3da559f4030fa0147b4a93da519ed27cf69367b4973da065ed02a0093b7a1243d0911e8090f404476a2f3b5169da8aced45276926bb4905e1248ed15a77da83b4559da27ced13976826bb41040126eec14c711233ac531c448ae215e7409e3a04d1d0030e8014710ad388559cd258e2152710a7388535c427ce2136710973884b5c4032e201500499b84521ad6bcd6b526b52f35a969ad4acdd8286ec1235a949ad49cd6a4a6b523366971b34a8d98286cc1235a909b1268d695a6b4ab35a0a5ad04a0092f6692f3349499a494cd2466691f3348f59a2bccd15a668ab3345499a29ccd14a668a33345099a26ccd12e6680cb3405401256cc1445e5af2f2d69926b8c93506482e324141796acbcb525e5a72f2d298a8b0c5450628263141017968cbcb4261d242f2979794a4c22485e4af3044f1792a4bc94a5f9202fc5017928cbc92e5e494af20f579062009275dd1a2ac969752b8ab2565cc9e2ac8d971278ab2355bca42ac5796c278b612c558ad2ac55966298b31445980c2cc051562a4ab14e558a52ac5195d2b8ae954574962ba0615d028ab1425589f2ac4f55625cab12d5580caac05401246a7b4953da2a9e9254f48aa794953ca280213d3c4b29e2514f0af2785753c0ac9e04e4f026a781313c08c9e045508272840c93c0889e03e4f01b2780b93c04c9e01e00425a66d75336a299a5d4cd28a66575332a29984e4cc2480211d214b290a514bc2e2425592d0b8909554842f2421752109c908464841f2420d92105c908264840f2445112103a0084347c24221179108a48835e441ad220d59182708c134441a92208e51046a881394409aa24111100b4880560041fa02579012a48094e404a6a02179010b480856404292021190107c80836404172020990103c0083b3fc221d5178ea8b47ca5c3e5281f2570f92a0754563aa291ecd20ea6bc753523a9269d4904ea29a751413bda41d4178ed098750523a81f1d40e40106e74144338ad1cc170ce2ac7204c338a31c4130ce28a700483382f1ba130dd0386705a3382b1ae0f0d70686b82c35c1219c148ce09c6704d3381f19c0d8ce05c670263380f19c074010665ea5e32894194490bd4b45ea562f52917a938bd4945ea463012e180950c0250601242f52117a4a4bd24a0082f2ec2214a568a52ac5294a294a314a4f8a527a5285e2c826164110a50b4528562b81615c090a50a45284e2942514a118a5084528362941714a098a503c0082b281a4140d10a029050144221af110d68886ac44352221a7110d28968b04b450258a612c5008868c443422209e9104c4910884405a23d281101588809445a4022d181101188805c440290041390c0f06b26c4203c1ac9a8d61787e0983f0441f8160fc0906b0b4358561ec0e0d61486b09c3584a1ac230e4170720a83902c1c8120e40706b0843583e1ac1e8d60b86b04c3581e1ac0e80208c5a2bc3393c19c9a0b45685a2ac3194c18ca20b45485a29c2d14a168a30b45085a27c2d13a1689b0b44c80103e2292e1149688a178540982a0441142d08a15850078280341142908a13845094228461142108a0f845074228361141908a0984503c0081b0912f04896841278122590912c048958244a41e13c09128848940386b81c35409127048928328b0194500c9260649002448c122420b92e05c9502447c1223a0a1ac050d4028690143400911b0488c82403c120190040b8440b00224c1002c008928041781a0980d0440681e0340d0020b4010560082900413802094010460402e0201501007808034008210040f802074010360202e0101500809804044008190040b80205a0101e00c0a004074010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 796 bds_12 (dagTraceF m_12 s_12 7 f_12) (cur_12 0) s_12 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_0 : treeBlockF 0 32 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_1 : treeBlockF 32 64 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_2 : treeBlockF 64 96 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_3 : treeBlockF 96 128 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_4 : treeBlockF 128 160 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_5 : treeBlockF 160 192 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_6 : treeBlockF 192 224 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_7 : treeBlockF 224 256 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_8 : treeBlockF 256 288 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_9 : treeBlockF 288 320 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_10 : treeBlockF 320 352 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_11 : treeBlockF 352 384 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_12 : treeBlockF 384 416 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_13 : treeBlockF 416 448 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_14 : treeBlockF 448 480 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_15 : treeBlockF 480 512 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_16 : treeBlockF 512 544 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_17 : treeBlockF 544 576 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_18 : treeBlockF 576 608 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_19 : treeBlockF 608 640 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_20 : treeBlockF 640 672 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_21 : treeBlockF 672 704 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_22 : treeBlockF 704 736 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_23 : treeBlockF 736 768 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_12_24 : treeBlockF 768 796 (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) = true := by decide +kernel
theorem nj_12_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_12_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_12_1 h1 h2)
theorem nj_12_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_1 (fun _ h1 h2 => treeBlockF_at nb_12_2 h1 h2)
theorem nj_12_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_2 (fun _ h1 h2 => treeBlockF_at nb_12_3 h1 h2)
theorem nj_12_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_3 (fun _ h1 h2 => treeBlockF_at nb_12_4 h1 h2)
theorem nj_12_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_4 (fun _ h1 h2 => treeBlockF_at nb_12_5 h1 h2)
theorem nj_12_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_5 (fun _ h1 h2 => treeBlockF_at nb_12_6 h1 h2)
theorem nj_12_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_6 (fun _ h1 h2 => treeBlockF_at nb_12_7 h1 h2)
theorem nj_12_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_7 (fun _ h1 h2 => treeBlockF_at nb_12_8 h1 h2)
theorem nj_12_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_8 (fun _ h1 h2 => treeBlockF_at nb_12_9 h1 h2)
theorem nj_12_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_9 (fun _ h1 h2 => treeBlockF_at nb_12_10 h1 h2)
theorem nj_12_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_10 (fun _ h1 h2 => treeBlockF_at nb_12_11 h1 h2)
theorem nj_12_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_11 (fun _ h1 h2 => treeBlockF_at nb_12_12 h1 h2)
theorem nj_12_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_12 (fun _ h1 h2 => treeBlockF_at nb_12_13 h1 h2)
theorem nj_12_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_13 (fun _ h1 h2 => treeBlockF_at nb_12_14 h1 h2)
theorem nj_12_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_14 (fun _ h1 h2 => treeBlockF_at nb_12_15 h1 h2)
theorem nj_12_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_15 (fun _ h1 h2 => treeBlockF_at nb_12_16 h1 h2)
theorem nj_12_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_16 (fun _ h1 h2 => treeBlockF_at nb_12_17 h1 h2)
theorem nj_12_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_17 (fun _ h1 h2 => treeBlockF_at nb_12_18 h1 h2)
theorem nj_12_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_18 (fun _ h1 h2 => treeBlockF_at nb_12_19 h1 h2)
theorem nj_12_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_19 (fun _ h1 h2 => treeBlockF_at nb_12_20 h1 h2)
theorem nj_12_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_20 (fun _ h1 h2 => treeBlockF_at nb_12_21 h1 h2)
theorem nj_12_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_21 (fun _ h1 h2 => treeBlockF_at nb_12_22 h1 h2)
theorem nj_12_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_22 (fun _ h1 h2 => treeBlockF_at nb_12_23 h1 h2)
theorem nj_12_24 : ∀ i, 0 ≤ i → i < 796 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := block_join nj_12_23 (fun _ h1 h2 => treeBlockF_at nb_12_24 h1 h2)
theorem nc_12 : ∀ i, 0 ≤ i → i < 796 → (dagCheckNodeV4 m_12 g_12 ep_12 bds_12 796 (dagTraceF m_12 s_12 7 f_12) cur_12) i = true := nj_12_24
theorem lb_12 : LowerBin m_12 s_12 g_12 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0x5a5a5a5a5a5a5a5a
def s_13 : List Nat := [0xa0a0a0a0a0a0a0a, 0x1212121212121212, 0x5a005a005a005a, 0x5a5a00005a5a, 0x5a5a5a5a]
def g_13 : Nat := 0x101a101a125a525a
def ep_13 : Nat := 0x24042400000000000004000000a000a00480008000000000000000010101010120002000000000000000000
theorem epk_13 : ep_13 = edgePack 0x5a5a5a5a5a5a5a5a g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_13 : KnownBin bds_13 := by intro b hb; simp [bds_13] at hb
theorem sub_13 : ∀ b ∈ bds_13, 0x5a5a5a5a5a5a5a5a &&& b.1 = b.1 := by intro b hb; simp [bds_13] at hb
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_13] at hb
def cc_13_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa004f067813819a0cd026033009804c02505280920c902480f8b7a0bc05e00f007803c01d04e807403a01d00e4172031200e0001 0x1e068080d0101a0c93c1625c2a4884c1a0e84a1c08c360f4681d0c0361706a280d04815088261003c040740c96011280a08812090101a0604a0b08c100e81c1b0302a0504c06078080edc34fb369764d1ebda1d624fa94975091e8521cf23f9b477348de4d19c914f912971652a28a3c214682287024fdf89dba13a7326eda4d9ac99b512f69256c24a98093a9926512469c13d3425a504743086780fcec1d9a037310665c0bcb41595027230464407c7c0d878190e02e1a04c04088001f 13 8191 6 63 10 1023 19 524287
def cc_13_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x84421cad26834192c8642e92a9048209008039188c06029140a05028140a0260c8603003 0x2135c82d51f9487c4e1e934340a04020088d0213c6c491d24c72901c14c6e501a938660b19024604a17924240a03020584f159305217140544e13130444a0b12024204b01120421310044 9 511 3 7 10 1023 18 262143
def cc_13_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xe874365a1d06472181c060300ea70345a0d0592492090391c0e070381c0e016080402001 0x2f24cba102c124b40c2c128be92ae246b68eaca36ae4fab132aa4ba912d240a6a021a44b281489e510e82818082615c96542484c90112383c8c0d2282c880920124 9 511 4 15 10 1023 18 262143
def cc_13_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8ea0a4690a4281a028098a51635715c1705c1705c0f8384d1304b12c0b0284a0280a02441800400 0x3824480278fe4d1f4922c1244005a6c094101a3e14a7b28cf44d9c09abc92d66254f0499dc92bb1243f07a6a0d5d40c8401170270e4d29c5a33823e6c47ade4f5649a8d0396e062b0491b0963212455468b04918c1a3414a6728ccc4e9949b321265524ac40641808aa928 10 1023 4 15 10 1023 19 524287
def cc_13_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x88e2088202789e0781e0781e078177585515415054150504c82c4b02c0a1280a00a0200440100000 0x501389f268ae49274944e12466290b2512652e4c254562692e4a258924a8289404920512252a468349028d12515f09d47936682551c49a300c8601189291104d225a741b4d8749ae291618a6ae1451d0930a1060c963d134 10 1023 4 15 10 1023 19 524287
def cc_13_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xd8d8d8d8d8d8aea8a8a8a88c7a78786a68685a58584a3a3838383838380e0100 0x17c922f5225e148bb28974122e4225b938b62696a0e2d01a3e158712a9624e2c09a57148ad289564a2a892341585c2a94e932992252928a4249460a288122c124 8 255 3 7 10 1023 19 524287
def cur_13 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_13_5 (Nat.sub p 160)) (cc_13_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_13_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_13_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_13_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_13_0 p) (Nat.blt p 32)
def f_13 : Nat → Nat × Nat := unpackForestF 0x2e648b9912e548b9512e448b9110074fb44e2d134b40e2d03401d2c0747b04e2c13401d0eb548ad510064faa4a2a9240192c0647a29328a44a24a28924a20a288240190e7d389f4d0063f9c4a27124018ec0637949725254944a25124940a25024018cc054f0152e31468c4da31268d0d2301901528054785d3a213485936154d851040546834b00543014fdfd3c7f4d0053b7d491d54a75519d536754b5d52675495d52475064053a014ddbb4a6ed19ba3e6e4f5b831014d9b12c014cc052f014ad894a62519893a624d98926630d18819014a8052754929764c5d1015246548e96830548d96128544f95132544b9502101499492c0148d3d484f510044f0112d2d5c4b5400447441311044440f11034440b110240110cf75c3dd5101243d520f5383d4d0043f010ecd64c35900d54c35500d924354e00437320b0c824010ccbd282f490042f010acad3c2b4c00427241709054241309044240b090240108c041f2013080440106c7834101284046100f4403a194f04036100d4552e154884034130d0402a10098401e0106404170104c084a02118244409090083a020d8082a02098103402078081d01044001f 8 10
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 191 bds_13 (dagTraceF m_13 s_13 6 f_13) (cur_13 0) s_13 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_0 : treeBlockF 0 32 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 191 (dagTraceF m_13 s_13 6 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_1 : treeBlockF 32 64 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 191 (dagTraceF m_13 s_13 6 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_2 : treeBlockF 64 96 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 191 (dagTraceF m_13 s_13 6 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_3 : treeBlockF 96 128 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 191 (dagTraceF m_13 s_13 6 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_4 : treeBlockF 128 160 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 191 (dagTraceF m_13 s_13 6 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_5 : treeBlockF 160 191 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 191 (dagTraceF m_13 s_13 6 f_13) cur_13) = true := by decide +kernel
theorem nj_13_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 191 (dagTraceF m_13 s_13 6 f_13) cur_13) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_13_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_13_1 h1 h2)
theorem nj_13_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 191 (dagTraceF m_13 s_13 6 f_13) cur_13) i = true := block_join nj_13_1 (fun _ h1 h2 => treeBlockF_at nb_13_2 h1 h2)
theorem nj_13_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 191 (dagTraceF m_13 s_13 6 f_13) cur_13) i = true := block_join nj_13_2 (fun _ h1 h2 => treeBlockF_at nb_13_3 h1 h2)
theorem nj_13_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 191 (dagTraceF m_13 s_13 6 f_13) cur_13) i = true := block_join nj_13_3 (fun _ h1 h2 => treeBlockF_at nb_13_4 h1 h2)
theorem nj_13_5 : ∀ i, 0 ≤ i → i < 191 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 191 (dagTraceF m_13 s_13 6 f_13) cur_13) i = true := block_join nj_13_4 (fun _ h1 h2 => treeBlockF_at nb_13_5 h1 h2)
theorem nc_13 : ∀ i, 0 ≤ i → i < 191 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 191 (dagTraceF m_13 s_13 6 f_13) cur_13) i = true := nj_13_5
theorem lb_13 : LowerBin m_13 s_13 g_13 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0x55aa55aa55aa55aa
def s_14 : List Nat := [0xaa00aa00aa00aa, 0x1122112211221122, 0x50a050a050a050a, 0x55aa000055aa, 0x55aa55aa]
def g_14 : Nat := 0x110a152a110a552a
def ep_14 : Nat := 0x400000000420000044200000000000000000000a0408000a000811001020110000200000000000000000
theorem epk_14 : ep_14 = edgePack 0x55aa55aa55aa55aa g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_14 : KnownBin bds_14 := by intro b hb; simp [bds_14] at hb
theorem sub_14 : ∀ b ∈ bds_14, 0x55aa55aa55aa55aa &&& b.1 = b.1 := by intro b hb; simp [bds_14] at hb
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_14] at hb
def cc_14_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00d0028013c19e04e06683340980cc026013009413f2df80f817a0bc05e00f007803c01e00f007413a01d00e4172031200e0001 0xf8241c0480809010120ba38142522648478250e8461b074340d864168c02a1604c2a09448120801e0203a200700c160112c080880e0d010120604a0b08c140e8241b0302a0504c06078080ede34fb969770d1ec5a1d524fa54974891e8521cf23f9b477348de4d19c814f8f2971851e14a1c113f81276fc4dddc99b912f71256d849da491b404f67096c21298023ad04658086ae0fd581da783a4e06e880d90819a082f3e0565e0a8b81393026230464007c440f0781b0e02e1a04c04090001f 13 8191 6 63 10 1023 19 524287
def cc_14_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x94e4188a2084610805f17c1f07c1f0749d0704fd384e0380e0380d1340d016050104310c03000c00 0x504d2004c7e111a034660d0202c760d128344a0d1a01d6605420247a4b5e12574129c846700f5b83a6c0d9a835640d1882650095801e0c0494028540c16a4a589195a3a528d9412e484b4c0294e085283448071113c424d01020 10 1023 4 15 10 1023 18 262143
def cc_14_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x9826094650761d0705b1685a0681a0681a0645184050040100388e0344c1300c00a8200440100000 0xba8d2fb4eb2d36f24d94916e14d58514f049b6106c81ca60d24944a2092a84aa811a9836920d5b82aa409a801e1404a48389853258404a8d1293c9ad2a5346928fa1a3d904f549358e4a63121360e62831860718824 10 1023 4 15 10 1023 18 262143
def cc_14_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x84a108421084210841b66c1b06c1b059542501404c530394e0380c22c4a1280a0280a02441800400 0x100131fc203e95c7c2a8f64f1e89a3c81878028ec971d52a1e83874050e6090600e0301004248e0d21bda03703c6d060780a1ac0c3501466088be5518c12330465f08aaa0e9941b1d02a6404cc407830092f848 10 1023 4 15 10 1023 19 524287
def cc_14_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xeae1e0cbbab8b8b8b8b8b8878080726260605250505050505026202012020000 0x1400e27c1a12834470893a0a270121b8482908932972612a4b928962488c11254144a0249209122110780e060108e0b91a1422ca64514489279104d21c0c4301484071060d06c0e05010 8 255 3 7 10 1023 19 524287
def cc_14_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0d0c2c0c0b2a2a0a0a0a0a0a076707070707070464040404024121010020000 0x2f8245e844bb071740d1542c25054b74716c8d2d49c5a134b3071640d2c1a457b44ae2915a512b02455844a9251504929c14530243a0b0581528c1451024 8 255 3 7 10 1023 19 524287
def cur_14 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_14_5 (Nat.sub p 160)) (cc_14_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_14_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_14_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_14_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_14_0 p) (Nat.blt p 32)
def f_14 : Nat → Nat × Nat := unpackForestF 0x2f448bd110074fba0e2e83401d2c0747b28e2ca34b24e2c934b20e2c83401d0eaf48abd12ad48ab512ac48ab110064fa64a29924a60a298240192c0647a20a288240190e7c389f0d0063f9c0a27024018ec0637949725254944a25124940a25024018ce444891110054f0152e345c8d1400547865321944864f219348606218140150e0c38830d0053f014edfc4c7f100053778571e154784f1e13478061e014014cdce5c73951cc2873090052f014adb7486dd01b43c6d0c005276a061a8140148c044f0112d8846620d9882663091881e0112804475bd396e4d5d8d16d4d5b1040446590700443010fc043b501294046500d9402651091401e010e8043745d292d4c4b1011746458f9153d454a51521450c40436430700433010bcfc4c3f110042b304b4c1253b0d0c04a30118c03d300e8c036300d4cc1d33054c03430098c01e010a80427279289e46278e8a830278d89d2e270840426250d0901c0108c853c214d0041f1f090484a121187024120e84836120b4482a178e04826120944d2913484482401078401c0106c04170104c084a02118083a020d81c44070d0082a02098102402078081d01048001f 8 10
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 191 bds_14 (dagTraceF m_14 s_14 6 f_14) (cur_14 0) s_14 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_0 : treeBlockF 0 32 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 191 (dagTraceF m_14 s_14 6 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_1 : treeBlockF 32 64 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 191 (dagTraceF m_14 s_14 6 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_2 : treeBlockF 64 96 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 191 (dagTraceF m_14 s_14 6 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_3 : treeBlockF 96 128 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 191 (dagTraceF m_14 s_14 6 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_4 : treeBlockF 128 160 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 191 (dagTraceF m_14 s_14 6 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_5 : treeBlockF 160 191 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 191 (dagTraceF m_14 s_14 6 f_14) cur_14) = true := by decide +kernel
theorem nj_14_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 191 (dagTraceF m_14 s_14 6 f_14) cur_14) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_14_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_14_1 h1 h2)
theorem nj_14_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 191 (dagTraceF m_14 s_14 6 f_14) cur_14) i = true := block_join nj_14_1 (fun _ h1 h2 => treeBlockF_at nb_14_2 h1 h2)
theorem nj_14_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 191 (dagTraceF m_14 s_14 6 f_14) cur_14) i = true := block_join nj_14_2 (fun _ h1 h2 => treeBlockF_at nb_14_3 h1 h2)
theorem nj_14_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 191 (dagTraceF m_14 s_14 6 f_14) cur_14) i = true := block_join nj_14_3 (fun _ h1 h2 => treeBlockF_at nb_14_4 h1 h2)
theorem nj_14_5 : ∀ i, 0 ≤ i → i < 191 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 191 (dagTraceF m_14 s_14 6 f_14) cur_14) i = true := block_join nj_14_4 (fun _ h1 h2 => treeBlockF_at nb_14_5 h1 h2)
theorem nc_14 : ∀ i, 0 ≤ i → i < 191 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 191 (dagTraceF m_14 s_14 6 f_14) cur_14) i = true := nj_14_5
theorem lb_14 : LowerBin m_14 s_14 g_14 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0x5555aaaa5555aaaa
def s_15 : List Nat := [0xaaaa0000aaaa, 0x1111222211112222, 0x5050a0a05050a0a, 0x5500aa005500aa, 0x5555aaaa]
def g_15 : Nat := 0x1115002a1155022a
def ep_15 : Nat := 0x40020000000000000000000004002a00440028000400080000020811100020110002200000000000000000
theorem epk_15 : ep_15 = edgePack 0x5555aaaa5555aaaa g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 5, g_1), (m_0, s_0, 4, g_0)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_0
theorem sub_15 : ∀ b ∈ bds_15, 0x5555aaaa5555aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_15_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe40f107881c40de1556aa03500a415202901480a404f0e7813c09e04f0250b2809404a024832409204902481105860a9680d0001 0x20380481c0d82c004241495a00d561414a00d4600d3e00d3d00d35011320052a005261285e1085a100560f8520f04e0e84a0e0460d04200c3600c3500c2e0042a0042600c2200c1e0101d090140b92c048140055c09950090500804c078440702c004240681c048400385c030540282c004240201c0041400d5e0c15200d4e0b14200d3d0113a00d3600d3500d2e00d220a85e0a05a08856060520584e0504a040460184200c3e00c3d00c2e0042a0042600c2200c1e0101de5b4fdc34bd7347cfb43caa4fc5a4bb6247a32439ca3f93a3b882376c2330054f6894b00547631430053f5613b005374d9330052f4092b005273292300c4f2f84b00c472b84300c3f2403b00c371503300c2f0c82b00c270082300c1f0041b0041700c130001f 13 8191 6 63 10 1023 20 1048575
def cc_15_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x940470e3811c08e047021890c08213e0df00f807c03e01e82f40780ae39700b021510904402200100050c2801400a00014000000 0x1f816008247c038ec0f1d01a3902c0104806d0048180184c01048b007189220083468694ccd19911cb02315e094061180c1eac03a0306c060d40c17170225c034020596016008148e8b51915a29a4c3341842b4065580ca6ab14a0328c065140c9f16132012540249a002f3d05a780ace01480c270184d6e07c680e9b01b030320305cd40b568160082a0104c060940412018220303cac074680a040144e69098d1068242404c46088880b004121201c 13 8191 6 63 11 2047 19 524287
def cc_15_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xae1ae0ae0ae0ae0a83a6173a7016e16c16c06826616416406405e35c15c056354119e1421211010e1083042040002000 0x7c0716cd22d1a0120300102806576c0ad01956032ab445280ca30193e30264024a804930185e030bb7813a60255d04670085700f8f81d5903618064060b8041500826030440607ac00e81944030b8060d299aa019347c02806d1004ae4e1507c0a1040725894009240805006d22b22d55456a869348d040caf511520329c065340ca2ab14250274064d80c9701922a00bd3c16a682b4c0520308c06116501f1d03a9206c280c80c170082a0104c060880c0f2b01d03088d00b198163202c6205910d500c1a3002c5e059040500da441048 12 4095 5 31 11 2047 19 524287
def cc_15_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xa42a21a209e29e09c19c09c09c09c09259209208e28e08e08e08e08e08458027c27c07c07443dc3c03a13a034334001a 0x7a248d006003243e01801828f4541e0a63b94476258ea060060a3901801828de571b8aa3692c6c03003050029233818672580305002a734142672540149a01ad3fb5600cbcfc948031eb523a00c6c018d5f4af3d95a792ace8549cca73894a7028cd6508029f0053d00a5cd44b4060eb481a01832cc060060b00c15018280304504203112800a481a0a006af00d5d01aaab054806a72114229274034d8069700d22018ac0315590272784a6308c7a109841f1083a6006c280c806170042a0084c03088060f2c01d 12 4095 5 31 10 1023 19 524287
def cc_15_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xa80a23a016da6c06a16a06626606606036006006005465405405404a54a04a04a04434404404403c43c03c005c021001 0xb400183c9e03000924ab45aaa456a9349a734100a4d9c24a00a4600a45a515ea215aa1156a01520094e0094d9f13e8213a9d1366b1320092e9c12d0184d018450181d0181901815018110095c76124980189613c6d12495018933489234400a447614891048018448f14c8e1447a12c8d018018146d13889038018348715c8615485018018149a35a993569725a00a569424a00a4600a3e00a3d00a356a2329015e8c15a8b1568a1528814e8414a831468214200936009350092e6a12d00829018210181d0181901815018110093400a5c 12 4095 5 31 11 2047 20 1048575
def cc_15_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x92149024812408a244062010828013f05f02f417a03d01e80ec27602f305c824212009004801830c0030c1800c00018000000000 0xbf35400b44bd13cbc134bb01801814a4150b801801814961386d12800b480181401834b024401824b334ab2346b1239af2310094eae1429512a009260183d008352e01d00815c545ac4456c3349c134100a5ec025200a4e00a4d00a459c2429423a00a36be15eba15ab9156b71520094600945b613e8413ab5136711320092e9c12d0184d018450182d008250181db401a01819ad018018160181501814018110094401844a8354009340183400b48a604801844a412ca301801814 13 8191 6 63 11 2047 20 1048575
def cc_15_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe07f03f81fc0fe07a16a4d500a8053069814429a23369980c036003001800c006002b15580a421ed0c0c4861c20c08210004000 0x370571b62a80412c6d00c0060521a8bd0c452771a6bb0d2a1468d073458312f414976084b90025a7e92b3f0955ec4a8f1252781273b8935da47cec23d608a4a9c5040125ae912a74094b9c4a1c824c00925004921ac484a40924304100c16b7c0a9bc052dd0286c81300609403048030213b0943204b0030280094e640a12604a80124c00a5e0052e8029558e4a49723a0051b002558012aad714e5d0a535851944284d513e4609d3504d8f62640092e63896806075a6034018196900c0060580302a0181400c08a904e1a007001834661a432cd00f42600183c650180024919005000a5d6392d002958014aac024a005230028f8fc4640095e004aeb3c5396e294ce146500a13344f914274c91363a0990024b98e25a0082900c10806074030320181500c0880291003088b3018004ae2fc53164030009345880c2c0061846a800a3400c1a2bc06148248ae028 13 8191 6 63 11 2047 21 2097151
def cc_15_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xac28389a20846108420162180601806012648120409003c4f03c0a5280a0280a0154501405014005 0x1fed43e9a67f340f54b9de933a89472924e2051b6093ec1c7c030fa69df2d0bbd1efba35c2273504c54c1ca2031f54b9e8933cc9400524f205003093bd2a0064400c69d6973a92a00524e1051b409398ae729546d259c0060060a71a5ce24a9c24a3809200c24 10 1023 4 15 10 1023 19 524287
def cc_15_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xf41d8bb0722e03b0b606a1cc598330660cc17915d2a050288cf11e0382700d0943280294500a014028002800 0x11e34c8a020470d422606000a4c00526448100126991234c00c26450d2a2668d1223984118c9517a488b5204568fa29474d6a366ad1934e769a6c68939e049b1a23e8c91cc288ca0e4620094d420a4802516302831704e00c268061303a092018458b02145410622080fb2447d12a43c9121c090fe2547f92242c931f0488f725484926420102064a8eb1287309238c0a1b804903254810940024920205001824 11 2047 5 31 11 2047 21 2097151
def cc_15_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xa20a20a209e29e07367206e26c16a16816806806806805e55e05e054550244644044011a1000c20c00c00c00c0025001 0x13c01800c0a51516a888ad4235e9f9ad4f8d5a7a6a52a34e771a6cd492a684931a24677120c688da5646a0093d9d89c8024d5042620183d9d01c8060d434063232449c0244789121646909244919ae002572622a00185c980284709125c250009249681400609003098090407a92e40c950da25000924020140060926e8bd364529a9a74d0d363268aec3429992f4c896a5e4ad2c252959234649165447cec23d618a4aa45040125b29129004929c4484a80924504100c16ca00a40304a0a02193024006112466b80095c910a8006172420a11c344 12 4095 5 31 11 2047 21 2097151
def cc_15_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x86143020850408203b19d80ec07603909c80e40682b401a00d006802f15780bc05e02f01780a8515009044022000a18500280005 0xb024dafa4500634ab928ada4cad244aba3c00524a7828a4024aba4aab246aa14ca99443b12ca701800c14a8a4ca8244a7928a712400c24a514ca49440692ca401800c14b335dae35ab5356b4355b3a5eb325db2a4eb224db1a4c9624ab1246b0a45af24478a42aea3eae23d0052dac92aac129aa928a912600525005243a12100c2da682aa6029a5828a382600c2500c24060217a34487b5c7a348a184800c447fb4ca093800534a003800c34 13 8191 6 63 10 1023 20 1048575
def cc_15_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x92044162011007e2bf01f80fc07e03f01d0ae807403a01d00d456a035008c84401e10f006843401610b0030a1800c00018000000 0x7a45cbf92e5f8940030b971050be1ae5ecd40012b97505cb8028049172ee4b97625000c2e5d4142e66b972350b88ae5c0540030b98045eaea2ee28d7b126bb8835c9f9acc80d570e6a586351c29a860cd370468b8125eb392ee0493b004936a242b4120df4578012ba0095c460ac802556f42a579151bc0a82644a4fe2437405e00c2e806170420b201855b78295b8146da0a16b25cab0945a4972be48800a54b0122470912b625154124a8814528092c04b8f424cad09454c492a005149024 13 8191 6 63 11 2047 21 2097151
def cc_15_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa1aa0aa0aa0a05a00a009c29c07166e16c16066006005c25065005002561a51a01a01050c2082080061041021001000 0x1ea8a8f535cce09c0024d33607001834cc00c0060531c8bd6645dcf1aee74d564a69b9a349cc9a2cf4d07284b593259c092b5989470248d92245004a6e5c5240128a8a14100c26e581240308a1f041b59225a4952466b8ff350004ae1e8540030b81205000c26640101e84991c2443b0940024901a05001824ca1af64cd77006ab5c352c912b6009572249d3224ac792340090b1c47d5c23d4d09ca004c40125b8d129004929ec4840305b8c02900c12850085fe6b97f15cbe0a85dc172e60a12335cbf0ae5ec542ec0b972050c222e40cd530869af9345c21a840d140016b800a5c 12 4095 5 31 11 2047 21 2097151
def cc_15_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xe406f0f781bc0de06c0e54528090147063811c08e0411a0810404ae2501202900460a1090027043609b00d806033001608b00016 0x37e271be13400c1a0f88f37405001824e4a2f7211776a8aba6452e39ab6d4d578c69da634da2926c749167e47bc5239e211ac008c58a292ab1410049ef0c4eb84273c1138e009b0024d401268a21312b02491c1040307bbd03ade01ceec0e37206c0183500c1a0f40c4016b9b7038005ae40c95238489b3128004926c80a003049b545ed3a2eed8d7b526bbb634eda9a4eb0d0b54683b425d9912cc80957624a39d24dc1122d108f63646a0095d5d0ac802557602a2c4139550988061749e0b201855d78289540e48c063ad35cd59ae1041200308800b545209c0024d07c07001834005a23fcd0003079a4030d100c006053508bba645ad622b6a9157526bda835dd39a7698d366c4930c2419e91ee948e74646af12310049ee844e40126aa013100c1ee800e40306a38031 13 8191 6 63 11 2047 21 2097151
def cc_15_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xb83686d0562ac13926095c280408708e01c0304600630c018001800 0x3d497246699b734400c22728d2b6e68d3823987118904d338c8bda845de49ad720d676c6ada8351db1a371cd173c4bb8325592926f48927a248b2c2419b91cc348c40129bd0149004a2adc5040309bcf04ae7024f341239808c0184500c221301075a689ca048d59aa3d093001269bf038dd01a2908f37c05001824 11 2047 5 31 11 2047 21 2097151
def cur_15 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_15_14 (Nat.sub p 448)) (cc_15_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_15_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_15_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_15_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_15_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_15_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_15_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_15_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_15_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_15_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_15_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_15_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_15_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_15_0 p) (Nat.blt p 32)
def f_15 : Nat → Nat × Nat := unpackForestF 0xe6249e6245e6149e604ae6049e6048e604600b4fe5048dcc5edcc5ddcb56dcb4edca39dca35dc93adc939dc938dc936df138df134dc83adc839dc838dd028dc83600b4bdb838d7b4ed7b49d7a5dd9128d9028d7a51d7951d785100b47d6b5cd0456d5b5cd0455d035ed035dd034ed034dd0239d2030d0235d1018d0139d003900b43cb35dcb355cd938cd838cb349cb345cc018cb149cb04900a4fc635ec635dc6256c624ec8040c6246c623ec6129c602900a4bb6b5eb6b5db6b5cb6b52b6b51b6b50c2350b6b4db6b45b6a4eb6a49bf25cbf250b695ebdb5cbdb50b6952b6951b6950baa5cbaa50ba850b685eb835cb8350b815cb8150b6852b6851b685000a47b5a5ca3b56b4a5ca3b55a3a5ea3a5da3a4ea3a4da3a4ca3a46a3a45afa4dafa45a3a44a3a3ea3a3dad24cad244a392aa3929ab24aab246a3928a994ca9944a3926a724ca7244a7128a7124a382aa3829a3828a414ca4144a4018a382600a439d45a9d456a18489d35ea0138a00389d35a9d3569d3529e0189d1399d03900a3f9c0489445e944529434e9434d9425e9425a981509805094256969289682894252942469423e941299402900a3b9304888c5e88c5a90b5c909509085088c5688c528f34c88b5a8e35088b5688a3e88a39889418884e88842888418934a89346892398884000a3787244870486cc5e6cc5285a4c6cb468424c840406cb456ca5e6ca5d6ca5c80a5480928808286ca5a7f3507f3406ca566ca557d8387bb4e7bb427c0307ba356ca547925c7924c79128790286ca526ca4e77a546ca4d6ca3e6ca3d7525c752546c92a6c9296c9287295c729546c9267025c7025470128701246c82a6c8296c8286d15c6d1546d0186c82600a336914e691466913e691366901a690180094b680386394e639466393e65348653406503063936640286392d0094356c5a56c5656b496135456b4156a525fb545695e5d93c5d9345d8185695a569565c018569525693e569365681a5734a5734657239582445723157142568180093b4e45a4e4564e349543544e341530484e15e5192c518184e15a4e1564e1524e13e4f0304e1364e12d009334135a413564c0184125a4a93c4a8184124a48b4848b44488484115e4694c46944468184115a4115641152448384114e4295c42954428184114a41146411420092b3335a33356332523315e3e0183315a3d150331563a94c3a9443a92c3a818331523314e390183314a331463615c361543612c36018331423312d3301a339423392a33018009233004e30046311283003e300360084b2c04e2c0462c03e2d3482d3402c0362c01d0084324c5a24c5624b4929b5424b41249522485e2485a271502485624852259282483e248360083b15c5a15c5615b492235415b411595a208481585e1f02c1f01c1585a158561c83c1c8341c82c158521583e158361582d1734a173461723918a44172311704a1701a1582c1602c1581d008330d15a0d14a13348133440d05e1104c110441102c0d05a0d0560d0520d04e0d04a0d0460d82c0d0420082b011520b92c011420105e0105a0915009050010560684c068440682c0681c010520104e0104a04840010460205c020540202c0201c010420101d008230001f 9 11
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 467 bds_15 (dagTraceF m_15 s_15 7 f_15) (cur_15 0) s_15 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_0 : treeBlockF 0 32 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 467 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_1 : treeBlockF 32 64 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 467 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_2 : treeBlockF 64 96 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 467 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_3 : treeBlockF 96 128 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 467 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_4 : treeBlockF 128 160 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 467 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_5 : treeBlockF 160 192 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 467 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_6 : treeBlockF 192 224 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 467 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_7 : treeBlockF 224 256 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 467 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_8 : treeBlockF 256 288 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 467 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_9 : treeBlockF 288 320 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 467 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_10 : treeBlockF 320 352 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 467 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_11 : treeBlockF 352 384 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 467 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_12 : treeBlockF 384 416 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 467 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_13 : treeBlockF 416 448 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 467 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_14 : treeBlockF 448 467 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 467 (dagTraceF m_15 s_15 7 f_15) cur_15) = true := by decide +kernel
theorem nj_15_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 467 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_15_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_15_1 h1 h2)
theorem nj_15_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 467 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_1 (fun _ h1 h2 => treeBlockF_at nb_15_2 h1 h2)
theorem nj_15_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 467 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_2 (fun _ h1 h2 => treeBlockF_at nb_15_3 h1 h2)
theorem nj_15_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 467 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_3 (fun _ h1 h2 => treeBlockF_at nb_15_4 h1 h2)
theorem nj_15_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 467 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_4 (fun _ h1 h2 => treeBlockF_at nb_15_5 h1 h2)
theorem nj_15_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 467 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_5 (fun _ h1 h2 => treeBlockF_at nb_15_6 h1 h2)
theorem nj_15_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 467 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_6 (fun _ h1 h2 => treeBlockF_at nb_15_7 h1 h2)
theorem nj_15_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 467 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_7 (fun _ h1 h2 => treeBlockF_at nb_15_8 h1 h2)
theorem nj_15_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 467 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_8 (fun _ h1 h2 => treeBlockF_at nb_15_9 h1 h2)
theorem nj_15_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 467 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_9 (fun _ h1 h2 => treeBlockF_at nb_15_10 h1 h2)
theorem nj_15_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 467 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_10 (fun _ h1 h2 => treeBlockF_at nb_15_11 h1 h2)
theorem nj_15_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 467 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_11 (fun _ h1 h2 => treeBlockF_at nb_15_12 h1 h2)
theorem nj_15_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 467 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_12 (fun _ h1 h2 => treeBlockF_at nb_15_13 h1 h2)
theorem nj_15_14 : ∀ i, 0 ≤ i → i < 467 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 467 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := block_join nj_15_13 (fun _ h1 h2 => treeBlockF_at nb_15_14 h1 h2)
theorem nc_15 : ∀ i, 0 ≤ i → i < 467 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 467 (dagTraceF m_15 s_15 7 f_15) cur_15) i = true := nj_15_14
theorem lb_15 : LowerBin m_15 s_15 g_15 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0x55555555aaaaaaaa
def s_16 : List Nat := [0xaaaaaaaa, 0x1111111122222222, 0x50505050a0a0a0a, 0x55005500aa00aa, 0x55550000aaaa]
def g_16 : Nat := 0x11151515020a022a
def ep_16 : Nat := 0x40000000020000400000008002800040404020a020811101010020002200000000000000000
theorem epk_16 : ep_16 = edgePack 0x55555555aaaaaaaa g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 5, g_3), (m_0, s_0, 4, g_0)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
  · exact lb_0
theorem sub_16 : ∀ b ∈ bds_16, 0x55555555aaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_16_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a0220288022008705ecc57915425501540550148352013c34f013c04c0d3004c013004c01300490d240490124049011054304a5a01a0001 0xf24400d240052410a4a102460fa3e0ea3200d2d005250044e0e0420d83a004360d01a004161db5a1d3561cb4e1bb4200e3d00e350055e1b1521a94a005460053e0053d005350113200d2a005261985e1785a17056160521504e1304a1284611842004360043500c2e1102d0c82c00c2a00c2600c2500c2400c220041e0101d00e34004340a35400e3400434006480914800d440802c00c240781c0064000d4c049400385c030540282c00c240201c004140bb5a0b3560ab4e09b4200e3d00e350053d0113a00536005350885e0705a06856060520584e0504a04046018420043e0043d00c2e00c2a00c2600c220041e0101de5b4fe0b4bd2b47bfb43ba24fb0a4baaa47a32439c23f93a3b882376c23300d4f6914b00d476514300d3f5e93b00d375713300d2f4e12b00d273a9230044f3704b00447318430043f2883b004371e0330042f0c02b00427008230041f00c1b0041700c130001f 14 16383 6 63 10 1023 20 1048575
def cc_16_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8808424dc4634033c23a13242e22832802422402402401c41a11a01621601221201201200a4081080042021001000000 0x7c05802052822d4f456012bd3854804a6bd14a0128c02516682f4b05a920ad1014804270084d8607c8c0ea101b030320305d040b5f8160182a0304c060940c12018220103cf40740d1a009344205802171a0262002c010687c0b0f0163835403468024d0e8161c12c1e028ac530d89604014684a802911902631044600580609078282d02c03048ac120201c2905c500a89c0b00c1200a4c48058060900c1201924 12 4095 5 31 11 2047 19 524287
def cc_16_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xf41e83d06e6dc1b8370645c81903205e3bc09f120a213c4704e0182300584b01602c0580628c018020840004 0xb44bc49174912e0a4019448a091680f2c81a5802c0304928072a09401924080518916b0a2b5f15a012ac0253804a6809457a284d44e8049b0092e032456c17ab82d56056aa0a4021180422d303e4c075480d850190182e03054060980c110081e7a03a0211004ae4002c9402802d22601601824940a1200f2381a4602c03049140700c123e01c0109d00109f01d00836 11 2047 5 31 11 2047 19 524287
def cc_16_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xf207903c81e40f00f803c01e00d47488a3831c08e047022850444ed27013809c04e022151007c33e01f00e840da0600204100002 0x3da447e494fa919f11f3d2327929403518069f3c13201a5aee4a8069300d251a03a010566dad4d3569969d2ed0a592d00e5601c9d2a908071ec023a01c6c038d64caf4815a8f2ad1654a28a74414a8628d02508069f00d3d01a5d004b40216804250083afe068060cbb0180182c01054020a00c114507003091940e0044e65084c00e8021b0055e00aba0155590a92f94a00a8c01158022aba04e57094e61192c213903e2f074e20d8381900c2e7005ade0b0061500c260184a0309006110041e6403ad8931ad2000d4c6a28094101a09400d240f050ca4b0020a0055d642b40155802aa8054e4e2846c4e8029b0052e01a4401178022eb684e55094d211910213383e2c074cc0d8301900c2e018540309806110041e6403a01171801622814 13 8191 6 63 10 1023 19 524287
def cc_16_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x82182047e4224013e13c13633222e22e02a22a02a02432402402402401c41c01c01821801421401401401400a5062003 0x72656b5aac6ad56d3aa5a100e5ea84a54e928072300e3e01c7a038d601195315ea52b54655a88a95014e9f2953c51a74a100d3601a6a034ba009680c290184201074060c8041501822034d1f80c3e8187c030f606261aa00d347a03128491e40c43924780300392250a44912c910300105238a6469448c03001052240c0041401c810e50214ae421548325904060020a0052477030034f1dc9600414 12 4095 5 31 10 1023 19 524287
def cc_16_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e06ba68168068068068062362062062062058558056154121a1e11c11a11a01621411211011001000a3081080023001 0x192968072b00e4e01c9a03916bd2153a3a01c6d8c57b08ad60956c02a40351806a2df93e9f2757c4da209900d2eaf25a010b402128041d01832010540608dc924b92a001172e0285b13cb5269684b2cc0c004148726001490072f5e25201c9b5e928072300e4501c7d2a8caecaf5d15ab72ad6454806a700d4db127d3a4eac09b4093201a5d5e4b4061480c210083a03064020a80c1101c6803570069a5535401c69244920c9200e44922a00117290284a12c83271420e0021a4392c 12 4095 5 31 10 1023 19 524287
def cc_16_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xe407203901c80e406d163cd1c0881c4022010c152d2901480a404c1a50528090114d09044802400c186003001800228100080001 0x6e15c6d9540212c6d01800c1486b5e8635277b4d7634a84b4683b458325e82a5d8225c8025a7ea567e2557b25478a527824e77a4d7723e7623d549394b93100d2d7492a74129739287212600d2500d24409211b839098310042d6f82a6f0296e8286c8260042500424018215a1386b838004344a13000e5e00e5d00e5565a5264a4a00e4600e3e4b23200d5600d556b14e6114a6a9465d1426a13e5293a699364813200d2e6592d00c2900c210041d00c190041500c116824c67a405c940491280052400e5d65a5a00e5600e5500e4e5e2425423a00e3600d5e00d5d6894e6014a67146591426693e5113a661364593200d2e6592d0042d004250041d00c190041500c115a1246424863a445a1486293c621345c92c618180041441928 13 8191 6 63 10 1023 20 1048575
def cc_16_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xac28389a20846108420162180601806012648111441103c8f03c0a5280a0280a0154501405014005 0x1fe943e9267f240f54b9da8f3a89472924e2051b6093ec9c7c130fa49df290bb51d7ba36aa25330484e0148a021f54b9e88f3cc9400d24f205001090032276a5400c69d6973a92a00d24e1051b409398ae7295483259c0060060a71a5ce24a9c24a3809200424 10 1023 4 15 10 1023 19 524287
def cc_16_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xf41d8bb0722dc5b0750e62cc198330660bc97815d2a050288cf11e038258cb0141280294500a014028002800 0x11e24c8a8a0470d422826000a4c898a00029310e6991324c00ca645492a2848d1323e8511949517a488b5204568fa29464d39dc69b1d25a8d92b468939e049b1a23e8c91cc248ca0e4631814e00ca68065313e292019458b8a1458506242800084d1302480211622082fb2447d12a43c9121c290fe2547f91a3e0911ee4a90b24c850a0420932064a8eb1287309238c0a1b804903254810940064920205000824 11 2047 5 31 11 2047 21 2097151
def cc_16_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xa25a209e29c19c09c069a6616416216016005a35a05a05055005004c24064004003c21161000c20c00c00c00c0025001 0x8e234a013800d349f8380043491a449e9488f234a2b5ea235aa0b569f35295b4e77b4d9e25e9da529aa4a9a2498d24677a418d2369623500d3d9d13900d354e931559294c9210043d9c83900435118311c8290a8217a23487a5c85a34842447a2489994800d447fa3c9892800d24980280042400d4c439407aa5c81a544192800d2402028004249482c00c249bb5a9b3569ab4e9a34d8cb45763429925e97a5a9725696a52962468ca4595a3e7623d00d2d9512900d25441210042d9402900425050219314800d4491a5c00d5c911500045c908508e234 12 4095 5 31 10 1023 20 1048575
def cc_16_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xa009469409219208e28c18c08c055c5405215205014c24a14a04a04433c43a13a03a03620b60a00a00a00a0005000000 0x819aa4708d2be27001934af01c0020d2068a000b5cad09c002972b08bd4b45db01aed10d66406ab5d351ae1a6d6cd16b24bd5025dac927560926a6485512419b11d46c8d8032baa515900caad5c545582529a1210042e8bc164010ab560511d014858086a84b95225c4a0a4006510014a8ff24000ca6534501242500192407814002090014694802c00c1253cd76946b553356a89aacecd3a186855025ea792ed3893a5a4954c2467892152c8fa9447a0192da4894806495162420082da3814802094180432325c00cae50c540010b942050 12 4095 5 31 11 2047 21 2097151
def cc_16_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xb00d802b83581aa0d30a9813c49c0ce01938c806012f05780b815c02e01586ac0560280d400a004a1a5012809404418088000000 0xf5454be9283d4d72464b95a24400ca25cc92ab448d3d23e87119250d32da8bd4f45dbf1aedf0d564a69b7b349bd1a2cf8d06e44b571259ac92b53c946b248d702459e11f4348c80329b7914abc0a4ddc522ec28c0194500ca22885040109b75049004228b0106a848973148a912a3d08e00324968028b18122484b2ce03001814b409459c490010480f12cb180c006052e46bd7135dac1aad28d4a6e6951d346b812b560956de49d2f24ab712340090ada47d4a23d5689ca6c4c40325b6c12ab5894da84a2d224c0192500c92240484760721703100416d980aaca05364028b1013002094010480e021 13 8191 6 63 11 2047 21 2097151
def cc_16_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c04409f8afc07e03919c80e407203709b80dc0642b201900c806402d15680b405a02d0138c9c04e027012849404a0250100a020 0x1689860388e11a6504e31e2698c038c181a65c971e847993128c709262c0a3040499734dcb1a2e508e32646801934c501c6040d1684798f128c70926240a0030498634cc611c62c8d314271891340041a618d2b0a68c4523cc18946084930205001824cfa2ee7516b468ada1455d01af67cd773c69d9d34d9f11ee708eb364739a238cc91b6608d72a468f123100c9ee484eb2227390138c689b0064d403268b21310041ee200eb0e07384038c001b0020d40106844031 13 8191 6 63 11 2047 21 2097151
def cc_16_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e2c7023810858013e09f00f80722b901c80d056803401a00d006802f15780bc05e02f0150aa8054006903001020800208100002 0x7fa2e6e05736a2a1b005cd602848c9736e2b9b4150d782e6ac142fa6b903254be926be4915728b9b815cdb8a8006173540a1b525cda1280065735c0b9a90502522e6c05735e2a00185cd70286b0973564a1aa15cd48a80021737e8bd9e45de01af680d778069dbf349d19a1684d077c4bdbd25dde12e4bc966404abbb252dd128ee4942f849b5b245db0af006574032b8c215900caaecc54b642a3b1150d682f002174010b8570590042aea014b4e0a3a60503081c93c0c7486b985038d11ae6588d0016a997234 13 8191 6 63 11 2047 21 2097151
def cc_16_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a08a08058008008007c25164e14c1406346340340302300300056021001 0xf525ce9094006493a205000824e68160060938e8bd9f45de51ad724d67806ad9f351e01a3720d16fc4bb5c25592926f409279e48b2d24100ca6f385240328ac014100426f301240108a55041d21a2688d52464b8ff25000cae2e4540010b84a0507a11c4708d168270019342281c0020d003279c5130e522f7251777e8ab9d452e41ab6fcd578e69d9d34da211ef188e78846b0023100c9ef0c4e40326aba131310249401040107bc20390041a92c0c4016b800b5c 12 4095 5 31 11 2047 21 2097151
def cur_16 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_16_14 (Nat.sub p 448)) (cc_16_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_16_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_16_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_16_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_16_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_16_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_16_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_16_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_16_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_16_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_16_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_16_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_16_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_16_0 p) (Nat.blt p 32)
def f_16 : Nat → Nat × Nat := unpackForestF 0xe8928e8828e6249e6245e6149e682ce604900b4fe145ee145de1356e134ee1239e2930e1235e1139e103900b4bd334ed3349d325ed325dd325cd3252d3251d3250db95cdb950d315eda25cda250d3152d3151d3150d715cd7150d7050d305ed4a5cd4a50d495cd4950d3052d3051d305000b47d235cc0456d135cc0455c035ec035dc034ec034dc023ac0239c0238c0236c0235cb34dcb345c0234c9a38c9a34c013ac0139c0138c7128c7124c0136c4a38c4a34c4938c4934c003ac0039c2b4ac2b46c0038c0928c0924c0828c003600b43bab5dbea50bab55bab49bab45ba94aba949ba948ba946ba84900a4fb9948b135eb135db1256b124eb1246b123eb112ab1129b1128b1126b3928b3924b102ab1029b1028b1818b102600a4bab35daf138af038ab351ab34dab345ad138ab24eab249ab151ab05100a47aa25ca3b56a925ca3b55a3a5ea3a5da3a4ea6940a3a46a3a3ea3a3da3929a402ca382900a439cb5e9cb5aa1150a10509cb569f9389f8389cb529e9489ca5e9ca529c9399c83900a3f9435a943569434e9434d999489425e98128980289425a9425694252942469423e941299482c9402900a3b9314888c5e88c5a90a5c909509085088c5688c528f24c88a5a8e35088a5688a3e88a398894e889428894189a4a89a4689a3e889408884100a3787244871486cb5e6cb528524c851406cb468424c6cb456ca5e6ca5d6ca5c80a5480928808286ca5a7f2507f2406ca566ca557d9387ba4e7ba427c1307ba366ca547925c7923c79128790286ca526ca4e6ca4d6ca3e76a546ca3d7525c752546c92a6c9296c9287295c729546c9267025c7025470128701246c82a6c8296c8286d15c6d1546d0186c82600a336b8386994e699466993e699360094b6594e67a4c67a40659466593e659366592d009435f25a63a4863a445f15e6193c61934618185f15a5f1565f1525f13e5f1360093b57a525795e5795a5c1505c050579565993c599345992c59818579525793e579365792d009334eb5a4eb564eb4e553544eb424ea524ea4a4e95e4e95a520504e9564e952508384e94e4e94a4e9464e9420092b3b35a3b3563b34e4c3543b3423b25a3b2424a1483b15e4892c488183b15a3b1564614c46144460183b1523b14e448183b14a439403b1464115c411544112c410183b1423b12d3b01a3ba4a3ba463ba3e3da443ba323b94a3b9323b92a3b018009233784e378463783e378363782d3782c0084b3204e3524c352403514032046341283203e320363292c3201d008432945a294563002c2915a2e2482e2442e1482905e2c03c2c0342c02c2905a29056290522a1282903e290360083b1ec5a1ec561e9521e85e2602c1e85a250501e8562283c228342282c2281c1e8521e83e1e8361e82d200421e82c1f02c1e81d008330cb5a0cb560cb4e1c3540cb420c9520c94a1a2540c85e1804c180441802c0c85a0c8561682c0c852158480c84e1385c138541382c0c84a0c8461202c0c8420c82d0d24a0d2460d23e0f2440d2320d0420d03a0d01a0c82c0082b0135a013560134e0a35401342091480105e0782c0781c0105a01056010520104e0104a04940010460205c020540202c0201c010420101d008230001f 9 11
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 467 bds_16 (dagTraceF m_16 s_16 7 f_16) (cur_16 0) s_16 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_0 : treeBlockF 0 32 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 467 (dagTraceF m_16 s_16 7 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_1 : treeBlockF 32 64 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 467 (dagTraceF m_16 s_16 7 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_2 : treeBlockF 64 96 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 467 (dagTraceF m_16 s_16 7 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_3 : treeBlockF 96 128 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 467 (dagTraceF m_16 s_16 7 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_4 : treeBlockF 128 160 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 467 (dagTraceF m_16 s_16 7 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_5 : treeBlockF 160 192 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 467 (dagTraceF m_16 s_16 7 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_6 : treeBlockF 192 224 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 467 (dagTraceF m_16 s_16 7 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_7 : treeBlockF 224 256 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 467 (dagTraceF m_16 s_16 7 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_8 : treeBlockF 256 288 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 467 (dagTraceF m_16 s_16 7 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_9 : treeBlockF 288 320 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 467 (dagTraceF m_16 s_16 7 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_10 : treeBlockF 320 352 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 467 (dagTraceF m_16 s_16 7 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_11 : treeBlockF 352 384 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 467 (dagTraceF m_16 s_16 7 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_12 : treeBlockF 384 416 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 467 (dagTraceF m_16 s_16 7 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_13 : treeBlockF 416 448 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 467 (dagTraceF m_16 s_16 7 f_16) cur_16) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_16_14 : treeBlockF 448 467 (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 467 (dagTraceF m_16 s_16 7 f_16) cur_16) = true := by decide +kernel
theorem nj_16_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 467 (dagTraceF m_16 s_16 7 f_16) cur_16) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_16_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_16_1 h1 h2)
theorem nj_16_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 467 (dagTraceF m_16 s_16 7 f_16) cur_16) i = true := block_join nj_16_1 (fun _ h1 h2 => treeBlockF_at nb_16_2 h1 h2)
theorem nj_16_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 467 (dagTraceF m_16 s_16 7 f_16) cur_16) i = true := block_join nj_16_2 (fun _ h1 h2 => treeBlockF_at nb_16_3 h1 h2)
theorem nj_16_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 467 (dagTraceF m_16 s_16 7 f_16) cur_16) i = true := block_join nj_16_3 (fun _ h1 h2 => treeBlockF_at nb_16_4 h1 h2)
theorem nj_16_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 467 (dagTraceF m_16 s_16 7 f_16) cur_16) i = true := block_join nj_16_4 (fun _ h1 h2 => treeBlockF_at nb_16_5 h1 h2)
theorem nj_16_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 467 (dagTraceF m_16 s_16 7 f_16) cur_16) i = true := block_join nj_16_5 (fun _ h1 h2 => treeBlockF_at nb_16_6 h1 h2)
theorem nj_16_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 467 (dagTraceF m_16 s_16 7 f_16) cur_16) i = true := block_join nj_16_6 (fun _ h1 h2 => treeBlockF_at nb_16_7 h1 h2)
theorem nj_16_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 467 (dagTraceF m_16 s_16 7 f_16) cur_16) i = true := block_join nj_16_7 (fun _ h1 h2 => treeBlockF_at nb_16_8 h1 h2)
theorem nj_16_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 467 (dagTraceF m_16 s_16 7 f_16) cur_16) i = true := block_join nj_16_8 (fun _ h1 h2 => treeBlockF_at nb_16_9 h1 h2)
theorem nj_16_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 467 (dagTraceF m_16 s_16 7 f_16) cur_16) i = true := block_join nj_16_9 (fun _ h1 h2 => treeBlockF_at nb_16_10 h1 h2)
theorem nj_16_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 467 (dagTraceF m_16 s_16 7 f_16) cur_16) i = true := block_join nj_16_10 (fun _ h1 h2 => treeBlockF_at nb_16_11 h1 h2)
theorem nj_16_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 467 (dagTraceF m_16 s_16 7 f_16) cur_16) i = true := block_join nj_16_11 (fun _ h1 h2 => treeBlockF_at nb_16_12 h1 h2)
theorem nj_16_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 467 (dagTraceF m_16 s_16 7 f_16) cur_16) i = true := block_join nj_16_12 (fun _ h1 h2 => treeBlockF_at nb_16_13 h1 h2)
theorem nj_16_14 : ∀ i, 0 ≤ i → i < 467 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 467 (dagTraceF m_16 s_16 7 f_16) cur_16) i = true := block_join nj_16_13 (fun _ h1 h2 => treeBlockF_at nb_16_14 h1 h2)
theorem nc_16 : ∀ i, 0 ≤ i → i < 467 → (dagCheckNodeV4 m_16 g_16 ep_16 bds_16 467 (dagTraceF m_16 s_16 7 f_16) cur_16) i = true := nj_16_14
theorem lb_16 : LowerBin m_16 s_16 g_16 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xc3c3c3c3c3c3c3c3
def s_17 : List Nat := [0x4141414141414141, 0x303030303030303, 0xc300c300c300c3, 0xc3c30000c3c3, 0xc3c3c3c3]
def g_17 : Nat := 0x103010303434343
def ep_17 : Nat := 0x240424000000000000040000002000200400000000000000000000000000000000000000100010000404040
theorem epk_17 : ep_17 = edgePack 0xc3c3c3c3c3c3c3c3 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_17 : KnownBin bds_17 := by intro b hb; simp [bds_17] at hb
theorem sub_17 : ∀ b ∈ bds_17, 0xc3c3c3c3c3c3c3c3 &&& b.1 = b.1 := by intro b hb; simp [bds_17] at hb
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_17] at hb
def cc_17_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00d0028014009e0cf027033809a0c522203100880410e0810408203f09f80f817c03d05e80f017803c01e00f00780312c0e0001 0xf9341b2783213020120f04e1d084380e8681b0c02a1704c2c078080e8192c02250260f0481a078340e048180902012040241009c1a1082c1d050360905a0e0a81813028250404806078080ee834fcc6978ad1ef9a1dea4fb84976a91ec921d7a3fac477568de9119d194f9d29d3652e68a3cb9438e2851a4fe289dc013a7f26eee4d9d499ba12f73256d84a9ac93ab92655246a013d2c25a384745086820fd001d9c83732066560bca81592827220464207c800d8a8191402e2204c04088001f 13 8191 6 63 10 1023 19 524287
def cc_17_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xf8f8f8f8f8cec8c8c8c8c8c89e98919089888865525049483a23202012090100 0x3f458f9143d24cf0903b14ce8503805cdc153603cd40d3402ccc092f124bc513125cc0952e134b44a2c124600a070202049081209c082913ca04c26124900b23024584b02120 8 255 3 7 11 2047 18 262143
def cc_17_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa02719c27094a508c95e5414150140501404110040100400c4300c02c48320053140411002200800 0xbc4a2e144b60513924100934a4ed090b3a3ac88db114abe51ae93eb44cac92eac4b4c029b0085701d4c056b12ca89229a44a452289449e0f270349a0b2602492492515c9054230408c550e8281a0822124864e21134380a05820 10 1023 4 15 10 1023 18 262143
def cc_17_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x882208461084210805885c561545415013148520481202a0912408118851140500c8300842008002 0xfa493c824fcd3be342f68fbb23df44f72135380e7c031bc493b12cdc492ca34c2492f124e453b8942e04eb7936dc49ac925da0643811b24a35038c09130924bc4933340ca0c31814c25030130 10 1023 4 15 10 1023 18 262143
def cc_17_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xb06488c62184610841e3781e0781d1741d0741d04ad114411038ce0380d1340c1300c0300c006c01 0x4f8249c69d2ad35f91ed0a356927b404d6781c8e83161249384b258ae4aa5c99279304d184924b14e9529b0e4ea509b4992d712552449a4492c81248f0321a046189a3da448c279164d220922f1248929d0e50a189b3d9358525ae04aa10934192582249020642c08bd938 10 1023 4 15 10 1023 19 524287
def cc_17_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x873e9f0f87c3c59ac860aad50a84d245207b3c1e0d45a2c144a050281242e09040040000 0x1888e30d1a61138c1269800e2fc1a3494c71280c6091889a5e128bb249740a2e41230924b72b96c5417c925a128b3248bc492c49c581345d2495c4a2b4923814864288b84916c125525ca94a8b44d2a09453924a60514a09254a85114c 9 511 3 7 10 1023 19 524287
def cc_17_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x2548830193060c183060180000000000 0xfc5321ca067924ce2719a4d32d2e65250c92b9905431c2e63050 7 127 3 7 10 1023 19 524287
def cur_17 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_17_6 (Nat.sub p 192)) (cc_17_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_17_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_17_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_17_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_17_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_17_0 p) (Nat.blt p 32)
def f_17 : Nat → Nat × Nat := unpackForestF 0xb4fcf2499a4e3349a00b4bc64b98c94318ae63150c60b98c14005a3dfa38bf4697e4e2fc9a5f838bf06802d0c0527dc928b9249720a2e41200a4bb62b96c5400523d9928b32480290ec09c581340147f5a4a2b49200a3b0146f4a972952a52928a52494a0a2941200a330129f44532791acf1359f0493c0e404a74e12c012960251e609e4c134012871e53a3ca6c79368f25b1e49a3c92c79248f03202508049fc593c8b268024ee04a74412481285024da0496c09268124b02492040c8093a0126ef0d39f4923c3427847cf04f5e4123c0310126cec4b004998092f01256da539b4a13693a6d26cda499b40c8092a0124ed40e161272c24258474cad0194182c23663028b052980a0301305828cbc4a1609f2d9445b028b04c960972c0210124cac4b00491a8a4851488a252144a20084f4c078980d130162602401096905712492241500108e8c5500421a212442270844d0041f8083b3a8b075140e9261d2403a29874500041b9985c330a8660f0cc1a1982c33048020ccb12e162542f288584d0b094161240105e020ac989e13130270404c49004139182c230480208c040f8081b1f2682c13858210b03a1b2782c0d864260b02a1604c2c078040c8081712078240d004098104e0e0681c09008210602402074040d808168402402054040980812810240203c0407404088001f 8 11
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 209 bds_17 (dagTraceF m_17 s_17 6 f_17) (cur_17 0) s_17 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_0 : treeBlockF 0 32 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 209 (dagTraceF m_17 s_17 6 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_1 : treeBlockF 32 64 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 209 (dagTraceF m_17 s_17 6 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_2 : treeBlockF 64 96 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 209 (dagTraceF m_17 s_17 6 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_3 : treeBlockF 96 128 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 209 (dagTraceF m_17 s_17 6 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_4 : treeBlockF 128 160 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 209 (dagTraceF m_17 s_17 6 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_5 : treeBlockF 160 192 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 209 (dagTraceF m_17 s_17 6 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_6 : treeBlockF 192 209 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 209 (dagTraceF m_17 s_17 6 f_17) cur_17) = true := by decide +kernel
theorem nj_17_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 209 (dagTraceF m_17 s_17 6 f_17) cur_17) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_17_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_17_1 h1 h2)
theorem nj_17_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 209 (dagTraceF m_17 s_17 6 f_17) cur_17) i = true := block_join nj_17_1 (fun _ h1 h2 => treeBlockF_at nb_17_2 h1 h2)
theorem nj_17_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 209 (dagTraceF m_17 s_17 6 f_17) cur_17) i = true := block_join nj_17_2 (fun _ h1 h2 => treeBlockF_at nb_17_3 h1 h2)
theorem nj_17_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 209 (dagTraceF m_17 s_17 6 f_17) cur_17) i = true := block_join nj_17_3 (fun _ h1 h2 => treeBlockF_at nb_17_4 h1 h2)
theorem nj_17_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 209 (dagTraceF m_17 s_17 6 f_17) cur_17) i = true := block_join nj_17_4 (fun _ h1 h2 => treeBlockF_at nb_17_5 h1 h2)
theorem nj_17_6 : ∀ i, 0 ≤ i → i < 209 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 209 (dagTraceF m_17 s_17 6 f_17) cur_17) i = true := block_join nj_17_5 (fun _ h1 h2 => treeBlockF_at nb_17_6 h1 h2)
theorem nc_17 : ∀ i, 0 ≤ i → i < 209 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 209 (dagTraceF m_17 s_17 6 f_17) cur_17) i = true := nj_17_6
theorem lb_17 : LowerBin m_17 s_17 g_17 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xcc33cc33cc33cc33
def s_18 : List Nat := [0x4411441144114411, 0x33003300330033, 0xc030c030c030c03, 0xcc330000cc33, 0xcc33cc33]
def g_18 : Nat := 0x13043300134433
def ep_18 : Nat := 0x400000000420000044200000000000000000000204000002000000000000000000000010040000104400
theorem epk_18 : ep_18 = edgePack 0xcc33cc33cc33cc33 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_18 : KnownBin bds_18 := by intro b hb; simp [bds_18] at hb
theorem sub_18 : ∀ b ∈ bds_18, 0xcc33cc33cc33cc33 &&& b.1 = b.1 := by intro b hb; simp [bds_18] at hb
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_18] at hb
def cc_18_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa205102803400a0050027831c88c0c506203100880410e0810408203f09f02f807a0bd01e80f407a03c05e00f00780312c0e0001 0xe84c194703e13878210e03a1b06c340a860130b01e0203a160d0580e0182c02258261304822078340e048160d02c1a030341009c1a108301e8503a0906c100d41c1a0282a0404c06078080ee834fcb69790d1f15a1e224fc04977291ec921d7a3fac477568de9119cf94f9a2972c51e50a1c793f8e277164de2099c212f83256f849dd491ba04f6e09cd812dac23b40435f084bc0fd741dab83a5606e840d900199f82f3c056620a8c01392826220464207c5c0f0a81b1402e2204c04090001f 13 8191 6 63 10 1023 19 524287
def cc_18_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x882207cdf07c1e1745c1701c0701c07011b40500400f13c0f03c0d2340d030448100310841104001 0x28269f04cf422740d240692034ec277210b807bb83ad81b6a0d740699826a012e407850254028b89a56d02a0613834bd275a90ac4754a36a097464b5a0533021901a4607020410234 10 1023 4 15 10 1023 17 131071
def cc_18_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8691a4281a0280a02087c5f0785c2701b16c1b064990605715c170549324c121481020b82004401 0x2d0349a5128034b813ad842b40da68356e0aac826b007850129a0e2a8389ed128234a409282409e8c12234484f25144920522134160d23244168c22020a8d3a9b42a292a72469a8fa0a3d984f54935964a64121380e638318a0b61825820719824 10 1023 4 15 10 1023 18 262143
def cc_18_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xa42908da308c2308c2308c1d6705c0701b16c1a14a111404f13c0f030cc0300b12c0b02c0b02c00b 0x41358816a100d21fda03f03c7d060f6571e8aa3c94c78288ee061d80a3305072498e00d1b5a73334d5447ae68d4bc9eb89356f0723c0c5401a3681c670b8cc571a8263484450068ce1399826b283d5b074c80d98c1ab103439054c2099800f06812 10 1023 4 15 10 1023 19 524287
def cc_18_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xf0f0f0f0d4d0d0c9b3b09b989190906d5a58513b38382a282120120200000000 0x278a64e9449c03136052601a4a940990b92e142552a0f01c0d0208c0d24dae4935445089220e2401a0e01c0a020160d23426460404306914062240a43834860510a090680e02810 8 255 3 7 10 1023 19 524287
def cc_18_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x84422110884379b0d86c361b0d8572a1509a48a40f66a34184c0592c1604e20100804004 0x5fb5cbe6a17a572f0a85d85cba0a170932dd225b128b5249680a2cc1258838b0068480d12c2257028ad0486e120a422250344906954972a52a54128a724890112981452824a369144d12842450044 9 511 3 7 10 1023 19 524287
def cc_18_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a888180805d58513b38382a1a1811100200 0x1504c5b1014834cf4e33934511133438cc0d14034ca17324504e0d31c38c60d0bc4c391030c34c20a30424 8 255 3 7 9 511 18 262143
def cur_18 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_18_6 (Nat.sub p 192)) (cc_18_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_18_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_18_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_18_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_18_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_18_0 p) (Nat.blt p 32)
def f_18 : Nat → Nat × Nat := unpackForestF 0x74fcc4e33134cc0e3303401d2f245cc91400747c60e3183401d0c064fc30d30428c1090064bbad72eb50ba572e950ba172e8500191ece4cb3912cd28b3492cc28b30900643b00e2c034018feb428ad090063b018de965ca59529528a54929428a50900633a0d228344a012280440153e6d4c9b5126c189b050054b97172603497140054795950054390d724354900e24034014fc053b8c1323040014de2418890500533870d2142885090052f014adf7587dd41f7487dd01f43c7d0c0052776571d95476531d94476061d8140148c044f6f8d5ca4c6f4d5c0346f0e4044e6d070044b0111da44c69110044360139804d600f58036600d5803460099801e01108043f010ed604e58109603658099601e010e80437550e10f4e43d094824439293e404f8c10e46438f90d3d434a52544490510d21430c51a44430b51020430940436410700433010bcf44c3d110042b32138e83432108c83d320e8c836320d4c83432098c81e010a8042726938b934269089a3a2ad00a830268d8992e270d098210109890342307004230107c82341813860421d130603a180d8602a198e0602601078581c0106c04171213048440104c084e0e0d0382402108083d0b0d0083a020d80835020d01834020a8082602078081d01048001f 8 10
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 209 bds_18 (dagTraceF m_18 s_18 6 f_18) (cur_18 0) s_18 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_0 : treeBlockF 0 32 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 209 (dagTraceF m_18 s_18 6 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_1 : treeBlockF 32 64 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 209 (dagTraceF m_18 s_18 6 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_2 : treeBlockF 64 96 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 209 (dagTraceF m_18 s_18 6 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_3 : treeBlockF 96 128 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 209 (dagTraceF m_18 s_18 6 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_4 : treeBlockF 128 160 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 209 (dagTraceF m_18 s_18 6 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_5 : treeBlockF 160 192 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 209 (dagTraceF m_18 s_18 6 f_18) cur_18) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_18_6 : treeBlockF 192 209 (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 209 (dagTraceF m_18 s_18 6 f_18) cur_18) = true := by decide +kernel
theorem nj_18_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 209 (dagTraceF m_18 s_18 6 f_18) cur_18) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_18_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_18_1 h1 h2)
theorem nj_18_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 209 (dagTraceF m_18 s_18 6 f_18) cur_18) i = true := block_join nj_18_1 (fun _ h1 h2 => treeBlockF_at nb_18_2 h1 h2)
theorem nj_18_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 209 (dagTraceF m_18 s_18 6 f_18) cur_18) i = true := block_join nj_18_2 (fun _ h1 h2 => treeBlockF_at nb_18_3 h1 h2)
theorem nj_18_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 209 (dagTraceF m_18 s_18 6 f_18) cur_18) i = true := block_join nj_18_3 (fun _ h1 h2 => treeBlockF_at nb_18_4 h1 h2)
theorem nj_18_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 209 (dagTraceF m_18 s_18 6 f_18) cur_18) i = true := block_join nj_18_4 (fun _ h1 h2 => treeBlockF_at nb_18_5 h1 h2)
theorem nj_18_6 : ∀ i, 0 ≤ i → i < 209 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 209 (dagTraceF m_18 s_18 6 f_18) cur_18) i = true := block_join nj_18_5 (fun _ h1 h2 => treeBlockF_at nb_18_6 h1 h2)
theorem nc_18 : ∀ i, 0 ≤ i → i < 209 → (dagCheckNodeV4 m_18 g_18 ep_18 bds_18 209 (dagTraceF m_18 s_18 6 f_18) cur_18) i = true := nj_18_6
theorem lb_18 : LowerBin m_18 s_18 g_18 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xff00ff00ff00ff0
def s_19 : List Nat := [0x550055005500550, 0x330033003300330, 0xf000f000f000f0, 0xff000000ff0, 0xff00ff0]
def g_19 : Nat := 0x110053003500770
def ep_19 : Nat := 0x240024000000420000004200000000000000000000000000000000001100030030002200110050000500440
theorem epk_19 : ep_19 = edgePack 0xff00ff00ff00ff0 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_19 : KnownBin bds_19 := by intro b hb; simp [bds_19] at hb
theorem sub_19 : ∀ b ∈ bds_19, 0xff00ff00ff00ff0 &&& b.1 = b.1 := by intro b hb; simp [bds_19] at hb
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_19] at hb
def cc_19_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa2051028813449a04d026812c29604b025812c096047123811818c04602283140880c4022010c18604206101080820a9600d0001 0xf84c0782203a0f01c0680c83c0601a02a170140a80983c0481a01a0d00d0680403c0201e006090030280292d0089504e4982524a1205e0842d0401581b0a40d04e05c2502c118110840803e03c1e81c0f00c074058360281a8120d0070640302e014168080780203ba9b4fd11a5e46d1efc68777a4fb7925d9e91eba48751a3fa211dcd88de4a4672194f8e0a5c5e51e202870893f7f89dbd44ddd0266dd92f68895b0a49d62246ad84f54025a8e11d380869483f4581da040dce80666882f2d81592c09c700462f81f1280d85205c010260001f 13 8191 6 63 10 1023 21 2097151
def cc_19_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0130a604c09813026044488108610420803001f0be07c0f05e03a1702260400610c01042004008000800000 0x7e470f88d1da2c3a45072498e0901991e3313c5c478b84f018160302c8e4bd1896a092b402527a49cf0929b923362426a47cd08e9911cb12386046cbc8c96918ac2305425c104b558170602d5603ca806538092501150058980b1181e22034 11 2047 5 31 11 2047 19 524287
def cc_19_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c310620440881102204408811022044088100a00400800f09c13421a8300600821002004008010001000000 0x500513024a617290549e13270445c8e19a30100f06834bc4bae92d544941122b817ad85ab415ac852b013ab84aac11aa842a80fa883aa00da683298099502596078101d9292242448ad722350869721250 11 2047 5 31 10 1023 18 262143
def cc_19_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xe41c83906e2dc1b07606a1d41a0740661cc19058d300600c0180300600c0180300600c01612c0580b0141014 0x3e82c7c048f4101e00e018343346006052511cc9a31922b52055a38a7469427527ae24ea2c9b44935870bd0a16a102b3f8527e09cf6129e4233b8427607cea0f5d0172682a7304c0e089c80f3881d66298ca51188ae309546f2bcdc569b4ab361526b29cd4529a4a3341426727cc84e98c9b301324b25c0a4b578152e8292b04c0a084ac0b26015 11 2047 5 31 10 1023 19 524287
def cc_19_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41606c0561ac150690d013b4700d09812c2580a0940242404800e11c0304600a11402044008010020040004 0x4f03c9c079349000c9e0183cb46bd66d6ab9ab56b52aa69d52d2a9da3533429747ce48f6949eb21393026b484c68896d09259f0bd3a14a6c254c8469807cec0f660174b8298b0451208654121982488029221723c1a3d0148c079140f220244301c8309904112041640024 11 2047 5 31 10 1023 19 524287
def cc_19_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d0524a4148280d003b4700d0981300600c018020840080100184300600a11022003086008208410001 0x5f85cbe0a97a0b2f01217238d04739e8c738af66952cc2959651b289f6493d9726ae24cb202f6285ac40ad8614b08276084ac008d7610ae81b4b835b905ca20aae01306022b703ce2076d42250024b26b962d42c0ae57950ac271564d2a0264d0240d269468f0351850248 11 2047 5 31 10 1023 19 524287
def cc_19_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xd41a8312601bc3706d0d81b01586a0d21a02768d09812c2504909011c2304600c01802083084104200400000 0x7025cdf4a9bc4a374925404c9a048108d2551e0413c9e0496a572a09a4e024e74bdcc96b952b71252e149db892b6d236d242b747cea8f7649eec1353525bae4a75892b0121d50b5a815b4c2769042ca075920e6601b3a8319804d74094b81251824910890c051e00a4784c8c049140d31c1663024860a110071e01c3d01c 11 2047 5 31 10 1023 19 524287
def cc_19_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c1306604a19412825048190120240480900f95f03c1780e85d03a0740e044c0610821002004000400000000 0xfe131f8263e0507b078f50d1e8163cc247903803110f41800c14802bcff549dea6ba54a7ea8cfb515a49f235327d0bcf9169ee2b3c4527809cef135dc1f2ec3a7686c770c9d8171542a7584c11089d40f3a41d5a888a0091c89438d24 11 2047 5 31 9 511 19 524287
def cc_19_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xf81f03e07a1f41e83d07a0971282504a0941282504a080af85f03c1780f01e03a1740e05b0b410b010010801 0xf00512815a938ab49853a4a29b03145748a13304e93626d2405e8f82d47815a3a0a51c04681822c6c0f9820751a0363d8194640b8ae055180260b81145c079d203b1325c89128444572202a10f05c8301a26809210099063500192600c1322a8bd1445a8722b43514a0669cea34d86126b709254e48b0b241850a69a85246e28b091418382d41415a0809cf004d8201f40c0e5fa064fb0316581526409a02088f8014 11 2047 5 31 11 2047 21 2097151
def cc_19_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x8818808808808808615785605605415405405405404a54a04814804804614411581211010e10c10a10a00a00a00a0005 0x4302801814a095d9c95aa2956a19559514e7f9426693a4e936a105ea085da004e8e84a9f846788429f03e6183a9e8363f8329e02e2c82a9d8260d8229d01e9c81d8785c9a23899a349913898934830345404c87a44840349bb5e9b35a9ab56983528bb4e77b4d5523d97a39972356d2311e93d9693996135341319585e950529304a928498204677841820368e0356982e47022790148085c7f0347e044790489183c910349082c900247c01c 12 4095 5 31 10 1023 20 1048575
def cc_19_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xa80a80a807987617417407217207207017007007004184003e13c13c03c03c03a1381098080061060041040021020001 0xa8a2f5051762a69b61349b01a2cc0d056849b5f249af122b889048e29b5d149ae0a29b0506b40b559059a482b5041469208d580459581f4000c99c0549f026a3022510151e407088030ad0af564576902ab39152940a541c519aa27c92132ac02b520156ae09d1f04aab0233e410aaa07cc503aaa01b2140caa605c5b02aa901308408aa203d3901d8301a2d4110066b80305ca422f4e91769e6bb36359871aad38d469a4bae62595712ad30946962ba6e159208aad28546920bd4205da48275201268a085430419381d4140d9a805c90022a302e510170060a8f8040 12 4095 5 31 11 2047 21 2097151
def cc_19_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xac1506a0521a41482904e29c1306604a1941206404618c1182304608c0f91f03c1780e85d03810b410010801 0xbf13cbe13cbc818bc014bb150ba12cb9138b812cb695cb6154b5818b5014019340192419930c1a5ec1252c0a4abfa46b3a3db2a3abea36bda35bd15ebb95aba956b9952b894eb794ab7146b4942b413eb393db312eb292d67839498313001db2019b1815038118785c50024 11 2047 5 31 10 1023 20 1048575
def cc_19_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682c0d61ac150690d20a41482904a494128240c808c318220c40843005f0be07822684006108208410001 0x19d15cc78926684d31a24997458cb228654133280819113cc79286348e3162780313c0189e0340d33e6bd9e35ace1ab66cd4b3269d9834ac99a3648d0b1047d6623dc80ad63855b1829d8a142c489f5a04f71225d88129be8915ec4870e07a510391801ae180c5b005aa1025c20a25d8492e42498014c 11 2047 5 31 11 2047 21 2097151
def cc_19_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x9018e18e05ba5815615415215014e14c14a14a04a04a04a04a04244204204203e23c13a13a03a03a038105a040040002 0xcd14c0403ce7a5ee525ae4a56e4252e3a4ee324ae2a46e1242d2a3eb3a3de095ee0152df94adf146db13ada939c4936b3931c4926d31256c83d510351a82dde829de02526821ba124c215cc0134b8124bf124be134ba148bb12cd894cd8144d7818d7014d5818d5014b8140b912c17138dd25adca56dc24edba42db23edaa3dc4235b2a32da15ed995ad9156d6952d614ed494ad4146d3942d3136c4135d292eb292d680394a0313201dd2019d181506011d0848d0044 12 4095 5 31 10 1023 20 1048575
def cc_19_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b41416804e1983302604a1941280dc1a0340680d01a0248404708c1142280500a00c410410801 0xef13cee934ee12ced818ed01401944b812801924f425ef3a52eba4de9a4af2a46f1a45dba3ac5236f115ef095aef956ec952ec14eeb94deb13ed393aea936b4932ea12ee992d3401de9019e881508811e724ce6a44e6028e5824ce95cc7924cd134c6924e2028e1824ce944c8924c5924 11 2047 5 31 10 1023 20 1048575
def cc_19_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xa3140280500a01402805008cb10610c20841006003e1782e85d03a0170280408610c01042002104008010001 0x84096a0f25683893a0d24d7b4915d32426fc8f98123283057a0715a81855a05152810519ed14580c4f9a913a8084d96f1328044b9d312d1a8076000197fc054170117ec971fa2507e4571f805c7dc141f01346684d1f214c7c0d400324c00c531fd45e7f1169f64567d5149ed34e750d35f424d718925932457cc905f115a7bc559ee14e760535ee13e7b44e5e513278c4c5be12e5fc489ec04d15c124370457ac105e9144780491e614c790531e0150 11 2047 5 31 11 2047 22 4194303
def cc_19_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xb01586b0560ac158262ca194120630c608c05e0a0921202384608c0180300600250400801002000200000000 0x7e4ae4388e21b468f81348681c4320d18d248fca447c89a43ed7a1e6b50eb56861a9402d39d769acca3d85d1cc2c8d5c24630a95e850a941c52a0d292f714675ca0bdc4da0426adc12a6309307a0f6130730903515418bb8491e92b8f3134790a23b85220b279051347809641206208028b9130 11 2047 5 31 10 1023 21 2097151
def cc_19_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xa60a41a40a40a40a407587407217207016e16c16c06c03d83c03a13a0381380361360341340321320301300300018000 0x17412890897a4125d8c895623252840929f12466e88e99023690055a321558fc53a0714a8f8519e11428f44f9b313a8f04d9771328ec4ba2312d1b80763a0198e4054210117c04d18f12400cd700315c8c917a2445d8dcd761e3597d8d56363518d4975ca259670956342518cc57a2a15d8cc53a321498b450a2b14183c4e9ef1366e44a98e1268c41745b059104156300518b85722c15c00c551e01405d84c0031248a49762325a8b495a2b255850939e72427008f9822328a857a2915d8a053a0514a89c519d91428984f9ad13a8944d9731328904ba2312d1b0076220198840541b011 12 4095 5 31 11 2047 22 4194303
def cc_19_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e08838808808808808807e57a27817427217207207017007006e16e06e03ba3a0381380361360360078041021020001 0x26025097c5725e1509708f25b12896849259028960091721386684d0032445c04a18d12400c8d09a0241e04b26a35e9a4d4a5534d94cd2a67346994d166425e98496a5d25695c94a5624e9549365423e94c8f5c212d9484a6511255a4484da02d9400aa4f0299380a24d0269300964b0241dc085f915c6745723b45e8a5175fd34d924d2648345860d059f24d91c926462457209064215a904566331568a4546331469005161513e7a04c9c112e60c4884704d914126440451641062e1448b0551dc138 12 4095 5 31 11 2047 22 4194303
def cc_19_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4b482904c3981286504818c310620440843082104018010006d0c0142204400610c01042004008000800000 0xa0c9728215ca045428005c9fc142782349f44e27c1349e89327835000c9300324c1e8d30a804ca1517a8445a9f915a7b4529d4d3a5434d9e496a772569d893a5624d9d88fa7523999c8ca652319d0535a914964c516731419c813a7104d9c0130c104929c1166f0429b81066d0409ac912602349a09326624c98c0a262024 11 2047 5 31 11 2047 22 4194303
def cc_19_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0160291d20a414829048590120240442804f09d0ba0740e05c0380700e002d0400800080000000000000000 0x9712453c1229d0893023ca6c94534492990514c024a5494528490a80983d0401e0141340918d248b812ca89ad542d5aa069d4fb4d9d5a2ca6d0a9c4bd4ba5aa592b52694a9248d3aa45a451f4a68f5c625b4812aa3c94d1c4a28d24d46125a2c922de484dc05b45029a24128f60868709143044 11 2047 5 31 10 1023 21 2097151
def cc_19_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c08c08c08c059a5805805805425405404e34e04e04e04e04454214013e13e03e03c13c03c03c03c009a061041021001 0x2c96bb61b5ab35ab596d56ac69d34b42b292f592976c849d49a4ab15234ae90ac447d61a3d72096d844aac125360128afc9357c496bd248b992138816d780a6bb04a3f821ae09c56e4d2834b95a85cad0284f08d2b227158934ac01c55e0d2834893d2346689a2e48f2b96bd5b35aacdab55cd4a9169d2ab4dab52f55894aa04954fa499d9234aa9067646d492356649ed564eaaa27354938aa09b54e4d6a6268d39312a81ed4a0e6a406a5d8319711a4d69726846933244 12 4095 5 31 10 1023 21 2097151
def cc_19_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xbb5702e05c0ac750690d01a0140270ce09c1382701ba340604c01612444048010020028c3104104208010001 0xbb8d7aed35db60d56c3352a88d2a79346bb095ad8255ba493a9724aba091a61242b9c8fac323d7284b6e6129b94495771213980b6e402ab8c0a6e2028b8409ae0025b7c090850219e08d2dc038b6c0d00335c00c9717645c674572d845eb11176dd35dad8d667e355b68d46d925eb28976d924eb60926cd242b2c906a123a9dc8dad715eb58576d515c6cc5659c155b5054ad3151b48542d105d314164ae055b40146ce25cb30970880482d411003254980902c704cb18100860282800900323463c4917412c 11 2047 5 31 11 2047 22 4194303
def cc_19_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x9404a01540a805402a013869c04e026053009804a0a5012802da14089043841c00e0040c20008204002000820400200004000000 0xc751771b45ac8515b1f455c78d7b1d35dc70d3b1b34dab88f71a23ac648e718238c5c8db16235c548d2572318604f71213ac444e710138c344db0c135c2c4d1d91314c00f70603ac140e704038bfc0dafe035bf40d0f1031a0c972fa15cbe4540b5044220d32e745eb251768534dbecd26f8345ab8d06ee25abb4966d9256b24946d9246bb0916ad23e9a88c99f14dbdc526f61456b4504b404dbd412af4049bcc122f2046bc4116f004430c106ce244b309519d15c5d85425c238bac4e2ea1345d04a18f1242800908612c 13 8191 6 63 11 2047 22 4194303
def cc_19_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x803e5f0f166b2190a55028140a03e9e0f0783c154a05028140a050168a05028140a05005 0xdaa006d12784698a138c3c9a6140e3030692e23cc4c9461c4930905181024c511c6268d1f026984038c041a3b88f30f25187124c1c146000930a47184a34c209c60e4d1060687923cc0c946044930105180024 9 511 3 7 10 1023 21 2097151
def cc_19_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xd85d80d80d80d80c45c40c40c40c40b05b00b00b00b00b00b009c59c09c09c09c09c09c08858808800a0080041040001 0x28325cce857335150cc0173290507811733b15cce85432f05cca01433625ccd4941f915ccb8173270503e11733115ccc05432f05ccb81432a25cca49432815cc9c5410f05cd0917b1c45dd0cd7b1e35dd0cd3b42349c84d0b1f341d0497b4025dcfc972972599f89573e252cf49473c250ce457b3815dcdc572071597d855734152ccc54732150cb417b2c05dcac1711f05943815726052c9414724050c88d732035c 12 4095 6 63 11 2047 22 4194303
def cc_19_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a08a08628608608228208208208205b45815614a63e63e03e03a23a03a03623603603603600f40c10a1005000000 0x35d028d700935a14cd645034f45ec751775235ad44d6743356c74d4743346d40d168524dd6c92758245a4c905fd14dd5c527561458145051504dd541275404547410722344c80d528325c980941f915c7805410f05c3e01425c2389e08d1dc1387c04d0f20384180d34e128d344934b03cd280c35245ed4517742455c6d14b50356d08d574f34ec6cd36b623dd308e7492359848c61e13dd204e7471357844c53603dd180e7450353e40c40335c00cd726045ccec57336150cc41732a050 12 4095 5 31 11 2047 22 4194303
def cur_19 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_19_26 (Nat.sub p 832)) (cc_19_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_19_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_19_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_19_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_19_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_19_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_19_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_19_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_19_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_19_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_19_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_19_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_19_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_19_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_19_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_19_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_19_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_19_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_19_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_19_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_19_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_19_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_19_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_19_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_19_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_19_0 p) (Nat.blt p 32)
def f_19 : Nat → Nat × Nat := unpackForestF 0x35c051ae024d5124eb253359281aa245d50a4ea851754093aa045005a7e8b17b458bba2b56d15a769a4a34d249a2a39d281e6940c34546ba2939d149ae8a0e74506a00b4bc91a7648d27244bd9225dc912e64894b244a392250ce8ae674543242bd9215dc90ae66a973354a192152c90a8e485432e2b997150cb82e65c143240bd9205dc902e64e973274a19395cc9ca864814b240a392050005a3e44d72fd8ad9035cbf62adfad7afd6bb7eb4ebf5a6dfa8eafd4737ea38bf51b5fa8d6fd46989a38c4d1a5fa4eafd2737e938c389461c492fd26d7e935bf49a60e8e30746983938c1c9a5fa0eafd0737e838c00946004930005180024bf41b5fa0d6fd06800b43bc1a4df2572f92a178345bc0a4de0516f009578049bc0245e011af008b7804400527dbed7adf6bb6fa56ba89c5d44d2df49d6fa46b7d1f5be4a6df24b6f82ab7c14dbe0a2df04d6f825b7c1200292ed06bb6d838b6c1a5a0d46d049d68249b40af5a0576d02b968152b40a8da0542d00bb6805100523d9c972bb6ad6625caedaad7697abb4bb5da4eb182658c102bb48d5da3eaed1ed764aabb2535d928aec93576496bb2495d829aec1280290ea46bd5b938adc9a548d6ab40b95a050a91ab55e4e2af26957838abc1a548d4aa44bd52252a909d5484e6a427152136a909ad484d2a4073520350051fd12d6a896ad44b4ea25a6d3a1229d08944a5ea6094530492980514c024a252d51295a942514a124a252951291a8947d4492aa2494d124a28924d44925a24925120a68904a00a3ba182450c1126d8bd36c5a9fd2e4fe5727f2a13f85c9fc284db15a7c2713e1349b6294f49326d4b53c3509b52b4da8fa6d4733694d9b4a0cda13a6d09b3684c9b4214da1066d08000a379ad22496d7a4b6a53424c92da34cc9324b68b25a5e988144c40924b4b52f250978ae4bc5424b4ad2c23c960944b0492580512c02492d2949693a4b49b25a3e92d1ec964a64b24b2582a92c14c960a24b04d2582592c120028ce446932234591124c889164409322045004a7c7297a394bb1c9568e4a747251a3927d1c9368e4974720663902a0094b8c1aec60d46304bb182518c0a7460526300bb18051004a3c5c572214ad1615c8852ac4257a212bb1094e884a34424fa2126d1092e88496c420662102a00943849af424d6a126ad0ca388651a4320e219069093528491cc248d6122bd091528481cc240d40127effa5a7fd2b3fe939ff49aff95e8209e4104d208031040147fcad3fe559ff2a4ff9467fc9f3fe4d9ff25cff8197fc0a8024edeb8bcf5c5a7dd2e3ee941f72b8fb85c7dc283d7159eb8a4f5a4d7ad20be4531eb2b4f83507acab3d64f9eb272f584d7ac208024dde9288e8a5e745293cc531d148cf214c74522ba2579d12b4f0150744ab3b44f1da268ed12c7680c3b4051d12a4e894e744a6ba24f9d126ce892e74496ba2065d102a009336f12f396931cb488e582872c12378969bc4acde2526f127378929bc48ce182870c12378909bc2bcde1526f0a5378519bc052de02500497b46969a34acd1a4e68d213468f9a347ad195e68cad346559ae298d71446b80c35c051a32a4d194e6a80c354051a3294d194668ca13464d9a325cd181968c0a8024ada0090d0044619af30cd699d2b8c3356619a93344d18669cc334a6522c32914194098ca040619a330cd0991278c315a63d2830c5598d470c314e62c9e30c5098625cc31296181eb0c0c40124ec214458d2f2c694963494c014c58d232fc4f16346cbe13c58d1aac657978030bc01458cad2ec541632acba12c58ca92e44e16329cb812c58ca52c65196a2b8b51545a80c2d405163284b193e58c9eac64b96325ab181958c0a80248d5c692ae34557124ab89155c292ae14500427aa2579512baa8856544272a21195107ca8836544172a20995103c0084b521aea90d45484baa4251520aea905454809ca404900423a8c171392aca205c4e4aaa72179390ba9c84e4e4232720f93906c9c82e4e4132720793903a008434a9af254d692a6ac98a384c51a2624e131268953524a91ca548d52a272951354a82f2541480107e8b95a45cab22e5391729a8b85e4801e2400d1200589002445c2d22e159170a48b84645c1f22e0d91705c8b82645c0f0020ed038bc81c5a43d2e21e9410f2b88795043c2e207159038a481a4d40d20a06535032828404c40c2d20cd41030ac8183e40c1c8020dd010887495e3a4a91fc130e928c7e04c3a4a29d2178e90b47c0503a42b1e40f0f20687902c3c8121e4070e90a47484e3a4269d20f8e906c7482e3a4131d2078e903a008333492f1a4968d24ac7192838c921a4948d249c6ea5c3752a1ba4a0dd2486924a349231a4908d227a69135348949a4494d20b469056348271a41080105e5ba392dd1896e578b72a45b94a2dca316e4f8b727a5b85e3181618c090b70b45b8562dc2916e138b70945b8462f02e178150bc0585e0242dc2116e0d8b705c5b8262dc0f0020acb50884bb5e25dad15ed70af6a05795c2bca812ed58976a4559382ac9a12ed38976945404c25da312ed089727a4b93128d1e12e4b49724a5024825c2f13c0f0970a44e03c25c251349009708c4b82e25c1480209c9504838a391c5188e2568910b83895623c1a0e2538712844603c1c49b1140f07126a440481c42f10c070710b4388562002610011080058400241c4290e21387c0583e0241c4250f41007108c3c01c1c4210e20f87107a3882e1c4130e20787103a00823180af0c0568602ac30152180a70c05286028c301421809f0ca530652883013a1809b0c2570612a8301320040f8964b84b25a2585e12c2d0961584b0a42584e12c250961184b0842583e1482e0a41504b074258361382609c1104b0642582612c0f00206c48490242440a92f054968426b8213501092e0849402a4ac152520f91c07c8d02a49c1524a0e22c071140384981c2400a9230549082a47c1523a0cc9e0548e42a470152360a91905c4f02a462152300a80f0540640102e1402c0089304c0b00224a0105e0881e0440d0020b401056070260381101c0780e03400829004138180780c03400825004118120b8090540481e0240d0020840103e0081e8040f00d0680103a0081b0040d4020680403c008190040b80205a0101e00c0a004074010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 862 bds_19 (dagTraceF m_19 s_19 7 f_19) (cur_19 0) s_19 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_0 : treeBlockF 0 32 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_1 : treeBlockF 32 64 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_2 : treeBlockF 64 96 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_3 : treeBlockF 96 128 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_4 : treeBlockF 128 160 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_5 : treeBlockF 160 192 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_6 : treeBlockF 192 224 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_7 : treeBlockF 224 256 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_8 : treeBlockF 256 288 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_9 : treeBlockF 288 320 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_10 : treeBlockF 320 352 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_11 : treeBlockF 352 384 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_12 : treeBlockF 384 416 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_13 : treeBlockF 416 448 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_14 : treeBlockF 448 480 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_15 : treeBlockF 480 512 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_16 : treeBlockF 512 544 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_17 : treeBlockF 544 576 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_18 : treeBlockF 576 608 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_19 : treeBlockF 608 640 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_20 : treeBlockF 640 672 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_21 : treeBlockF 672 704 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_22 : treeBlockF 704 736 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_23 : treeBlockF 736 768 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_24 : treeBlockF 768 800 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_25 : treeBlockF 800 832 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_26 : treeBlockF 832 862 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) = true := by decide +kernel
theorem nj_19_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_19_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_19_1 h1 h2)
theorem nj_19_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_1 (fun _ h1 h2 => treeBlockF_at nb_19_2 h1 h2)
theorem nj_19_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_2 (fun _ h1 h2 => treeBlockF_at nb_19_3 h1 h2)
theorem nj_19_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_3 (fun _ h1 h2 => treeBlockF_at nb_19_4 h1 h2)
theorem nj_19_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_4 (fun _ h1 h2 => treeBlockF_at nb_19_5 h1 h2)
theorem nj_19_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_5 (fun _ h1 h2 => treeBlockF_at nb_19_6 h1 h2)
theorem nj_19_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_6 (fun _ h1 h2 => treeBlockF_at nb_19_7 h1 h2)
theorem nj_19_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_7 (fun _ h1 h2 => treeBlockF_at nb_19_8 h1 h2)
theorem nj_19_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_8 (fun _ h1 h2 => treeBlockF_at nb_19_9 h1 h2)
theorem nj_19_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_9 (fun _ h1 h2 => treeBlockF_at nb_19_10 h1 h2)
theorem nj_19_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_10 (fun _ h1 h2 => treeBlockF_at nb_19_11 h1 h2)
theorem nj_19_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_11 (fun _ h1 h2 => treeBlockF_at nb_19_12 h1 h2)
theorem nj_19_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_12 (fun _ h1 h2 => treeBlockF_at nb_19_13 h1 h2)
theorem nj_19_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_13 (fun _ h1 h2 => treeBlockF_at nb_19_14 h1 h2)
theorem nj_19_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_14 (fun _ h1 h2 => treeBlockF_at nb_19_15 h1 h2)
theorem nj_19_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_15 (fun _ h1 h2 => treeBlockF_at nb_19_16 h1 h2)
theorem nj_19_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_16 (fun _ h1 h2 => treeBlockF_at nb_19_17 h1 h2)
theorem nj_19_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_17 (fun _ h1 h2 => treeBlockF_at nb_19_18 h1 h2)
theorem nj_19_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_18 (fun _ h1 h2 => treeBlockF_at nb_19_19 h1 h2)
theorem nj_19_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_19 (fun _ h1 h2 => treeBlockF_at nb_19_20 h1 h2)
theorem nj_19_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_20 (fun _ h1 h2 => treeBlockF_at nb_19_21 h1 h2)
theorem nj_19_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_21 (fun _ h1 h2 => treeBlockF_at nb_19_22 h1 h2)
theorem nj_19_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_22 (fun _ h1 h2 => treeBlockF_at nb_19_23 h1 h2)
theorem nj_19_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_23 (fun _ h1 h2 => treeBlockF_at nb_19_24 h1 h2)
theorem nj_19_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_24 (fun _ h1 h2 => treeBlockF_at nb_19_25 h1 h2)
theorem nj_19_26 : ∀ i, 0 ≤ i → i < 862 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := block_join nj_19_25 (fun _ h1 h2 => treeBlockF_at nb_19_26 h1 h2)
theorem nc_19 : ∀ i, 0 ≤ i → i < 862 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 862 (dagTraceF m_19 s_19 7 f_19) cur_19) i = true := nj_19_26
theorem lb_19 : LowerBin m_19 s_19 g_19 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xf0f0f0f00f0f0f0f
def s_20 : List Nat := [0x5050505005050505, 0x3030303003030303, 0xf0f0f0f, 0xf000f0000f000f, 0xf0f000000f0f]
def g_20 : Nat := 0x10101030030f070f
def ep_20 : Nat := 0x200000040000000020000c0008000000000000000010101030030002001010100000000400
theorem epk_20 : ep_20 = edgePack 0xf0f0f0f00f0f0f0f g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_20 : KnownBin bds_20 := by intro b hb; simp [bds_20] at hb
theorem sub_20 : ∀ b ∈ bds_20, 0xf0f0f0f00f0f0f0f &&& b.1 = b.1 := by intro b hb; simp [bds_20] at hb
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_20] at hb
def cc_20_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa05502a81540aa0520e901480a4052029013459a04d026813019804c0260130098047163811818c04602205100860a9680d0001 0x1c4580368a00685000c02e01705402c0780540d00a01601013001c0b80341500602600b04401405800c0900302e0050540060280e09681b12b03324e0644840c08f81711900712d0042540b04981489282705e04a0b40901580f82901e04e03a0940641180982101203e02207403c0d80481900802e00e05a0100780100ecee34f9ba69733cd1e521a1c9524f90c4971c491e2d121c4723f84447701c8ddf5919be114f79c296f0c51dd28a1b8613f6e4276d3c4dd98899b1812f5fa256b6449d4e891a7d04f4ce09693011d1a821a1e03f40a0767400dccc01998102f2ba0564dc09c6c0118b901f0fe0360e405c0080980001f 13 8191 6 63 11 2047 23 8388607
def cc_20_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd03a0330e41bc68f900a003c2780f01a2302600b096024448080900200308600a11402044008010020040004 0x1e04c7a4d1e1207c8c1d85c060b3da5ef496baa56e894b8a4ee092b5246d290b423ece8eb2a39c88e31236be8caea31b08c2a95ea054a694a8e51a213a804d9d12e084b5f82e100b5f81e7406560125204540246e171aa38680d0d024620917a5420091682c568c1502c50521302c461311044420f10034 11 2047 5 31 10 1023 18 262143
def cc_20_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c21284201801f15695054132485204451038ce0380c22c4b02c0a12446318060108401003104801 0xf88f2f09e5a124b42895893aa1214f23a9046d70536d8a2c612db224af80a55810d7148ac2414c492989054230a4269444b279184e12c922412849249a04c450962812048231184512c842890c4c208900302c 10 1023 4 15 11 2047 19 524287
def cc_20_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0d0d0bbb1b0b0b0b094909090828080808080805d5149484841404032302905 0x3f1247d244f82895c493c9ae78350ee4b9d8943991c72234de8b1b914369266c240d62992c493311e6613cbc4798c4f2109246238824698457300aa43124 8 255 3 7 11 2047 19 524287
def cc_20_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1f07e068ac8590310e20c0380300600b85686d05a0b4168282d00a01402614a1941282504a080af09e001e 0x13c512a12553a46a62954851a849f501329f25d3a48a700e9d815050a8ae090182e0305c940b926151aca64805c8f0a91c0f2341a258248a0b9121518c9e4305c850a9081320c22218245e470cc8c2e12d5ba56b549d6890acd1f58a32b025d5e4b4e89281122aa0bd521766c2e4d05a990ad301565c2a4b0529509d2412a4423460428b07d100ea1c1b410328104c74096000f0101d 11 2047 5 31 10 1023 19 524287
def cc_20_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xf03e03c0780e85069e13826c2c0d612824c280cf09a2340604c016118a208400610c01802084004200400000 0x812cbc2b9765535d2f6aa52d4495a491b451d68236cf2bd9c56b34ab65152c729d8452b04a360142bf27d7c4eaf49b5d1328025c0e4b6c015578293f04c0e084fc0b40815a60b8a2091f02e5584ca20996c8e2842e35834a00b89c0927c2e318249e09964952742e228242d02938170a81256134ac2695c922b52253158ab2a8f8510142a1d824a52694a4d28c9a51128 11 2047 5 31 10 1023 19 524287
def cc_20_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8204006000f047803b04acc50128012088824401e10e046823401a00c0460030012189004801830c006003001800228100080001 0x531406f125374919b8252591210180a4d8d6a686ad3134e981a14bc8e65a462ec13d6c89d4ac4da5026b2605e9282ec88172380b51b0568d02ac64152260a51204e87826c38132100950504681022bd8111de084ee03e7601ebac0b9cc05ae502c41015390099be04adb02404811368079b203a371446b09a09849028248d34501a0a602849062278261506609e32c4d050258c92386411a0504e18c2b8c51546209e30c4d0342580a128 13 8191 6 63 11 2047 21 2097151
def cc_20_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xf8787c1e0f0747a1c1a45028140a050280e67038184c06030180c03a9c0a45028140a005 0x7f1287d1447c12080a4a7fa467ea3e7e2327d9297c9217682d7b8257a85c7a0547984c7903c7882c7802476844018347505c748547404c7384421824332306e1387185c710547084c700440502c 9 511 4 15 10 1023 20 1048575
def cc_20_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c461eaf066b2190c86432190a550281407d3c1e0f0783c1e0aa50280ec7038070201001 0x908549004c8f8448f02c8e8248c05c8804c818447482c710248c05c8b84c8b0448a82c8a0248885c88054858447402c708248685c86054858448502c8482483a407ea3c832308205c818547984c7683c7382c7002480140 9 511 3 7 10 1023 20 1048575
def cc_20_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x8808808808047e17e07a247a4033c23443213202c32822422211c31c01a11811801231200e2045040040002000000000 0x9ea3a9e2369c829950210193c9ca300183cacb5eac35aa9b56a9352a7b4ea734aa4346a3b42a2a4aa1a469c23e6d23da113ea093da013c5f139311359f9329f1319d9309d03e7703d9d02e9c029958229402180844938346f02480034298249aa509184c7f8346e8247f03499a387e8449903483044838347d8446e0347d034972547c844330249603c7c034952307b8449483c91a5493a48908548884c820447502c718249224a91a46 12 4095 5 31 10 1023 20 1048575
def cc_20_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0cb69602c058098d302604c0981301e43c0780f01a2340680d01a0340680828e11c02885006208210020002 0x2300b9210547982642c1101405843024c01ad5f8d5af869d7b342bd11cde08c6ee27d7613d9c09ab644cae60bd7005ab782b5b814ada09d6c04ab382358810ac206d38035b00172200aabe04c11022af00f364076b84895b148ad0a255cd72ac6a15515caa0a85444e2a02694d458a622852c9329429949140a211a5188f27a261442409e0900404f2724786313c 11 2047 5 31 11 2047 21 2097151
def cc_20_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xcac8bab1a9a8a1999190907b78786a686868686868686845404040401d0a0801 0x5fc942b80b97d238a581a5180d0bc04979254960124a40d2b848975148ba0a25c80b2e20496b458b522852c932d229968140b302e594152880696402cb181218c4f0202605e238 8 255 3 7 11 2047 21 2097151
def cc_20_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x98047163811c08e045092c0901460a3011808c046021090808403c19e00f006c33601b00d806c02c29600b005802c00058000000 0xd085cd0054cf83ccf0340a02ccd05401814db14dcc94ae7146e6145e585ee505de485ce185ae1056e0855df854dc052db84edb04dda83ed903dd883cb103ad8036d6835d503477832d482ed202dd182c4602ad1026ce825ce02409822cd81ecc81d792349924cc995cc915093a3cc8128c792479238c6938c6134c525cc4a5483a3cc4128c3924cbb4acb346caa5eca25ac8a56c7252c5a4ec324ac2a46c2242af23e7623d3412dc1929c11255d121bb83abb0399d036760319d026b0825 13 8191 6 63 10 1023 20 1048575
def cc_20_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0d0d0d0d0d0a6a0929090906d686868683e38382a2828282828050000000000 0x37cb9bd3cde1a6ecb37449b91c01a26b0d368b9b354a21a698b33e49af5cd72a6b131e479a52ccf126b0f7566ba85cd3aa698f34a684b24 8 255 3 7 7 127 17 131071
def cc_20_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x86043021810c08603e15f00f807c03d05e80f01760ba04b4858028114009044801a28d006803401a00d006802051000218100002 0x1dd458771141db24c7689006b14c759141d435000c9300304c801179ff45a7f5165fc4587dd159f64527d1145f2450744d399b34d7bc939ee24d7b493186249520915ea2427a4905e82407988f5e5235780539df14d778530c21491a8515d9142760505d7140754169d3056748139b704d7480f9d10397380c9cc031700151cf04c734131ab034720151b403c6bc0d1a802c684091c805471c0f1c60347140b1c40246f8171b303c6b80d1a702c6800919a01c6680e9c0036 13 8191 6 63 11 2047 22 4194303
def cc_20_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xa047631188c46230f5713817ab8552a150854020100802e9287438188a45028140a00a00 0xff1ae7c4973d84a1e415cee8a87d5173f64b9fa250fc8ae7e0543ac0b1d4034fa9ae7c0973d64a1e315cee0a87580ebe606df1458f822841c933c4299db140f622c7ad14296499e114ced0a079cd3216489e723d7e11af9c90216681e4458f1a28068933c4299e1140 9 511 3 7 11 2047 21 2097151
def cc_20_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xd6da0740661c8390320640c81696d05a0ac5582b04a6941282504628c1182304226cc2d8500a014028002800 0x23435e8ccd6a303568acd4a0634e6d8d362a24d8a49154f23d8908e6232356108c47113d8884e61f1353004c61b04a868125d20466d8105d203683c0d5b901473c0d1cd0448649221824485c522161446e41221402c84c091f54587f91414b24c41c9006b14c0685020d13c8304c2092388208c1be05c720150f203c5100d01402c12c0921d15a87055a1b14e868535d114566450a1505e84816a1105684014a0f0467441160e03e5b00ea0b0364200ca0a02e2480aa0702607408a0601e664075fe45c8109220324480852201144 11 2047 5 31 11 2047 22 4194303
def cc_20_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xa87502a0540a05402804c29427d8f01e03c0780d11a0340680d01051c2380700e01c03802284008010020002 0x1fe4509005323f1408f04f23b1300980b05702400c0524a4599211464215d8d856a461569105564305e9081764104e84012a3e0466e010a3d03e5b80ea3a03644c0ca3902e2580aa3802607c08a3701e8d80763215c8c45422f2388b88d22d1388b04d1d40343ccd122825c89c950f324c8984a22512488516220450 11 2047 5 31 11 2047 22 4194303
def cc_20_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0190b20640c8178ef05e0bc160eb0d60a8350290d01a01308ae140242480710e01823005082400200000000 0x7211425e1504849525b1289684912145095c542560500151500515c9444d00335c00c1724e02c93517a3745d998d76333597dcd566135197cd365d3459709759425954c9565925196093655245950574ce1591d4556531519485265014193c17a4305d93c13a4d04991810a440418700e9d303692c112491447f81124705c91417127248570910281481f051003054 11 2047 5 31 11 2047 22 4194303
def cc_20_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xb023689a04cc1601af05684b40580ab05580ac05602909480a40500a801208900460a3011801dc0e007003801c00e00118080001 0xa04d38a4342a004f67f1359a117a4245da70d769a355800d3699349a60d162b341a5c976952555649369424aa4c92691248a4091a8f245a389118e241a345668b1511ec5368814aa1c52686148a0c51a821459f8510ca1419e416a7805993c15a4205193c11a770457d41127002c9bc0727b1449801126e02c91c112450549b40b1b90387d51624e05415c0926f0349c0d266e3419b41364e0450980b27c4599e91467915e9e05764d1558d854a1d14a75451a770569341567604e84812a7504670c10a7403e5c00ea730364700ca7202e9c40b66c02c2680aa6b0269a80966902409408a6801e8d8075c83549948e26423498c4e2621347500d26045c 13 8191 6 63 11 2047 22 4194303
def cc_20_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x8412088f827c03a11c04e00682320960c9864422200f086063001800b0458024212009003061800c006003000c30210100080001 0x1984c010120b60d2ad7346b5497ad3252b4892acf246a8c8f6a023ab348dacb235b2857ac915db20572c615ab0c55ac2155adc552b3152ac053aac14aaac51aa6142a944faa313da884baa012d5e00e52d0312c40a42e0212e80769f019a78054090116f91524b45ca6c541be35c4611528015427851292248a585427f1445709128a148a14512923544609712424da489152735ca244e284134a0495006154a304d28a248a249107c1440a0d7285138a104d006450a045209e340 13 8191 6 63 11 2047 22 4194303
def cc_20_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x801f17c1f0785e07810e40100400d3340d02c8b02c0b020c80200802008011040100220802000800 0xaf892576d02c147560236afca757a50abc2755d136a9096d424aab924d5c1255e414a5c084b203217811ad8ae56a4f2b425959238ac49c55e572ae2a95692caa8ae552552a803153814a90aa0064d2a12a801924 10 1023 4 15 10 1023 21 2097151
def cc_20_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xec3d0790f20e02e71a1321640b8960a63444805001a3340588b0122240404801001c23806086300600000000 0xb7c4f00313c00c4f043024be8d7af935abdcd5af6352bccd3af234abb4d1aec342bac96ae9256b708faa223db9c56ae4156b8053ade142b744faa513db744badc129b3448acb121b6c0f4880391880d6da03134007440015b04552b2134b00552bf154b58512be144b508d2c4154b14492bc154ac4492bb134b45142ba154b40532b9154b384f2b8154b304f2c7154b1c552be124b14542bf14cb10502b615ca904f2a112c 11 2047 5 31 11 2047 22 4194303
def cc_20_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xc82a7940280484901202213c4780f01a2302600c018030041080100200308600a1140280310600c010401000 0x5e138c58d2b15346c5096b13256c4493b10242c3c8fb0e23db708d6a0232c3457b0c15ac2c55b0a152c2453b0814ac1451b04142c0c4dadc135c084baa012d5e80e52f0313440b4440252f8076ff019bf805411011bf0122fb044be0572ea234b98492f5234bd04d2e3124bc5162f0450bbc132ee040ba8942e5144ba04f2e6250b94512e2144b8c8e2e1138 11 2047 5 31 11 2047 22 4194303
def cc_20_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xd85a8750662cc19056e2c0542a0530a41480808f09c1342604b09602824849012024030c508a00c418030003 0xc7c4d2e8124b7c4931c450bd05306312ccc0d6b2e356cb497b2a25aca495b28252c9c93b2424ac8c91b22242c088faa323dc8057b1e152c7452b1b146c3c4eb0e139b744daa3131b7449b031251a00b71a029c64094820212cc06430011c5c8d2f514cad0492d615cc488e2d0134ab4492ce124b304d2b4148b144b2ea134bd48d307458c19142ad140ac44b2b615cb1c5530105cc001500a02c 11 2047 5 31 11 2047 22 4194303
def cc_20_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xd81b0312de2b83686d05a0b03602c0580a467e8e09c0304584b0160244404708c11803003186008210001000 0x341279a0134cfc9667c0633d02959238bd51a006512ad25001924cd09c6664c01a241a6a5ed2d2967493736495a4246d1922e208eade46da295ed10ad68455b3c2a59d94ece8a6e724fb042759c136a989966e4bb3625a5a0290c810980077350339901504c08d6a8d32f2a19094cad5246589332b4897c15cb98925e84d3264b992a54b8c925648f3214a97c144 11 2047 5 31 10 1023 21 2097151
def cc_20_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8190301600c01786d1581b01586a0ce3983302508fe1c030460082100200210400420801002000200000000 0xd791435d14cd684935b350d64d0355138d5849355340d5d1400324cd504a00314c12c0937145edc116b6e459db51636b456da114b66451d851435234ecdcd376024dc90926ed245d7c9075c15ad6055b5314ecec5375313ed484e748132d184c71b12eb3c48b5104d2481246a045d40104d201d11c0574e144d308d343124d291434914cd1c53343150 11 2047 5 31 11 2047 22 4194303
def cc_20_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xec1d83b0722dc5b8360ec0d81b0331e60674c05803005c2b81702a2540a04f29e0344680c09802c20a800800 0x37d13cdf04d367458dbd142b1130dd8173750540500b38525ae1095b8224ee0493752245cd890b1d23eb488cb8015edfc56b7e156dec54b7a146d485177913ec204eb78136ab04cb7712ecd84b4d402d134094c201ddd0067730150740476f45cdbcd736745cdb05735a144da88e369234d7856359154d6c4d36735cd5c57363124d8c4936523ad908db5714ed2850b5e13ad884db1c12eb44488d301d130056f4134 11 2047 5 31 11 2047 22 4194303
def cc_20_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e08e08e08458028007e17457407217207015ca5a15a05a05a05625415405214c34c04a10fe0c10a10a0062041021001 0x73e8e39e469ad934e741c7380d2f5469aa134b8892732973984a989138b849a5c649394249ca144e5926f2a9178e29dc6142e0c9d6a84db12255c99262d80c86a046b2499b6244e38947164938b251c6238d749a7144906b279d235ee85ad740d5b9b6a5bbb4ece9a6de68f79a475cba39e491c7228db9046bc7a34c8918f1a57b892a5c114ae04a4ea651b3a283a9936de89ae224aae024c3883de201cf0e0d48c0625a8190cc08e7e4934e2b9c1a38d249a68e5133f291a192c 12 4095 5 31 10 1023 21 2097151
def cc_20_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c1460220510084142020050007e0bf01e06e437203901c02e007003801b82a4e52029013849424a003881800c00600108002000 0xefc573ae124ef4573ad13400c553af134dbd14343140ba84d2c5130c7c4b2d4120ebc572b513cea44b3b1034af8513b2349ec0d07af14dea452bae146eb45178a13ed304cb1f12eeb048a8c04d944114d601d148057a913400c4900605c0980b3c2459f01147ba25dea096bbe256ef09578924ed2c90b1e23eb4c8cbbb15eee8577b914edec52bb8146cf050bb713eed84f7b513cc284ebb4136ecc4d7ab134acc4cbaa12eea04b68b05d940154d502d140094ca01de9c067a601507c047a3238e888d36c15c 13 8191 6 63 11 2047 22 4194303
def cc_20_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xac0a82a61a41a40a40a409e39c19a19a09629419409408e353e5205015004c24c04824614414214200bc081061003000 0xf7c913de044efc513bd154f648e3d8234cfc4e367458ad04a2b513cba84d005054f444e3d01300a0483e0459f75147dc25ef6c977c6255ea094b8524ad7091b1423ab9c8dbda156f18557d714edfc52bd6146d1050bd513ec304ebd4136b184cbd312eea04b68d05d948154b80290e0084ce01df48067cf0150940475b134b1c952e6124b1d142e512400cd700315c1f0553c645eea9177cd35de84d676b355f30d47cb25dca8966f7255f28947c924df20917c715eeec577c714ef18527be142ef05078413ad604db1312ab9049bc505d26816475055f10144b70190d8047b2134ec40936f144ec04d3c1044 12 4095 5 31 11 2047 22 4194303
def cc_20_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x9429409409409409408a58628418408407c47a17a07a07a07a07a07434964804614414404023e13c13a13a003c001000 0x8002b8ffc541fe91e3fc1287f6248fe80a1fc8122b11385e826800c911fa92e3f425455a250b8c4900191a1072307dc258fb4481fb1a6bf234a80a68d00cd160112f40125a7fc4acfe0949fb9273f624d7e647cfc88f591096bf11297e024aa98484bd81c93003130805afbc0a5f60128ef0216d82b8ad9151f38a832112c56c4b8be05702b8123d345e7748badc4d35f51a4be9345736682fa0975f312aafa24d7ca492f9091594120bdc15a7b62b2f1c559dd0a8bc71467b428ae344f9a689932012e5aa2441ec135f1824be204512c08235c0742a80ab67144 12 4095 5 31 11 2047 23 8388607
def cc_20_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xc81903205c4b81702b1d60ac1582b0503a0130a50c8190120240480901201e305c0800841000100000000000 0x20f8ae41e15083a0b90701420b11a41a138832269058d420a9284141500064990484a0019262f52448180b902c1508582214403481405902409210a2f42045a8368ad06114a081a73f334d82e4b504c95a089273f724d82247d0408e60291940323181e29ac20525768a2c0e14162a252b5c4860682696c04929008b0201051481e9e503532c05a50c0960312640424c 11 2047 5 31 11 2047 23 8388607
def cc_20_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xec0ec0e42e40e40d83d80cc3cc0cc0cc0c03c00c00c00c00b43b40b40b40b40a83a02a009c18c4881880022000000000 0x21f24a87a919fa2548764a21d1247ea97217928854491faa5c86a4a21a12486097217a545c64921595c8545515692c5648c18b93871650213a4a84c9198b9297264847903c88cd6a22356884d3a20b4d820d15f934288097a1fa5d8789721ca5a87095a1ba5586c95219a5286491a082458628f9f923d62c4e56c1316484b61712a85a4a61612885249a1412584a4915612132e0f4a283530c0b61202984609484021 12 4095 6 63 10 1023 22 4194303
def cc_20_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xac0a44a40a407587407407407027007007007007006656226205a45815805805615411dc1821611031000c20a1062003 0x8c29363024a8be91a2f2458d6d7633b5a8ded5a36b558d897a35a5d8d493a19a4a8d2919fc2428d08fa33a3d6504b63312a8ca4a6321288c649a311258ba4915992131c0b62e0298b6094898218b04e22b93482c8d22a1388a64d2290388a20d2092345e84d221a3a8248d8be82926608558a3c1e6130a5a3c8b2d7a2b35a8aad5a28352862d39fb34d88492a20a49822919fb2418228da192355e64f62793a89c4e6269388984da259358944d182131454134f304529e0f6248398900d4b10312f80a4988217fa8d2139347164921ea4c88a5421312480c8d2219388089121ea547fa921fa2548604a215924 12 4095 5 31 10 1023 22 4194303
def cc_20_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x900c7063031808c045060890408203f09998c816010c9060028214008084001820c0060030010206083001800030000000000000 0x335c0064b8b151717c0ae3e725c65e478b1c5517509a2bb1348ec0691dcd263a9a0c4523a82846cf9c5355e8a2b2f12d75824aa581352b82297f02926a0425709512b0aa1210548fa8bd1a1176429aec563598366ab210d46419a4c7f3418fc4bd1b09763f12747d2498de4851b49062211d4132368f82bd1ec5763d0ae30c1595ee2ab1e454a3c0a8c741507cc29af2051597096ae91258e60ba5c0164a982ac7205152a09a954114bf0149340218e04b917c4923712e45e1240064a91844900191a4601245cc2491845723009e2b412c 13 8191 6 63 11 2047 23 8388607
def cc_20_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xa60a60a039e19e09e09e098398065a6216015c25c05c05635605225015005005005004a317a1411020c20c00a1081004 0xfd51424f0ae49d15056c2b84601724c81649802491a8bd1ad176519acca035184269b27cd264e1a2c503419284b524c9663f12b46b2518fc48d248915f40aebc91555f429b26c5264d0a2b0a14152e0ba960154ac826c9704992c08a5b81063812246e2545f02b8b14541fe91c491138920268ad04a1730922b513c24e4612244b24409049435e9266bb1f4d56339a944634a82e68d24895a3e92ac8f24e87249523891a0092148d23e8ce47acc04f57589ab2a12d91825322c4956309098003926c0626500b645014c87025238042fd11520a9224162347e86b91dc5415d9204760409044711d45424089a480034 12 4095 5 31 11 2047 23 8388607
def cc_20_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xa004b165812c09604b0230b10280240020010008003b15d80ec07603b01d80ec06a3320d900c80620a9201cc0c00600300006000 0x97e4712f88d1ad89a4b3038958068cfc8f25d0944b91249640512ac091b79a83df1587be492d88906510a6c8114596a4712d08d25989c4b21343a80692a0970dc91e4ae12895a2492b00a2558121fe3504f60b0924142538204a834d94c68a9ec924f9920ca114d90028af78125e0820cc845d98c8b533515a6522acc935e9906bb31cd3a631a6ca025d8fe4ab1408f66291d4c42399864713088da6091acc02347f0462f74565e00a8b9b13d97a2752f04e65d89c4b813696e26b2d84d19e098a7a0594900a28ac0f65881d4b003995e0712a80da5481aca5034370062fd4d525109a4a1034 13 8191 6 63 11 2047 23 8388607
def cc_20_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa577a7417027007006e16e06e06a26a06a06246206012da2c02a12a02812232201e21e01c11250e20a2005000000000 0xfa9ac4e223c9c24613804f26f8984ed45e9d88bb36d156632294eb3569b66ab3a8d3a631a6ca325d9064ab1588f67391cce6235802462f80565e10a8ba113d9ca2733904d5a2098a7c0594940a28cc0f67181ccde03538606200cd70019ae4d31506868b934d171b60ae4d3349996682a6c1352f0229c80549b68bd31d1766e1af4c935d9b869d36cd26669a14ca3419b44bb0e49660d92acd92519b02bd35c5766b0ae37f1596d62ab35454a6a0a8cd21509a20ba848164fb82acd005153409a974116671ae4a70349986b932c5425301a00335495006800cd120b11a4bf1389742692d40e25701a4823547ea4b90f893641122bfd23c97c2512e44925a0144ad024 12 4095 5 31 11 2047 23 8388607
def cc_20_39 : Nat → List (Nat × Nat) := unpackCursorV4 0x290520a4138a704e09c138241c803ac684c094210c200400230400800080000000000000 0x4f714c9ec2806f8172790164f10249d48bd321176769ad4ec3599b86ad320d466e1a34eb34584249b3e09267a922c332416e229b3d0526798a2b7b1415380ba97c15500026cf00499de08a840106671a24cc3546d82b8d0c541fe91c41623467e270d6c4d0dc81c1d40347e84a93a44a274092367358 11 2047 5 31 11 2047 23 8388607
def cur_20 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_20_39 (Nat.sub p 1248)) (cc_20_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_20_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_20_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_20_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_20_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_20_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_20_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_20_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_20_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_20_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_20_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_20_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_20_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_20_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_20_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_20_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_20_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_20_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_20_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_20_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_20_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_20_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_20_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_20_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_20_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_20_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_20_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_20_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_20_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_20_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_20_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_20_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_20_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_20_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_20_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_20_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_20_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_20_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_20_0 p) (Nat.blt p 32)
def f_20 : Nat → Nat × Nat := unpackForestF 0x277a499ec5327b1409de916779499de5167882c9e2092778499de11400b4f9bd17a6f45d9bcd5a6f34e9d04a2741249bc8e66f2359bc4e66f1359bc0e66fa3c9be8c26f93c9be4c26f035002d2e6834e9a0d266825d9a09466815e9a05766815c9a054a681519a6d26681509a017668051002d1e6735c94b15a65b5c99654252c5594ad7a52b5d94ad3a52b4d94a8ea52a3994a8e252a3694a8d652a3497c8e25f23494a4ea5293994a4e25c9289724925293694a4d6529349648e2592349644e25913494a0ea5283994a0e255928956492558289560925283694a0d65334d94e1025334594a0d000b4392cd66509349420d24b35192cd264e95c93a5424b34592c5264b1459300b24c02492c1264b04500293e43b5e90ed7643a569204e24813490e93a43a4690e8fa4392990e496438299104b24412090e09400a4b8e4d76393518e4d26402389004d2400348e4d063924e8e49263915e8e45763915c8e454a391518ead263b0348ead06391508e41763905100291e3825c8b6d5a3725c8b6d562da5e8b69762da4e8b691a2da3e8b68f62d92a8b64a62d9288b649a2d9258bc9362f24a8bc91a2f2458b64922d8298b609400a43890d7a2b9388ae4d22435a890d5a289388a24d2288388a20d2243528904ea241398904e2241368904d6241348900e6240350028fe11b5a88a54211b568864e211b4e846d3611a5e8469761ea4a87a91a11a5c8744a21d12484696a11a5684695611a548684a21a12484694a11a468468fa17a5c85e9521192a8464a6119288545721515484649a1192584c92a132468464921182984609400a3b81117a0445a8385720e1508381720e05081115a0c9388324d20445281096a0a3508289420a15081095a091288108fa04239810536041418101360485c8121520482c812092040410028de0324c7d8d1a0224c7d8d15f625e7d8969ff95c7fe541f62567f28f1fc9287f2491fc8287f2091f62527d8939f624d7e8971fa2547d88f9f623d7d84a5f61257d80a5f692c7da481f60250028cdf13497c4d15f125d7ce541f12557c4925f12457c4125f104500253de7c597bc911ef04479f145e7a5e79e975e79567b08e1ec23479e539e794679e4f9e793679e4b9e78197a04e1e813079e0540094b788d75e2351788975e2251788935e2245788539e2149788175e205100251dd3459782111d345177e571d325677a571d325574c579d315d74c539d314674c4f9d313d74c4f1d313674c4d5d63497620d1d6341758535d6146758515d612274c4d1d312e7524d1d312d74c065d301500250dc3b5e7448e1d123470ed69c3b567388e1ce2347380e1ce03470ed49c3a3a730971cc25470e8e5c9a4d726915ca144726499c3a3870e8d9c3a3570e8d1c712870e579c52387164a1c512470e549c383970e0d40093f6e6969b9a567068e1b9a4e6e6935b995e6e6569b99566f84f1be1346e6549b99466e64f9b99366e64b9ba85c6ea151b98196e60540093b6a1179a845a6ded71a84596a1161b615c6a1159b4a386d28d1a84526ced71a84516c48e9b12366c6491b11366a1141a824d6a0905aec506ba531a815a6b2d41ad1246b2d01a81566a9141ab1246aad01aa1286a04f9a81396a0135a80410024dda7144664979a6234664949a4c506925319924668e531992456645799915a6865419915667a4f19e93467a4b19e81867a051991526645399914d6644f9991366644b99912d664065999386664c1990150024cd8cb5a65e5418cb5663297995a4c6569118ca5a6329598ca5263293992a5c64a9518ca4a6329198ca426429518c95e63e4d18c9526325298e4506325198c8296320940092f62e8d17f34a5fcd197f25a5fc959892385fc9397f2425fc8f97f23d5fc5797f15a5fc5597f1525fc5397f14a60d161834505fc5197f1425fc4d97f12e600171800545fc0657f0150024ad7d8485f61116d35e5b4d697c15c5b4d596d3525e88d17a1345b4d396d34a5dd161774505dc131770405b4d196d3425b4969752505b49597413c5b456972a505ca5116d1565c28e1711445c24e16d14e5be4f16d1425b44b96d1295b40f56d03100249d4f34a53cd196b14453c9796a23453c9494f24a5a11416814c53c9196713c53c8d96613c53c8d54f15e53c5754f15c58e5514f15a5885416214053c5594f1555708e95c2365705395f1245705095c13a576d015c1365704995c12553c5515a15c5684f15a12c53c54958a385624e14f14e55a5715695455a4b14f14a53c5195395c54e5515381854e0514f14253c4f95215453c4f54f12e5425514f12d53c0654f01500248d3f35d5365413f3554fcd253f3454fc9754b1504fc9553f24a4fc925492454fc9213f2464fc9153f2444fc565461344fc54544a485129113f14a4fc5253f1485084e1421344fc5193f1454fed393f93d4fe4d53f14400213d344594f6511344514d05793415d4d01593404e4d01193403e4d00d93402e4d00b536b494de0d136b414da1353402c4d0099340254d00913401e00212d26b5d4c48e1312344c44e13113449ad453045c49ad352f15049ad1526a5d4b44a12d12449a94526a4d4ac5412b05049a9152695d49a545269494a24d12694149a1392702c49a124008474961111b4594925111b45148e1711b15648a1711b15546c1791b05d46c1391f94c47e5011b04646c0f91d93c4764c11b03646c0b91b02646c0791b01d00210d0fb5e43ed691895c4625410fb564588e1162344584e11613443ed490fa4d43e91512a5c44a9511292844a4910fa3943e8d50f9394411611045043e4d40083f40c5690315640c5390314d42c9210b24442c5210b14440c1790982c4260910305a40c1590305240c1190303e4184f10613040c0d90302e4108e10423040c0990301e0020ed00a4840291100948402510e8c5e3a3168ff35c3a3164e8c583f0970fc2503f0570fc1503a3158e8c523ead70e8c513e60d8e8c503e1160f84503a2938e8a4d3a2930f5c583d7140e8a423a2904e8a403ce900e8a3d3a28d4f0c583c3140f094c3c2500e894e3a2534e894c3b5160ed4503b4930ed2403a2508e89413a2500eb4503a2168ea3503a2158e883e3a20e40083739e130cc94639a130cc945332178cc85d332170e20543880f0e20343880b0e2024332168cc856332154e0036332150dc85c3720f0dc8343720b0dc824372070cc852332138cc84d3320f8d985c366150cc83d3320f0cc83635c170d70543320d4d583d3560d4cc8343320b8d285c34a150d283c34a0d0cc82d3320b0cc82633c170cf05433c0f0cf034332094cc824332078cd05433207400833304d28c1346304978c125a324570c9150304958c792831e490c12523184e0c6134304938c3a5c30e950c392830e490c124a304918c12423044a4c11250020bcaf35a2fe940af3562fa8e0af34e2bcd08af2392f2950af2312bc4f8af13d2e8520ba1442bc178b882c2e2090af05a2bc158af0522bc138af04a2d1160b44502d0530b41402bc118b185c2c6150b182c2c6090af0422bc0d8af02e2bc098af01e0020acad2442b4520ad144270d789c35a2a8d70aa3502a8570aa150270d589c3522a04e0a8134270d389c34a293160a4c50292930a494c2925009c346270d08a323c270928a22402709189c13e2704f49c13c2704c89c1312788e89e2362704c09c02e2728c09c02900209c6cb5a26a9406cb562648e0990341b2d386cb421b28e4972541b28c49603c1b24d894a302520f06c93524e9206c85e1b217491a4a2469186c85c23a1508e84c23a1108e82c23a0906c85a1b21586c8551b21508a05c2281308a0442280b08a0241b21486c84e220170880541b21346c84c212170848542121108482c2120906c84a20c900832301b21188185c2061506c8451ee928801401ee9187f1281ee8f87ba321ee4a47d1441ee4847c1201ee0946c8441e0170780541e01307803c1e00b0780241b21086c83e1da1106c83d1b20b87385c1ce1507384c1ce1106c82d1b20b06c8261c0170700541c0130700441b20946e24a1b89186e1291b20906c81e1b2074008231749786b1341749485d24a1a71405d2461748e85d2361745785d15a1745586593c1964d05d1521908e0642341745386195c1865506193c1864d05d14a1745185d1421744f85d13a1744d85d95c1765505d13200207c4025a1009585b238100938402421008f8592541008c84012e1004b455a48156910561341565504005e1001744e24a1389184e14a14a4d04e1461464d0511281384f84e1321384b84f1441384884e01d1001704005a10015840055100150400521001384985c1261504004a1001184685c11a1504683c11a0d0400421000f84485c1121504003a1000d84185c1061504184c106110400321000984001e00206c3e2480f89103e1440749781d25a0ecd703b3500ec9703b2500749581d2520e48e0392340749381d24a0d716035c500d693035a400d65301d2460749081d23e0748e83313c0748e41d2380c64f01d2360c0570301540748c82f13c0748c42c94d0b25142d1440b24941d2300ac5202b12007457828a300a6480289340a24b01d15209c8c02712c0745282445009050025124092d002412007451822a3008a4b01d13a0824c0211440824801d1360740781da3007a4d01e1200761701d01900205c0125a06e170012560688e01a034004938012420620900123e05e9500123205a0b0011260548c01502c004494141480041781302c00416801056040130100440400f0100340041480104e0041280d4580351400d1400041180a05c0281500a03c0280d00a02c0041080103e0040e8081300040d80505c0141500504c0141100502c0040c80102e0040b40285c00a1500101e0060500101d00204c0001f 11 11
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

def m_21 : Nat := 0xff0000ffff0000ff
def s_21 : List Nat := [0x5500005555000055, 0x3300003333000033, 0xf00000f0f00000f, 0xff000000ff, 0xff0000ff]
def g_21 : Nat := 0x1100003f1300007f
def ep_21 : Nat := 0x2000040000000000000000000000000000000000000000c0200000811000030130000201100000010000040
theorem epk_21 : ep_21 = edgePack 0xff0000ffff0000ff g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_21 : KnownBin bds_21 := by intro b hb; simp [bds_21] at hb
theorem sub_21 : ∀ b ∈ bds_21, 0xff0000ffff0000ff &&& b.1 = b.1 := by intro b hb; simp [bds_21] at hb
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_21] at hb
def cc_21_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa05502a81540aa0520e901480a4052029013459a04d026813019804c0260130098047163811c08a14406201100860a9680d0001 0x1c4580368a00681000c02e01705402c0780540d00a00e01003001c0b80341500602600b044014038020570038aa0030240060280e05681b0ab03314e0642840c04f81709900512d0042540ac4981489282705e04a0b40901580f82901e04e03a0940641180982101203e02207403c0d80481900602e00a05a0100780100ecee34f9ba69733cd1e521a1c9524f90c4971c491e2d121c4723f84447701c8ddf5919bcf14f772296e8451dc50a1b7313f6b4276c944dd76899ad612f56a256a3c49d1b891a2d04f42e09683011cf50219cb03f36e0766500dcbb01995d02f27c05646809c6c0118a301f0fe0360e405c0080980001f 13 8191 6 63 11 2047 23 8388607
def cc_21_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd41a0730e03bc28f900a003c2780f01a2302600b0960244480900e21c0304600a11402044008010020040004 0x1f0347a481fa3078170182c060b3da5ef496baa56e894b8a4ee092b5246d290b423ece8eb2a39c88e31236be8caea31b08c1d12e084b6a85ea014a684a8e11a203a800d9d82e0c0b5d81e7406558125204540146e171aa38680d0d014620917954200516a30580b1502c50121301c461311044420f10034 11 2047 5 31 10 1023 18 262143
def cc_21_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c21284201801f15695054132485204451038ce0380c22c4b02c0a12446318060108401003104801 0x1784f1f81e5a014b408970536d8a2d604ea80853c0ea401b3f02e5a0451806ac80b57148ac2414c052989054230a4069440b279184e02c922412809249a04c450962812048231184502c840890c4c208903d14c 10 1023 4 15 11 2047 19 524287
def cc_21_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0d0d0bbb1b0b0b0b094909090828080808080805d5149484841404032302905 0x3f1247d244f80895c053c9ae78350ee4b9d8943991c72234de8b1b914369266c240d60992c053311e6613cbc4798c0f210126115cc02a9180e2081a43014 8 255 3 7 11 2047 19 524287
def cc_21_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc188b00de1bc168ac0d80b01586b0560a07402804a3941282504a080b002003e1782f01e03c0704d09a001a 0x9e4503404c0a0143103c9a15c2c0142a024260509403c930342801c9123890234140388e05c8d0548c03c8b0341a01c0a0281001c8405c830545e23866230a215ea01529f14a9d1469c13a9b1369912e9812d3a125021229705e9605a95056920528f04e8a04a89046880428703e8603a8503682032810263a0258001e0201d 11 2047 5 31 11 2047 20 1048575
def cc_21_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xf81f03c1761ec1d83b0760d8bb0341680cc388b00e00bc3706b1d60a45482714c19812862189e0c218011001 0x2f8ae5e9546307974572e4aa5c14cb728886052d4ae28814b3268f8172c8265704caf2695c4a2c11c5685c6b06956571380a5485c630494c11298265395ca50a88a05354af6a15dcf2b99c56b34ab66155cb2a99454b24a76314ac528d8050afc9f5e13abb26d6c4ca00970292db40b56215ab02755042a807d480ca64154c0293b04c0a084ec0b4081537089420d0980a0a014 11 2047 5 31 10 1023 19 524287
def cc_21_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c1460220510088042090448003e09a14c046002e09700b0230a1410a0048224010088004002000c105042801400a0050000a000 0x6f8540183433230080206d054018148cb4a8c3468ba398aa318995e889528814a869466f13d6c93a85936849355212e171228405e8385d8305c8205a808568005579054770527584e7384a73046708427003e6f03d6e82e4102a6e026048226d81e6c81d598346ba486b2445a858590543e044039541e014688346893469a4a692465a84a680465683e558325482e538224d01a1e016039542b8140415c0415c6415c639543584c6215c619546113c6093425814 13 8191 6 63 10 1023 20 1048575
def cc_21_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xe8743a1c1e070363b0d868741a06730180c049a412072381c0e043201008040200100000 0x7e134f9049ecd03fd1d7f236fd253f6487e8277c042f7075ea0db7c16ed02af404de6096940f17812f10b9e00f3bc0e76a38ec071d4173a42a7401ce50b9c81538c1671024 9 511 4 15 10 1023 19 524287
def cc_21_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x8007e17c17a143c3e23c13a13813233202e22c12632222012001a31a01621601221201011001000e10e00c1063003000 0x8f01e00c4f0060793b35e9d1ad4e0d5a6e6a53434e999a54b8d1a5a6852c25a9512b46c8f9b647b2913d5e09c9884d6502632605a9182b47c13a3a0851c03e7001ec700ba360530b02284810a6c0688002cff0547681a3f8151fa0a8fc0448b1223ec150cc048fa0548a0223e411224269020548180a3dc151d8028f603487a283d41521c098f40548601e3cc15214079050548282a3e4092060a0fa04c810203c4171be078da01c 12 4095 5 31 11 2047 21 2097151
def cc_21_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xafaa0a8262982609060280200709a1681a0681a04912048120388e0304c0284a0280621806010402 0x56cd2ab468d59239ab118d5456aa82ad5214ea88a15404fa9e27b1b1356c8992704a88824d4e05ea682d53015a960a54a04ea482551811a8a085440368d81ad040b90c05540026088114fc079b203b3d1489e0a24e417256469250249b11a4d40d2440493245898a284c05325e2812b2509202210c0524e07925250920a24845124447120138 10 1023 5 31 11 2047 21 2097151
def cc_21_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xd84d71a0321602b85702e0544a0530a60444804f09c1342604c0161282500a01401c6304600c018018c20802 0xafa284d4532ea6b573356b912f5bc96adc4ad6d252b61275a492ad048d672429f91f3788f4d025b66129b2892ad8486c60bd61052b002557811aa00754f0398e01b3780c63804d440255400f0c004ab82693604c2f012560912ae248ef0148a02e54c8e21c068e8014860124280d1de0910301c9581a4d88d2908b147450740203b0072862b9421540500c1788e1e20b905054 11 2047 5 31 11 2047 21 2097151
def cc_21_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xc4388310620c4170ee05a14f4905202023c2780f01a2302584a094028038c700c1180284500620c008800800 0x74028bda38bd2300d02001814c915ec8152bf94dbb94ac6946c5945a893a8e9365512e19122c505ec485ac3856c0852c004ebf84dbf03ea283abe83670832be02e4402abc82609822bc01ebb81d78234ba050b204c78248b8a4cb82449c85c928249a834b5a5cb52549102476a3c3183cb22549c944b1034938248f024 11 2047 5 31 10 1023 20 1048575
def cc_21_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1b8360e82cc398320e21b87684ff1e0382700c1180300508a0121240480901012004008010020019411001 0x6744933c6a19c340cc09c664493306819a4500192665c4a006099b645edaa2d6cd167648b1b0456d6a296ad1474c8a19534ebc1a6e94936d24932e245d2120e8c5358c2926a145d10a0e7c16b360ad9604ec0026e580fb2a0738d032c5818d780ba1a0449d01a2380b64c1132226988014c7a286381331809988050c301e6140d30805983024c100e3b48e26c46803044 11 2047 5 31 11 2047 21 2097151
def cc_21_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xe81c8790720d87b036039a6c2d81b0341680d01813005c291520202400784f01c11141843006008210020002 0x1d8061bc15cdd8aa050063942b5c9156e38a77185372a28b77142b009f4404c93e2544d126e282f71016b860adc0052df8236541177c07d4903ade81b39c0cb7405c8a02adc81307408b7003d7701dda22e6d0d73588b9b105cce8226bc8e35c469a1058ce02a6780d3586b99a05cd40126a049354475a9236cd02763c10b42075a7036af81743c0893c0344c0169a81a12c053428a1a004c 11 2047 5 31 11 2047 21 2097151
def cc_21_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x8808617c57c07a17a078164a6216206206206016005c25a15a058152317e1411211200e20c10a1081080080080042002 0x90812778973ba4a9530389001a488093b2049d9144ed926f68917a209dcf042e401d65c0daa6055d80265800f0d4049da4986b04cd89227444a39c049ce128e791c6800d39a049e935ef31ad794d5bc06a5b834ebf9a6cd08f7be475dc239eb91c7588dbaa46bd4234b39189c44f7a6273d213560098f4017b980a5c704ae3024e5811afe08396036df81ad480aa3e04cac01e19809608053260b9c8238c701a630113040918801ce101e7040d3588b1b4450 12 4095 5 31 11 2047 21 2097151
def cc_21_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e046063010c3801c002000fc17e03f01f80fc07e03e0581cb825c02e01700b021510a0050028010107043801c00e0070010a002 0x12b03440c0c16202c448081f405c3c00f1ec01c7e04d0f90447e4d25f73417d8535f51457d0135ec04a7cc119f20457340f9910325880b9f102228406852016020570260187b00d00301482d1660945182097607255804575eb15a81455a03155730539901425844f9111322804a85012680817a0105d800139c004a7fc119810427f80f9fd03d7f00f14b03a7ec0d9fa0357c00d0ee0327bc0b89202a7b80981f0227b4079eb01d7a08e1e72346c4171e423878c8d1e21387844d19e0344d88d197034 13 8191 6 63 11 2047 22 4194303
def cc_21_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xb01b00ae1ae0ae0a83a4269e6806616606226205e25c15c05a158121c1e11c11631221011000c20c0082080042040002 0xef02801c5521b2388688c0280203c00f12b0348b11662945189c9762625589457a2415d834555eb1527285299f1465544e9261362d04b83812288c15a0d055880139c404a87c119890428780f94d03a8740d9040328700b89602a86409825022860079eb01d6780d105254494091054504900907c04400cd700305c835179ed45d858d75e63596c0d56153518509756f2594e09561325184893611245840574ce1591d45560f15183817a0205d83813a0d04981410a030417240e99b0365500a9230262c4078360127e40d1f8024828911b40447dc0d0080547d80d1f5034818171f3024810171f203400c151f40346d114188040 12 4095 5 31 11 2047 22 4194303
def cc_21_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xc006002d8b642b205806a08ba65c02d05602b0054129054029c14e00b7050228014008084001c10c085042021000800400086001 0x9001723f0548f81323d0440280706613055c0e0530408e892a3924655c0a459021a38d6a8c356a24d3a883429288f64823aa188da83235a0457a8015d9f45727715a9d855a751559d05526e1529b453a6a14d9a45326314a98051a5d1459505124d1429304fa4a13d9244ba4812d5580e5150312d80764301a908066410188f005a3b0158e0050090116c4170f14548cc1416402c3c49713905c15c0521845e805175b634d8d8d2635345780d063425d8c89553b24d8c4926302455b49047b14d8bc5262e1453285062505a8901660e0568041460e04688c115d003e6480c96302e44c088a201a154059ac0448ac9122a1448a05500705c818112040548888e2212346080e1ac458 13 8191 6 63 11 2047 22 4194303
def cc_21_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xf865b2190c0e02e370b8585d0e070381c0e070219008031180a25028140a005000000000 0x4be5725e2a92894c92c9e4880623d0292d840964144ac0825c4952d2469611f4ae8ca4b25b2a92556014a2c086532b929154944a64a04f24f0312701492ca20064d0032492395c918aa48a5324428821814 9 511 4 15 10 1023 21 2097151
def cc_21_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xf0e2e0e0e0e0e0bdb8959090909090906d686868454040404040401d18180300 0x27f4953f2469f0aa4f65327a2893c8189e00a4e65726b2992f1449180c47e052732b93914c9c4a24e00626f0293615c9acaa4cc512450311f0149a0ae4ce55266289328189900a4c49025847930a30 8 255 3 7 10 1023 21 2097151
def cc_21_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x8608228207e27c17827617607607227207207207206a437a3032c22442402211c31821801611601410e30e00a2005000 0x53c8f2930614e240a48100064f003279488300411e5228f06307949a3aa491b5224a68424358b5eac1ad556d5aaa6a553b4ea99a5540d1a9f6854ea4aa6d235328fa4947b4d13e9309ed344ba9925343122a0c90d300fa9707b4b03c2181c8c40d6950654a031a40184b8512822691d01496c9a0a60527e2992d134a3428472052592692c144a2c9a5140e26128931134a1c9e4ac4d2552894293ca10184fc952824913e1549b0a64be5124703120014 12 4095 5 31 10 1023 21 2097151
def cc_21_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1b83706e0c8b80aa3540a427e8f01e03c060cc0180300600c0104200400800c2180300600c018030012801 0x2be15caf45529c134af0062bb01418c0f0100309cc5727c15494453266144028060430141784e2d535ab4cd5ad134eb40d0acf23eb388f6992359208cacb15eb2056ac7156b1854ac514eb1052abf146ae850ab9136a644d6b812e9204b55903945c0c4bc01dadc066b6015044046b4244acc122b2044abcd72ae350ab4172ac050aa40e2a8034a95162a4450a8c932a204ca841029c234 11 2047 5 31 11 2047 22 4194303
def cc_21_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xb01602c04e59c1382704e046c881101e23c0688c0961282500a00e31c0380510a0140280500a014028050005 0xb7c972de2549888f2dd028b70092ec34abacd1aea25eba496ae6256b8c94ae024eb6c92ada246b6490ab823e9288f6cf13ab384e69a1369284c69a126ae44946802db600a6d7025208086b415cb50142a3134b480e29e134a1c49285134ad0912cd048b30112ca018b24052c3458b09142a324cb04132c0040 11 2047 5 31 11 2047 22 4194303
def cc_21_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xd80d80d02d00d00d00d00bc5bc0bc0bc0bc0bc0bc0a85a80a802a02412012002002002001821801800c30c00c0003000 0x2fd2a801924becae5f4552f92797c13412c0a5e8172f30a97903cbc41a0280730b49b7e24ac8d23642917202bd8f95dc78ae63056b172ad8b155c50aa61a54b0c29d8594dc289f60e4f7062795d13ac149b6044d6ff26926932bf8975f84b4c003b7b81abd80cdea062f002d77815bb80a0260465046945a4cba02e5ce1428247972828b90124a08e2e207170834 12 4095 6 63 10 1023 21 2097151
def cc_21_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x88442211088441dae85f2e154a8542a150a8541f8f06a341a0d0452010080400b0402002 0xc7554c713cc6d34c6818c6414c4d5cc213cc0d34bf52cbe818bcc14bf53ac5536c4d5cc493cc4534c412cc3c18c381400d44c0534c255cc2154a7134be418bc814c115cc0d54c054c9413cbe018bc414c053dc0135 9 511 3 7 9 511 20 1048575
def cc_21_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc2f42f40f01ec1ec0e81e80e41e01dc1dc0dc0dc0dc0c85c80c80c80c80c80c80b45b40b402642401c21c0142140005 0x33c34c9989133c23d95c8d73c240998d0339450cdcd400324c00c53333458cc91401a34ccc453330140cb11632b450ca8933292401ac1335545ed5116b52459d451634c456d2d14b49451d1d1433434ebf8d374424ed0c9374224cb6c926a0245cfc90b3e241cf49033b23dce88d73815acd855b3514ec305373513ecd04e723132c844c72f04ecb81372d04c2281246a045ca010b27041c9810315154c905332214cc004d31d154c244f304134bec062f4014 12 4095 6 63 11 2047 22 4194303
def cc_21_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xe81d03a07028ad10220440880e95d03a060ac0180300600c0132a22440614c0142280500528a014028050005 0xd744e35c130dc896b71256dc093b6f24dcd0916fc242da857b6715ad9855b65152d9051b34145d8c4fac413ad804da63132d7c4bafc12d3180775e019d6c0541d011d4d17359248d6091357048d581135335cd1897341250ccc1732c050d291735025cd3c9434e05cd3414339158cdc4d34a35cd1497340250cc81732b050ce44eb48136d19163454509889333104cca810341458d01142a324ccc013329040 11 2047 5 31 11 2047 22 4194303
def cc_21_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xd41a83506a0d4181700600c01802e13165c2b8160aa1540a81502a040a801001c23807008310020040061006 0x37d25cdf09525124cdec0a37a024dd8d6375350e24d7b8835ae14d5b80352d7cd3b0b34ddfc9377e245a9c8f779239de08d6d9231dc052b6f149cd451b0b141cd44db641351c40f777039dd00d488031c4049324134c885136e248db491310148db01236b044da406368014d2916353450a8c932622401ac1301a040d880f361030c4c5731d1549404f29c1340500604b014 11 2047 5 31 11 2047 22 4194303
def cc_21_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc168ad0581b01586724c1981302604638c1182304227c4f05e03c022c40080100200308600c018030012801 0x39e244d4c5139c15ce6857282248ad0910280481f011003154d4d1439504ce501039103ce400c02601815c05003124e7d1679d451e5c9778d25ae6c95b99255e6057b9715de5853b6514ae4c51b0d142e484fac613ae3c4da6e132e384bb8d12d3280778c019e2c0541f011e1c17386050e108e383234cdc4d382038e040d251344 11 2047 5 31 11 2047 22 4194303
def cc_21_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xa209a498198098061c6006006006006005465405215204e24e04e04e04834804804804234014003c23a13a003c020001 0x3c1349efcd07be14de945142601cf39167cc451f2c97bca25de909578d252dc892b38246f2455ba4155f2053b6714af1c51b18142f184fac813af144da77132f104bb8d12d338077c301af08067bd018ef005bbb015ee805025011c74d53b7238ed88d337134ed40e3b4034ec91731d450ec01427c254eb40a3ac0249f1143a9150ea01400335c00c573a501801d153a445ee39177b835de20d674c355eccd47b134debcd17ae25dba4966ab255eac947aa24de9c917a615ee60577a614ee905279b142e645077113acd84dba305d25816475055e881462604981c107a0144 12 4095 5 31 11 2047 22 4194303
def cc_21_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xf43f40f40f40f40e83e80e80e80e80dc3d42d40d01c043a23022c12031c11421401010c10c00c00c0042040040040001 0xa08d73da038f540d3db248f689107c0440a0d33d6138f544d0084508a0160a63408a0d24d0341f48537d1145f1117b9745dfa8d77e8355d54d37e7349f98d1780341f94977e3255ac4937e224af84927df248f7891bdd245f70912e3241f2c56bca159e9855b97151e9851bc914589c166080511ec137d904af60127d7048f5011bd3045f4011092041d28513c1018f00063cd244ec8513bf018e705139a154ef806310138d29163a515415c053c0134 12 4095 6 63 11 2047 22 4194303
def cc_21_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc5b83706e0dc1b8322e02bc3782f0564a83502a05409c738270236402800e11a1340588a08e310610820002 0x40005c7fe0a0ff48f1fe0943fb1247f4050fe40907601c135034006488fd4971fa12a0e802824404800c8d1311183f002c7de040fd8d35f91a540534680668b00897a0092d3fe2567f04a4fdc939fb126bf323e7e447ab404e544098ad912d7e2252fb84952689096702d7da052fb009470810b134547408b8fa4141899ae2734547a40a8298111f01243e40507a2088ad0911ed8243d60447c06a89cc9713f926be0245 11 2047 5 31 11 2047 23 8388607
def cc_21_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xc81903205c4b81702b1d60ac1582b0503a0130a50ca0941282504a07ccf05e005c0800841000100000000000 0x20f8ae41e15083a0b90701420b11a41a038832069058d420a9284140500064990480a00192640e15c81a2a89985114e09a40c0188160284d891210a2f42045a8368ad06114a081a73f334d82e4b504c95a089273f724d82247d0408e60291940323181e29ab10525500a2c0a1416fc27ace84d575896a9b12581209a52412497022c080412b40524600860312640424c 11 2047 5 31 11 2047 23 8388607
def cc_21_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xec0ec0e42e40e40d83d80cc3cc0cc0cc0c03c00c00bc1bc0bc0bc0b03b00b00b00b00a439c29c0981884022000000000 0x21f24a87a919fa2548760a21d0247ea97216828850091faa5c86a0a21a0244a04f21725c85a95091024852572141541d04b076a302b80e0e714084a92a122462b84a4ec12188cd6a22356884d3a20b4d820d15f934288097a1fa5d8789721ca5a87095a1ba5586c95219a5286491a082458628f9f923d5d84f54e9355b64b61812985e495319212b60e48c8312d20b61602a8560a61502884e09a1302584609073821 12 4095 6 63 10 1023 22 4194303
def cc_21_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xac0ac0ac0a447587407407407027007007007007006656416215e25e05645415405401dc1821611031000c20a1062003 0x8be9362f24a8ba91a2e2458d6d7633b5a8ded5a36b558d897a35a5d8d493a19a4a8d2919fc2428d08fa33a3d5c64b6331298ca495371212da0b63202a8c60a6310288c209a300258b6090770218b00e22b83482c8d22a1388a64d2290388a20d12894c5468f20923426a0d221a3a8248d9691295144847623c8b2d7a2b35a8aad5a28352862d39fb34d88492a20a49822919fb2418228da192356fe5359d94554e4f62793989c4d55d1315a24a5449212680f62683a8980e6258388940da248358900d0a28317fa8d21283439c0921ea4c88a1421202480c8d2218388089121ea547fa921fa25485c0a214824 12 4095 5 31 10 1023 22 4194303
def cc_21_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x900c706303102860c3021810817c23e01f00f026060c9060028214008084001820c0060030010208004001820c0060000c000000 0x335c0064b8ad0951d492a27c1542068b84e4171198ae17413c20a0a84ac0d23a09a0f60348ea6931ccd062291d4142367c829aea05156a094a8d12146609a3e0114ba0169f10258fa8bd1a1176429aec563598366ab210d46419a4c7f3418fc4bd1b09763f12747d2498de4851b49062211d4132368f82bab20565558aac7b1517c629ae9c51569894a8c1218f40bd1e41763c02e14d0592700ab1dc14a3b028c7205046409a844114b981692a0258e04b91740923712e45c0240064a917c0900191a45e02424a04917c5722f09e0ef12c 13 8191 6 63 11 2047 23 8388607
def cc_21_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xa60a60a03a00a009a39a098198065a6216015c25c05c05635605225205205204c34a14a017a1411020c20c00a1081004 0xfd51424f02e49d0504e62b926c0624d00a0f105c91a8bd1ad176519acca035184269b27cd264e1a2c503419284b524c9663f12b46b2518fc48d248915f28aebaa15556229b2645264c0a2ac61414680ba8481549d826c9704992c08a52c1063812246e2542720b840c141fe91c4910389200683bc0a0928122822309160592280807801e49435e9266bb1f4d56339a944634a82e68d24895a3e92ac8f24e87249523891a0092148d23e8ce47ab544e547098ae912d9182532244953b89097503d25806a5bc0b644014c87025208042fd11520a9224162347e86b91d41423a0200f62409044712044d239828480034 12 4095 5 31 11 2047 23 8388607
def cc_21_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xa004b165812c09604b0228d0838404202082e487203901c80e40682b401a00d006803401a00bc55a129101cc0c00600300006000 0x97e4712f88d19b89a4b00389520692d89718811e4ba1289722492bc0a25401235335079a2b0e785425a8204b634d96868af34925a4120ca214d90228a8ac12505020cb22389624692c04e25789a19e0343044792ac4a2550924a90289500486d0d411502c22a24934e483284536400a2cc845d98c8b533515a6522acc935e9906bb31cd3a631a6ca025d8fe4ab1408f66291d4c42399864713088da6091acc02347f0462f30565ce8a8b8013d97a2752f04e65d89c4b813696e26b2cc4d186898a290594120a27800f65701d4ad03995807129c0da5301aca5034302062fd4d525109a4a1034 13 8191 6 63 11 2047 23 8388607
def cc_21_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa177a7417027007007006e16c16c06c06826806806042da2c02a12a02812232201e21e01c11250e20a2005000000000 0xd61ac4ed45e9d88bb36d156632294eb3569b66ab3a8d3a631a6ca325d9064ab1588f67391cce6235802462f38565cf8a8b8813d9ca2733804d58c098a2c0594160a27980f66f81ccde03531206200cd70019ae4d105063a2a862117268a2e1b105c9a269332cd05f48a6bb01459b68bd31d1766e1af4c935d9b869d36cd26669a14ca3419b44bb0e49660d92acd92519b02bad9c565a60aacd71517d029aebc5166b02f4d505d9a80b8710164d802acd30529a40a3340142671ae4b51349986b92d04d26582800335496c26800cd120b11a4bf1389742692c80e25581a4823547ea4b90f893641122bfd23c97c2512e4492588144aa024 12 4095 5 31 11 2047 23 8388607
def cc_21_39 : Nat → List (Nat × Nat) := unpackCursorV4 0x2d05a0b4158ab0560a07402805004ac885009c220c400800a3140280500a014028002800 0x4f704c9ec080c4c5727a00c4f30149d48bd321176769ad4ec3599b86ad320d466e1a34eb34584249b3e09267a922c332417d42baec4555aa8a6cf21499e228ad94504db026cf00499de08a700106671a24cc3543620b8620141fe91c416234620270cdc4d0c101c19e0347e84a93a40a27401234a3589c847938c8c27101e4e1030 11 2047 5 31 11 2047 23 8388607
def cur_21 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_21_39 (Nat.sub p 1248)) (cc_21_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_21_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_21_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_21_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_21_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_21_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_21_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_21_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_21_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_21_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_21_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_21_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_21_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_21_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_21_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_21_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_21_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_21_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_21_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_21_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_21_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_21_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_21_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_21_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_21_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_21_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_21_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_21_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_21_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_21_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_21_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_21_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_21_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_21_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_21_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_21_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_21_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_21_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_21_0 p) (Nat.blt p 32)
def f_21 : Nat → Nat × Nat := unpackForestF 0x277a499ec1327b0409de916798189e6052779499de516778499de11400b4f9bd17a6f45d9bcd5a6f34e9d00a2740249bc8e66f2359bc4e670a3c9c28c27083c9c20c26f1359bc0e66f035002d2e6834e9a0d266825d9a09466815d9a05466805e9a01766805c9a014a680519a2d2668050002d1e6735c94b15a65b5c99614252c5594ad7a52b5d94ad3a52b4d94a8ea52a3994a8e252a3694a8d652a3497c8e25f23494a4ea5293994a4e25c9289724925293694a4d65a34d96a1025a34594a4d257a3895e8d25793895e4d25283a94a0e6528389504a2541249500a25402494a0da5283594a0d000b4392cd66509349420d24b35192cd264e85c93a1424b3459340624d01492c5264b14592c1264b04500293e43b5e90ed7643a569200e24803490e93a43a4690e8fa439299140b24502090e4964382990e09400a4b8e4d76393518e4d26402389004d2400348e4d063924e8e49263915d8e45463905e8e41763905c8e414a390518e6d263a1348e6d063905000291e3825c8b6d5a3725c8b6d562da5e8b69762da4e8b691a2da3e8b68f62d9298b64962d82a8b60a62d8288b609a2d8258b89362e24a8b891a2e2458b609000a43890d7a2b8388ae0d22435a890d5a289388a24d2288388a20d2243528904e6241358900ea240398900e2240368900d6240340028fe11b5a88a14211b568860e211b4e846d3611a5e8469761ea4a87a91a11a5c8740a21d02484696a11a5684695611a548680a21a02484694a11a468468fa1192984649616a5c85a9521182a8460a6118288505721415484609a1182584892a1224684609000a3b81117a0445a8385720e1508381720e05081115a0c8388320d20445281096a0a3508289420a05081095a090288108fa042398105360595c8165520581881605204141810136040410028de0324c7d8d1a0224c7d8d15f625e7d8969ff85c7fe141f62567f28f1fc9287f2491fc8287f2091f62527d8939f624d7e8971fa2547d88f9f623d7d84a5f782c7de081f61257d80a5f60250028cde835d7d2141e83557a0d25e83457a0975f20507a0955e824a7a0925f02457a0921e82467a0915e82447b4921ed2447a0129e80497a0121ea9387aa4d1e80467a0115e894d7a2515e804400253ddd45979a911dd451774979dd25d774559dd14e774519dd13e7744d9dd12e774069dd01977cd25e013477cd05df14d774061dd016774055dd01400252dd135d7688e1da2347680e1da034744d45d945c744d35d8050744d15d125d7580a1d6024744945d124d750541d4050744915d114e74a061d1149744175d105100251dd0144717165cf244717145ce15c716959cd15c716955c595e716575c594e728131ca040716519c593e7200f1c80307164d9c592e7164b5c5819716054009436e8d79ba35a70c171c30506e8d59c0a387028d1c08387020d1ba3526e8935ba2456f4971bd2546f40a1bd0246e88e5ba2356e80e5bab586ead41ba0350024fdada5a6b6959ada4e6b6935b5a486d6911b58486d6111ad95e6d0061b40146b6569ad9566b6549ad9466b64f9b083c6c20c1ad9366b64b9ad8196b84e1ae1306b60540093b6ac921ab2446ac121ab04464d1799345a6a6d719345964d161a6a5c69a941a685c69a1419345664d149a535c64d145a413664d141a2c5868b1419324e64c9359324c681161a045064c9099324164c9019e24064c8f5932356731419315a66ed419315664c4f993139661161984506605319814064c1399304d64c13194c5865314194a4c6529019304264c105930400024dd9214c5dc9199114c5dc9157715e5dc5757715c6325518c93c6324d18c8186320517715a5dc5597715562a4d97715461c5718713c61c4d18712c61c061870145dc5497714e5dc5357713e610571841545dc4f57713c5dc4d98195c606551771356004f5801355dc4d17712e5fa5517712d5f05717c1545f04f17c1345dc069770195dc0617885c5e21517883c5e20d1770165dc055770140024cd6bb4a5aed196ba5e5ae9697385c5ce1416ba565c80a1720245ae949708385c20d16ba4e5b89716e2545b80a16e0245ae9296ba465ae9096b8295ae0940092f56cd696a05056cd596903856cd395b34256c8f95b23d5981216604456c579648185920515b15a56c5595b15256c5395b14a581161604505801316004056c5195d95c5765515d8185760515b14256c4d95b12e56c0655b0150024ad5924456412159044520d794835a558d715635055817156050520d59483525500e154034520d394834a54316150c505429315084c54210148346520d094f23c5209294e2405209194812e5204a54803e5200f54803c5200c9480315228e948a365224a54803000249d1c35a51a1411c3565144d145038470d391c34250e4f11c2365084f1420304708d5412484705791c15d4fc9293f2464705713c1544f05313c1444f00613c0144705691c1564705551c1544de5713794c4de511378184de0511c1524705393595c4d65511c14d4705313215c4c8551321444c80613201447052930a404c28c11c1464bc5712f1544705152aa4a4b61012aa464b20a12aa3e4aa8c92b0204aa4951c14449c5712715449c5312713c49c061270144705091c13e4965111c13d4704b91c12d48857122154488531221444700691c0194700611e85c47a1511e84c47a1111c0164700551ca4a4729191c01400248d1734945cd151725d4661411725545c9251724545c5251714500213d0c45945491115144431145141544309750c2554305790c15d43015910a384428d10c04e4301190c03e4300d90c02e4348e10d2304300990c01e00212d06b5d41ad4506a5d41a94506a4d41a9150695d41a5450684e41a124008473d7165052443d7144f5a5d3d69550305c3d65590205c3d6554f585e3d6174f584e3d6118f583e3d60f4f583c3d60d8f58353e2d24fc1343e2d04f894d3e2514f884d3e2118f88453e2088f58343d60b8f58263d6078f60343d607400843398d78f3a383ce8d0e635a398d58f0a383c28d0f09383c24d0e63523988e8eea5c3ba950e62393b0934ec2453b2510ec0263988e0e62363988d4e62343984e4e61353a24a0e605e39a8e0e712839a090e60520020fcdc15a370558e4238370538dc14d370178dc05a370158e083c3820d0dc052370118dc03e3700d8dd95c376550dc02e370098dc01e0020eccac5e32b168da35c32b164cac58362170cac5635c8e0d723432b148d635c32b144d3a3a34e8d8d412434e0d8cac5032a934caa4132a534ca941341140d004c32a168ce35033a490ce34032a158cbc50332490cc34032e4a0ca83e32a0e400837326110bb95e3224d0bb95231d140c704c2ee518c604c2ee514bb85e2ee168c40502ee158c103c3040d0c102c304090c101c2ee148bb84e2ee134bb83e2ee0d8bb82e2f48e0bd2302ee098bb81e2ee074008332bcd68ba0502bcd58af25e2e0930b82442bc968af2562bc948af24e2d4970b52542bc928af2462bc908af1292bc494b22542bc178b10342bc148af04a2bf140af0460020bcae13427ed289fb4627e8e4aba442ae4909fa3127e5689f9562a68e09f94e27e5089f93e27e4f49f85e27e1689f85627e1489f84e27e128a3c5828f1409f84627e1089f836284570a115427e0b89f82627e0780082b2785209e144236d788db5a2721708db56236d489aa3426a0d08db4e236d2897c5825f1409794c25e5008db46236d088da5a2569408da562364f48d93124e0f08d85a2489409214423615890238242510901382361388f03c2361088d82e2360a4008271b2d286cb461b28e48b2441b28c48a0441b2578891341b25486c94a21d1408704c1b25188603c1b24d88503c1b24d46c85e1b21746c85c20a1506c85a204140810401b21586c8551e68e879a361e64a47e1341e64847984e1f2090798421e60e87b3401e60d8798261e60946c8541de1707783c1de0706c8521d88e0760381b21387405c1d01507401c1b21286c8461c4170710541c40b0710241b21086c83e1be1506c83d1b20b86c8261b20786d0541b2074008231ac9206b2441485785215d1a0928682461a24d0680461485705215a14855852155148550521521485386395c18e5505214a1485186095c1825506093c1824d0521421484f85e95c17a5505213a1484d85b95c16e5505b94c16e5105213216a5705205a1664d05904c14815856a3815e4d05712815a1705204e156570520421521705203e14a5705304c14a1505203200207c4015e1420d0401521005284f4501005184013a1004d84d15c1004b84012d1001784005a1001584983c1260d0400521208e0482341001384585c1161504583c1160d04004a100118400421000f84003a1000d84185c106150400321000984001e00206c3e2480f89103e0440749781d25a0ecd703b3500ec9703b2500749581d2520e48e0392340749381d24a0d716035c500d693035a400d61301d2460749081d23e0748e83313c0748e41d2380c60f01d2360c0570301540748c82f13c0748c42c94d0b25142d0440b20581d2300ac5202b12007417828a300a6480288340a20b01d05209c8c02702c0741282445009050025024092d002412007411822a3008a0b01d03a0824c0210440824801d0360788c01f03407a4801e05c0740781d01900205c0115a06e170011560688e01a034004538011420620900113e05e550011320588c01602c0044981502c004494140480041781301c00416801056040130100440400f0100340041480104e0041280d4580351400d0400041180a05c0281500a03c0280d00a01c0041080103e0040e8080300040d80505c0141500504c0141100501c0040c80395c00e5500102e0040b40101e0060500101d00204c0001f 11 11
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 1273 bds_21 (dagTraceF m_21 s_21 7 f_21) (cur_21 0) s_21 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_0 : treeBlockF 0 32 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_1 : treeBlockF 32 64 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_2 : treeBlockF 64 96 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_3 : treeBlockF 96 128 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_4 : treeBlockF 128 160 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_5 : treeBlockF 160 192 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_6 : treeBlockF 192 224 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_7 : treeBlockF 224 256 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_8 : treeBlockF 256 288 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_9 : treeBlockF 288 320 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_10 : treeBlockF 320 352 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_11 : treeBlockF 352 384 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_12 : treeBlockF 384 416 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_13 : treeBlockF 416 448 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_14 : treeBlockF 448 480 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_15 : treeBlockF 480 512 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_16 : treeBlockF 512 544 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_17 : treeBlockF 544 576 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_18 : treeBlockF 576 608 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_19 : treeBlockF 608 640 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_20 : treeBlockF 640 672 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_21 : treeBlockF 672 704 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_22 : treeBlockF 704 736 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_23 : treeBlockF 736 768 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_24 : treeBlockF 768 800 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_25 : treeBlockF 800 832 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_26 : treeBlockF 832 864 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_27 : treeBlockF 864 896 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_28 : treeBlockF 896 928 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_29 : treeBlockF 928 960 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_30 : treeBlockF 960 992 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_39 : treeBlockF 1248 1273 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
theorem nj_21_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_21_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_21_1 h1 h2)
theorem nj_21_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_1 (fun _ h1 h2 => treeBlockF_at nb_21_2 h1 h2)
theorem nj_21_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_2 (fun _ h1 h2 => treeBlockF_at nb_21_3 h1 h2)
theorem nj_21_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_3 (fun _ h1 h2 => treeBlockF_at nb_21_4 h1 h2)
theorem nj_21_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_4 (fun _ h1 h2 => treeBlockF_at nb_21_5 h1 h2)
theorem nj_21_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_5 (fun _ h1 h2 => treeBlockF_at nb_21_6 h1 h2)
theorem nj_21_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_6 (fun _ h1 h2 => treeBlockF_at nb_21_7 h1 h2)
theorem nj_21_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_7 (fun _ h1 h2 => treeBlockF_at nb_21_8 h1 h2)
theorem nj_21_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_8 (fun _ h1 h2 => treeBlockF_at nb_21_9 h1 h2)
theorem nj_21_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_9 (fun _ h1 h2 => treeBlockF_at nb_21_10 h1 h2)
theorem nj_21_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_10 (fun _ h1 h2 => treeBlockF_at nb_21_11 h1 h2)
theorem nj_21_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_11 (fun _ h1 h2 => treeBlockF_at nb_21_12 h1 h2)
theorem nj_21_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_12 (fun _ h1 h2 => treeBlockF_at nb_21_13 h1 h2)
theorem nj_21_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_13 (fun _ h1 h2 => treeBlockF_at nb_21_14 h1 h2)
theorem nj_21_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_14 (fun _ h1 h2 => treeBlockF_at nb_21_15 h1 h2)
theorem nj_21_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_15 (fun _ h1 h2 => treeBlockF_at nb_21_16 h1 h2)
theorem nj_21_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_16 (fun _ h1 h2 => treeBlockF_at nb_21_17 h1 h2)
theorem nj_21_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_17 (fun _ h1 h2 => treeBlockF_at nb_21_18 h1 h2)
theorem nj_21_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_18 (fun _ h1 h2 => treeBlockF_at nb_21_19 h1 h2)
theorem nj_21_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_19 (fun _ h1 h2 => treeBlockF_at nb_21_20 h1 h2)
theorem nj_21_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_20 (fun _ h1 h2 => treeBlockF_at nb_21_21 h1 h2)
theorem nj_21_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_21 (fun _ h1 h2 => treeBlockF_at nb_21_22 h1 h2)
theorem nj_21_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_22 (fun _ h1 h2 => treeBlockF_at nb_21_23 h1 h2)
theorem nj_21_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_23 (fun _ h1 h2 => treeBlockF_at nb_21_24 h1 h2)
theorem nj_21_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_24 (fun _ h1 h2 => treeBlockF_at nb_21_25 h1 h2)
theorem nj_21_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_25 (fun _ h1 h2 => treeBlockF_at nb_21_26 h1 h2)
theorem nj_21_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_26 (fun _ h1 h2 => treeBlockF_at nb_21_27 h1 h2)
theorem nj_21_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_27 (fun _ h1 h2 => treeBlockF_at nb_21_28 h1 h2)
theorem nj_21_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_28 (fun _ h1 h2 => treeBlockF_at nb_21_29 h1 h2)
theorem nj_21_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_29 (fun _ h1 h2 => treeBlockF_at nb_21_30 h1 h2)
theorem nj_21_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_30 (fun _ h1 h2 => treeBlockF_at nb_21_31 h1 h2)
theorem nj_21_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_31 (fun _ h1 h2 => treeBlockF_at nb_21_32 h1 h2)
theorem nj_21_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_32 (fun _ h1 h2 => treeBlockF_at nb_21_33 h1 h2)
theorem nj_21_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_33 (fun _ h1 h2 => treeBlockF_at nb_21_34 h1 h2)
theorem nj_21_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_34 (fun _ h1 h2 => treeBlockF_at nb_21_35 h1 h2)
theorem nj_21_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_35 (fun _ h1 h2 => treeBlockF_at nb_21_36 h1 h2)
theorem nj_21_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_36 (fun _ h1 h2 => treeBlockF_at nb_21_37 h1 h2)
theorem nj_21_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_37 (fun _ h1 h2 => treeBlockF_at nb_21_38 h1 h2)
theorem nj_21_39 : ∀ i, 0 ≤ i → i < 1273 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_38 (fun _ h1 h2 => treeBlockF_at nb_21_39 h1 h2)
theorem nc_21 : ∀ i, 0 ≤ i → i < 1273 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 1273 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := nj_21_39
theorem lb_21 : LowerBin m_21 s_21 g_21 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def g_22 : Nat := 0x111f153f135f577f
def ep_22 : Nat := 0x24042400000042000004420000e002a004c0028000e040c020a020811101030130002201110150010505440
theorem epk_22 : ep_22 = edgePack fullMask g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 7, g_7), (m_6, s_6, 7, g_6), (m_12, s_12, 8, g_12), (m_19, s_19, 8, g_19), (m_10, s_10, 7, g_10), (m_5, s_5, 6, g_5), (m_8, s_8, 7, g_8), (m_15, s_15, 8, g_15), (m_20, s_20, 8, g_20), (m_21, s_21, 8, g_21), (m_16, s_16, 8, g_16), (m_11, s_11, 7, g_11), (m_9, s_9, 7, g_9), (m_14, s_14, 7, g_14), (m_13, s_13, 7, g_13), (m_18, s_18, 7, g_18), (m_17, s_17, 7, g_17), (m_4, s_4, 6, g_4), (m_2, s_2, 6, g_2)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_7
  · exact lb_6
  · exact lb_12
  · exact lb_19
  · exact lb_10
  · exact lb_5
  · exact lb_8
  · exact lb_15
  · exact lb_20
  · exact lb_21
  · exact lb_16
  · exact lb_11
  · exact lb_9
  · exact lb_14
  · exact lb_13
  · exact lb_18
  · exact lb_17
  · exact lb_4
  · exact lb_2
theorem sub_22 : ∀ b ∈ bds_22, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_22_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x91818d888c038a838a8089038489848083037f087c067b0278857880718e6c8a6c806b826b806b8061156100610060816080608060805f8253191ee900bc0001 0x18a00b5e02eb800d6c01ad00b59006b000a683c4c80a91064a406944388d836930052002b6c090d82e1801eb61a56832ac8175801dae01b50104e8029a01d320e354192901a510babe0ed7805ae8595c069a207264090f8221c00e3600c58018a006da01db20c354192701a4d09a3610b541f4b82212024221145e218ba06d640da890b460368a029a831330fa5e014ba0292405209084a2108c075b006b400d6401ac00ed700da810b4c074d8029807d260e360084a807178062c80c52018a2031400db50d366216bc06d7461a701b490368406d04053503266164bc02964052900a511f49c02934211a05460084a8035b806b685c6e1b8d20b188163082c600b8bc371642e29094511b6dc36da46db10fb610169c02d34412e872550c47a0c8d46cb70d9620d29a1a5150ab785d6e40ad60b5a816b382d663eac617588ea379b46b058ce0b18c062f80c5e018ba60dbc0db595367036c650d7c1dae81b5b036b20ed5c1daa81b53036a248d3c81a681b4b1e68e28d140da180a6f014d6029a8053382266014c60297c7d2f00a5d0149e3e938052580a490148602908052080a3f01476028dc05198696f192d61a59c3cb18695f0d2ba2656c4cac869570d2aa3254c4ca88694f192961a51c64a18193f192761a4dc0c998092f012560249c04918486f170d61219c54318485f090ba2e16c5c2c84857090aa2e14c5c288484f170961211c5c218183f11076120dc0c198082f010560209c04118481f0d0361205c5c09f345fd88b60b15c1629e835f036b788d5c0da9db34f036973cd1c0da1c425f014b6d495c0529a324f014960491c052181a3f014760e8dc05198695f192b61a55c3ca98694f192961a51c64a18193f192761a4dc0c998092f132561a49c04918485f170b61215c54298484f170961211c5c218183f11076120dc0c198082f170561209c04118481f0d0361205c5c098003f 16 65535 7 127 11 2047 19 524287
def cc_22_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd790d08ec21dc200bb8dbb80ba03b981b5887e6f7c83778a77017681760166206502620662005b8d548e4a1549024685468046803f8e0a6b0981070504060008 0x375b82eb681b69036c216d580daa85a6e014da02964052880a4a1048c365b86cb10092d0d24a079f0073c00e7401ce00edb00db005b5c074f8029c02d2e0696c132c0121f0443801d6e01ad20358806b080d600b6dc06db46daf01b59036a406d440da5373461b4dc029a4053100a610b4bc029740525072461b2bc365480496869251d0dc3a1880c1e84835768f80f1e06e3a10c70076f806dc0312a00a48074881a5f04cb80884809088149505c240484408468e55f06ebc02d7470ae0dcd9019220697c132e0035bc06b700d6d1b8de0b1b46e358dc69058ce0b1946e31c14610b8befd16c162b82c531b6de0edb40db581b69076ce0ed940db181b610b6bef8d740dadbd357786aa06d4dd1a781b4b6c68e06d0c053785a6e014da0297c2d2f00a5b014b20294c052900a510149e0292c052500a470448c0290c051f80a3b0146e028cc34b78d96e0d2da1a5b04cb5899690d2ce1a59464b18d962132c2265802caf8c95b0d2ae1654c34a78c94b0d28e3250c0c9f8c93b0d26e064cc04978092d012560249c349280923090de121b45c358b869090ce121945c318b861090be2e16c242b858530909e2e12c24238b8430307e220ec241b818330105e020ac0413808230903e1a06c240b8b8131b8c82652034a202d7c64ae80b170062c00c54018a0029207d22099580d2a8031b05eb60486c1badc375b4163680c69018ca03185922c82c511d6da06da475b281b61014da029a4053280a61014ba0295405250fa460d2da325a434b28c961620dc121b424360b869090cac01885c308b860090d82e1802e360fc685c8c80b1804ca406944588f80f1e0763a0fc704a6a806d201da203a7c014e02652034a20487c110e007170062c00c54018a042d900dac03b541f4c8029201d22099580d2a822120242201c5d018b403158062a80c54036b406d647dab01b512168c06d147d2b00a5501494029247d2300a411f2b43e55884251084617070120d1423610b5c1f4a82652034a22645e1f8ba06da929b310b5e036ba06d240da080a59014a23e91805228f94a1f28cd15bd9ab582d6705ac63f1bc16370fc6b1b8d43f19d7a3302c63058c40317c062f00c5d5a6de06dad59b381b63546bea4d740dada7357486aa06d4c1da783b4d0369606d247da383b450368606d04053780a6b014ce0298c052d80a5a014b20295c7d2b00a53014a20291c7d2300a450147e028ec051b80a330d2de325ac34b3879630d2be3256c34ab8c9530d29e1a53464a58f94a132922652034a38f9460d28a1a5104ca1899410327e324ec349b819330125e024ac049380923090de2e1ac24338a863090be2e16c242b8b8530909e121345c258b8490908e121145c218b8410307e220ec241b818330105e020ac0413808230903e1a06c240b8b813018c00b5e02eb802d64448c878990173e02e740b8d8369d06d2600a400bcf80b9d0163609274014900a9103ca406944 16 65535 7 127 11 2047 19 524287
def cc_22_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8640c3005f840c6eb6300b0e15810cbc885e00ae0216d06b5035a802a2654b0c716938801c204c14058902bc115218a9005303298013a2436ce1a020c810169c0a02000a 0x66b60696c1dadc3b5b4163681c69038ca07186fa2c82c51036da06da40db281b61036ba06d540da510b461b4da029a46d3280a61bc2dc1a5b434b60c9690d2cb7458864b08c960090da2e1a424328b861c2adf815ac16b382d63218de0b1b886358ec6a218cf71198163182c62038be071780e2e81b6f036d606d9c0db181b5b036b406d640dab90b56036a606d440da390b460368b249bc0535ba267014c6a897d492e80a5b244ae40954052983a4f0749a0292c052490a470748a0290c052081a3f01476068dc05198696f192d61a59c3cb18695f192b61a55c64a98694f0d29a3252c64a4869470d28a3250c64a08193f03276064dc0c998092f132561a49c04918486f170d61219c54318485f170b61215c5c298484f0909a2e12c842508849110901211c842304845090882210c44208183f03076060dc0c198082f170561209c04118481f0d0361205c5c0980c6005af0175c016b25a464ac6c80b9f0173a05c6c1d6e83ad300da005e7c05ce80b1b291ba01b48056882a120242200c5005af0175c00eb601d6805ac8075800db456364056882e12024225446c1d69806d000eb701d6d0b8dc3b1a4163102c61058c017178762c85c52a48a23adb875b48eb62216c206d380da6c625d6e4aa948f4691a8e86e1d0c412134242280d6c038b803140053403a6416489655bc2eb75856b05ad40b59c16b3575630bac5551be9a3582c67058c60717c0e2f01c5d036de06dac0db501b67a26cc06d8c0daf90b5e036ba06d3c85a701b4b0369206d0c0da101b418a4de029adb13380a63a04be0e974052d80a59074ae0e954052980a514e49e9093405258f2471448a0290c0d1f80a3b0346e028cc34b78c96b0d2ce1e58c34af8695d192b63256434ab86955192a63254434a78c94b0d28e3250c0c9f8193b0326e064cc04978992b0d24e0248c24378b86b090ce2a18c242f8485d110b622164242b84855170a62214424278b84b0908e2e10c0c1f8183b0306e060cc04178b82b0904e0208c240f8681b0902e2e04c34b602d6d01ad20359406b085c6e0b8da1717816294e36d036d31cd940db080a6d014d202994053080a5a0b4ac0293405229296e0d2da1a5b064b4869659a2c43258464b00486d170d2121945c308ed6e0bada16db80db681b59036a206d2a31a300a69014c216958052a8e86e1d0c4060f4241a8696c192c0171b086344a464058c022120242202a6c0d2d8325801eb6485688eac81758231ba01b68076c80e970052800d6f01adc035b42e3785c6b058ce0b18c2e2f85c5d0b8b60b1642e2bcc455058a60b1442db785b6d036d616d9e59b281b63076be0ed740dad81b590b6ae0ed540da981b519269e06d2e29a381b43014d6029a8053480a670b4cc0298c053080a570b4ac02954052780a4b0148e0290c051f80a3b0146e028cc2cb78596b0b2ce1658c2caf8595d0b2b61e5642cab869550b2a61654434a78c94b0d28e3250c0c9f8c93b0d26e064cc04978092b0124e0248c24378586b090ce1618c242f8485d0b0b62a164242b848550b0a61614424278b84b0908e2e10c0c1f8883b0906e060cc04178082b0104e0208c240f8681b0902e2e04c7d2204844176983e4d202b502d66058dc031a8063300c621b8bc371740dac81b512169a06d2485a281b41014ba029687d2b00a550149a0292805248fa460148a0a91005208694d192921a51464a08b859170a21213618250b8491709108118242284844170820315016be40570018f8031e0163a00c70014903691034be09970 17 131071 7 127 11 2047 19 524287
def cc_22_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x147019b904da064d40f4657843bbc0dc434de876e81b40693bca9d804e80a3480b3ce58822bc11109c87023e8a03b78160c01140001 0x1217016b701d6a03acc075880e2e81c59058aa071442db701b620b6bc06d740da556346074ba029641d2a80a510d2ba3256434aa8c951230bc12174242e08859090abdc1484428888500307a120d434ae02d6e01ad40359806b100c5d018b20b154062883b5d036b20ed540da885a6e014c416978052e80a4a3c48c4a57834ae8695c132b21a557a8a909951132a0024b434928485d170b2121545c2882d6f05adc0b5b4163582c6a058d20b19c163302c63058c20b15c162b02c550b6de06dac2db381b630b6be16d740dad81b590b6afd8d540da981b51c269e06d2ea9a381b430b4de029ac2d3380a630b4be16974052d80a590b4afd0954052980a516849e0292ce92380a430347e028ec1d1b80a330b2de165ac2cb3859630b2be165742cad879590b2ae1a5542ca9859510d29e3252c34a38c9430327e324ec349b819330125e264ac349380923090de161ac243385863090be121742c2d8a859090ae121542c29858510909e2e12c24238b8430307e220ec241b818330105e2e0ac2413808230903e1a06c240b8b813be8e9911b00e2e01b581d6a822120242201c5c1d69806d000e3701c6a058cc07188162f01c5a038ac071480db50eb66216bc06d4875a701b4d0749a029241d2280a410d29a3252434a28c9410909a22124242288841648e9011b0062e00a581b4a82652034a200c5c1b49802900063700c6a058cc03188162f00c5a018ac031481da681b490768a06d0405350da661f4bc029486d2700a4d0d29a2652434a2899410909a2e12424228b84105ade0b5b816b682d6705aca0b58c16b102c67058cc0b194162f82c5e058ba16dbc0db5e3367036c780d7c0dadd3357036a7c8d3c75a681b4b03693c4d1f81a281b4303682169bc0535bf267014c6cc97c052d9b257014a7bc93c6d2680a4b01493b891f692280a4301482068fc051d83a3701466165bc64b5869670b2c61a57c64ad86957192a61a53c34a68c94b192921a51c34a28c94319282064fc649d8693703266024bc4c958692701246121bc5c35848670b0c61217c5c2d84857170a61213c24268b84b170921211c24228b84317082060fc441d8483703066020bc5c1584827010461207c340d8481717026121b016b681d6903aca075842e3705c6d0b8bc0b1480db681b69036ca06d840dad05b560369a06d17593680a69324ca0298434b68c9690d2ca325848c370486d090d82e1a42432ea062170c22e1800eb781d6e03ada171bc2e3582c67058c61717c2e2e85c5b058b21715f4a2a82c53058a206dac0db501b69036ce16d980db181b61036ae16d580daa81b4f0369606d1c0da185a6f0b4da029ac2d33be265014c60e97c1d2e80a5b014b21695c1d2a80a53014a2b493c05259824701486068fc051d81a3701466165bc2cb5859670b2c61657c2cae8595b0f2b21655c34aa859530b2a21a53c64a58694719286064fc0c9d8193703266024bc4c958692701246121bc2c35848670b0c61217c242e8585b110b21215c242a858530b0a21213c5c258484717086060fc0c1d8183703066020bc5c1584827010461207c340d848171702642d1034a20cb4c21469915a816b302c6e038d4071980e310ec5e1d8ba06d740dad10b56036aa06d340da501b492168c06d1415a201b41014b2029447d2680a491f48a0290464ac8c9510d29b9c52864a48c948cc28c1a51434a20c9410909a2e12424228b841018a80b5f322b801c7c038f00b1d00e3801b481d688121f0443801d6f03adc075b4763782c6d1d8d63b1a4163382c651d8c7951842e2fe345b058ae0b14c0db785b6e036da06d7c2daf01b5b036b206d4c0da901b510369e06d2c0da501b47a268c06d0c753783a6d014d6029a41d3383a65014c6029842d2fcb25d014b6f495de12a80a535649e0292ca92380a430347e028ec0d1b80a330d2de1a5b464b58c9690d2ce1a59464b18c9610b2be3256c34ab859530d29e3252c34a38c9430327e064ec0c9b819330125e264ac349380923090de3a1b824368486c110d6221a4243384865170c63a188443088860090be2e16c242b858530909e2e12c24238b8430307e060f40c1d818370906a060cc04178b82b0904e0208c240f8681b0902e2e04c763208848090880b5f2faba02c5c038b0071500e2801b482168822160242a00c6c 17 131071 7 127 11 2047 19 524287
def cur_22 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (cc_22_3 (Nat.sub p 96)) (cc_22_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_22_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_22_0 p) (Nat.blt p 32)
def f_22 : Nat → Nat × Nat := unpackForestF 0xee14ba355ea54ba2550317f6b4fdad1f6b45da93f6a47da9140c5bd49b75062d31540b5fcc52b3146c71872570c716c0b57b95bee56bbb166e96eba58ae46602d3ed464a15be856ba158eb364a11bea46ca11ae9451a0d9a825f02d1e6b6d9a58a2c558ad9654648ad3e35688d59233748ad1c0a5f8412a10466d18605706d16db35d6cd5db355771f1b34f6f5f1bd706ed91b3470295d256f495ad8459601b9806249199746448dbd647c48d9d235f48d75446c48d5d2c5e4ad9923550293d1464055bc156b0558cf264051bce46c051accd6833590136f2d5f0b57004d9c135f271b0134f23178134d04d1c736016d985b4e169781345071441a5d069541a3d091802254068d412660291c003f 7 11
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 fullMask g_22 ep_22 120 bds_22 (dagTraceF fullMask rootStock 9 f_22) (cur_22 0) rootStock 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_22 ep_22 bds_22 120 (dagTraceF fullMask rootStock 9 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_22 ep_22 bds_22 120 (dagTraceF fullMask rootStock 9 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_22 ep_22 bds_22 120 (dagTraceF fullMask rootStock 9 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_3 : treeBlockF 96 120 (dagCheckNodeV4 fullMask g_22 ep_22 bds_22 120 (dagTraceF fullMask rootStock 9 f_22) cur_22) = true := by decide +kernel
theorem nj_22_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_22 ep_22 bds_22 120 (dagTraceF fullMask rootStock 9 f_22) cur_22) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_22_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_22_1 h1 h2)
theorem nj_22_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_22 ep_22 bds_22 120 (dagTraceF fullMask rootStock 9 f_22) cur_22) i = true := block_join nj_22_1 (fun _ h1 h2 => treeBlockF_at nb_22_2 h1 h2)
theorem nj_22_3 : ∀ i, 0 ≤ i → i < 120 → (dagCheckNodeV4 fullMask g_22 ep_22 bds_22 120 (dagTraceF fullMask rootStock 9 f_22) cur_22) i = true := block_join nj_22_2 (fun _ h1 h2 => treeBlockF_at nb_22_3 h1 h2)
theorem nc_22 : ∀ i, 0 ≤ i → i < 120 → (dagCheckNodeV4 fullMask g_22 ep_22 bds_22 120 (dagTraceF fullMask rootStock 9 f_22) cur_22) i = true := nj_22_3
theorem lb_22 : LowerBin fullMask rootStock g_22 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def wg : List Gate := [⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [4, 0]⟩, ⟨GateOp.or, [5, 0]⟩, ⟨GateOp.or, [5, 2]⟩, ⟨GateOp.and, [9, 0]⟩, ⟨GateOp.and, [10, 6]⟩, ⟨GateOp.or, [1, 11]⟩, ⟨GateOp.and, [2, 8]⟩, ⟨GateOp.and, [7, 3]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.and, [15, 12]⟩]
theorem wfits : Monotone2 ⟨wg, 16⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 16⟩ (List.ofFn x) = Nat.testBit (4007717568 * 2 ^ 32 + 3969951872) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4007717568 * 2 ^ 32 + 3969951872)) (11 - 1) := by
  rw [show canon fullMask (4007717568 * 2 ^ 32 + 3969951872) = g_22 by decide]
  exact lb_22

end PEqualNP.Outside.L_meta_123280

theorem PEqualNP.Outside.L_meta_123280 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717568 * 2 ^ 32 + 3969951872) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717568 * 2 ^ 32 + 3969951872) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_123280.table2_from_lowerBin (4007717568 * 2 ^ 32 + 3969951872) 11 PEqualNP.Outside.L_meta_123280.root_lb PEqualNP.Outside.L_meta_123280.wg 16 rfl PEqualNP.Outside.L_meta_123280.wfits PEqualNP.Outside.L_meta_123280.weval
