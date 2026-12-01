import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123308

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

def m_0 : Nat := 0xff000000000000
def s_0 : List Nat := [0x55000000000000, 0x33000000000000, 0xf000000000000]
def g_0 : Nat := 0x17000000000000
def ep_0 : Nat := 0x600000000000000120000000000000014000000000000
theorem epk_0 : ep_0 = edgePack 0xff000000000000 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0xff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xff00ff00000000
def s_1 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_1 : Nat := 0x17005700000000
def ep_1 : Nat := 0x40000000000000000000000000000600020000000000120002000000000014005400000000
theorem epk_1 : ep_1 = edgePack 0xff00ff00000000 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_1 : KnownBin bds_1 := by
  intro b hb; simp only [bds_1, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_1 : ∀ b ∈ bds_1, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_1, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_1 : ∀ b ∈ bds_1, canon b.1 g_1 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_1, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_1 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_1 : dagCheckRootsV4 m_1 g_1 ep_1 0 bds_1 (dagTraceF m_1 s_1 4 f_1) (cur_1 0) s_1 4 = true := by decide +kernel
theorem nc_1 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_1 g_1 ep_1 bds_1 0 (dagTraceF m_1 s_1 4 f_1) cur_1 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_1 : LowerBin m_1 s_1 g_1 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_1 kn_1 sub_1 gl_1 rc_1 nc_1

def m_2 : Nat := 0xff00ffff00ff00
def s_2 : List Nat := [0x55005555005500, 0x33003333003300, 0xf000f0f000f00, 0xff00ff00, 0xff0000ff00]
def g_2 : Nat := 0x17005711001f00
def ep_2 : Nat := 0x4000000e0000000000000000000006000200000e0000120002110010000014005411001000
theorem epk_2 : ep_2 = edgePack 0xff00ffff00ff00 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 5, g_1), (m_0, s_0, 4, g_0)]
theorem kn_2 : KnownBin bds_2 := by
  intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_0
theorem sub_2 : ∀ b ∈ bds_2, 0xff00ffff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_2 : ∀ b ∈ bds_2, canon b.1 g_2 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_2, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_2_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xcd099807241e401c8018e071c06301c6018a071406182a24342068405080a10142028404d869b0136026c04b8497012c065804a817a3653440540001 0x2035c00f9a800345700180b800192800489a00020e0010068001928000c94006051002c29800193c00a01e00889780424b401e25600e929007093803649401a24600c92100028f800147a01715e000ca9000652802a28c00193a000c9c804c4d800326200192d000c9500064a4003250013126000c92800648400107200083100041680020a400104a00082100040e800205400109000f35c0071a800345700032a000c05c00042800064e001226800083800401a000210000127801135e0081ad002cd580146a400734e0031a50014d18008684000a3e00051e80064f4003272001935000c9880064a400324200303e00041e80020e400106a00083200041880020c000605c000829000411000208415a8be0aa45b05322b828114c1386be09935b0499ab8240d4c11869e08934b0429a38208d0c0034be07e25e000d2d800695c0034a6001a52000d27800692c003494001a4703c923000690c00347e001a3b000d1d00068dc0d446c001a330004af800256c0012ae0009530004a7800252c00128e00094300049f817c4f800127600093700049980024c800125e00092d00049580024a800124e001926000492800217c0a40bc00085b00042d000215c0880ac000853000429000213c06a09c00084b000425000211c04608c00084300042100020fc02407c00083b00041d00020dc00406c00083300041900020bc00305c00082d00040f800207800103bd0c34fe681a5f23cd1f5ae687a8f24fd1c925e23491eff84876c623faff91dd4d88de8584673c814f9c10a5cbfc51e55428721913f8e789dc4344de106266fbb12f7bb095b7cc49dad2246caa04f615825abe011d55208695403f45b81d9db40dce2e06652902f2510158e4009c5f004627701f0a380d82bc05c00202600001f 15 32767 7 127 11 2047 25 33554431
def cc_2_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb61b60b60aa6a62a60a41a40a2165f6406216206205a45a05a05625415404e34834614224014003e103e020001000000 0x16a0f48e1e11a019385e268020e1701a00b4401070029300d264345e828a500d79f9ad3e356766a402d3805a6ba24d7248a1c8f5c11cb723532462065280ca4b614603282064f40c9d0193903270d84d80c9a819310109202104041e808390106a020c405a23225c624a00654004282f1345c06802d21591a0193801070064e0489a0803401488064e0041c00b404a028d11799a2d304565a8a4b0d7951a900b4e0169aa4934d92485245504829c8f5311a8194d03292065140ca081939032620213404248084501082020e40418a402e01044020680c0b01928 12 4095 5 31 11 2047 19 524287
def cc_2_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xb805c02d05680b20d806c01543a80d01278338164e3105706b415a02a0d500a4152029013849814c02504242100080010c080001 0x16a9748d0062800c54b06a006540042800a5c1a2b806540602e5402c0308150910062f00c5dbc6b370d45a1a6db349b468aecd06c92ed72552249b58926a9229d241032b2065440ca6819490328a06504042c808510109a02124042280841a605c02088062a2f13401070b80d005ae4e23403270020e0052a00c50926a006d7231a800c5e018bb44d75f9acb0355a06a33cd2669a0cc25d424b22c9565928ca24d9048b1c5780cae81959032aa065480ca8819508e29c065240ca10194103275144d8042e80859010aa0214404248084101689088d0041c01938 13 8191 6 63 11 2047 19 524287
def cc_2_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xcf2ce0cc1c82c80a14a00a009c29c09c09c09c09c09639228a48628607e45745605415405215204c34a14813c638201c 0x1c5e01c5d7d34d813457624d802450094d009456812e009220085a470567f046008451702e008220081e0081d460346712c160347d45e7c45201b4e01b4d7b24d702450094d009456612e009220085a450567a04e0084d3603e008321502e008220081e0081d7814477044734507214c7104c0193c6c03c62026008251401e008126c03c008306c02e008226501e008127635e753527434a7034601a3e01a3d6f13e0093d6e13c00935009326412e009226d03e0083d6b03c1302e008220081e0081d692446724c01a3c0193c6503c01a3c008200192e009220083a250366202e0082d018380181800a3e00a3d6815e019520194a661460193a019390193864136019310192d0192a6312601925611245305e008520084a240460083a00839030360083160026008250181e0081d 12 4095 5 31 11 2047 20 1048575
def cc_2_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a330615420840f19e03a2740e81c12cc580b01332604c0908d51a0340518a01312422284008004c08001000 0x9f14c019407625c01a50009589e1545906c4a0641105c008589d0540085001a389b2342103c008389a034008305805c490540d15c0c05c9846c974609626c01a609516c009609406c008680b064008605705c4805401a38922341d03c008389103400830091340803401a488f244009488e1443a05c270540704c008488d0440084001a388b2341b03c008388a03400830881440194801a58702548715c009508605c0085805054008503904c2604401a38842341903c0083883034008306912c1805c 11 2047 4 15 11 2047 20 1048575
def cc_2_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xb103345e6804c81990132025c14b8095052a02540498293012601e8c96cd2c02482090012001c1038007000e0014102800402080010001c080070000 0x327801a3e00d1eb0c578032a40194a608a30064e803272bf13600c988064a801252009285f89300248403094b104600c150020a57c04c0082100c0f00607403270ba3505c82e0069316e048b514c5a00a2f0d79766a400b4e005a6806569702acb614e00ca480650803282019405b09f0064e40326401931598970064896409c0184900c210061056205c018220040f002076888bf4145b9fa2bce514e6a6bf3335b969abca8d4e4c69f2434b901a3c74d0c034bf1525e00d2d806968034af0d25600d298069480349efd24e00d258069280348ef024600d218069080347edc23e00d1d8068e80346ec523600d198068c8032be0195b00cab80654c0329e0194b00ca380650c0327ebd13e00c9d8064dc0326601932004978024b80125a0185f0042d80615c010a60184f004258061280308eb0046004218060fc0107601837004198060bc0305c0182d00c0f80607801036008190040980604801022019403e92e006940680b8008585702a002140860982c04400d242b0910bc0d84f0641f826002121560880084054936006981502d800960538360021a0600c8008602e82e138150840982b0441789a0b80d14a690a434400d2428c91001290a21442e036134190820b82a0541d8260021214208800840 15 32767 7 127 11 2047 21 2097151
def cc_2_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8868615d55c05a15a05a05a05a05a05245205205204e24e04e04e04e04834804424403e3326095080061060041040002 0x192e019220183ab40366202e018220092cef25eed25aec256e8252e724ee524ae4246e024201a3e01a3d0193901931df12601925de1240184ab3046dd026018250181e01812db044d835cd7350d615cd505cd2134d1034ce458cd450cc04c0093cc803c00a3c0193cc803c0082a62026c001e018190181201811da35ed935ad4356d3352d034ecf34acb346ca34201a3e01a3dc913e0193dbf12e019290192201921c703e0183dc603c0081900811c4144c214c0093cc003c 12 4095 5 31 11 2047 20 1048575
def cc_2_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xd051c6304608c1182304607c8f81e0bc0742e04a914028048490120240480618a11402044008010020011801 0x1478ff024861af428d6a126ad0435200da7006d35a047b032398111ab808c60226c019358009a0061296c08cfe03600c1abe8971f24a0f815c7b82e3084d00149800b4c7e22f3ed169ec8acf545200da7006d35e849ae524965922bcc905e429c0194d60897006489e209c0184d0040c802045dc248eb24c751223a44916a068e61247192e388951c22480093c 11 2047 5 31 11 2047 21 2097151
def cc_2_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xf03b1b606c0d81a8731660c44fc9f03c1780f01d0b626824c490120202400801002004004208010010801000 0x19207011e0068e23e46801a300041c4780d1882b800b5c8b81a002d322e06801c5e00e2ebf0d36386931b345821a0b68936344931924574120c605180328ac312e00c914581180308a0081900408ae80d0016b80182a5c813003170038bc01c5d8a1aec28d65ec6ab133518912ebb4965a84ab11251880af0065761e2b90e05e00c2e8060e97006d0b1348411c41c8d20c26905034005263fc09003054b7026 11 2047 5 31 11 2047 21 2097151
def cc_2_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x84108210411802d6da8341662b5968294520a41482814e2768e81c12cc580a8941190300420800e218403000 0x1260019309f1a44f4d120849801a489e122006900032913b1445d82a002122740893814c004a0368970034b13725400d280065626c2a8ed23c00d1c4d08d0034600095800cac4c91b2628c13026c00d34350990034c12f16c00cb04b81b0010c0019207411e0068e25846801a300041c4ac0d00126001930681260069225248801a4000ca44a051001091270447291e0068e24a46801a30918a2002522444b801a586592a006942422b801950 11 2047 4 15 11 2047 21 2097151
def cc_2_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e013c027804f009e013c027804c06980130026004c009801300248349009201240238247008e011c0199408d5110020042c285800a0208181000004 0x56c8e15a2340064e1591340020e158034550d715335054857001950544170008500064e14e1340020e14d034578d3d5d34b570d1d5734355893d5524b54091d4f2435308fd4b23b5288dd4923300653c0194b00651c019430064fc0193b0064dc019330064bc0192b00649c0192300213c0084b00211c008430020fc0083b0020dc008330020bc0082b00209c0082300207c0081b00205c008139d517e7145b9b515e6545398cd7e5f35b964d5e55353944d3e4d34b92cd1e4734300697e3e25e00696c01a5700694c01a5200693c01a4b00692801a478d891801a430068fc01a3b0068e801a378a48d801a3300257c0095b00255c0095300253c0094b0025280094787c518009430024fc0093b0024dc009330024bc0192e0024b400927002494009230024880085f8601780085b00216800857820158008530021480084f7e81380084b002128008477b8118008430021080083f6f80f80083d5d00f00083b0020e80083757c0d8008355200d0008330020c8008270060980082500207c0081e0020754614c3f097001a5851495001a502f01100193042893001a4850c91001a40002121420445009b001a683d899001a60 15 32767 7 127 11 2047 22 4194303
def cc_2_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x810604081020408005fc17f01fc07e05b903ad0e803904e403900cc63204b842d04b402c04ac12b00ac02b0098526008c323008812200022 0xbf924bda3400d3cbb938c024ebf2420063e0063dbe92dbe125bd04e00c4200c3a00c39bc83600c3100c2abc02600c1abb016deb4fdd34bdbb47d9343d8a4fd724bd4a47d2243d0a3fcf23bcea37cc23300d4fc914e00d4b00d4700d4300d4200d3f00d3b00d3a00d37c613600d3300d2f00d2b00d2a00d27c092600d230044f0044b00447004430043f0043b0043a00437ba836004330042f0042b00427004230041f00c1e0041d0041b0041700415004130041200634b8b5cb83506b15c00d500605c004500063400d38691340043804034006340063400648b3b5cb33500065000d50a885c0063800d38a683400640b9b5eb935ab7b56b7352b6b4eb634ab5b46b5342b4a5eb425ab2a56b2252b1a4eb124ab0a46b02420063e0063d00d3d00d3900d3500d3100d2d00d2900d2500d210043d0043900435004310042d004290042500421 14 16383 6 63 10 1023 20 1048575
def cc_2_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4b63d8360d8360c1af1bc2f0bc2d2836007c5f07c1f04f1304852044510440f23c0f03480d00000 0xd28cf92400d48c2944be034ce25ccda5400d28cd12400428cc824bd844ca12dbd92500f4e00f4dc823dcba35c513dcb1350043d0043aca83600435c98340042abd026c8834c834ec7b4200e3e00e3dc713dc2935c683e0043d00435004320042abc026c5834bb81cc3b40c303cbb92ac1926c524ec4a42c423ac2a3600d2e00d2d0043abb036c202e0042dc102c0042500422 10 1023 4 15 10 1023 20 1048575
def cc_2_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xa739839809808848808417c27c07817807805c7542540501482480480480480306300300300300186180180045040001 0xf6b5ef5b5af3b56f2b52f1b4ef0b4af0346ef342eea5eee25aeca56eb252eaa4eea24ae9a46e82420063e0063de695e00d5200d4ae594600d3d00d3a00d3900d38e513600d35e193400d3100d2d00d2a00d29e092600d256f12400d210044adf8460043d0043900435004310042d00429004250042100c1e0041d0041500412c814c00d40c003400d38de13400438dd834dc844dc15c00d50bf834db238daa3400d38da134bf04400438d9834c514c00d40d801c00d28d7924d6b5cd6350d595c00d50d505c00450d424cd3a4400d28d312400428d282400d38d1934be84400438d1034d001c 12 4095 6 63 10 1023 20 1048575
def cc_2_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xd1731c8720c82d5b42d0a5263946419024081200801d3741b260d715c161581425007d1c0430c403 0x63400d28ef92400428cc8240064877124edb5ced3500065000d500605cec24ceba4474924004280063800d38040347312400640e925ce8a547092400428e4a4ce7a44e7044e624ce2a4400e3c00d3ce103cc5834bb81ce3340c303ce4a4ee4242e3a3ae2a3600d2e00d2d0043ae0036e202e0042dc102c004250042200e3c00634e103cbb93800c28e00245a014 10 1023 4 15 10 1023 20 1048575
def cc_2_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xd20660f2058828114001f82f817c03e01d08e417203709988cc036c1908c025432a01500a803c61e00a145001840a0820c004000 0x1a4c0020e0008280020a0b7024002930b702481d17a06452814d7a0435a80cd5a00352002d3800b4d5b48f5ff2397f88d5d02310065340194a7f4518019450064f40193a0064e5fc1360064d5001340064c40084a002125fb0460021040083d0020e8008390020e1fb0360020d400831002d10f815c7d88e1f52340064e02e034002d21f21340020e0019383084d0008380200d1f945e7e1169f74567d1149f335e7c4d4800b4e002d35f024d7509256b2457bc9040194d006524019450065040193d0064d40084d00212400845002104008390020c5c914c006501b001c0028d0019287b0491ea35c7a4d41e815c006541aa05c00214000a340064a1e61240020a1a50240064e1e41340020e1a203468007000a340064a1e2124006521c5144 13 8191 6 63 11 2047 22 4194303
def cc_2_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xac05506a81501a805011c30dc16e03701988c816402f0d780bc05e02e05700b415a02b0854228012089003841810c0060000c000 0x2d5000c50310570019500301700085000317800c5d878d661d3517e4d361c34986cd16003415cc9361a249864915d6241006574019550065340194900651401941002164008510021340084900211400841003152162388548d0019380b80d000b5c8484d20a0440020e001b5c830d020a2402e417000c5e0031761735d810d65f7355850d4613349844d061025d7709656f25583c9460e15e0065750f15c00656401955006548019518345380194d006514019420064ea0b1360021740085900215400851002124008410020ea09036002d110b1340020e000b508088e2012340064e1061340020e02e034 13 8191 6 63 11 2047 22 4194303
def cc_2_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x8aec486187082840410a04302063f31057c6bc15c12d85682ac4531a9054809294521664ac2522280928c8864021f08e0c6c201b 0x1c5e0071763c34d918d163424d9109140094d00252a43146002516401440024ea251360021740085a834158008550021340084a8fc1180084543c111cd02e0020b59202c002094008220020780081d6440723d1445181119002c8301518f02c8e80d1cc02c6340723c45e8ed14801b4e006d363924d8bc9163814e002534009450025080093a88c4d80085a82c15a3704e0021350004c002114008427f40f80083d0020d40083272c0b80082d6300b0008250020880081e0020758b01c8d4511380447240b1c803c8884b1c703c7180b18601c8c51423014c48c131c502c1880f0008307100718301c8888ea2d2368b0098008257080780081d608070008150020480193c0024806203c0020c23435e8ccd4a3234a8bcd1801a3e0068f40094a88451a2e13e0024f62b13c0024d4009328a80f80083d3780f0008350020c9ca02e0020b5c302c002094008220020780081d6000b20a0545f80b17b01c898d10b90445e807001a4c2dc1317901c2dc1317801c5dc0b2222482d00b1c001c2dc0922835e89cd4800b4e002d362515e0065480194a006526241460065040193a88c4d80192a8844980085a82415a2004e002135fb03e0020c9bf02e0020b57502c0020940082200605800815 13 8191 5 31 11 2047 22 4194303
def cc_2_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0598b21622be74f2895019e316a194127c6d2998b035e29e1291d8364684c88fa1a4340590a112224004800 0x7a80f1670347a40f166034358151e802c6a80b151024002940019500301725e46c9751825c26c0069825b16c0025825a06c0021a16f064002181e703c5940d1e603c3a40b1a503c0028d001a389608d00093895c4d1e504c590111d603c0020e2560340020c0d203c7900b1a202c53409000a380064e00803400692254244002522531445b4130008489481100084078c0f1630346800b25012c7880f0e602c0028d001a3893c8d1e104c588111d403c0020e24e0340020c000a4048c51001a588bc9524c05c0021616b054002141e003c5840d1df03c3840b19903c0028d001a389288d0009389244d1de04c580111d003c0020e2480340020c22615465c0b24505c73c0b19501c6500724223d8988d64103e0020f5ce01e0020759301c00205400812 11 2047 4 15 11 2047 22 4194303
def cc_2_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xce07980b2c0e501c8058a0eacd2f4d5d02a42d40127814f0086310809f833f006e20dc01a8235006608b82960228082e4454106880c02120c2008008 0x193c300090650140028c062014006080018200064f0008300060800181818805000a3e0028f67e13e0064e4019320064c4019300064b40192a9f4498019259f01780185200612a7b0460060f40183a9e80d8018350060b40182a9e4098018253180900081e002076f645fbd116eef457ba514ee535fb8cd6edd357b6cd4ed734fb54d2ed1347b3cd0c01a5f00696c01a5700694c01a4f00692c01a4700690c01a3fb308f801a3b0068dc01a330068c80195fb105780195b00656801957afc558019530065480194fac85380194b00652801947a8c518019430065080193fa4c4f80193b0064e8019379fc4d8019330064c80092f0024b80092d00617c0085b00615c0085300613c0084b00611c008430060fe7803e0020ec018370020cc018320020ac0182a0020a4018270060980082300208401817006058018155185323c25c006942281447e4170008589d81500085081c131f30446f40f15e03442c0f1bc02c6ec0b001a489d0910009489cc5121e06c84c1920404c00212272044002101ba03c5740d1b901c9c0550f80546e00b26f26c0069826e06c0021a1f7064002181b703c5700d1b603c9b00d26a03c5680d2120547c81110603c6d00b1590246cc0b1580246d88e15a2340064e02e0349acd22693440069226824489c5500094899c5121d06c8441920605c7c41520004c00212266044002101b203c55c0d000a484e05323425c0069417305c00216264054002141ed03c5a40d1b002c9884b1ec03c3b80b000a340068e2612347ac131680447700f0008389800d000830 15 32767 7 127 11 2047 22 4194303
def cc_2_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xca0630b103841c205e0ef01684b405906c80fda7a13d01e80f406e33605908c416203101688b405a02d01584a815402809304026 0x1938a780d001a340069200d15c006540008500064e0091340020e0b5034006902a235aa7cd5a9d34ea70d0a9b25ea6896a99256a6094a9724ea5892a95246a5090801a3e0068f4019390064c40192d0024a4019250024840183d0060d40182d0020a4018250020840094836c1129035ca3cd400d15c002540d505c00214001a340024e0091340020e0d10340068d28a458a25140009403301328535000694001a380024f0c003c3000f001830a48d7a9135aa38d5a8d352a30d3a8b34aa20d1a87342a1896a84256a0c93a822420068f801a3da044f80193d0024e4019350064c8009310024c28112e0064a4019220064868003e0060f4c603c0020e4018350060c8008319e80b80182d0060940182200206400811 13 8191 6 63 11 2047 22 4194303
def cc_2_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xac0d602a83540aa05502a813c69e04e0670134166d3301980c81640320160cb005802a093869c04c0a6013001220608300180003 0x1b44006d22b9238ae08d0009380bc4d0008384140d001a44006d02be45aaf515abc35eaecd6aba356adcd4801b4e006d36b6249ad49068c23dad08e6b3235a508c4019490065040193d0024e4019350024c40184d0061140183d0020e4018350020c4f705caa915001b44ab88e2ad2340bc4d000838006d42aa340006d10091340020e001a4cac517ab045aabd15aac452aacd6aa9356006d3801b4daa093696249a20916a7241a988e6a523100653400949006514009410064e401931a904b80192200613400849006114008410060f4018359ec0b80182200606800819006058008110068d2a1350006542a005c 13 8191 6 63 11 2047 22 4194303
def cc_2_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x8813e31f00f047803b09d04d4a6a032198c2c60620ad21680a48501268cea67403a01d00e807403621b006b83401620b00580016 0x354152a002cb891b2e1460b809b001a60b7c5b001968a3859001960a7c4f284134b781b000860a604f001938b704d0019300244d0008383440f29e02c006922da244a3053001948b6451001940a744f283134002122d8044ad8572a6154a584f001938b584d0019301c4510cc044b5097001a50b4c57001958a2055001950b4817000850ad4572a5154a7053282144a504f001938b404d0019303000f0018100068f00193c30005001a3e0068f6c515e0065480194aa905180193aa044dace1260064946b1249f80f801832b340b8008290060880082100605801815b20d72c73500345700085000717801c5dac4d36cb349b28d16b7341a48936c9249b1891698241006564019510065340094900651400941b144b8019220061740185500613400849006114008419f00b801822002064008110064e02f1340020e0ba03400717801c5db0cd76bb359abcd56c2351b049769a259a38956c0251006574009590065540095100652401941006174008590061540085100613401845 13 8191 5 31 11 2047 22 4194303
def cc_2_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xab035406a015302a5030a80da79b0032086400b0316002c005604a411088210042008400f821e0228284c08980120214202800206040004080800002 0x64f001840bf49100c144020530b40140024f30c25ec2c96b08256c1494b0424ec0c92b02246bfc90800a3e0028f4019390064c40192d0064a8019290064a2fe126006494de124006486fc05e0021480084abec1180083a0020e6fa0360020c6fa0260020940181e00204b8d45fe2916f85457dfd14f7c35fde8d6f74357dc8d4f6e34fdb0d2f69347d98d0c01a5f00696c01a5700694c01a4f00692c01a4700690c01a3f0068ec01a370068cc0095fd805780095b00255c009530025480094f00252c0094a00251f5814600250c0093f0024f40093b0024e800937d384d8009350024bc0192e0024ac0092700248c0092200217f4505e00216c0085a00215f3005600214c0085200213f1e04e00212c0084a00211f0d04600210c008420020fef903e0020f40082f0060b80082b0020a800827006098008230020880081f0020780081dac457001958bdc55001950af8572ab154aec53001948bd451001940bc8502f11543dc152f316c0065a2af164006582bd14caa4512f006c0021802f1340020e10503cbb8d22ed344006922ec244adc53001948bac51001940002122ea0441dc530db04c006962e8254a4857001958b9c55001950002162e6054a8853286144a684f001938b904d001930a844f28513403457000850 15 32767 7 127 11 2047 22 4194303
def cc_2_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xea3e80e41e40e40d44d40cc2c81c80c80bc3ac4ac0ac0a81a8041a4003823803802c32c02c01c4181102100100100004 0x32f45ecb514b2c35eca8d6b29356c98d4800b4e002d3725249c909071223dc8c8e711235bfc8c40194d0065140193d0064e8019390064e3221360064d7211340064c40084a0021271f0460021040083d0020e8008390020e31f0360020d400831002d131b250c6857001950002143182340b80d000b48c548e3141340020e0019380244d0008380200d000a4cc7517b1c45ac6515b17452c58d7b13352002d3800b4dc4893703249c4491710241c3c8e70e23100653401949006514019410064f40193500213400849002114008410020e4008310064a0ee124c28d73093500301730724cc18910019283a4490080340064a0e6124c04973002540064a0e1124 12 4095 6 63 11 2047 22 4194303
def cc_2_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x92049024810c686042061010027c13d05e80f407a03a0caca5402a0120c9004801e18e0470038010308003821c00818208100002 0x33d35ccf0d400d15c0065400c05c00214000a5c006d70008500020ab32026002d7334350ccc9033205c00317800c5dd10d772a359c64d5743351d08d273f341cf89770b259cec9573a251ce492738241cdc5780195dcd857001959006554019520065440195000653401945cd41780085d00216400855002148008510021433504e002124008420021040083acc40d800b44cb84d0008380064e32b1340020e000b50ca08e3182340064e3271340020e02e03400291001a4c0020a3200240020ab2002600293320024 13 8191 6 63 11 2047 22 4194303
def cc_2_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xa01a009e19a29a09817147006e16e06e06e06c16c06c06824ed4e04e048348046146044144011a0e10a2081080080004 0x334034ccc150019380200d35a034d7d17b5e452d74d7b5c352002d3800b4dd6c937522450065240194100216b31056d641380084dc7c0f800832bec0b80082d00206801816d5c1135304c0060ab50026d58d7b55352d50d2b523460028f800a3d0064e401931d440f80083dd3c0f2fa02e0020b400b54d304d00083800314000a5400317800c5dd34d674b351c74d374a349d24d1726341d2096747251cf893746249cec91705241006574019550065340194900651401941002164008510021340084900211400841003153182340b80d000b5cd048e340134ccc11000838 12 4095 5 31 11 2047 22 4194303
def cc_2_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xa209c39639608688608608608608417677606686606606415a55a04a84a04433c43c03c02a92a0281261203200010000 0x37e14c00650000840d5857000950df415000938dec4d34806cce41930b03c0020e3460340020c00c05cde51b378460ddc9b001a60dd85b000960dd41b000938dcc4d34706cce01930503c0020e33a0340020c0080340069237124400252370144dbc11000938db44d32505cc3c1530303c0020e3230340020c001948dac51000848da0d0000958d485536a05cda115000938d9c4d32405cc38152ff03c0020e3100340020c000b5400314001950030172fd02c00317800c5dd94d6764351d7cd3763345d58937622450065240194100216b35056d8411800845bf00b80082d 12 4095 5 31 11 2047 22 4194303
def cc_2_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xa90352029c153809e133c026034b0296012c02540ca0193030444de59b8034065624ac01580221244008409080210032205818b00120824004010010 0x526000a38003270e84d71819ac3a035473e6a0e78d21ce9a039c25c7364a0bec0f0005a6000a3c003250e644900041c0008305fa488030510040a600093c001058e5cd79cb1a939534a72868c0028f80051e80093e00127a0024f00049700092d0030720060c400c14801821726034e4805a4ea2fc9a45b92e8af24114e479afc8635e9066b71f4d6a3c9abc5f3568b66a7150d4a291a7c3d34e8726970b8d2a169a3c1f346836687024d0a0292fc0325b7f64aefe494df8927bef24b7d648efa490c0051f800a3e00147af8857c00cadbdd1570032a6f5453c00ca5bce147003286f344fde109e80193b003272f044dc6289a801933003262f004bc00c9580192977a24e00648c00c90bb705f0010b6eb015c00429ba204f001096e6811c00421b9803f72207cbe40f5cc017b9102e0010560020a400411b4e02200104200607c0040d801817001026e3c53000ca00008406be2b8002541ae8a231d05c0010b0e381500042832f04c62c088d945b0004a438c14469a0d8d08191950260008487160880021018d81a38936c7106c0e1c5b0004b038606c0010d0c641900043034105462a088ca00d1a602e34005465c098c501118c11a02e034708690e0cd1000d243822446c82d8d70550004a43811446960d8cfc1919682e31305464c098002121c0022000840 15 32767 7 127 11 2047 23 8388607
def cc_2_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xf533acc321c8320bce69982609821584201801f17c1f05694144d10441103c8f03c0d20e80300000 0x638320160030800182000f4c003a4003d1000e8000e4cefc9e0034c001a41df04c0022000195000ca000d50bf416778da3bb6c1db35cee9ac766d53056a1dca58ee12a5f80f3b56b9da350358ae0035400c0b80065c0032476cdb30b6d1d9b64ec9b0762d63b06a1d7a6ceb93075a5b001ac1d2944e9da2001913a428800640e9d1874a8e3a4461d5b58ea9a8742d33a9691d0344bfda0750923a648800d48e8ca20034e0d226804034 10 1023 4 15 10 1023 21 2097151
def cc_2_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xba0ae6ae0aa2aa0a81a80a80a429489029008e18e08c18c076b6a66a06816616415e35c15c05a158156119f0c6044002 0x1f0b6cf2db41a8d93e06c1efa6cf79307aed1001c8800f40003207ae8c3dc6b1edb50341a67b4d23d9689e2b40f61247ac91001e8869134007260018e3d46b9e3b5832daa7a6d43d2691e8b40f412e79e943c327800d300069000393001c7800634006a419251001a7000634358ae0018d0d2268004382d41a0018d000c686b144348a679897bcb4b5e5256f252979093bc7495e3246f15210038f801c7a0063a0031b0038d400c6800e32f10af00354801a95e19460069d0034e7bf26c00d31324930034940185a00429006128010840183a00c15007a6003930c927800d300069077c13001c9800e3c006a417e51000a786403c 12 4095 5 31 10 1023 21 2097151
def cc_2_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xec3b0e4adcb42c1a8a82a028098a60909aa68191605805c4f83c0e1380e0380b32c0a10641004001 0x2961fe92040246c8028c0ed8db0005b43b33640016c1000d61ff9a83fe16c0032c0ff01b0004303fa24c7ec288fcc110005223f51447ec490fd4901f9924000a307f06b0fdcd41d09a6000b48740688002d0000ca43f4144001090fc8111f8126000a4c001490e84d70005ac3a03540016a0fb8d21f69a03ec05c0010a0fa8931f39ae3e63501ac2b80029406d1ae3e83587ca6a8f24d41f212c3e32547882780064c000c90000a48 10 1023 4 15 11 2047 23 8388607
def cc_2_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xe81c87906c3d81b0360644c8190320602c0180300546a8138e704e09c06e8d01812c21a03004108010010801 0x20f12640d45c83a8a90709320c9a2414254768489060511da1a84143408244780028d000c94411124001051040091d39a2000a4481c28906917a0ba293f734d7da68b05897a0a92d41325681e4a4e8493a06926c0c23e0014740028da059193db14d7a228af144b400c94c0a125003242ea8135ce822aff02d001052e7c09400410800a54001481020da2039b03b635c0016b0eccd50005a800085880c0a90109300052e3fd05c 11 2047 5 31 11 2047 23 8388607
def cc_2_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xc009b39a09439408c48a18a08a08a08438028007e17e07e047c3a63a03a03a03a03a03053002e12c1263260241202010 0x8a26bd138d6a269ab44935287469d034d362411b4472351a027b1184e800c9c80193888a26d1104d62189a00193188006d0fc0d61f01a41e244878288fcc1121da2e425454874498e54131da92243734486c2890d41120912400084876a6b90e117a1a2293f834d7dc68b0cc97a1912d4312568604a4e8091a12922c0b23e0014740028da061193dc14d7a428af1c4b400c94c2f125003242eac135cf022b9503e6a8064c0c0b400414ba9025001042e84d72129a441d3407384b8fb0171ca01e3b535c8544b90a457000ca842805c00149800293000c9c0c2134010068002d3000ca41231448588bd0ad16a13a2b42645284a69d070d361212742324d84429a006524658a280194184209d080135ca017352022 12 4095 5 31 11 2047 23 8388607
def cc_2_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xe81c0b80684cc398330660cc1981bc32248e90120240388700e01c03805108110018418c300600c018001800 0x22f12e3fd05c8b48d91751922e12639604c0014a901cd75ff9aabb625e8b44bb16493a1812545824681e48515c8f80051d000a368ac464f244b400c94c55125003242eec175d802ab9603e6aa064c140b400414bb20250010430f09220712043b35881a6a0e80d11d31220019488a6288fc8111da1a60019388a026913c0d22611a0019388962691280d0005263a723c1a42691080d207126001a3c8820480028f221014441024 11 2047 5 31 11 2047 23 8388607
def cc_2_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e07367207207206095e15645605604c54c04c04c04824804804804044004004004003843803803803802e52e02e0017 0x1020d76001aabb32568f04ab20093a1912547f24682a4851588f80051d000a368ae464f2c4b400c94c7e125003242ef0175d882ab0b02d001052ee809400410c7c46c8f68c0ed8db23c1ac45d35075e4d91e85b000cb03fc06c0014b8ed0d72370ae4691508cc0b8ed4d723892e46d15c8d02a1194170005ae4712500038b91b89723692846405c8d26b91a0d406b0ae46305c0018b91989723292846405c8c60a11e117a2e22ec7735e8ec6bb1d4d72271acc273558e86a51ccd46391a847025e8de4bb1b057a358aec6a15c0032b2350556338a90019510032a118817a3082ec6005c 12 4095 5 31 11 2047 23 8388607
def cc_2_36 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a48e68e08e08648608607e47a27817807236e26a252c4664604604223a43a03a03623221301011000a30a00a0005000 0x3b534c9402980065024f82642c35c9426b1278d52181a8438348834681138d324e1a449b34482a681264db2191b44273649306c10488c0004103b434086e491064900005184362488304810d49220811843435882e6a1124d324b1a449534481e68125092249922001948924288002122488224853688b46c0eccd51dc12a40605472e078002d724481a0c415c0032a00301717e816000b4c9122684e053000ca048445e8b48bb0b0d36471a4c8d34589268323091a459228da14d00329322851400ca0c8804690e08ae5c0b9ab01145e25490a8d91e1192421264122380032712084d00041c481034 12 4095 5 31 11 2047 23 8388607
def cc_2_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xba057402e805c81b9016222156428085010a02140428085010a01fc33f807f00fe01fc03f80790cf201e403a847500ea01d4026a8009a00000000000 0x97e09800210000c204bc24a97648c0024b80049680182900304200606a5d00b4d634f9aa697348d1e669a1ccb24f99449731491e62121cc123f9804772f88de5e91980194f00329600651c00ca180193f0032760064dc00c9980192f00325600649c00c9180084f00109600211c0042180083f0010760020dc0041980082f97205c0020b40041580082700104a00208c0041100081f00103600205c00409cb42389664680064e25909a0008389620692b4d72561a80c415c0032a12ac170004280019381842680020e25401a4b734f96c6972d4d1e581a1caf24f95c4972a891e54921ca723f94c4772948de5211980194f00329600651c00ca180193f0032760064dc00c9980192f00325600649c00c9180084f00109600211c0042180083f0010760020dc0041980082f00105600209c0041180081f00103600205c00409d2745fa4a8b748515e8d229d1835fa2e6b7444d5e881a9d0c34fa16697424d1e839a1801a5f0034b600695c00d29801a4f00349600691c00d21801a3f0034760068dc00d1980095f0012b600255c004a980094f00129600251c004a180093fa0227c0024f40049b8009350012660024c80049780092b00124e00248c0042fcf805e0010b60021680042bcee0560010a600214800427ce404e00109600212800423cd80460010860021080041bcd703600106a0020bc00c1700082d9700580020ac0041500082700304c0020965181200082300104400207c0040f00081d 15 32767 7 127 11 2047 23 8388607
def cc_2_38 : Nat → List (Nat × Nat) := unpackCursorV4 0x9419409028e18c18c059a2d62c02c02c02c02822802802802801c61c0182161160160160160087080080080004000000 0x2d226e91a000838001070002d0271a2f4e245a9c28ad37d14a6f1af4dc35200169c002d3611926c0c24974048b02c9066d91ecda23500329a00652400ca280194100109a002124004228008410010720020c66c81700082276c6bd170d69d99ab48435274269d070d29d01a343a34200147c0028f400c9e80193900326a0064c400c948019215f407c0020f57d0170008290010440020866a12e4d32509a24713408d000c9c4cf1340010713380d0004244cc044978079324d72641a84c715c0032a1318170004284bb02c00327130c4d00041c4c2034 12 4095 5 31 11 2047 23 8388607
def cc_2_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xd20d01ce1ce0ca2c8195a9219208858618608228208207e24f84e04c14c04c04a14a03e63c13c00d80c00a1081080004 0xc500018a93ecd40004282fd2440018bc003176801accff3519c669b3f8d267e9a2ce73419f84bb3e8955db126c5724991648b15890400ca680194900328a0065040042c80085100109a002124004228008419f205c0020880062a4122380032713d84d00041c02e0340016b93cc8d00041c000c509e06a00031780062ecf735d9d46b3384d567a9a8cf43499e46831bc9762b92cbb32558ac4a33c49367792280195d0032b200655400ca880085d0010b200215400428800849001082002d10005a84122388984680064e27409a00083805c068002d1276a2f4ec4529d66bd3a8d6a749ab4e735200169c002d3673126ce524574247b0308e62391ac0b23100327a0064e400c9a8019310010920021040041e80083900106a0020c4005a242a25c8244700064e27009a02e034 12 4095 5 31 11 2047 23 8388607
def cc_2_40 : Nat → List (Nat × Nat) := unpackCursorV4 0x880430a1050047083709914c045e12d11680b0256123bd1068804212008d186232f1122c9004041f08e0c68434017180d8040001 0xa3c0792c80d26700e4b10148244700064e25909a02e034a4069147cd1000d2451d2440012914705127f8364f20649d80b937015273826000848a36088002102668164b00246ae099330070004ac5191549f80d93c4191db02e0008588de0a8002142658164af024a0c298fe80d2650164ae0249920592b40927d82e4f00549900592b00906202e51405498c0392ac0528b236515460a264d8006982890b6000960a0a27922c1b0004343b30640010c13e81727782a4c502c9540490100d2620164a9024a1e0783080d26100e4a8014003491438910004a450d1449cc0b936c151d0826000848846088002102608164a70247d40693000b25301235304497e039420d02850ae00095088e0b8002161d002a0008509ca0993681125f0164a5024a108a8fc00d25e8164a40249780380065417e82e4bb01c97407940c05000c1c001818a06029418d6a829ab000a3e00147a0064e400c9880192aa0824d3e41780042900084a9b208cbe80d80041ad0202600104ad3c09000c0f00081d97203800205400409000b54 13 8191 5 31 11 2047 23 8388607
def cc_2_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0035e06b80d700ae01560eac05482a9015202a405303a30746028c05101a20142068404b8a774045548800d081a00242040107810f000e201410005 0x53f24ca6a0294d00529d8aa00814ca740294e05305a00a53604ca6a0794d00d0004900018400030305dc48000c0c53124ea604840028f80051ed2f139a5c2634b40fa9601900181e2ec02553917aa6a2954c35ea946a4002d38005a6d4924ea9049ae50916a392154515aa842ad50453aa00a6c3e14c72828b4e450a9f09f53d13da7826b4e44c80049700092d00309200610400c1480182116603b4dc06a9980b532015a56029c4d17f8722df09457e008a7bfcd7f7f1adefa357df26a7bdcd3f7b1a5ef5347de8687bcc97f7592f6e725bdbc4b5b6c95f6192b6bb253d484a5a8c93f4b92769324bd06495a0891f3a92366d243c9a4840028fc0051f000a3dc8e2be00656f208ab801953c7629e00652f1a8a3801943c6827e0064ec00c9ce331370032660064c7188978dc12d0032578884a800c94e0e128c1a24f7dc49af0092db0124003246006486d382fd8b05e0010b760415c00429d78052ade09e00212eac825550047a5408c00210c0041dd0103a001072e600ddc881b000833001062e6009dc88134d702500303e9e00780040d80181700102617c04a7182e000858a500a8002142768264de0449ac0592dc092800364f40649d4098002122930220008409aa0592d80921502a4d402c9a6059490db2919b052206c0010d1384190004304d202c96a0493440b25a0124f30549ba0891300f2680164b3024 15 32767 7 127 11 2047 23 8388607
def cc_2_42 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c09c088a86186053a4e24834804804424214203c324c2211e21e01a21a01621220e20c10c0082080080042040002000 0xac292ab0246abe52aaf1460014b80052d0030a400c2100306aae8160014f2b6a5aad895ab5a4ead09080063e0018f400d390034c400d2d0034aab3926003496b2924ac41780045dab8170004550011497d8460011140043aab60daad02600109400c1e00104800d38aa6492aab440018d2a9134001d02aaa300034a2a994caa450000438ab0d72abb5087e97181a587409517fa50aac932aa2440034a2a8924001120004300030c2a7a4493e512a1954a62052a5934a6005000c28a5a051a99340030e296024902532a3014a88942a1a4ca700629b014 12 4095 5 31 10 1023 22 4194303
def cc_2_43 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc3f07e07a1f41e06a9521a414068050098530231acd580a0930a41480900f19c13422a04088004608000800 0x18172bd0140014f2bd014afe96abf2560018f80063d0034e400d310034aabe9265f81780045d00112abe0460010eabd836af209800425003078004120018d000744ae653091944ae28e091a341680d2bbb48aecd12baa5cae8951d0a4c606922102445fe90000d48ae451000d28ae04917d844adc492af85cac617004034ad4952b4924a7e092ae85c00108000d2e0014880044d0011145a0360010d6b302e00108800c40ac8912af958ac651000c40 11 2047 5 31 10 1023 22 4194303
def cc_2_44 : Nat → List (Nat × Nat) := unpackCursorV4 0x9819619608498408218017c27a17a07437217207017006a36816806422dc2c02a12a02a02622602222201e202e020001 0x183000369967c53acf0a6d9d04e00309367010800c20801840b2603563805ac01ae592018b306a1644060060a22fd254b2003163405000c20592240b26489644552c80a2001940b1c2896341100062f000c5db4c6b3690d46a71a6da334572e49b68892ad09235a0245b36489668576cb0ad599156b2e2aae5c536cb0a5595146b2828b1805100049700092d00309200610400c14801821b1e0356300580051a000c50b0e6a04e0532c28a213825cb064a1628db2c49b048726c6164d0ecc9918293058825cb0c4a96105b000cb0001928b04248bf01b00041c580024 12 4095 5 31 11 2047 23 8388607
def cc_2_45 : Nat → List (Nat × Nat) := unpackCursorV4 0xd00680310d880c015c12e01700b805a0ab875819a4ca0ce5c6823011704b805812c015049841cc0e007002841010608204004000 0xb7c6b96f4d41bf12e001a50b1a0b80021400040c5bb014003470dac8d00041c5360340010316d80500049800083800106060c0429789d5b313600125c0024b400c17000829308044708084c101000193c0012401880f2ef9a7ddd34bbb868f758d0ee9927dd224bb9a48f73090ee491fdc823bb8646f7048cee00a7dbf14bb7828f6e850edc89fdb813bb6e26f6d44cc00c9780192e0012568a849ce0891981122b5009e00212ec1023800843ae007e0020eeb281d551037a5606c0020ceda017db202e0010576c409c004118610225fc03e00206dcc80b8008130014696a84d000ca85a91240018a96b0d4000ca05aa148b522896bcd62d71aa5ad26cb564c8ed89718592c46125460a4a00064a2d4092000860001060002d52d289a000c505fa288006141ab8ae001850 13 8191 6 63 11 2047 23 8388607
def cc_2_46 : Nat → List (Nat × Nat) := unpackCursorV4 0xa04ca6130984c261307fbe1e2cd6432190c8642792290481d0b658289409217080080000 0x10717780d2ed91c5da234bb22717604d298022000838bae06862c040004a45d5144314240002122ea0225d135cba06a173c570004a85ce05c0010a06248c00049c5cb1340010717280d0c411852f01c00102061c480c30085c7458b8c8a1714530004a0185120b880980021000040c5c2014 9 511 3 7 11 2047 23 8388607
def cc_2_47 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa17d03e81f40f227903b8571bb415906c81640aa25406905441a2051026892c29604a0620d0438203d11e80e056a1b1100e0001 0x21229a01a5fd15cbf82a97ec4f2db00a5f91300030780068fb0611960b15ec122b581855b010a960114ebfe2957f851afd0a100193e00327a0064f00049700092db180bd5f414ab3825533046bf007c18c0ca8201500082972404c002085c900b39901500149036c110770925f435cbe66a00029406a82e0e91240014703440d0730925ee458bda8a0002900660260e1124001050002040771245ea148baa288002480004245e90441d24a173c570004280e6238b962680020e2f301a0e1240b8a299790500004900008400012783000f00040c00193c0032600020a000c0c5f635ebea6b57c8d5af89a95f034ebde6957b0d1af59a1001a3e00347a0028e400d1a801a320014620028c2f40af00195abce2ac00654af28a700194abc628c0065086f89f00193dbc425c0064a800c9480192845424c00648800c9080184aa6408d7840f800c1e8c603c0010720060d400c1900083100303c0060740040c80181500302400204430808531034 13 8191 6 63 11 2047 23 8388607
def cc_2_48 : Nat → List (Nat × Nat) := unpackCursorV4 0xa815402a01500a804e1a7013809c04e0240d200882440220110039410307043801c00d046803401418a005002800a2820c100002 0xc3e17000450c3a8e30e2340034e30d9340010e30d034c2cd730ab5003057000d50b20170004500034e00b1340010e29c034c42d3f1034bc3cd1f0cb43c3093f0ba4bc2891f09a43c248ff08a3bc208df07a3300353c00d4b00351c00d430034fc00d3b0034dc00d330034bc00d2b00349c0052300313c0044b00311c004430030fc0043b0030dc004330030bc0042b00309c0042300307c0041b00305c00413003d300074000393000d380034c06f92c0034a000d204f2130004404fa070318100034f2fc83cc144f30435cc0ed42c685cc0a53302144c064f2d512cb760529a8440010e29b034c004f2a912c 13 8191 6 63 10 1023 22 4194303
def cc_2_49 : Nat → List (Nat × Nat) := unpackCursorV4 0xc82c61c22aeaaa2a62a41a029c284c70a6085e15265205015004e14644604604033e13c13c03c03c036301b000000000 0x34a0731240035206893cbcc05320348c7ed12f824cc7c9231ea441c090000d28bca49000448c78112e29240ce04000634bc84d000d300034a07092419851000c20c74d731cb50c7097072a58bd89531ba500034c000d28bc64931b05c0011403301000393000e3c0018e0006340038c000d38bc44d000428c640913f01c003d3000e4c0034c000d284544913c84c001100320100014a000e4c0038f000d381be4d17f124c6409301924b241331735cc5ad42c805cb2213315a4cc5491305124a700d2fd924c4a97312254c004931825ec5e96b16256c5294b1424ec4e92b13246c469080063e0018f400d390014c57f1260034946f124b1e17800c5200312a9b8460030e8004397260d80043172609800c2500307800c12 12 4095 5 31 10 1023 22 4194303
def cc_2_50 : Nat → List (Nat × Nat) := unpackCursorV4 0xb00a46a40a02a009c29c09c09639609608e48e08a28a08a084351a4c24824424213c324c2212011e11a218104a021001 0x6024b8c1c9319411e001928cbc2490400932e12a000a44cb44a80028d32c12e6572541c22499545732a0aa00192cc9e0295a40ea9d01b65015400125993c05335a2f66a452cd24bd9a09773392e66525acc64ad9889572f92a65d25260849d96c9359191f65923d1c025b9584a800c94801928ca624d94849728892001921ad00954e411b2701339f0250014697a84d2ea8920690100032503b849000cac0db14c0030417a4053261ac64b354bec4b99289632492a0e82500032600064a2f4092000858c900a81a0042e7892000a340032800064a0748920d5154c8c6d9914d83221360ed268be44c990c98000c945e7124c840d80021800051a5cb124 12 4095 5 31 11 2047 23 8388607
def cc_2_51 : Nat → List (Nat × Nat) := unpackCursorV4 0xa009659609419218e28c18c08c05d85c05825425404c44824422eb2e02a22622602032002001a31a0143086080080004 0x60c688c608d000c9c67e1340010719f0d31831a8000a4caaa47800293340a2f68045acfe8ad9f514b3d9ad67a356cf269cc0cd3589126800a4962248a0029073c11ce77231cec29a006526f60a280194184009a002125d0022800841ae807b5500d73892a67424cc4a2517f44932e126671244c482517f049000c940019240012516d80932d9ae673354ce44d99c0992bb92630323cc462717e84d000c9466f124cdc04998495336122664254612488c009532c0946551246004a80064a333092309350cc2699990d018092e65c24ccb447995c4a32a092650024cc269d980d0ab501d53b036 12 4095 5 31 11 2047 23 8388607
def cc_2_52 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe0be0b26b20b01b00b0077d7417026e15c95a15815805805235015004a34434214203e23e03e03c1154048040040002 0x28e18c11a001938d3a2680020e22501a000a44d448b5a8515b501af69f35ad3c6ada70d497f9a765b34dd36493a689058911e800a3962246a0028c6f809e801939d3226a0064c6ba826d6b04aa7c08d558115d081ed6b03a001073a600da1f81ac3e0340010639d091000c94001924001251a58d733c9aa55724c5fe47989c4e2ff89a001928d2a249a500918512267c2446364780064a34789230a35c60c4880064a346092555344001469a204d07309268813c0032580024b34922f691452d204bda3896b4692b68b25260448d9e49158811f68a23d1ca25ba244a800c94801928d0e24da1849742892001921d0804cea40958212e679248ce64818984a2ff0920008587280a94f0111851ae42805c 12 4095 5 31 11 2047 23 8388607
def cc_2_53 : Nat → List (Nat × Nat) := unpackCursorV4 0x9649228e278b7427406e36e06e06e06266206205c35c05c05635605605604c54c04c04c04c04631b60a8081061041002 0x35aa5cd7e95315128c0849000d2800349000528b760935d36cd82d936025cd7c952d7a4c6168f314938c044d000d28d7a4935e0240019535aa4460c91358128d5a4935aa5c60e9335923cd5e4a356124d4e093592440018d355924d6093357a441d24935694cd585135593c0034b353014d4e5100052cd4c0518625ed749775ca4ed709375ba4cd1692b5b246d6891759a44cba909a323ed628f47412dd5c4a800d290034a355126d5249754124003487528267640974b258cb694181244c504a300924a7a15000448a8011183b44cd8d7183b48612d3227834 12 4095 5 31 10 1023 22 4194303
def cc_2_54 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4b500a6870ca840c00a0010007c13e01b8edc06e03701b80dc06e02d29680ac2540a905480a4052029013841230800208004000 0x6104adb689577312768e24adca48d9949099d11f6e423d1da25bb8c4a800c94801928dc424db8449770092001921b2c0bd5fc14ab6825545046dbe04cee809717094608124c5a25181c492cc02e6dd46cdb88c0c309b36d12c6c1250c58251818492ca036000860b2e0b8002971849ae6c605c6146b9b141736622e3003546304680064e36a89a544044001071b30d37301a2ed323ada446db444eb6809b5ac04db0e08bb3c0eb6701b6cc350a86068c011400052e6c625cd8a4a1b6917985a2eed935edb06bbb5cd734f9ace7f355dac6a5b50d47669a86cb34dd9468acf89740052cb3b2550014a3b2492764120ec715d0032b37c855400ca8ec405e8c20bb1801700042cbb3055afc0a4002146cc8275ab04db0c08b5f810ab601d542036d844b9afc91315894605124 13 8191 6 63 11 2047 23 8388607
def cc_2_55 : Nat → List (Nat × Nat) := unpackCursorV4 0xe6be22de2da2c6ab2aae2a078ca8256ea5e85c15c05a15a05a05815802982612222010e90c10c00a1081061060022001 0x3771b66c936460a4780028e00051a30b230c2e2716fc4d283024000828dd00498584a2df092615128b7a248df85700c0aa6fd46cdf88c0df49b37d8b6001960c282516f0492ca036000860a0a071bb4db3641b230b23c0014700028d182918613138b742680020a35e01201613c6d6268da891000ca46f8144c242516e449000424540044d366b99e0d517f91e000a38001468c0c8c30889c5b8134001051a50091b792e610128b6e248002161ca02a69a35ccee6a8c0c8f00051c000a345fe46183c4e2da89a000828cdc049ba89a35d130308254c6025182c492cd03639705c0010a0c05151809ae000a5460a8bdae9177791aeef1355d0269bbc0d27779a2e9c341ddc4b3bb49459f126800a4967648a002906fb0a6801949dd828a006506d682ed8805576c09a00212643822800841d844a80064a000c92000928dd46d9b68d92c492630523cc5e2718244d000c946e9124dd00492040d00051a0ee1240032595b80eaa301b00092c 12 4095 5 31 11 2047 23 8388607
def cc_2_56 : Nat → List (Nat × Nat) := unpackCursorV4 0xc40d86070c06082bf057e0294d2e495c00b20d5c1250d4a008e0d1c022823a167400e801b04340450309419182230042086838d0018042a0c1480005 0x19e9ae3b4350e3e2b80065400602e00085000146800294000ca8000a38003271c84d7b901ad71e356e3a6a4e84d3a061a5311346874685c7096b8d92b71a24ee324840028f80051e80193d0032720064d400c988019290032420020f40041c8008350010620020a400410f6b45fed08b7d9915fb0a29f5f35feba6b7d5cd5fa99a9f5034fe9c697d30d1fa49a1801a5f0034b600695c00d29801a4f00349600691c00d21801a3f0034760068dc00d1980095f0012b600255c004a980094f00129a00252c004a5000947e8c28c0025140049f80093b00126e0024cc0049780092b00124e00248c0042ff3f05e0010b60021680042bf360560010a600214800427f2d04e00109a0020ff9101f00083b0010740020df8c01b0008330010640020bc00c1700082b00105400209c00c1300082300104400207c0040f00081d6024b80064a38b09230a34c93e099bc89b36593268125ce2a4b1c5095345928692248cd64818844a2ef89254e05c0010a153011183926001928e2424913c4f2ef00a6a225ccf64a9a7c93388924710244cca4818804a2ee8925a606c001091c3c1118012a306244003251c30492140aa61f018e1a4d9a389a33f93270b260de24b9b289535092667a244c3c251770493850360008600014698744e2ec89a61c128bb02480064a3830923093406304680064e2ed09a5a505ca960880020e38189e5da134894279868062eb80a708348e0e689a449633512869c24ce0a491c109132e920001948e042898644a2eb0925a406ca940a800212380822375254c30251700491cb82e000850 15 32767 7 127 11 2047 23 8388607
def cc_2_57 : Nat → List (Nat × Nat) := unpackCursorV4 0xd40d40d21d01ce1ce0ce0ce09f89e09c19c09829618c588284251a4e14e04834424214014003a338138001c000000000 0x1701a000b5c0010700031780062ef3e35de646b3cf4d579e1a8f3b349e74683ce49779312cf1e255e704a200657400cac8019550032a20021740042c8008550010a20021240042080083ae6e06c002d1000c9c10b1340016a0ca08e22611a00193820c2680b80d000d260b70240014982dc0939aa2f734452e666bdcc8d6b989ab73035200169c002d35d091eb2323988e46abfc8c400c9e80193a0032720064e39789b0019352002680064c400425000849e5c08c0021079701b000835001469cacd4000ca80008500032700020e00051a000a4867a6b8c24d400602e30724ce586b5ca8d5b949a7728342e4e4bdc9896b9292b72425260849d030929889232ff24200147c0028f400c9c80193100325a0064a400c92801921001095c8c1180041c80083100105a0020a400412800821 12 4095 5 31 11 2047 23 8388607
def cc_2_58 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe0b26b20ae2ae0ae0aa292c90190090084684084070a7006e16e06a26a06815695605603cd3c03a13a03a03a0305018 0x1cb01338e02272603c001071d780d0004183b4044e56078cf4d700602e75c46ceb68c1d689b000d3075916c0012c1d601b00043471e0640010c1ca80f38d81a307044eac6b9d54d539201e000838ea80680020c000d24752244001291d44511d08260008486080880021039481e71a034e9e069d2cd03a682e53f02ce968a80024e3a509a72804ce32088bfc0f00041c43a034001060002d38005a680085ae6e0add2013800426f4704ce5c07c0020f791817000822001034006058005aa33d35ce822b80065400602e0008500018bc003177a29acf44351e7c69bd0cd279e9a2f30341e4249bd08927a0122f2424100329a00652400ca28019410010b20021440042680084900108a0021040041e800835 12 4095 5 31 11 2047 23 8388607
def cc_2_59 : Nat → List (Nat × Nat) := unpackCursorV4 0xb10728764c0c6868c03140a280440287030e0214142018401080210040046e243b447400d821b0034044840900110222004400880110008341000004 0x78035077f2400b905c000c5e000c5d7a835e7773597ab3527aa3517a93507a834e7a73497a53427a43417a325e7772597a22527a125179f24e79c24979a24279824178b240000a3e000a3d54515978a15178505e78405d78105c0b805577e052000828000c5c000b4c00193877c134000848000840771024000a3477003402e24c778024000a50000a4c0b702400093c77114e77014200092e00092d77a35e779352000b4e000b4d77725a776256000a4e000a4d000a4c000a3e000a3d7751295391210b602d77402a77302677202576f0248b645f8ad45e8aa45b8a545a8a145788a45688645387e45287935f86f35e86a35b86535785c353841352000b4f000b4e000b4d83b25f83625b82f25782b25382924f81824d81424b68324981324741f24581024380424180123f7fd23b7f82377f62337f015f00195b7eb1570019537ea14f7df14d00194b0019497de1470f01450019430019417dd13f00193b7da1370019337d412f00192b7c91270019237c205f00085b7b605a7ac05777d05600085377b04f76e04e72d04d77b03f76e03e00083b00083900083374603200083155002f52a02e00082b39a02700082335802200181f00081b21f01a0018170b001600081376c05473504c76a03c00094876914474506c73b06473204c00084874304400084076706c765348764344001a4876324400094876214474406c73a06473405c73004c00084873c04400084072105c000858760054000850 15 32767 7 127 11 2047 24 16777215
def cc_2_60 : Nat → List (Nat × Nat) := unpackCursorV4 0xf87c3a5d0d96c343a0c8e42e570b85c28740a0502448a402010080401108040200100000 0x3cf24cf3a8f3cda5cf04173cca4cf24493c8924f1c093c914cf224f3c6814f1c4f3c6814f2e93bcb24df2a8fbca23df264abc8126f0c13bbf842f1e0abc6026f12943c415cf0e543c3140f0653bc11420014b80052d 9 511 4 15 10 1023 22 4194303
def cc_2_61 : Nat → List (Nat × Nat) := unpackCursorV4 0x8027a37817807427406c46c04734603e43e03c13c03a13a03813611cd1821801801611411401211010c2082061060003 0x3ce82a7a003405c6a1e749005c82e000a30001499eec0900051f000a3d003055ee409be0a2f7c0452f7e6bdef8d48005a7000b4df7a0ac002157de02700084df7407c0020f7dc01e000835001065edc0b80041100081a00302d0a89718d9280f815c0032a0002d70005a4000838001051ed51b3992347b4464f668c1ec9163d8a287b036cf5e6c1eb8d43d68b60019600010b00020e3c482e78005005c6b9e748f3d312e79d230f3a699e20173ce92078705ced4499e80d73ce9a678305c 12 4095 5 31 11 2047 23 8388607
def cc_2_62 : Nat → List (Nat × Nat) := unpackCursorV4 0x9cd2ce50c827f2f85e8bb2742e817dac3526a05312514648c1182303ac4ac901112203c8780d207408408801 0x38b8006d70790a6001940fb60b889006000dae0b603c001060002930005a40b70440038b800316000e2a000c50fb8298006503ed82e0008504460300064e000d1a0c213416a068006903ec9ae7d8350fae4b8394963eb12a7d52500032b0304550598160008201620283084d00041c0d10340034683984911100c000820003471f340b3e601e0e6238f96058344933e68a67cc140f960980061005a0127d335cfa46b032cd53e89a87d025cf9e4a1f3857000ca87ca03c001060884060005aa000b54f3a0a8003140005a87c8468f8e8c1ed5173e322c7b4454e608a1f14d83e21ac7c3354f7a0a9e981101701a79b044 11 2047 4 15 11 2047 23 8388607
def cc_2_63 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41a48a21a20a209e28e88c18638608608607e47836696606416216015084464404214014004003a338138038034201a 0x94080035c7ff350000a5c3032583a0254000a500008287fe024000a4c000b487fa04430345c000c583a0454000c507fc24c7fb2407f905c0008500080347f725c53902c0008207f425c7f32500f815c2260181053400b904c7e103c0fc45c7f54587f24547e44507e014c0019400008587f10542250180ba034000b480008387ef46c7e84680f64647ee4607ed36c7ec3600008680b8064001b5c0019580f21540b603c0008300b2014000b440f815c7e62387e52341050340e61240f82447e10447e935e7e835a7e73567e4352001b4e000b4a000b46001b427d323d7e32397e22357d52317e015e00195200194a7dc1460f213600193500192a7ce12600183d00083900183500083100181d001815 12 4095 5 31 11 2047 24 16777215
def cc_2_64 : Nat → List (Nat × Nat) := unpackCursorV4 0xd416a03501a80d40680a2c70c28604109d0ed456a0340570cb805a0ad01602b00560ab01580946480a3043b81810c00114080001 0x1a3c81a02481b02881a02482835e82635a82535682335240b34e000b4a000b4631234282125e82025280024a7fc2464242363a02357d313d81f13a00193900193881e13681d13581c1340019317d912d7d01253a103d35b03a00083981903643f03543e03400083154802e55802d39c02535b02281223481612481624c68824081735c68a3503a02545542440019288151247fe02430345c39e35c42424c8112407f905c81224c68a35881135442325c54703c53902c00082080925431b234000a4433c35080934031b25080815c00195000085041002400082080f45e80e45280d35e80c3527ff34a7fb34680b25e80a25a80725680625231224e000a4a000a4640b24230323e68a23d7d813d7cf1357d512d00192980512500192155703d39b0352ff02d00082939f02500082100082080335c001938802134000838541034000a34 13 8191 6 63 11 2047 24 16777215
def cc_2_65 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a714211ba8722e41c0b715f0bc1692c1580b0158a1a420804f89782e03e0780f012c204400530a00c818003 0x42a25c83f15c00195044a34082213c83d04c42c45c84045883e45482345082124c80d24000085883c054481034000838000b4083a25c68e25883925480a25083824c83724454502c00082033c340000830000b4844f35883546c82646842746483446083336c83236083116c00196083006c00086031b24041014082035c80c35082e25c68b25882d25480625000082882c02431035c81725842425400193882a13400083854103454902c33c34c000b4400193882713400083844f03442a25c00193882413444a03442a2448220440c213400183881b034 11 2047 4 15 11 2047 24 16777215
def cc_2_66 : Nat → List (Nat × Nat) := unpackCursorV4 0xa40a408ad8628418408408028008007c27a17a07817236a46626415c45825615414c44c04c04c04254203c301e000000 0x86456c86256485146c86146486035c85f23885e23400193885d13479806477904c0008387aa034000b54852054000b4485935c85825085635c85505c000b48852054000b5c79505400083084d23484a13479405484303479305484703879104484d24c84912479005484602878f05400183878e04478d04484a24c84912478c05484502884723884623400193884513479d05479d35484324c000a3c85b45d85a45a85745685445585335e85135d85034e84f34d69124980e24184e23a84c23684b13a8481367c505d7be05a79a0567ae05578b05477904e73404d84403a00083900083884203600083154a02e35c02222701a0bb016 12 4095 5 31 11 2047 24 16777215
def cc_2_67 : Nat → List (Nat × Nat) := unpackCursorV4 0xa1d9e19c19c096382a8017e17e07e07e07a27a07a07624594214013a33622872612602412020ca0a10a0081061003000 0x87c45d8674557b535e88535d88434e000b4a000b4688334282323d8822398812358062317e413d0019398801350019317c705d7c005a7a50567b105573003d7c003a00083987f0367b30357a903400083154d02e35e022863354000b54000b4085225087b04c87d46887c4607b545c000c587b4454000c5085136000085887a05477a03c859344856354000b5c87425085235c87104c86b45e85145d87835a87735987335687635187534a000b49000b48873346000b4169223980f2317bf05a79f05687204a00084987004600084177a03e73503d54c02e35d02222801a0bc016868354000b5c000b5479e05402e03479d05400083886e56c86d56486c35c86b34c79c06477703c000830000b5c86835c000b588552407b546c000c687b4464000c6086945886745085336c86135086606c000860000b5486335c85505c000b5c799054000830 12 4095 5 31 11 2047 24 16777215
def cc_2_68 : Nat → List (Nat × Nat) := unpackCursorV4 0x8417e37e07e07e07457407027007006a36a06a06a06a06246206205c35c029a280261241129101100046040002000000 0xc5431b45c89615c89115089a35c42a25c89515c89015088e05c87434e858342001c5c89615c89515089125c8902500f815c88d05c000c5c88e15088d0508a045e88745d89f35e89e35d87334e86d34985734286234189d25e89c25d89b25c68e25942725589925289825189725089415e89315d89215c0019590f615588f15200195100195088c05e88b05d88935c000b4488556c88856487646c88735c000b4886b3407a40640008387aa034000b5441223831823400193802f13400083802e03433c340000830 12 4095 5 31 11 2047 24 16777215
def cc_2_69 : Nat → List (Nat × Nat) := unpackCursorV4 0xcd019a031c36380c7018c06a4eab53500c9e05380a7004e009411280248147046650c80988128125000a00140028001a6c34006800d0006280808002 0x3b535c33c3508bd15c00195000c05c000850000a408bf35e8be35a8bc3568bb35231234e41c34a3a034640b3428ba24a8b9246000a3e000a3d00193d00193900193500193100192900192155b03e00083d00083900083500083200083100083055b02e00082900082200082195145f95045b94e45794945394535f94335b93d35793835393534f93334b93034792e343001a5f001a5b001a57001a53001a4f001a4b001a47001a43001a3f001a3b001a37001a3300095f00095b00095a00095792615600095300094f91d14e00094d00094700094500094300094200093f55913e00093b00093700093300093200092f00092b00092a00092700192600092300085f90f05e00085d8ee05c00085b00085a0008578e40560008558c90540008530008520008478c804600084500083f8c003e00083b00083a0008378b803600083300083200082f00182e00082b00082a00082700182600082300082200081f00081e00081d8ac4688854607b445485b3607c335487a054000b5c000c508b214c00194049f04c54f02c000b4c14614c0019408ab45e88545d86e3598643518b53468b434542c24d8b32498b124568b2410fc14d0019498b01450019417c105a7a80568af0468ae04554e02e35f02288935402e0348ac56c8a056487746c8ab35c86b34c000b447a706477703c00083087845e87d45d86945585a4527b43568a035588334e85a34d000b4a000b468a9345000b4488434282623d8a82398a723580a2317e813d0019398a61350019317c805d7b205573203d0008397c60350008317b546c8a04588884507b036c8543508a426c8a32608a216c00196086606c000b5c000b5c89a250 15 32767 7 127 11 2047 24 16777215
def cc_2_70 : Nat → List (Nat × Nat) := unpackCursorV4 0xf407517a81d40ea0750378dbc0de06f03781bc0de0691b481a40d206513281940ca03da10b880140020010007433a019100b0001 0x8e125c8e02508df15c0019508de05c8dc2388db2340019388da1340008388d90348d535c8d43508d315c0019508d205c0008500019388cf1340008388ce0348e334f8e234b8dd3478d83438d724f8d624b8d12478d02438cd23f8cc23b8cb2378ca23300194f00194b00194700194300193f00193b00193700193300192f00192b00192700192300084f00084b00084700084300083f00083b00083700083300082f00082b00082700082300081f00081b0008170008137b545e88745a7b44568ab45285335e86b352000b4e000b4d42324d3032493a024531024100194d00194900194500194100085a7bd05672e04e00084d72e03e0008390008320008312fb02e00082200081a001816000a3430a35c33c35000c05c3062440019288c21240008288c734a8c63468c525e8c425a8c32568c125231224e30324a30224640b242000a3e000a3d00193900193100192d00192900192500192100083900083100082d000829000825000821000848 13 8191 6 63 11 2047 24 16777215
def cc_2_71 : Nat → List (Nat × Nat) := unpackCursorV4 0xd83ec03601b00d80661b301980c426203101802c0060030016865972c01504a41500a8013829c0442a2000440000000000000000 0x90235c90135090015c0019508ff05c00085056002c8fd24c8fc2440019288fb1240008288fa0240019388f81340008388f70348f404c000840000b4e000b4d55f1498f11418f004e00184290d34f90c34b90b34790634390424f90324b8fe2478f92438f623f8f523b8f32378f223300194f00194b00194700194300193f00193b00193700193300192f00192b00192700192300084f00084b00084a0008478ef04600084300083f00083d00083b00083700083500083300082f55c02e00082b00082700082300082200081f00081b000817000813000c508de05c000c54000a54000a5c000c508d43508e715c0019508d205c000c5e000c5d89e35d8843597b43558833518ed34d8e23498ec3458d83418eb25d8c42598bc2558ea2518e924d8e82498e62458e524100195d00195900195500195100194d00194900194500194100085d00085900085500085100084d000849000845000841 13 8191 6 63 11 2047 24 16777215
def cc_2_72 : Nat → List (Nat × Nat) := unpackCursorV4 0xc41504a705380961ca065012808834402008fc17e03919c0232c1800b045802c01600b005802c00a305001840030000000000000 0x182891f02492435a923356000b4e000b4d92223956823100193d00193a92113600193592013400085d00085572e04600084591e036000835747034000c5490e044000c5400084890504455f02c91835c90135091715c0019508ff05c000850000a548fd24c9152448fa024000a5c000c5033c35091215c00195000c05c56402c000b5c000c5e000c5d91c35d90c35991b3559063517b534d8843498b434588334191a25d9192599162559142518bf24d9132499112458c124100195d00195900195500195100194d00194900194500194100085d00085a0008599100560008558ef05400085100084d00084a00084900084891004600084500084100083d00083556202e00082290e04490a23890923400193890813400083890703400084890504456103c55f02c000820 13 8191 6 63 11 2047 24 16777215
def cc_2_73 : Nat → List (Nat × Nat) := unpackCursorV4 0xd83c0cbe1ba2b81b61a2a9e29a28c78c078a7807425eb5e05265014e14a24814613e43a20f60e00a20a00a0081004000 0xc5033c35000c05c94246c94146094026c001a6093f16c00096093e06c0008688bc06400086091605c8e60548fd05c91505c30604c8fa05c000a5493c35c93b35400093893a13491406c8e50648c103c0008389390340008308f805c8cf0548f705c8ce054001a489372440009489361448f606c8cd0647f70440009389341348f506c8cc0648c704c8ba04430303c00083841c0340008309321448f405c92f34093115c0009508f306c8cb06430205c0008583a00540008508c603c8b903492f45456813c0009308f206c8ca06480303402e03479903479d04479e0348f105c8f004c00084d0008450b9026000825000b40001850000c5e000c5d92435992d35192c34992b34156d25992a25192915e00195d92815c00195500195292705e00085d91004e00084d8ef04c0008450008427bd03600083592513476a03491f02400084d0008450b7026000825 12 4095 5 31 11 2047 24 16777215
def cc_2_74 : Nat → List (Nat × Nat) := unpackCursorV4 0xb1016006b815700ac055802a41d480a70532392a7a50048047e24e431c0130105c08b01150228043a2c7400d821a0224204010408060408080810002 0xb44000b4479d044000c50000b5014624c9592440b902414635c95735095e46c95d46095c4508ae36c7323687b436473036095b35c95a35495816c0019600019389561347bd034aa845faa545eaa445baa3457a9e453a8e452a8c35fa8435ea8035ba7435aa72357a66356a5d353a44352000b4f000b4e000b4da3e25fa3825ba2b257a27253a2524fa2424ba23247a22243a1f23f43d23da1d23ba0d239a0c237a002359f823364d2319f515f00195b9ef1570019539ee14f00194b9ed1470019439eb13f0fd13d00193b9db13a0019399c31389c21379ae1369a113597613400193300193197112f00192b96812700192395f05f00085b95505700085300084b91d04a00084977b04776e04600084300084177b03776e0368c803556f02f00082b3a202700082300181f00081b00181700081395314c90e05c00095895215491c06c8ed0647b505c00085889e05400085085304492c16492414c00094090c06c8e20648600448de04494f16c0009608b406c0008687b406400086091b05c8ec05490a05c8dc05490905c8db05490805c8da05490705c8d905494d34894c344001a4894b24492b16400094894a14490606c8d806486b05486c04494814c90505c000c5400095894715491a06c8e90648bf05c000858946054000850000a5c00082056d13c00093091906c8e80648c403c00083894403400083091805c3b504490105c8d405491704c8e70448ff04c8d2044 15 32767 7 127 11 2047 24 16777215
def cc_2_75 : Nat → List (Nat × Nat) := unpackCursorV4 0xd006413201900c80620b1018416f5340da00cc1640ac19504a024c125050888404009d0ca904c22210f087023411a00d0058400b 0x97f24c001a4400082897e02400081897a014001a4c9a034f99f34b99a34799934399824f99624b995247990243001a3f000a3b2372371fc23398f14f98e14b98814798714398613f98513b98313798013397d12f97c12b97b12797912396004f00084b95604700084397803f00083b97703700083372f02f00082b92002a77c02776f02600082357201f00081b3a30170008130019380d21340b50340019480d214c97524c9742489732440e02400019489721440019200008200cc04c0008400019280e112496b02c0e124096d14096a02c00082096b0300cc23400183896a0340d034c97034896f34496e34000194896c14496903c000830000b54000b44000b44962144000c50961134000c54000b5096224896124496746096645896545496436c9633647b535c73235888b354730350001938960134 13 8191 6 63 11 2047 24 16777215
def cc_2_76 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0e0e0e0b6b0a9a89a9898989898676060606060606036303030291310090100 0x99e4b8001942674ae4ce15099b0b8001141dc412000428997049328930007224c9928992248ee00d0002144c882498d6b9318d4262d2e4c52509890b8001142608104c09309840980011026081e4c0a44 8 255 3 7 10 1023 23 8388607
def cc_2_77 : Nat → List (Nat × Nat) := unpackCursorV4 0xb405a02c055c1ae05702b81485a404f0e7813c09e04f027812c46ab3501a02d006803011782b815812b055809c44818090000000 0x9bd24c997024000a509ba24c96223c9b91289b81249910249b624c3a423c97e0249b215c9b11549b014c97a0149c035e9bf3529be25e9bc25a9bb2569b7252001a4e001a4d001a4c000a3e000a3d9b512d9b41299b31259af12192103a00083977303600083177302677c02576f02410b134000b509ab25c9aa2500f705c1061340d213496d1340e112410b34810635099e25c9a405c000850000a4c0008280ff0249ad45e9ac45a9a94569a8452001b4d000b49001b45000b419a724d97424996f2459a62419a515e00195a9a315600195210114e00194d9a213e00193a23713600193297212e00192a96c12600192200184d00084900184500084100183a77203600181d000819001815000811 13 8191 6 63 11 2047 24 16777215
def cc_2_78 : Nat → List (Nat × Nat) := unpackCursorV4 0xb605b02c070d586043021030808404202101080763bb01d80ec07603b01d80d466a03501a80c4462031018802680828400104002 0x9de25c9dd2549b61249ea45e9e94529e835e9e735a9e53569e2352000b4e000b4d9e123d9e02399df2359dc23172f13600193510013400184a0008497740460008417740360018359d73409d74549d62389d52340019389d41340008389d30349cf35c9ce3509cd15c0019509cc05c0008500019389c91340008389c80349da34f9d934b9d83479d23439d124f9d024b9cb2479ca2439c723f9c623b9c52379c423300194f00194b00194700194300193f00193b00193700093300192f00192b00192700192300184f00084b00184700084300183f00083b00183700083300182f00082b00182700082300181f00081b001817000813001b5c10113c0019380019307720349c1244771024000a34770034 13 8191 6 63 11 2047 24 16777215
def cc_2_79 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4540a804b5907189d63826e2c5980af15c2acd491fa2f050c910b7160248480811001883006004800800000 0x9fc2549ff24c9de1389b213465a2389fc2349dd1389b113453b03400193800193453a03400093897a0346593489fe3449fd26c9fb26457525c3a124c9dc1489af1440019289fa1245390449f902400193810b1340019589ad35c9f73589f63541043500019389a513499e134000b440019400019381061340ba0340f72549a40249f446c9f34609f236c10a3689a93649f13600019389a31349f006c000860001b4c000b48000b44001b400019489a21440008389ec034001b5c001938237134000a380ff034001b5c001b4c00194810114472f1340b60449ec0349e6454000b449ba134000b509e63409e42389e32349bd1349d30349b01349c8034 11 2047 4 15 11 2047 24 16777215
def cc_2_80 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa29e69e09e09c19c09c09829809619419219019008848808614fc445440440440386361360360322301300300018000 0x9ff234a16034a1e34c6593404472449e01489b4144775044328234a19350a1805ca16034000a34328248000a4c33d35ca1115c001950000850000820a1c45ea1b452a1a35aa17356a1534ea14342a1325ea1225aa10256a0f252000a4e40c24a311246000a422ff23e65923d97412d001929a0e12500192192204a77504657703d3a803530302d0008293a902500082132335c44823c9fe2309df1389b313433d35c000b50a0915c00195042805c00085044c23444c350a05250000a4ca0b45ea0a45aa08456a0745240c34d000b49311345000b41a0625aa0425644824e3a124da0323ea02232a0114d00194996f14500194142004d0008493a004500084157602d3a6025 12 4095 5 31 11 2047 24 16777215
def cc_2_81 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc8da1da0da0d24d20beaba2ae6a64a609e49e09a29819809429408a56b06a06626605a65623ec3833231ea1a2124009 0xa4336ca42364a0b35ca40358a3f3544493509d113898f134000b44328238001938a3b134481034a1a348a06344a3d25ca3c254a3a24ca12248a392446652409d014898e1449cf13898b134a3245c000b44a19248a052449ce14898a14433d34c98d14c00194000084030035444c234001938a34134a32350a2d05c30045098d25ca2f254428254a2d24ca181289cc028989024a3746ca36460a3536c44e368a08364a33360a3135ca30354a17238a04234a2e16c0019609cb138988134a2c06c000860001938a2a134a2924ca0f248a2824465d2409ca148987144001a38001a342ff34c000b48000b443a1340a15248a032449c714897d144001938a26134000838a2003474d2449c614897c14474f35c9c513897b134a14348a023443a124c000a48000a442ff2409c41489791440008289f9024001a38001a34000a38a161389c803897e0343aa35c2ff34ca1e2484482449e11489b5144001938a21134a20034 12 4095 5 31 11 2047 24 16777215
def cc_2_82 : Nat → List (Nat × Nat) := unpackCursorV4 0x86470b6c26635e45e05e05e05e05265205205205204a44a04a04a0405400400400400400400365097061060060003000 0xa5f354000a389d3038991034a5c46ca6446496635c73234ca63238a612349e21489b7144001938a60134a5e034000b54a57234000b44a56234a4f13444c234a52138a4e134a49034a5725ca5624c32823ca51128a4d124a48024a52238a51234106134a47034a4f24c001a3ca4e128a4d124a46024000a3ca49128a48124a47028a4602473335ea5c35d74334ea5b34d44923da5a23aa59239a58238a55236a54235a5323465d23110413da5013a001939001938a4c136a4b135a4a134001931a450367b30357a903430145430135c001938a41134 12 4095 5 31 11 2047 24 16777215
def cc_2_83 : Nat → List (Nat × Nat) := unpackCursorV4 0xb21b01b00b00ae1aa2aa0a62a60a227767416296016005e15c15c05a15a056256054154017f1601030c20c0044002000 0xb44000b4410b134001a3ca7602492503a778036000a3ca76024a7f45ea7e452731356a7135573c34ea7d34d44e23da7c239a7b23566523110a13da7a13a001939001938a79136a78135a7713400193192404a777046a750367c60359e614873546c000c60a7345073336ca71358a643509e51389bb134776034000b5c000b5c000b5ca6d35ca6b234a5f034300254a7145e73245da6f35e73e35d000b5973d355a70352000b51000b50a6f34ea6e349a6c342a6a341a6925da12259a08255a68251a4224da30245a6715d0019599a915500195188b05d0008597b405500085196304d95a04592303a776036a6535ca62234a5f0349e41389b9134a5735ca623549e31389b8134001a38001a34 12 4095 5 31 11 2047 24 16777215
def cc_2_84 : Nat → List (Nat × Nat) := unpackCursorV4 0xcd1cc0c06c00be1be0b83b61b60b60b03b00b00aa3aa0a8173b7206286206205e25c15c05255202382011a316202a001 0xa9d56caa2564a8946ca6a46473234c000b48000b44730340aa1238aa02349d2148990144001938a9f134779054000838a5e034a9b238a99234001938a96134000838a90034a9b344a99244a95124a93028001b44a96244a95124a92028000b44a93234a92134a90244a8d45da7e45aa6c456a7345573535ea9d35da7e34d000b4a000b46a9c345000b44a1b24966a241a9a23aa982369e914a9bf146a9713aa9413696705d95c05577904686b045a9103a000839a8f036000831a8d46073545c000c50a83368a5c3607313549e81389be134000b54a8a23430125c33d34ca8714c00194049f04c00084073045ea5c45da8b359a8935173e34d000b4973d345000b41a4325da31255a0b24da88249a86245a0f2419ad14d001949a8514500194196405d95b0557b504d0008498ae045000841a65354001a38001a34778034000a38997034a8346ca7146495d35c73034c9e71489bc144001938a82134777044a81034a6d344 12 4095 5 31 11 2047 24 16777215
def cc_2_85 : Nat → List (Nat × Nat) := unpackCursorV4 0xc23584030015f81bf017e02e82dd00ba0172067cd4f809b093602680cc81980330026004b81783e5b2ca02940027023238385848508020c080820002 0x7b545e88445a73d4568ab452ac435eac3352000b4e000b4dac124dab7249ab0245ac024100194d00194900194500194100085aabf05600084d00084900084500084100083900083157c02e000822000a34000828000a34000a38001938ab913400083800803430125cabd35eabc352abb34aaba34630c25e45725a33b256305252ab824eab724aab6246ab5242000a3e000a3d00193900193100192d00192900192500192100083900083100082d000829000825000821001938ab3134000838008034000840000a34000a48000a403b635e45735a33b356484352ab234eab134aab0346aaf342aae25eaad252aac24aaab246000a3e000a3d00193d00193900193500193100192900192157b03e00083d00083900083500083200083100083057b02e000829000822000821af645faf445baf2457aed453aeb35fae935bae3357ae1353add34fadb34bad8347ad4343001a5f001a5b001a57001a53001a4f001a4b001a47001a43001a3f001a3b001a37001a3300095f00095d00095b00095a000957ace15600095500094f00094b00094700094300093f57813e00093b00093700093300093200092f00092b00092700092300085faca05e00085d00084fac504e00084b00084a000847abe04600084300084200083fab403e00083b00083a000837aaa03600083300083200082f00182e00082b00082a00082700182600082300082200081f00081e00081da9d4607673549da13899813477a0449c113473445ea9d45da7f35aa6f356aa7346aa6345a1c23966b2319ea13a9c013600084900084177a036853035a8b46ca6e46473435c73034c000b48000b447323409d9148996144000838a8103473546caa245076c36c9d81389951349d71489d6138993134a8a35ca6b3549d5138992134001a38001a34 15 32767 7 127 11 2047 24 16777215
def cc_2_86 : Nat → List (Nat × Nat) := unpackCursorV4 0xca1ba8ba0ae6ae0ae09e89c19c09c09069008e18e08a28a070d7006e16c13d83c03a13a03a00b8081061060003000000 0x8034001a48ae0244000948adf144ab204c000848ade044000840abb04caac044ab703c000838adc034000830ada15c000950ad905c000858ab0054000850aba03caab034301054ad736cad6364ab503c000838ad5034000830ad105cad105c001850000c5e000c5d57f259ad3251ad215e001952ad005e00085dacf05cacb04e00084d00083aabf036000b54000b5c000c5e000c5dacd359acc3517b534d7433498b43457303413b624d34624948b24530524100194d00194900194500194100085a000859acb056000851acb0460008452fc02e000822000b44ac945eac845273335e88435a73d356730352000b4e000b4dab223dac7239ac6235ab523100193d00193900193500193100085d00085500084900084100083d000839000835000831000b48000838001938ac2134008034 12 4095 5 31 11 2047 24 16777215
def cc_2_87 : Nat → List (Nat × Nat) := unpackCursorV4 0x98032e065c04b0195030c3cd689a012c105800a81150029025200a401480290038347000a081302200c4000800100020003c08407080000200000000 0xa44000b50000b5c000b5c000c5e000c5d000b5e000b5d000b5c000b4e000b4daff249afe2417a823dafd235596159afc151afb05eafa052000c5f000c5e000c5dc2a35fc2535dc2235ba74359c1e35788a355c1a353c15351c1334fc0f34bc08349c04347bfe343be6341be525fbe125dbde25b6de259bda25745f255bd6253bd1251bcf24fbcb24bbc1247bbf243bb323fba923bba2237b95233b9415fb8515eb8015db5615c00195b001959b5515710d155001953b3f152001951b25150b2414f00194bb21147001943b1813f00193bb10137001933b0b12f00192bb02127001923b0005faf905eaca05db0004faf904e00084b000849000843ace04200084195503f00083b92603a7ac03777d03600083358102f00082b3ac02700082300181f00081b0018170008137a604c000958af71547b505c000858733054000850ac904cac4044acd06caf5044af306caf1348af0344001a48aef244000948aee144acc06cac805cac305473004c0008488ab044000840000958aec1543b605c00085830c054000850abd03caae03400082057f13c000930aea03400c05cae846cae7460ae626c001a60ae516c000960ae406c000938ae2134abc04caad04430503c000838484034000830 15 32767 7 127 11 2047 24 16777215
def cc_2_88 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e11c221c13820fc9bc361684cc590b11620bc93c261484901189d6364648b9161248480888e30d018003000 0xb1e238b1d2341050340f8244000828b1a024105250b1a05cb2036c10a368b1f364b1c360b1b16c001960000838b19034000c5400193810b134001930000b5cb1215cb1235010b348b1746cb164680f6464b15460b14458b13450b1116c0019600019400d615c0019500d6144b0f26c0ed268b0e264b0d260b0c16c0019600008480db0440019280ee124001920000820b0502c0ee248b07148b0402c000820b050380db25cb0405c001850b0a36cb093680d4364b08360b0616c001960b0303c000830000d6c000c5cb0116c001960000858000850 11 2047 4 15 11 2047 24 16777215
def cc_2_89 : Nat → List (Nat × Nat) := unpackCursorV4 0xa2051028033439a04c066013008a3c5022811408a04502280fc67e03f01f80ec47603b01d80e4272011a07063021608320102002 0xb3a230b39340b3c05c000850b3a04cb39454b38238b37234001938046134000838780034b3335cb32350b3115c001950b3005c000850001938b2d134000838b2c034b29458b28450b3e34fb3d34bb3b347b36343b3524fb3424bb2f247b2e243b2b23fb2a23bb27237b2623300194f00094b00194700194300193f00193b00193700193300192f00192b00192700192300184f00084b00184700084300183f00083b00183700083300182f00082b00182700082300181f00081b001817000813001c6c23f16c001960000b5c000850000c58001d6c000d68001d64000d60b2315c001950b2206c0008600019400f815c001950 13 8191 6 63 11 2047 24 16777215
def cc_2_90 : Nat → List (Nat × Nat) := unpackCursorV4 0xc806013001800c005e0ae837016552c19582ac0540aa01482a40482a3051028804011d0ce807403809c00e007003021800b82017 0xb6024cb5f244000828b5e024000818b5a014001b5c000830001b4f000b4b20e34723f343b7f24fb7d24bb7c247b78243b7723fb7523bb74237b70233b6f14fb6e14bb69147b68143b6613fb6313bb62137b61133b5d12fb5c12bb5b127b59123b0104f00084bb40047000843b5803f00083bb5703700083395802f00082b92802a7ad02778102600082358401f00081b3ad017000813001d6c001c6cb4016c11015c001950b2206c000c54b53134b4b340b4a340b5125cb50250b4f15cb3c05c780034000b5cb4b240b3a04cb4a45477f044000838b47124b4535cb44350b4315cb3005c001b5c000c5e000c5db5435db52359b4e355b4d351b4c349b49341b4825db46259b42255b41251b4015e00195d10f15cafa05e00185dafa04e00084900184200084100183a77e036 13 8191 6 63 11 2047 24 16777215
def cc_2_91 : Nat → List (Nat × Nat) := unpackCursorV4 0xe8dad8d8d8d8a792908280808080646060606060603630291310090100000000 0x428b7e0496f6930007225bd128b79248f040d0002143c4824b126b8001d50002145bb024b732516e4490002145b8824b6d6b8003d42db12e5b5a50b6a0b8001142d941c5b21480008716ce0d2d941a5b224c 8 255 3 7 10 1023 23 8388607
def cc_2_92 : Nat → List (Nat × Nat) := unpackCursorV4 0xe006f07781bc0de06a17483a40cc1d936a89483a015002801343941c9063851c08c0c6023010848402b5d484a014c125040c8001 0x31b2343b4350b9b34031b250b9a15c001950410024b97340410150b5a05cba146cba0460b9f450b9e36cb9d360b9c26c665268b99264b98260b5916cb26160000828b96024001c6c001968110164001960000b54000830788024b4f244b7e024b5335cb9115cb90150787034000828789024000a5c786034000828b43144b4735cb8925cb88250b6a05c000c5e000c5d001b5e001b5d001b5cb9325db92259b8f255b8e251b8d249b8c241b8b15db8a159b87155b86151afb05eb0105dafb04e000849ad204200084192902a78502610b1340008380f815cb071340ee1240d615c001c5e000c5a000c56001c52b1734db84349b83345b1c341b0a24db82249b81245b0d24123f15e00195ab23156001952110146001945b1b13e00193ab11136001932b0c12e00192ab0612600192200184d00084900184500084100183a78403600181d000819001815000811783024 13 8191 6 63 11 2047 24 16777215
def cc_2_93 : Nat → List (Nat × Nat) := unpackCursorV4 0xf4fd0e8fa0d9351d0740c8b20b922c8461084210841e3745d07051b40500388e0308b10e03008402 0xb6014c00194000084042a25cbbd15c001950001938bbb13400083844a03442a244bb5034b6025cbb725044a250bb5150b5e05cb2c050bbe36c44e368bbc364bba360bb926cbb8260b5d16cb2b160001938bb6134000838bb40343b52443b535cbae15c001950000a54000c50bb246cbb1460bb0450baf26c68e268bad264bac260bab25cbaa254b5c16cb2a160000c54001938ba7134000b5cb29150b28150ba846cba6468427464ba5460ba4458ba3450b5b16cb271603b4244b9b254b97024 10 1023 4 15 11 2047 24 16777215
def cc_2_94 : Nat → List (Nat × Nat) := unpackCursorV4 0xdaad62ce4ca2b4bb40b40ae3a26a209c39a198161c6005a35a058156142a3e23643603223202e22a22a022406e060003 0xbe036c6e43603b3264586254b8a16cb46160001928bdf12459606cbcc024b8915cb4515047125cbd9250b8815cb44150001c58001c5030b56c3b146cbdd36cbdc36047025cbd7250bdb16c001960b8715cb42150bc206cbd9350bd825cbc305c6e4368bd736446f26cb8616cb41160afc06c001938bd513400083831b240000820bcd35abc5356bb834eb9d34233e25e000a5a000a56456252bd424ebac24abd3246b9824230b23e6e423db0d12d001929bd2125001921afc05ead305292a04a78a04658903d3ae03530502d0008293b2025000821bd046cb6f16cb35160000a34000950bce36cbcd360000a6c30b2683b3264000a60b6e16cb34160000828bcc024b6c15cb33150bc825cbc6250b6b15cb32150000b5cbc8250bc6350bc305c001c58001c50000c58bc3140b6a04cb3004030b56c000d683b3564000d60bca36cbc9360bc725cbc5250bc416c001960b6915cb2f150bc206c000860bc026cb6816cb2e160 12 4095 5 31 11 2047 24 16777215
def cc_2_95 : Nat → List (Nat × Nat) := unpackCursorV4 0xc6fc41c02c00be1bc1b44ae3a83a61a60a41a029e19649229018a38a08a08a08058007a343c385380361360078041002 0xa7e468857464bf3458c03454c0236cc01238c00234b7816cb36160001938bff134afe05c79a0440008387ab034000b54000b44bf4044b4b140b3a030bfb35cbfa250b4a140bf905c000b48000840797034bf1234796044be8034000b5cbf4044793044bec038792034bf125cbee124790044beb02878f04400183878d034bee12478c044bea028bec238beb234001938bea13479d04479d344be825c000a3cbfd45dbfc45abf8456862455bf735ebf635dbf534ebf334dbb0249b9f241bf223abf0236b8c15eb49152bef13abed136afe05eacc05d95c04d92b04a7980467ae04578b044be903a000839000838be703600083133a46cbe0268470264b8b16cb4816042a25c45645e000c5a000c5633e452ba834dbe4349be3345bba341bce25abc72564702463b3245bb923eb9e232b0a14d001949be21450019413b604d00084948704500084158a02d3af025bd824400195c001950 12 4095 5 31 11 2047 24 16777215
def cc_2_96 : Nat → List (Nat × Nat) := unpackCursorV4 0x8064002000fc2735b981c82e407202af5486929480a38510670c3709b04d8068234019847aa3a11c08c8c3581620628208084002 0x73256c7b246c89f35cc1b350bf8340c2126cc20260c1f16c001960b8f15cb4e150c0506cc1d35cc1c250a7d468c1b464c0c45889e36c000b58c0b350b8e16cb4d1607a20440008387ab0343b4340c1145ac0645673e35e000b5a000b5688335273234ea7d34dbb1249ba0241bba23dc19239c18235b98231b1c13d001939c1713500193195d04d92d04a7a10467af04573003d92d03a000839c160367b30357a9034000831000b447a004402e034c1446cc0b45ca7f368873364b7f16cb3e1607a804c00084079f034859344000b44bf4340000a50b7e05cc1246cc11460bf3450000b6c7323687b4364000b60b7d16cb3d160aff05c000838c10034bfb34486335479d044000838bf424cc0e45ec0d45d86d455c0c452000b5e8e235d000b5c86d355000b52c0b34ebf334db8d15eb4c152aff05eacd05d92c04a79c046c0a03a000839c09036000831000b5ca6d35c000c58bf9230b3c04073256c000d687b4564000d60bf546cc0735cc06350c03340b7c15cb3b150c0506c000860b39140bf905c000b48b7b14c00194000084079b034b7a15cb38150b7915cb37150b7b25c046250 13 8191 5 31 11 2047 24 16777215
def cc_2_97 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc01a8a34c0e882d003a0034006800cc099802c0e5800ac095802b005600ac01540a48c21cf38167000e00198533002c74540898209140e080828002 0x87534f8a934bc50347c4b343c4a24fc4924bc45247c44243c4123fc4023bc3f237c3e23300194f00194b00194700194300193f00193b00193700193300192f00192b00192700192300084f00084b00084700084300083f00083b00083700083300082f00082b00082700082300081f00081b000817000813000a34001950000850008034300254001928c37124000828c3c35ac3b35633e25e30b25a308256456252c3a24ec3924ac38246c36242000a3e000a3d00193900193100192d001929001925001921c3505e00085200084a7b704600083900083100082d000829000825000821001938c33134000838008034000a5000195033e35e45c35a3b3356456352c3234ec3134ac30346c2f342c2e25ac2d256000a3e000a3d00193d00193900193500193100192900192100083d000839000835000831000829000821ca945fca745bca5457ca0453c9f35fc9d35bc96357c95353c9134fc8f34bc8d347c88343001a5f001a5b001a57001a53001a4f001a4b001a47001a43001a3f001a3b001a37001a3300095fc8515e00095d00095700095500095300095200094f00094b00094a0009477b614600094300093f00093b00093700093300092f00092b000927000923000857c8405600085500084fc7704e00084dc6004c00084b00084a000847c55046000845c3d04400084300084200083fc3403e00083b00083a000837c2c03600083300083200082f00182e00082b00082a00082700182600082300082200081f00081e00081d73c46cc0b45c000c54c2436889f364c0e358b9316cb541607a804c0008407a30343b534cc2814c00194049f04c00084088345ebfd45d000c5a000c568e3455000c5473e452c1235ac0d359c07356bfd35189f3467b4345ba824dc29249c27245bac241bb2239ba1231b1714d001949c261450019417b504d0008498ae04500084195e03d7b0035c1d344001a5c001a50c2446ca7d460bfc4507b436495a354b9216cb52160001938c23134c10034b9114cb5114089a35cc1c350bfa340b9015cb50150001c58001c50 15 32767 7 127 11 2047 24 16777215
def cc_2_98 : Nat → List (Nat × Nat) := unpackCursorV4 0x8614301f0af417a03911c02dc16e01588a805402a0150080a40020010008002861400a0050028014004182001000800010000000 0xb50c5105c000b44001938c5d134000838008034000a44001938c5a134000838c42034000a4c000b4073e45e88745a7b445688345287535ec5f35ac5e356c4b352000b4e000b4dc5c24dc39249c30245c5b241c5923dc58239c57235c5623100194d00194900194500194100193d00193900193500193100084d00084900084500084100083d000839000835000831c5425cc53250c5215c001950c5105cc4f238c4e234001938c4d134000838c4c03430a35cc48350c4715c001950c4605c000850001938c43134000838c42034 13 8191 6 63 11 2047 24 16777215
def cc_2_99 : Nat → List (Nat × Nat) := unpackCursorV4 0x83020c07f11f817d05e4475111ee47011c04701103440110044011004400f863e00f803e00e843a00e803a00e803a00e803418b8600b8000 0xc6625cc7d254000a44c63024000a4c000b40001a4c7b90340008287bb024001a3e000a3200082a7bb026c7645ec8345ac82456a9c45273e35e73235a731356883352000b4e000b4dc8024dc7f249c7e245c7c241c3223dc7b239c7a235c3623100194d00194900194500194100193d00193a001939001938c79136001935c7813400193100085d00085500084d00084a0008497ba0460008457b804400084100083d00083a0008390008387ba036000835000831001938c75134c74034c7035c309350c6f15c001950c6e05c000850001938c6b134000838c6a034c6625cc65254001928c64124000828c63024001a3e001a3d00084d00084500082a7b9026c7634fc7334ba70347a9c343c7224fc7124bc6d247c6c243c6923fc6823bc67237c6223300194f00194b00194700194300193f00193b00193a001937c6113600193300192f00192b00192700192300084f00084d00084b00084700084500084300083f00083b00083a0008377b803600083300082f00082b00082700082300081f00081b000817000813 14 16383 6 63 11 2047 24 16777215
def cc_2_100 : Nat → List (Nat × Nat) := unpackCursorV4 0x800bb29d80e827403909c04dc26072e8d6c4b2257126a93028c64509f98f827823b09d04c1460030011b41f80a2050028000a000 0x58002c000938c9e134c7105cc49054c3c04cc2e04430b03c00083845c03400083030a04cc9c04430904cc9a044c6f03cc47034c6e03cc46034c9b46cc99460c9826c001a60c9716c00096030806c0008683b3064000860c6d04cc45044c3b03cc2d034c6c05cc44054bd0034c8104cc5a044c6a04cc42044000b44008034001a48c94244000948c93144c8005cc59054c3204c000848c92044000840000a4cc7f05cc58054c3903c000838c90034000830000b40c8e05c000858c30054000850c7e04cc57044c6604c30005cc7d04cc6304c000a44c8c36cc8b364000938c8a134c7c05cc56054c3603c000838c89034000830000c5e000c5d7c134dc87345acb056000855c86046000845acf04400083d000835c3502e000822000c5e000c5d89e35d7323597b435573c351bf5349c0b34146f25d30b2593b325533a251b4015e00195d10f15c001959001955001952001951001950acb05e00085dacb04e00084900084200084100083a7bd036000b44c74034000b44001938c81134000838c6a034 13 8191 5 31 11 2047 24 16777215
def cc_2_101 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4194606880d081a10140066044b819407280250048048f031a0a2c145808b011602182be0a2f9a5218a008f891e022c20501090210041c080c58003 0xccd468ccc4600fc45cccb458cc8454cc5450cc4358cc2354001958cc1154cbf04c000840001a34001950001a480c415ccbd358cbc354cbb25ccba258cb92540e82500c315c0019500008200c415c0d505c000850cb524ccb4244001a340e9124caf03c001a50cae02c0e9250cad02c0d5244caf148cae144001848cad0440da35ccb7358cb6354cb3350cb2258cb1254001958cb0154cac03c000830000c5f000c5e000c5dd6835fd6735bd64359d63357d5e353d54351d5234f8ad34dd4f34bd47349d45347d3b345d31343a44341d3025fd2f25bd2b257d2a253d2824f48624dd2624bd1f249d1d247d11245d082436a4241cfc23fcf323bce5237cdf233cde15f00195bcdd157001953cdb14f11514d00194b001949cda147cd4145001943001941cce13f00193bcbe137001933cb812f00192bcab12700192300085bc8505a000859b00057af9056000853000851b00047af9046c8404595f03f00083b7c20370008335a702f58b02e00082b3b702700082336002200181f00081b0018170008137c115c0009507bf144c02054c7604c875044c7404c000948ca8144bf5064c8305cc5f05473204c000848887044000840c51034ca616c00096073106c0008687b4064000860c8204cc5e044a9b04cc4f044a9904cc4e044a9604cc4d044a9004cc4c044ca4348ca3344001a48ca22447be154000948ca1144c0b064a9c05cc4b054c14044bc0054c7204cc4a044 15 32767 7 127 11 2047 24 16777215
def cc_2_102 : Nat → List (Nat × Nat) := unpackCursorV4 0x8688418027657037006a36a068164231a2e12e02c12c02c02062001c21c01c01c01441401400c40c00c0082042040002 0x1c5c000c58000c54001c50001958cd5154000848cdc044001c6c000b48117044001c6c001c5c001958118154cdc044001c6c11814c0019401061340008380ba0340e9124000b5c117034001c5d000c59001c55000c51cd935dcd0359cc8355cd8351cd725dcba259cb6255cd625111815e00195dcd514e00194200193acc113600192acb012600185d00085900185500085100181d001815001b44001b48cd3458cd2454cd135ccd0358ccf354104350cc3454000b54000c50cca25ccc92500f705c001b44cc7238cc6234106134001b50cc3340106350cc003c0f7344cc0044 12 4095 5 31 11 2047 24 16777215
def cc_2_103 : Nat → List (Nat × Nat) := unpackCursorV4 0xe8382baae0b46d0b06c0ac6a1a82198420180200711c0611805c570549504c87c184601806014405 0xcfe34444f248d07458d06454d0535cd03358d02354449350001938cff134000838cfd034328234000c54328248000a5ccfb460cfa358cf9354cf826ccf7264cf625ccf5258cf425468b250000b54000c50cef15c00195042805c30634444c234001938ced13430635044c350ce703c428344ce7144cf2468cf146042c45ccf0458cee454cec450ceb358cea354ce9258ce8254ce604c000840ce1254ce1340ce4460ce325cce2258ce025465d250 10 1023 4 15 11 2047 24 16777215
def cc_2_104 : Nat → List (Nat × Nat) := unpackCursorV4 0xae04f227813819814c0248724092045122811018219d90e806833401a00c046002c1150461228210107043800c40408200100002 0x34646c48c24cd0f240d1e16c00196059506c0008605a102c44c234000b5c489034001c5cd1405c59d01c0c415cd1305c00185059c02c0019402fd140d1405cd1305045745d000c5933b455000c51d1c35dd03359cee355d1b35148c25e3b625dd1a24ed19242cf923ace8236d1815ed1715dd1615c001959cb6155d15152001951001950cbc12dcb1125d1205e46105d46005c0008593b30553620520008515a002e5ae02d59b02c3b8025362022d1025cd0d234d0b1246b2248d0d2446ab248d0b2440009486b1358d0f3545ad26c3b625cd0e24cd0c244001928d0a124d09024307344d01144d00134cfe034307348001938d0413400083844f034000858d01348d00344 13 8191 6 63 11 2047 24 16777215
def cc_2_105 : Nat → List (Nat × Nat) := unpackCursorV4 0x8005fc17f017235c0160458016005609580540950052092494120f833e00f803e00dc72f20b4228149c1211884020048001b146c01a0401a 0x858306244d4345e88445d000c5973d45590b452000c51000c508b535e7b535dd4434ed43349d40342d3f341d3e25dcf5259cee255d3d251d0623dcea235d3c15d001959cc8155001951cd213dcc213588b05d0008597b4055000851c8704aafd04696503d7c30355a302e363022d3a35cd37234d35134d33034a56348d37344a4f348d35344d33344000a48a5b458d3945496436c7b535cd38238d36234001938d34134d3203430545c000c58000c543b6450d25258d1a254000848d29044ae425459602c000820aea46cd2e36cd2d360d2c16c00196059506c000860d24358d193543b625c000a58000a54305250000828d09024000b484891443bb46c30545cd2725848c254d29044d10244d2735c6b135048b2545a203c59602c000820000a34328238001938d23134000838481034000820d2535ed24352cfa34ace9346000a5e45725a33b256000a52d2224ecf524ad21246ce224230523e6b123dcbd13dcb2135cba12d001929d201250019215af03d3b903530b02d0008293ba025000821 14 16383 6 63 11 2047 24 16777215
def cc_2_106 : Nat → List (Nat × Nat) := unpackCursorV4 0xbcfbc0ba1b43b21b20ae2ae0aa2a8173b7016466406215665605605605034e14e04e01ba1a00c70a1081080080023001 0xd5d468d62464d4b458d404547b535c000b58000b54730350d61238d60234001938d5f134afe064000838d3203490a354909254d59124d57028001b54908254d59124000b54d5723490725486445dd5145ad46456d3f45586435d000b5a000b56906355000b54acd34ed5d34dcfb249ce4241d5c23ad5b236d5a13ad58136afe056c0b05596704d7c5045d5603a000839d550360008315a402e364022000b487c746c73045cd503588b53547a8054d53044d3a344d51460d5045ca5b450acd368000b608b4354000b44d4d234d4c13430724cd4e45ed4b452000b5e88435a73d356000b5273034ea5b34dd0724dceb245d0323dd4a239d49235ce2231cd314dcc4145cd013d001939d4813500193196604d7c404573203d0008397c6035000831acd56c000d6074346cd463508b534cd39340afd044000b5c000b5cd42234d41134d3303486835c 12 4095 5 31 11 2047 24 16777215
def cc_2_107 : Nat → List (Nat × Nat) := unpackCursorV4 0xb3096602b82d700ad035a02b00d60092352402480488191011c0e38047008e011a06300c50270343f445848983130026001c60203040008000810002 0xd80250001950d7f05c000850001b4431823402f134000838d7d034001b50000a4cd8245ed8145ad7e456d7c452d7b35ad7a356001b4e001b4d31224dd70249311245d79241d78239d7723100194d00194900194500194100193900193100184d00084900184500084100183d00183500d15c0091340008380b503400d14400914c00093c0c003cd7525ed7425ad73256d72252d7124ed7024ad6f246d6e242001a3e001a3dd6d15e00195200194ad6c14600193a001939d6b136001931d6b12600192500182d00082900182500082100181d001815df145fdee45bde9457de3453de135fddf35bdd9357dd7353dd334fdd134bdcf347dcd343001a5fdc725e001a5b001a57001a53001a52001a4f001a4b001a4a001a47dc0246001a43001a3f001a3d001a3b001a3a001a37da4236001a3500195fd9c15e00195b00195a001957d9015600195300195200194fd8314e00194b00194a001947d7614600194300194200193fd6a13e00193d00192f00192e00192d00185f00185b00185700185300184f00184b00184700184300183f00183d00183b00183700183500183300182f00182d00182b00182700182500182300181f00181d00181b000819001817001815001813000811acc46c73045c000c58000c547b5450d4e358d44354000848d53044d5d460af3354aff06486e45dd43455d66356d65355acc34ed5d34daff056bf50550008390008315a602e365022acd56caf546cd62350d4d348d42344d4c348d41344 15 32767 7 127 11 2047 24 16777215
def cc_2_108 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc0ee02a35500a804f167813819c04d066813019804b05542a4152028053829c04e0270108c840400a000f8201f0000000000000 0xa54001c5e001c5dda335dda2355d8234dda1349da0345d88341d9f259d9e25133e24dd9d24933b245d7224100195900195100194d00194900194500194100185d00185500184d000849001845000841001b5431823402f134000838d9a034001c50000a5c001b5cd92350001c5e001c5dd9b35dd8c359d7e355d99351d9834dd9734533e25dd7425933b255d96251d95249d94241d9315e00195d001959001955001952001951001950d9314e00194900194200194100193ad9113600185d00085900185500085100184d001845001b44001b48001938d8a23831823400193802f134000838d89034000a44001a4cd8f45ad8e456d8d35ed8c35ad8b356d88352001b4e001b4dd87249d8624131223dd85239311235d6e23100194a001949d8414600194100193d00193a001939001938d8413600193500193100184d00184500183d000839001835000831 13 8191 6 63 11 2047 24 16777215
def cc_2_109 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1e8bc0f61ec1d83b0703dc3b0750e24c0368ec0d42a8150281500a0130a50ca0902d282c02104000400000 0xdbf144dbe044001a34001a34dba450db914cdb804cdab03cdaa02c001940db5350001a50db405cda902c001928001a38db2034da802cda703cdad03c00183000193cdad03cdaa240001940001928001820dab14ada9146da813eda713200192e00192200082ada60260c001e00181ddbd35edbc352dbb34adb7346db625adb3256db124edb0242001a3e001a3ddaf13e00193ddae13cd6b12e00192ddac03e00183dda503c00183500183200182d001825000819000811001c54001b5c 11 2047 5 31 11 2047 24 16777215
def cc_2_110 : Nat → List (Nat × Nat) := unpackCursorV4 0xba0b81b80b61b41a48a409489409219018468407487216c36c05a95a05815615415403123003002e12a2281280014000 0xdb523400d15cdb4124dde46cddd460ddc26c001a60db3234ddb16cdda06c001860001a38dd8234d9e16cd94164d7213c001938d96134001930009134db2124001a48dd6244db1234dd5144001848dd4044001a38dd2234d8715cd78154d7013c001938d85134001930001948001a58db7254dd015cdb0244001a38dce234d8615cd77154d6e13c001938d79134001930dcc044dcb25c00d15c001c5e001c5ddc634ddca345dbd24ddc924500195ad93156dc8146001945d6d12e00192d00184d00184500182d001825000819000811dc502cdc4234d92134009134dc645edc3452001b4e001b4ddc224ddb724500195ad91156dc114e00194dd8413e001932d6c12e00192d00184d00184500182d001825000819000811 12 4095 5 31 11 2047 24 16777215
def cc_2_111 : Nat → List (Nat × Nat) := unpackCursorV4 0xb9017202cc35980b3016602bc25780af015e021d41c4f37025e20bc0178027104e009809300260034306408c8019002e085c0068a0c02120c2400009 0xe0035cdff350dfe15c001950dfd05c000850001938dfa134000838df9034e0a34fe0934be08347e03343e0224fe0124bdfc247dfb243df823fdf723bdf6237df523300194f00194b00194700194300193f00193b00193700193300192f00192b00192700192300084f00084b00084700084300083f00083b00083700083300082f00082b00082700082300081f00081b000817000813f7145ff6d45bf69457f60453f5e35ff5035ef4d35bf4335af3f357f23356f1e353f17352f1534feff34eefc34bef134aeed347ecd346ec8343ebd342eb925feb725bead257eab253ea524fea324be9f247e9d243001a3f001a3e001a3de9715f00195be8d157001953e8714f00194be7d147001943e7c13fe7413ed6a13de7c12fe7412e00192b001929001923da4122001921cab05f00185bb0205700185396804f00184b7c9047001843e7303fe6403ee5a03de1f03c00183b000839e1e0370c5035001833e0b032000831df403063302f00182b3bd02700182300181f00181b22901900181700181306a011001940dc625c001a50da316cd98164d8215c001958df2154001950001a48df0244d8f15cd7b154d8c14c001948def144001940d80134ded36cdec360deb26c001a60dea16c001968d7e164001960da215cd97154d8e14cd7a144d8a13431823402f134de8348de7344001a48de6244d8814c001948de5144001940001848de4044001940dbd25c001a50de2154db6244001a38de0234d9f16cd95164d7413c001938d9d134001930 15 32767 7 127 11 2047 24 16777215
def cc_2_112 : Nat → List (Nat × Nat) := unpackCursorV4 0xa9150290d20a41482904a4941282314608c118230403800f09b18d5180300600c01803006000600000000000 0xb4c001a4c001a3c3bf14c0bf13ce0c04c0c703c001830e1d044e1a35ce19350dfe15ce1805cdfa134e15034e12458e11450e1004c00093c0c003c000a3c00193c0c003ce1c35ee1b35ae17356e16352e1434ee1334ae0f346e0e342001a3e001a3de0d13e00193de0d12e001929001922001921e0c03e00183d0c603c000819000811e07238e06234001938e05134000838e04034 11 2047 5 31 11 2047 24 16777215
def cc_2_113 : Nat → List (Nat × Nat) := unpackCursorV4 0xa80520a883440a00d002801247920490248110588044021050418204101f84fc07e03c0de00f00721b901c80dc2681b20970802e 0x1891c7c1136ac106d5010e3b6b9c74d438e52e000e50e380b80031436a408000e38e354680030e38d01a6d4010e3109800310369c10717148e2d289c565738a8a8000c10e28271c4e4d00060871294ce242800034b000610031014001a580030800021503602600183c003077965a7f2c34be5768fca2d0f94127f2724be4b48fc8e90f9191ff2223be4146fc7e8cf8f4a7f1e14be3728fc6c50f8cc9ff1913be3026fc5e4cc00697800d2b28024e4f248f8b027800c4be2908e00310f8981f800c3be2306e0030cf88817800c2b06e054bc209d6c813000c23e2103fc400780060d800c19e0c02e00304f69409000c11 13 8191 6 63 10 1023 23 8388607
def cc_2_114 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0050026092433969c00e007003801c00e007003801618b00541261130098044222011008802c61600b0030a1800c0030c102002 0xe5e458e5d4500cc04c22d018001934000818000810e6335eb0935ae60356cb3352e5f34e7d234ae5c34696e342001a3d000a39001a35000a3100193d00093a0009395b41360019350de134000931e5b12e001929001922001921cac05e00185ab0305600185296904e00184a7ca0460018420c703600183527902e00182a3be02600182200181e00181a00081922b01800181600181200081106e010e56238e55234e54138e53134001838e52034b05010001818e4f014e4d35ce4c350e4a14ce49144caf12c001924001818e480147cc12c00192452f034001818e45014e43458e424505b302496b010001818e40014 13 8191 6 63 11 2047 24 16777215
def cc_2_115 : Nat → List (Nat × Nat) := unpackCursorV4 0xc61b0ba46a40a02a00a00a00a009a377262a5c35c05c05c05255204c34c04c04c04254203a43810b7081080080023001 0xe2403ce8635cd70358e83354e82350e81348e80340e7f25ce7e250d6c13ce2303c001830001b4c001a3c001938001930e2104c00184000d144e7b044e7745000914ce7604ce7a35ee79352e7834ae75346001a3e001a3d00193e00193d00093c00192e00192de6503ee5b03de2003c0bf035e0d032000819000811000b4c001a4ce5b14c00093822a1340018480c704400184022e01806f010e18244e2d144e3e044e7035ce6f350e1d25ce2b15ce3805ce10234e27134e34034e6a458e69450e1524ce2514ce3104c000a3c00093c00183c1c402000183ce7235ee7135ae6e356e6d352e6c34ee6b34ae68346e67342001a3e001a3d000a3c00193e00193d00193ce6503ee2103de2003c06f02ae66026e6501e001819dac0120018110db044e6235ce613500d505c0d1034 12 4095 5 31 11 2047 24 16777215
def cc_2_116 : Nat → List (Nat × Nat) := unpackCursorV4 0x840f91f03d17a0f05d12fb5a4b41682855009c53825248266cc81813005c4a90ab0e61c03803406008410002 0xe9e24cdb0130e2f04cdf5040000a54e2e03c000a50e2d02ce9c368e9b360e9635ce9a358e93354d72350e99258e98254d6d13ce2c03c0018300008480db044e9535ce9435000d15c0d505c000850000a5c000a48e2b02ce2a03ce9636cd74368e93364e92360e91358e90350e8f26ce8e260001920e2903c001830000a44e2803c000a40e2702ce8c358e8b350e8634ce8a348e83344d6e340e89248e88244001920e2603c0018300091340008380d1034e85458e844500cc04c000840000a4c000a38e2502c 11 2047 4 15 11 2047 24 16777215
def cc_2_117 : Nat → List (Nat × Nat) := unpackCursorV4 0xe60b78b60b41b029ca9c09449028658608228207e27e076470352f5204c34a14814804043a320d2001a318118014200a 0xec745eec6452ea934dea1345ec525eec425aec3256ec0252e8624eebf24d40c23e001a3a001a3640b232e8b14de80145d6e12d001929e8212500192196e02d000829ebe025000821000a54000a40e3e02cebc368ebb360e9635c001b58e93354001b50001958eba154e3d03ce02030eb824cdb6130e3c04ce01040e3b03ce00030eb4358eb2350db5120e3a03cdff030eb4450000a5ceb2450eb015c000a58eb0240e3802cdfe020001a58001a50db4010eb646ceb5460e9636c001b68e93364001b60eb3358eb1350eaf16c001960db3120eae06c001860e3703cdfc030eac24ce3604cdfb040ea8144000a44ea8248000a30e3402cdfa020001a38001a30db2010eaa358ea9350e8634c001b48e83344001b40001948ea7144db1120001848ea6044e3303cdf8030ea424ce3204cdf7040000a4c000a48e3102ce8635c001b58e83354001b50ea2348ea1340ea015c001950e3003cdf6030 12 4095 5 31 11 2047 24 16777215
def cc_2_118 : Nat → List (Nat × Nat) := unpackCursorV4 0x8207c37a17a07437407407407407406a56436215a45a05a054321a2002001c21c01251201011001000e10e00e0026001 0xede450000a4ced604c009134edb450000b4ced504ced8458ed7450000b4ced614ced504c12314423001807201018603007203aed2036e7601edb8012ed0458ecf4500cc04ceeb45eeea45aee9459ee8458ee4456ee3452ee2451ee1450edf34eec934dedd24eedc24deda14eed914de7512edb7122ed404eed304ded104c0008490cb045ece04200084100084022f019070011ecc450ecb24cebf45ceca454ec924ce6704ce0e040e94244e9435041223c001a34001928ec2124000828ec1024000a44 12 4095 5 31 11 2047 24 16777215
def cc_2_119 : Nat → List (Nat × Nat) := unpackCursorV4 0xb22b20a66a41a40a40a02a009849809619609415dc5824e548330c3002a32a02432402402402401861800c6044040002 0xecb244ea8144efe45cedf454efd24ce7814ce6b04ce13040e95244efa344ef9144412248001948000848ef7044e9535c001920efb45eef8452eaa34dea2345ef625eef525aef4256ef3252e83246edf24540b23e001a3a001a3640c232e8c14de81145e7813edbb132d7012d001929e8a1250019217d202d000829ef2025000821232019074011e6a03ce12030ee0358ecc350e7713ce6903ce11030000a48001a40e7602cef0568eef560e8635cedf348eca340e7f25cea015ce7513ceee05c001850e6803ce0f030e8445c000848eec044e8435ced805ced0050e8545ce9535cee725cee615cee505c000850ee045ce8535cede25cedb15ced705cecf050e7712edba122231019073011ee0450000a4c 12 4095 5 31 11 2047 24 16777215
def cc_2_120 : Nat → List (Nat × Nat) := unpackCursorV4 0xa06a009e19c19c09a198161c5c24a94a04a04a04244204204204203a43623603033003003002c22c02c0263260260013 0xf1b46cf20464f1f24ce7914ce6d04ce16040e84244000a54e84450001920f1d459f1c451ebb35deb1355e9625ef1b25df1a24eef324af19246ec024245723e001a3a001a36456232e9b15de90155e7913edbc132d7212d001929e92125001921cb302d000829f18025000821233019075011001a38000a30efe358ebf350e83344e88244ea7144001848f16044e6c03ce14030e9434cf13134000838f12034f0f234f0e134000838f0d034000a4cf04024000a3cf06028f03024f061340d1034000a3cf04124f03024f1435ef1135af10356f0c352efd34eebf34df0b236f0a235f09136f08135f071340d003df0503a000839000838f02036f01035f00034000831 12 4095 5 31 11 2047 24 16777215
def cc_2_121 : Nat → List (Nat × Nat) := unpackCursorV4 0xd4589310620c4159ab0560ac140e80500a01196304608c11823046078af01e03c0780f01a20770c018001800 0xf3a450000a5ce9435cf3315cf2e05cf27050f3a45ce9535cf3625cf3215cf2d05cf26050000b5cf36250f2c05c000c5cf3325cf32250f2b05cf25050000c5cf2e25cf2d250f2c15cf2b05cf2735cf26350f2515c0d505cf3e45ef1f45df3d35ef3c35df3b35cf11359ee4355f39352f38351f37350f3525ef3425df3115ef3015df2f15cf2a05ef2905df2805c0008590d4055f24052000851000850f22450f2125ceb015c 11 2047 5 31 11 2047 24 16777215
def cc_2_122 : Nat → List (Nat × Nat) := unpackCursorV4 0xc2ac20c20be2bc1b82b80b61b60b60b03aa3a81a047567217206856616606606226206205855615602782221a416200b 0xf4f368f1b360e93354e98254eba154e7a13c001858f5f054e7203ce1c030000b5cf5603400d15c000b4cf550340db044000b4cf56134f5503413814c23501807801018b028f5203e078032e7b01edbe012f4e45ef1b45deeb34df5d349f5c345f0c341f5b246f5a245f59146f58145e7a12edbd1220da04df5704a000849000848f54046f53045f51044000841234019076011f21254f4f46cf3e464f4e24ce7104ce1b040e85244f4b344f4a144412238001938f48134000838f47034e85458f4c459f49451ebc35deb3355e93256f3e255f4624eef524af45246ec424245623e001a3a001a36457232e9c15de91155d7412d001929e9a125001921b0902d000829f44025000821e7003ce1a030f3a358f22350e6f03ce19030000a58001a50f4246cf41460e9636cf3e358f20350e8f26ceaf16cf4006c001860e6e03ce17030 12 4095 5 31 11 2047 24 16777215
def cc_2_123 : Nat → List (Nat × Nat) := unpackCursorV4 0xd303a603401e702cd039a02bcf4a9a489a9001200240044087820f001e0039066220c4017822f005218942128021083e086828a85150026080c80003 0x1b48f7d234001938001838001938001838000b40f8245ef8145af80456f7f452f7e35ef7c352001b4e001b4dedc24d40c249e8324540b241f7b23df7a23500194d001949001945001941001939001931f7912e00192200184d000849001845000841001839001831001819001811e9635ef1f35ae93356f4e352e8634eec934ae83346efd342001a3e001a3dd6b13e00193dd6b12e001929001922001921e0c03e00183d0c603c000839001835001832000831000830001819001811fb945ffb745bfb3457fad453fab35ffaa35bfa5357fa4353fa134ffa034bf9e347f9d343001a5f001a5b001a57001a53001a4f001a4b001a47001a43001a3ff9b23e001a3d001a37001a35001a33001a3200195ff9515e00195b00195a001957f8f15600195300195200194ff8314e00194b00194a001947f78146001943001942001937f7713600193500192f00192e00192d00185f00185b00185700185300184f00184b00184700184300183f00183d00183b00183700183500183300182f00182b00182900182700182300182100181f00181d00181b000819001817001815001813000811e9534cf7414cf7304c000840eeb35cf75358f72354ef3350efb348ec7340e5903ce0a030e85358f6f03c000830f4c368f1d360f1134cf70348f6e344ec4340e5803ce09030000858f6c054f6b36cef5368ee4364f6a360e5703ce08030412230001920e5602c000820e84350e94340f6703c000830e5403ce07030f4b258efa248001a30e5302ce06020f4a258ef9248ec2230e5202ce05020e56238f62230f49368f1c360ef8358ec6350f0c34cf68348f66344ec0340f65248f64244001948f63144001848f61044e5103ce03030001a48000a40e7b02c 15 32767 7 127 11 2047 24 16777215
def cc_2_124 : Nat → List (Nat × Nat) := unpackCursorV4 0xe88e61e60c8fc80c80c61c41c4091a9009008658608415965805805045005005004c24c04063c23c009a080061041002 0xf9f25c001a50f0a15c001958e83154001950f8414cf7a144ea4134001a3e001a3df9615e00195200194af79146d6b136001935f9c126001925dae12400082900082100181d001815000c54001950001c5e001c5df8234df9a349f99345f86341f9825df97255e9624d457249f5a24545624100195900195100194d001949001945001941f9612e00192200184d00084900184500084100181900181141223800193802f134000838f93034000c50001c5e001c5df9435df8a359f80355f92351f3425d457259e93255456251f9124df9024500195d00195900195500195100194900194100185d000859001855000851f89454001b44f8d234001838001b50f89340412238f0f23400193802f134000838f87034000b44001838f8e45ef8c452f8b35ef8a35af88356f86352001b4e001b4df8524df84245e8623d40c239f0a23540b23100194900194100193d00193900193500193100184900184100183d000839001835000831001b44ee725c41223802f134 12 4095 5 31 11 2047 24 16777215
def cc_2_125 : Nat → List (Nat × Nat) := unpackCursorV4 0xac01580250c22cf45007e18fc01d843a027400e801a063400620cc4017822f0046308808d08190232006400c8019001a3030086000c0004280408001 0x65d92f3f0096961c4acfbf2524ba9273ef8928fac48cfbd242000d1f00028e800146c001a32000c9c80064c400325a000929000c928002484c6407c00183206e81700060b400303400181684022fc1f116e0f08af0714538381afc1bcd6e0d66af06a3538341a7c19cd2e0cc68f06534383212fc17897a0b64b705425a82992bc12c95a08e4a703f25281e927c0b493a05449702024a80f923c05891a024487008242000d1f80068f800347b00315f7fb0af000656dfe22ae0019537f48a93f9053c003296fd914a7ea0a3bf0c51800328600193b7cd89d00064e5cf826ee74136000c9980064c5cf824ee741267bb892b2e017c0030b6b0b057000c29a5c413c0030967d4047000c2198d00fc0030763c0037000c19bf080bc1b805a00182b000414bf0409df7804a001823000410800607c59803a00181b000c0b82f4054003026f8215c000cac3ee85500032a0f8e14c7bf0a23e28530003290fb8144000ca03b9c551f6c6d8fb53607da0b600065a1f002c80019607c68a63df4511e1e27841223801789a3ec8d21f62688001a487d81223e30571ef82a8f8614c000ca43ebc5100032800018487d702236fc5300034b0fac2547cc0b63e44591d2c2b800195879a0aa0006541d58268fa946c7d42303e9c9b00034c0f5a16c000cb43a4c5900032c0f9715c7c80aa3e981b00030c0eb8134000d243e8c911f0a2b8f7b1547430a60006521db8288001940000c243e88111d3c268db9144 15 32767 7 127 11 2047 25 33554431
def cc_2_126 : Nat → List (Nat × Nat) := unpackCursorV4 0xa61a419e39c19827527407217207015ca5a15a05a05815805615605605605605225205205015004e11d90e7007000000 0xfdf14400181c00193c00192cfdd03c00181c00192cfdb03cfe325afe2256fe124efe0242001a3e001a3dfde15e001952d6c14600194500193afdc136fda12600192500082900082100181d001815000a34000b40fd835cfd7350f0825cd70258e83254d6e250fd624cfd5244001948001930f74144db9134f4814cfca24c00082800914cfc5144fd345efd2452001b4e001b4dfd124efd024de75245fcf242fce15afcd156fcc14efcb14df0714ce75145fc6142fc913efc813dfc7135fc613200192e00192dfc404d0c1045000819000811001b4c001a4c000a3c5e21240018380dd0342cd01c001a4c000a3c0019380bf1340dd02c0018200be014 12 4095 5 31 11 2047 24 16777215
def cc_2_127 : Nat → List (Nat × Nat) := unpackCursorV4 0x9809619609419409409409026376206016005e14c94c04a14814804614033e11f01c11c01a11a0089080061022001000 0x7f81ae0034511ff0298000810000e2f0007175fa669b00234573d126c00492a00048cfff2457ff0aebfec569ffa2acffc15573d0a6bfec529ff428cff91457978a200064b800325a0c304d7fb8228002064001022000a340006283fd4db1fe86c0f5826c6ba1343a4c991ae44c0ff325c7f912a35b45b1fe024800d15c000c0e00064f0003258fec03c000c963fbc969fdc4ac001a3e000d1eb5b45780032ba00194a7f68a300064e9fd626cfea126000c9280020a400104200181d000c0a80028d0001688fe83487f39a23f98971fca4a8e8624c6b81243b64911adc480d6c1447ef8ae00244d0001070fca124 12 4095 5 31 11 2047 25 33554431
def cc_2_128 : Nat → List (Nat × Nat) := unpackCursorV4 0x9009008e18a28818618608225765605415214854804804804804043e13c13a13a01b018118016116002a020020020001 0x7730ae0c608d0003270000a4c000526000652024628901e45e80ea2d407115a0368a501a34e6b81a68c48934003492311245000d20c0648e6030462ed914d000ca4ba0c514003282fe513d7ea89ac05c1340010927d6045000420c05493000125100c35c80a1aa3fa0931ae04790131246c511e3b0849000105100e02400052200028d000125901125e80812d403c95a01a4a4d7124e806126b6148fa01647afe014a7e30a34028499d0424a0e002d000414c024094001042000a3400062a401cd6200c6a900526c8021323a58971ae84b0f302546b91280006580003260dbf15c 12 4095 5 31 11 2047 25 33554431
def cc_2_129 : Nat → List (Nat × Nat) := unpackCursorV4 0xb40a48a40a409e39e09e09269209018c28c086386082282082045f4214013653603603033003002c22c02822800ce006 0x8162588062506b7a447e4154000d487e5944000c4881f04478993400043881d834000e3818c234000d3878713400043881c034000644819828818824000d3881993405a83400063c81882481e35e81d35a81cb5681bb526b734e80634d81b24981aa4118923d000e39188a35000e317f314d7f094a7e49467eb14574313d7f093a000d3981a136784135783934000d314ba83d81903a00043900043881803681783581703400043180aa4400052881635c80d3547eba4c6b723c8159246c023c00042881402400063481193481193c00052c814a5e813a5a813256812a526b7a4680d2456bca3e81223d81112674512507282d0004298108250004216b8a5c80d24880a240000d5873a9547e3944 12 4095 5 31 10 1023 24 16777215
def cc_2_130 : Nat → List (Nat × Nat) := unpackCursorV4 0xbf6bc1ba1b05b00aa3aa0a81a61a608327667417407026e16e06e06e035d3403213012652412402402022001c21c000e 0xd7245e82322ec078d360c669306234581b9a0c1849660c04a233e24d000d248cec91400348300515d7f98aaba58534003292f58145000ca0b2ec13400109305f045000420c12895000125105d36c8291b23fd0931ae447905c1247a409a00020e20b4068000a3400049635cc95a0a44ab05924e813925416091a020484d9623e82b91ebfec579fde2a4fe314a7e70a34158499d3424a0ed02d000414c154094001042d7526c82912c4124941ff22d80019607fe0ae000297063046800193800052e4149179ae88bb05135d81d1acc070d560a06a233e25d000d2c8cec9540034a304f249827120c134579e602baf2f15c000cacba4c555fdc2a40019517fe8a74010535fe428afee1427f109d3f344da0980ba00085958702a80021460944b80009288231b64124d9200e498d7423c824092000295000146904212482109e00024b1aea4bd04625d822927409492a08848d00d2426ce91f410c8f608224ce9212507401680020a608004a000821 12 4095 5 31 11 2047 25 33554431
def cc_2_131 : Nat → List (Nat × Nat) := unpackCursorV4 0xae158683500a013c64b481901202314518a0ee9c1b08600c0180297430840e29482262601b0300600c010802 0x3c4c4f207449907f24883f122404090000329107d1447730aa41ec9b204e4d101c26483d13041e45b00032c0001a3418c11a00064e1e1c27907734883b1a240dc9320ea49107424480692000065220e6288001848839022376c951cf42b80019508309b6413cd91ae4478001a38000d1a35d08c000325105c12483723641b5181bc44d8ff916c000cb041b01b00030c106036c8271b235d08f0003470001a346b911800064a2090248dd0244000ca43f2c51000309106904481b1ae4064d51adc478001a38000d1a35c08c000325102b1246ea92e0006561cea2a903535c80c1aa35c08f0003470001a346b711800064a202624905d26882313035cc951ffc2d8e7a15c000ca80002950270298001940 11 2047 4 15 11 2047 25 33554431
def cc_2_132 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc017802e815c028e551c0238046818d011a023404680860f0c02180430086010c02180400680010001f023e007c00f80151403cd07000c040030000 0xc94427449000347c001a3d8599a7c2c4d2e16068f0ab343855127c2a492e14848f0a324385011fc27c8ee13c46f09c233000ca7800652c00328e001943000c9f80064ec00327400193784d89b00064cc00325e00192b000c93800648c00109e00084b000423800210c00107e00083b00041b80020cc00105e00082b000413800208c00103e00081b00040b800204e12c68109645484a91c42508d0003271093134000c1c02e80d211e6b908e3508468ae00065421180b8001850000c9c42244d00030700b503484c9a7c260d2e12e68f092343848927c24092e11648f08a24384411fc21c8ee10c46f085233000ca7800652c00328e001943000c9f80064ec00326e001933000c9780064ac00324e001923000c27800612c00308e001843000c1f80060ec00306e001833000c1780060ac00304e001823000c0f800606c00302e001813885a2fc42116e20c8af0ff45387e9afc3ecd6e1e86af0f23538771a7c3b0d2e1d468f0e8343000d2f800696c0034ae001a53000d278006934003496001a4a000d23c39491800348a001a3f000d1d80068dc00346600195f86d0af000656c0032b40019578680ab000654c0032a400194f8650a7000653400327f0be13e000c9d80064e800326f0b4136000c9980064c800325e00192e000c96800617c0030b6001857000c29800613c003096001847000c2180060fc003076001837000c1980060bc003056001827000c11800607c00303a00181b000c0d0002066134030001817000c0b0006056108028001813000408bdd053203c4b908225884092a4094941fa62b8001950 15 32767 7 127 11 2047 25 33554431
def cc_2_133 : Nat → List (Nat × Nat) := unpackCursorV4 0xcf598330660b4d606c0561a835012c2404808090020040080100146280500a01402805004308010020002000 0x864b5a863b5686334e862b4286225e861a5a860a568602526b8a4e20624a188a466b7242000e3e000e3d000d4a85f946000d39000d31000d2d000d29000d25000d21000c2d000429000c2500042119eb5c74a35000695c000d5085d85c000450000e34000e5000063885eb5e85e35a85d35685cb5274334e20634a188b4677eb4285c25a85ba5685b24e85aa42000e3e000e3d000d3d000d39000d35000d31000d29000d21000c3d000439000c35000431000d38859134857a38857234000d3885693400043885603485435c853b5085315c000d5085285c000450000d38851134000438850834 11 2047 5 31 10 1023 24 16777215
def cc_2_134 : Nat → List (Nat × Nat) := unpackCursorV4 0xc82c61c60bc58d88638418408028007e17e07c17c049a4804804803e53c11541211200e20c10a1081080080004000000 0x21be6a0001950000d2e0cf4d7001a2b800195086e02e00021400038bc001c5d8721acc388d44e7c69b0e134939e9a2c330d061c04bb0de25585e926c3749261b648b0c0241000cac800654400329a001949000ca2800650400309a000849000c22800210405e26800083805d01a0002d721ae468001938000d2a00071400038bc001c5d39f1aec338d64e7a6ab0d935186c1a4c358d061aa4bb0c325985d12ac3509461a649b0d2245000cae80065640032aa001951000ca480065040032750d1136000c2e80021640030aa0008516c511c3c3c8d005e26800083808281a000293219e6bd0ce35a8669ab4330d4800369c001b4d74311eb6148e5e1446ad6e231000ca5000652619628c00194186589b00064d400307a000839000c1a80020c40034690c8350000ca800064e0001468001a4819e9ae00345721840b8000850 12 4095 5 31 11 2047 25 33554431
def cc_2_135 : Nat → List (Nat × Nat) := unpackCursorV4 0xd40c48c40b48b02a65a229a49a09627707606a66626606224ac4a04434403e33a226a260260070060060022020001000 0x21c02d90d316485e8ae00065621fc2a800195085500c42440521922990b814486189e00064e21f826800193085480c424005215003108f01486f8ae3a505121902790a701884700a429806211a02833d35c0068ae42301700010a108c05c87b02a43e91b21f28c10f826c000d3043dc5b00032d10ba164000cb043785721a42a90c713c85b89a43d41b00030c10a401884580a43004f00032710f3134000c98428c0621140290a201884480a43c00f016a068001a488789223a18530003290d71144000ca043184f216c26800184887782242800621100290ed13484f80c421c0521d62b909e01884300a3f284b213a030001a3887491a431453216a288d6e13c000c9c3bf44d000326109c01884280a0006d3800369a00195a8688ab439c53800329b0e614c86589f00064f617e25c001922000c0d00020661360300018160004088002d521c6468001c54 12 4095 5 31 11 2047 25 33554431
def cc_2_136 : Nat → List (Nat × Nat) := unpackCursorV4 0xd501aa034c16980be2b7412e40dc80b90158369835300a405480288140a17c0a5b3cb4015032a0050087850f001a0832045c10984110422003c1000f 0x110a24c00041400071780038bb12335e88c1acc498d4a24a6a31243508919a74488d2624068511f34188f12f446096623a4a511c251000d1f00068f5f9c2b311b15100042c80021440038b8001b4c000ca4000650005e498001b4e000da6c46096a22e4ac001a4e000d26800293000347c001a3d88b094bf1848400105200082100062e000252046e28800185807882a08e00600016a00f705c0004a003301322268bcb1645a88922b331514800369a000b49000da28002d047a849b11124988812298dc90400329a00094a0004a4a5e051800328a1001440004a0bf104b8003244cbf05e000c2903c411800308a00183a3ed81b18d80b800304400181a00040c8006058001022000c5c000dae1f705701e20980018408e722fc71917a3868b71bf45a8dda2bc68515a3368a71944528c81afc638d6e3146af185353000da78006d3800369b18125f8be12dc5d495e2d64a716a24f8b0126c57892e04049315a247766922c55490e29448314723f8a191dc4fc8de27a46713615f000cadc4bc56a24e2af11a156000ca9c46453e22a29d0ca14d88c89fc4544f8003276001939000c99c3944c8003262fd412f7e189700064adcfa24e0019236e009132f817c0030b6b10057000c29c45013e21e09a00184b000424c43811c1e008a001843000420a7b40fc0030767da037000c1998d40bc0030563ce027000c11800607c003036236019000c0b800604c0f202310c15485980c42640522142790b2018000d2444249121c82d90d81648670a600065221c228800194085880c426005220a8a110716c85800c425c05212c0290af01884a80a438c5721ae2a90ae01884a00a42b406212602910103c05d01a4415592208691103344000d2444089121c42d90d61648660a600065221b2288001940000c244400112156031092014 15 32767 7 127 11 2047 25 33554431
def cc_2_137 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0713c42f2bc2f0bc2d29263188611842018012e480e4380d1340c13002a08020080110401000400 0x913489f12e3f184b00032411384540005aa0002d4227068113c46889da3044b91722748b112d45486622844e4d6226e6a91331548908a200bc4d005e6a0001a4c89aa2f44d114800369c001b4d8998ab000655626429c00194d89889f00064ca26025c00192200040c8002045dce4b8d8025007b82e00021400016b8000b4889723643391a225a8c912c460895a2c44a91422526d9128360000cac00064e005e6b912125c 10 1023 4 15 11 2047 25 33554431
def cc_2_138 : Nat → List (Nat × Nat) := unpackCursorV4 0xae5ae0aa2a629499409409408e38268208207e27e07e07e07457406c46c039a3613602c52c0282242148121120101008 0x8af9ae4090d41d064a8fd52448a20923b789722b24a0ed613c8ab89845755a22b8ac0d7045c7409ae3b749322ac48114015c8ad82e00061422b28a115824c8ab8264090d622ac6a8edc25c7e789e3f184b0003240d802348a989a0cf0d41b004a00019508a782e0002140003488ec212400041445340922a86bd1523528a29a54504d1a2a24bd15025a8a712b453094862449c001a4a000d23102c909ae047d02423d7eb89eb9f84d5adc25a0019297410928006484c7207a3cf03531b81680020a629604a000821000c904524d70003270fcc134000c1c45200d0001469023134811920000250228c6b9145350000d2e35c0961d064a8001a50000c944510490001498000b486b822e0007161d068a8001c508a112645049022802b8001950 12 4095 5 31 11 2047 25 33554431
def cc_2_139 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe0de06b11580a815306981481a40482a4011828c046021090808404009f04c8c5832c016009864a0a4051828c046022040c2001 0x7a409a3a15162300ad117f5608bf12e409c9622fa4a91502507e70960006480678680001930000da43c4cd622f68d916746877223245e91822f26d91783608bb8b600065822ec0d80018608b712a3a10911d088a0d802408b882600021022dc6a0001b408a99203b085022e8ad11735608b19ae4548d422e44b90252588b812a45309422de49916d244000c9445b0491af26b915f25876e92a00064e1f98268fd112c19e1a60006d10003270f1313400041c45a00d1dce4b8f0e13477392200064c22d26bd16735a8b31ab4594d4881669c001b4a000da30c48d0a2c84bd1632528a31254508919dba46ce8323574309eb7084e800327316213678409abc1c4d0003262fd012e7ec096b9fc495b842443d403d00041cc5840d400106263a02d1e801288e40640f6023158234 13 8191 6 63 11 2047 25 33554431
def cc_2_140 : Nat → List (Nat × Nat) := unpackCursorV4 0xc205e0ef01606ac15602a833c69e04e055c6ac0540a9050908013a19c04e006c126412049004802400b1c5802811208120002000 0x11a035c8cf9284678172334ad919d5648ce1ae447c59000327112513489c22a0002d51b8a020e8435019e1a000064c1b8824119803c00041800064c23248bb18c4558971af4668d7510869c001b4a000da3220cd0a2fe4b31732518b291ec6648e632e46b14c23189d8aec4d056a2402ad12a15586609ec4d04e800327319613689609ac4904d0003262fd212e6e189133301756260aacc503d00041cc6540d400106223b01903e0088002d500016811934688c923044b91700038b112d454000e2800065623222a802f1348c79ae44604f0003260000b5c0005ac44b91b00038d112d464000e3046351623188a118b16c000cb000064c23126b91882388c391a00064e224a2680018388c301a3b9c971e1c680eeb45c8c222c460d1522ca8a116424c8aa12000065623042a8e85244 13 8191 6 63 11 2047 25 33554431
def cc_2_141 : Nat → List (Nat × Nat) := unpackCursorV4 0xf81e0ba1629b8758eb0503a014028050088d102204407c6f81f03e07c0f81a2b40680d01a034058805800000 0x23688b119f4508d61a44678d0225c8d91ba4588cea2844a4db237c4d91bd2608c58b646f01b00030c0000b5c8da12846b01700016b91b32508d582e36011723540b91a50508da22e46ccd71dce4b91af15c8d482e46901400018b91af1508d182800031723586b91ab25c8d50ae46a454234a4b91a42508d18ae03dc1723748bd19c45d8dc9af46e0d7636e4bd1b625d8da92e409c965dc84ab1b22528d8928c6c094235c2bd1ad15d8d402f469c17634c0b800085907b02ac6881480010a2000850 11 2047 5 31 11 2047 25 33554431
def cc_2_142 : Nat → List (Nat × Nat) := unpackCursorV4 0xe705cc0738c6700cb0796032c06286c5018a030c15f84be036a26452214f3d0a7608ec01d803a027204e401b82232844048408d861b003404680001a 0x33c3500068ae00064a23c46951e13468f012f477c96a3bc4ad1dd25218912735c0929ade48c40b242000d1f00068f4003272001931000c9680064a400324a001921000c1c80060c400305a000829000c1280020840032900008488ed8223a54d706786a000d15c000ca847601700010a0000a40000ca000028f1fba078001830000c080006080003254001926000c154748099fba03c001819000c0900060440030211da35e8ec9ad475cd5a3ac6a431234e7649a53a0cd188166851d524a8ea12300068f800347afdc13e000c9e80064e400326a001932000c9880064c1fb825c001929000c9100064840032411d303e000c1ec7440f0001072001835000c1900020c4001060001829000c10800606400302321745f90b22dc85115e41c8a720b35f9049adc80cd5e4006a71fd34f8fd9a5c7e4d1e3f0686001a5f000d2d80069680034af1f4256000d29800693e3de49c001a4d000d238006914003486001a42000d1fbf648f8003476001a37000d1980068c80032bf1e915e000cad80065680032af1e4156000ca9800654800328f1e3146000ca280064fe3b827c00193b000c9d00064de3a026c001933000c9900064bc00325c00192d000c2f800616c0030ae001853000c27800612c00308e001843000c1f80060ec00306e001833000c1780060ac003052001827000c11800608400303e00181d000c0d800206400302e001815000c09800204638a8d119a460896a2a44dcd523222a8000b5c89c1a63dd053000169814614c11e80c471117a3348bb1cd3468e61a2bbac9363964931ca245812920c4d456a2462ad1c91468e40a2bf4c4b9b8c2440fc04d000424c71c11400108223c01903e808c680d5005e2691c556c8dd2b24710d722442c911813c000c983a14d623268bb18d4558969ab46e8d5510669c001b4a000da32210d0a3004b31742518b391ec7088e638246b15023189e0aec4ac55619c27a00193989d09a80064c599a0bab1405558b01e80020e638006a000831 15 32767 7 127 11 2047 25 33554431
def cc_2_143 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f022858a020888201e88770dd427501d4067399816601980660164d580560058015825504d213400cc13300cc01b6005a00040000000000 0x69223fe48913e144000c2447f81100034711fc2348f10a64754511ae027800193876489a00064c23f44b8001a506b78ae0006561d062a80019508f089e47504d1fc0478001a308a489a00bc4d0001070001c5e000e2ec7ccd663ee6a2fe32598fb128c7d45780032bb1ea14e000ca144cc4d800326a000859000428c4284d23e66b51f2356000da70006d363e2472fe02318658a300065163e026c00193587309a00020e4001062000c5419e1a800345700036b8001c5e000e2ec7b8d763da6ab12e34d4421a4c730d151066831da24d8f6124c7ac9163ba48200195a000cacc7a85580032a200194d000ca500065240032911ea146000ca28006505fbc25c001922000c2e800615400309a000849000c22800210400303200181100062800071780038bb1b835d4421acc4b4d551066a31e834d8f39a2c7989763be4b31d72558f292880065740032b2001955000ca8800652400328200185d00042c80061540010a200184d000c22c4b917a3388b512d4568e22290006d3800369aedc24d6b8124ba0c915af248200195a8998ab432c53800329b0cb13e000c9c80064c8003262d6c12e000c9100061340010920018450004208006064003022000a34 14 16383 6 63 11 2047 25 33554431
def cc_2_144 : Nat → List (Nat × Nat) := unpackCursorV4 0xa30344067c1cf8085347924f001a0831066200a04940028005000a001400201040008000d0619022618480890012002008400030a06000c000030000 0x5a204140d00012700c213406881a3344d7a43c6b4b1f35690e9a90006d38001694000b46000da148708f4c7c4723d923590d91880064f400127200193500049880061696320ac9ec04e000c2103f80f800307a63c02e000c11000606800302d2a945f95422dca9d15e5468a72a235f94d9af4a60d6e5246b52913579451ab4a08d4e4d86a4001b4f000da70006d364d24bf26525b92f12bc96494e4ae49f25624b92a923c95090e4a247eeff23d92711dc8fc8e647c46f230235916119c0208c644e2be00195b9108ab800654c0032971ef14a000ca4c46451e22a28c001943000ca0c4644de22a26d1e31357f209780064add0e24e00192366702f800616d6300ae0018534f7027800612cfba08e00184391001f83f40f400307600083990f81bc8680d400306600083131d81780060ac7aa04e001823000c0f800606c00302e001813000d2c48609523dc2d91e81648970ae00065623702a80019508f9926000690231228921345090a93600069823982d80019688968b200065823da2b91e7154909ab24848d22422688001a48908122463c51000309120f044000d2c48349523b42b80019589060aa0006540003240fe323c000d18477c4f000327120a134000c983a545106786a000d15c904236481d18240c4d8001a609028b600065a23ae2c800196090203600061800034712022348ee89e00064e2402268001930 15 32767 7 127 11 2047 25 33554431
def cc_2_145 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e39e09e09e09269019009009008a38a08628608224fa4e04c14a13e63c13c03a13a02a82a0262260260222109065003 0x1b0a6b8f0b23c9171180cf4d700036a0ee615c000ca848ec1700010a0f0f2347879a848dc94246c0b8000a4c91a012000652024628923d45e91e22d48e915a4728a440c34d000da48c44d1400368323825a91a92b3c2c939d0c49b23323e9191193b64534003292e83145000ca0bf9c4b5d1024b23104d0004248f6411400108263f02d1eb012c8bc93000127100b3489171a23f98971d0c498fc61449168920002d100018a922b45891522a48a4db24506c912e35c8671ac46b4d521986a12234540005a2000314244668122646c912a304720db219c6d112d3648661b04890d724446a9133134000dae0002d3134426800184807f0220002d301fc078001830 12 4095 5 31 11 2047 25 33554431
def cc_2_146 : Nat → List (Nat × Nat) := unpackCursorV4 0xaccaa1aa0aa0aa09e69a286a8418217286e26a25c75c05634e44c14c04c04c04634604604224013e13e03a238138001c 0x24c88d92634609311b63c44da24746c926136092491c48d48d24c02d800196092f836000618000368925d25c92e12a496c93248249125a244806920491c4e2468268d6e34c000da40006d11d0c68124624891992200064e24a626800183892c01a43ac9121da6b92453489191a23a18930003490001a446b712000064a245a248000a3892409c49404e1e08268e8b35c6b71a6493c921e16489253134000c1c49480d245e46924813492801a493cd32016680f0a24488b0a236288d24986a124b15c92502e49204d248e068000a346c51240cf4d700032a0001a4c9269ad4924d5a48c69d24534292212f490c96a4844ad241252000d27103092862248c001a426b711f402c8f63e22951161467f409eba244d5ae025a0019297450928006484c8007a3d803531f01680020a648004a000821 12 4095 5 31 11 2047 25 33554431
def cc_2_147 : Nat → List (Nat × Nat) := unpackCursorV4 0x8008007847807807807806e56e06e06e06646606606605e45e05e03173003002842802042001461400e30a2081042002 0x6c523c93c12493a82893882400063c93c92893c12493a02893802493b23893aa3493a13408283400063c939128938924938024867b5e940b5d870b4e94034d78623d93fa3a93f23993ea3893e23693da3593d234806a3193b93689613589213408203d93983a00043900043893783693703593683400043191eb5c935b589353547863506c52387a4134000438934034926b4891c344933a4c921a48933244808240000f4492624891ba4419eb4c000d40787a3477325492592892512891b124 12 4095 5 31 10 1023 24 16777215
def cc_2_148 : Nat → List (Nat × Nat) := unpackCursorV4 0xd60cc5c829d69a19818c68828808808618606705e45a25815615605605602782602222202202201e21e00c90a1081004 0xcf4d31ee829800194094f026000210028c29800194086622f4a051765426b32a035139f1a68006d24e7a68a001b4191e926ca7c92653a48b2412419148aec89055625c29a0019498e40a280065059a209a00084994e02280021065126a8000a3894d2364a4119244a6b90cc34c88c0a24a644d24468a8000b4400051e4334d5a5206ab0d934e94b9a6bc448f652c473295235808118c7cc52a23028d29413689d09a84280f4001073293035000418c33cdb25206b128835088b89a0002d72446698000b5c94289a4a4117a19c8ba73e35d000dac9cf4d540036a328f3499471a0ca349764864b323a255946128c6b45740032b312d155000ca8c8a053644428b1f213a88b89b4a2c1740010b2b1f055000428ca24d7250a26928535400051c4a051b25108c922b35c8671a64a1c8e250c469284134000c1c4a0c0d00016a8000b4478791a49e44d24ec071272034 12 4095 5 31 11 2047 25 33554431
def cc_2_149 : Nat → List (Nat × Nat) := unpackCursorV4 0xc70184170806100c201506aa005204a40148028024f819d053a027404d8297092c06344b3a61a9a3204444080110002000400020c010602000008000 0x68e000327000913400041c4af80d25846bd2c13529601a54afcd19aea4bc45725a19d92b35c894a57a49d2bc24a95d9234ae890800347c001a3d000c9c80064c400325a001929000c928006484003072001831000c1680020a400304a000821000c9c00244d00010712b8034742228000650256a098000840000d1a0002920003290001a40000ca000028f1fd8078001830000c080006080003254001926000c154ab4099fd803c001819000c090006044003020e9635e22b9ad0cecd59e9c6a52b734e95b1a54ad0d1a5666852b225e9589294ac092a55e48c001a3e000d1ebfac4f800327a001939000c9a80064c80032620019307f589700064a4003244001921000c904ab80f800307b2ac03c00041c80060d400306400083100041800060a4003042001819000c08cbf517e5f68b72f9457979a29cbc4d7e5de6b72e93579739a9cb8cd3e5c26972dc34796d1a1800697c0034ba001a5b000d2d000695e5ac4ac001a55000d27800692c00348e001a43000d1fbfa48f8003476001a37000d1980068c80032bf2d415e000cae800653e59829c00194b000ca5000651e58628c001943000ca100064fe57227c00193b000c9d00064de55626c001933000c9900064bc00325c00192d000c2f800616c0030ae001853000c27800612c00308e001843000c1f80060ec00306e001833000c1780060ac003052001827000c11800608400303e00181d000c0d800206400302e001815000c09800204620e6a92a146c947a324330d30003690001b448671a000064e253226910c36c9502364a3919219c698001b48000da24330d0254c4712a5234000c9c4a104d00030712a403494d1b44a04d8219a6a8000b54 15 32767 7 127 11 2047 25 33554431
def cc_2_150 : Nat → List (Nat × Nat) := unpackCursorV4 0x81020407531d407111c407101c4064358c14b612c04b01203460918045051402b68a812a009c32604941230888122000a002000410004000 0x12e056896fab04b789700034a12dd15c000cac4ad05500032a12cf14c9628a24afc4f255e2692ba13c000c9c4b6c4d0003260001c5e000e2ebfbc9665b24a32d815e000caecb5c5725aa29c00194d000c9d4b104d80010b20008510005ae00071780038bb12e34d8709a4c730d16198682e9624d6ce924bd68915ae448200195a000caccb545580032a32d5146000ca2b5b44b800324400184d0004248006114001082001819000c088002d125a4468001838000da200060e00034992d345e968a29433cd791086b473d3568661a90006d3800369b2d024d967922cadc8f659c4732cd23595d118800652400328200193d000c9c80064d4003262001849000c2080060f40010720018350004188002d22594468001938000c1c00244d0003488001938000c1c0006d0225c8bc88445a39ea2b471114a5966bd2c9352000da70006d3659049b2bc24995a122cb1c90658c47b2c5235000cad4b1055800329a001949000ca280065040032720019317f6897000648800309a000849000c228002104003072001831000c0c8006044001468001a34 14 16383 6 63 11 2047 25 33554431
def cc_2_151 : Nat → List (Nat × Nat) := unpackCursorV4 0x903022003f17e0f49e83d0764ec1d82ed5c09a128a234408811021142069cd01282404448807a0e005808001 0x112114c000d2c4bf895225c2b80019588678aa00065425a62992cb14497e0a24be11425f42d92d214c9650a24be15925ee6912f6344000d244bd49125a22b92c91548660a60006522388288001940000c244bd01100034b12f225474b0ae0006561aea2a800195096109e4ac84d0003240fef23c000d184bc04d001a2b92ee46c976a304bb09b00034c12eb16c97503600061800034712e82349608a64ac4511ae42780019387a709a00064c0012268001a489731224b4057258c2a92b714c000ca44b945100032800018489720224b005325602892bc13c000c9c4b884d0003260e84144 11 2047 4 15 11 2047 25 33554431
def cc_2_152 : Nat → List (Nat × Nat) := unpackCursorV4 0xa701421a8405080a1013a127404d829b0134066804d0096092c0248249009201200a3c0c18c7f08fe01fc0390d6f06de01b4136806a06a0692c2804b 0x4c891b26428c132026c8139344c7c99263c4c131c46c98da343b911926348c130e25474a12236008d1d286a0d8025098982e00021400034a8ec21240004144c440900038a130e3407610a84c611b262e8c131636c98a9b04c509b20204d13122649881304c3c97261a4a800192898609200075b00038b8001958000ca800071780038ba001b5e000dae8002d7000369c001b4d89191ecc248d5ff62b330815100042c8002144001ad800186808703200031401ee0b80c415c0004a803541700038ba000c59000e2a8003144fde6bb3053599821aaa7c4d447c24bb30325998112a990c9440032ba000959000caa800254421c0ac001855000c252c881193e007c00183232101700060880030340018160006b600071b16462d810e05c000c28000717c0038bc001c5d9c09afcdf0d766f46b72923599bb1abc684d566e06a73663519b21a7cd80d2e6b868f3573439ab12fcd489766a04b70542599a612bbc8c95668e4a73432519a0927ccf492e66248f32f24399191fcc748ee63246f30b2339850afcc1c57a5a82bb30a14f9838a7000652c00329200194396b0a1000650644227e00193b8fa09d449c4de23426c0019337f889780064add1a24e00192398302fcc041740030b600085998002b84341540030a600085166e827800612d64208e0018434f781f80060ecfd606e00183332081780060ac7ba04e001823000c0f800606c00302e001813 15 32767 7 127 11 2047 25 33554431
def cc_2_153 : Nat → List (Nat × Nat) := unpackCursorV4 0xec738cc312c42e3b82b3ac292a42909c9bc6c1a1645816014448902400e2380e03082a0441004001 0x4a84d00db267e6c0001a6c6ba1343a4c9900034c000192899f0924ce89726704a0000b5c99d1284cd01726706a133615c99982e000316266c28133414c9998a035d15b0003ad0e93564000eb04cf0db26766c133925c99b9284cd45b00032c133206c000c304cc09b0003280ee725c000c9c3c384d000107132c0347739224c980926502693250347871284ca054264c2b93251509971b63c44da265a6c932b3609951364ca4980003271327134000c1c4c900d1d2a488e9535c 10 1023 4 15 11 2047 25 33554431
def cc_2_154 : Nat → List (Nat × Nat) := unpackCursorV4 0xde0dc1cc8ca1ca0ca0ca0bc7b63b60b41b027da7a16e66e06a26625495405405404c444442140140005e040021020001 0x316219cad8001d68896ab200075826be6b935e3509ae8b6000658000328135b36c9ad11c4d648d0003271126134000c1c4d600d1b2c8d935126879a9323b9c97027029800194022b22f00071680038ac33e45298e1a6cd54d266a868b32b3419a012d4ce4959e6a48ce9324599511f4c588c9d2c29a0019497ac0a28006505fea25ae8f1251f082680021266a608a0008413230168f7c09669448935136c82b9b03a4c991fe44a8ffb16c99f0923cd89726964a0f2c14c9a48a035d15b1d228d934f36c9a71b03cd49726904a133516c9a683600061826966a134a25c99b0ae4d241720ae6d134836479a1364c205b0003270d8024099f9ad4cdcd5a65269d31534219f12f00069680034ac4562529a31274c7892a68a48d3102426ba11f415c8f66102bd2d91528fb0a5446c519fe827ae8e1356b909680064a5d2424a00192132281e8f780d4c8605a0008299a201280020866848d8000a34 12 4095 5 31 11 2047 25 33554431
def cc_2_155 : Nat → List (Nat × Nat) := unpackCursorV4 0xe82f20ac355c1a42d2028053828a4c502281140841c201d10e80720b709b80d036803209900c801f18e045862c01408904090001 0xe9534c7ba0a600065026fe0980008400a30a600065011068bc001c5a000e2b1cf914a6c66b535f3568dc9a344b4d1663849b3802499bf122cc789066444733182318970a6800652639028a00194191309ec4a44d4fde09a0008499be82280021053e807a7ed0359ba9a24ded1b252e8c112d3649111aa4d844d23666b93743508d59264dcc90219cad912b46c8dc9ae4dc8d426f24d93782609ae8b64ddc1b00030c137535c9ba1284dcc17252e8d13724648dc1b64474510003271126134000c1c4dc40d1d2868136c0289b501200064e26d82680ba03400051e4da80926c48b535e45639f1af0006d680036ac8833528671a74a5cd3664249331724199591ecdbc8e66dc46b3102319128a6c7dc52a23828d12814586609ec7dc4e800327336d13689609ac4904d00032629f304d3f6022a7c40f66d607400083900041c4da40da6d006b36703400041880bc4d26ca8d912314c000ca00002d100014a136346c9b12300006db219c6d112d364000db000064e26c2268000b5c 13 8191 6 63 11 2047 25 33554431
def cc_2_156 : Nat → List (Nat × Nat) := unpackCursorV4 0xce019a06b8fd700ad035a02a02d400a7034e0234d46018b031602201c40088010e061c0369a6d00d211a4034016800d0019c0a896069600180000000 0x36813a245a9d0a2b1cf8d7a19c6b50cd3564419a90006d3800369b3a02499cf920ce248f673c47339d2359c69188006528003293131146000ca080064f4003274001939000c9c44c44d800326a001931000c26800611400307a000839000c1a80020c40016a0001b44000c9c00244d0001071399034000d261cf917a3388b512d456441a294e6cd6a7346ac001b4e000da6ce6093671e4933872459cb920ce588e672a46200194d000ca48006514003282001939000c98800613400109200184500042080060f400306a000a34000ca800244d0001071391034000c944e4cd6a7246ac33e25e6ba12d35cc9588ac4a539024e9c79254e3891a71a484001a3e000d1ece305780032a400194a8980a300064e400326200192d000c94800649400324200182d000414800609400104200193800489a00020e2714068e854580005280cf8d79e3e6b4e9335622b1a94e24d3a7106953873469c31a14e1496a7084ac001a3e000d1e80064f4003272001935000c9880064a400324200183d00041c80060d40010633c745f9e2a2dcf0d15e77a8a73bc35f9dd1adced4d5e7686a73b034f9d71a5cea8d1e74e686001a5f9d212f00069740034ae001a55000d29800694800349e001a4b000d25000691e25e48c001a43000d1f80068ec00346e001a33000cabce8c5580032aa00194f9ce0a7000652c0032940019479ca0a3000650c00328400193f9c589f00064ec0032740019379c189b00064cc00326400192f000c9700064b40030be00185b000c2b800614c00309e00184b000c23800610c00307e00183b000c1b80060cc00305e00182b000c13800608c00303e00181d000c0d800206400302e001815000c0980020461b28d937b3688dc9b2448c53000328111e134 15 32767 7 127 11 2047 25 33554431
def cc_2_157 : Nat → List (Nat × Nat) := unpackCursorV4 0xc40b48b21b01a08a00a00a00a0088c8618608418407487406866616606605a65a05a04a84a04a030d056021020020001 0x2784ac93c13489e01a2000692277e489365144000c244ef81126602a8ff012c000d1c4eec8d27262993851446ba09e00064e1e3e2680019309dca364ee118276e4d8001a606b98b600065a1d262c80019609c909e4e104d276c0d80018609a109a00244d00034913b32449c48a60006522764288001940000c244ec41127402b93961549c789e00064e275e2680019307428a24eb55a2758ac13ab15c000cac4e1c5500032a0001a389d491a4e7c57272a2a938d13c000c9c4ea04d0003260001c5e000e2ec4d4d3674c68b2d5156000caace9451800328b2d71449c60970006488001032000811000e2f00071763706bb0ce3598969aac364d45e684bad7425974992ab6589465aa2bc00195d96a8a70006524003284001941000c9d44cc4d80030ba000859000c2a8002144001688001a44 12 4095 5 31 11 2047 25 33554431
def cc_2_158 : Nat → List (Nat × Nat) := unpackCursorV4 0xad014e1a9c05301a5034a02900d1819b1134066804d00990332024c34705880d0c0a140c1828300c2885268883110012202400009000000000000000 0x13e33589f11aa4f809727be4b13de2548129283b98571e1e468f0f3507731a23bad1727b88b13db4549ed2284f649627b04a93d714c000ca000071500034b93d526c9ea1324f4c9727a44b13d125480692800071b00018b8cd5144000c2c04581500018b823f15c0004a8045813000308024301800062a090806020a06800094806d82200071780018b4000c56000e294f34d353ee6927f23459e61a0cf2c934c944923e52459e5120ad5c53800329a10f14c0004a480065140012840009417fb89700064899b80bc00185208b02700061340030747f1036324017000608800303400081912000c0006058001022001c5f000e2f00071768566bf42a35ba149abd094d4e84669f1c634da109a5d06cd2683468f413345a059a1c9b0d068144bf40925ba0292bd01094e80249ef5024d9ff125cfdc9267ec48f3ef2459f5921c0fc9067c847f3dd23b9eb11bcf408cc0032b73a415a000caccc2855e60e2ac001953000ca8cc2851e60e28d3a314591389f80064ee26c26e001933801897bfd84b8003256e97127000c91b71c4899bc0be00185b59202b800614e79e09e11504d000c25800212679c08f3c9045000c2180021053ea07e00183b3f801b80060ccc8e05e00182b1f1013800608c00303e00181b11f00c800605c00302607e01189a92e00069426b62a8001a489e31224e885727362a90ce14c000ca446705100032813c24509e2136000698219a2d80019688968b2000658274229939a144 15 32767 7 127 11 2047 25 33554431
def cc_2_159 : Nat → List (Nat × Nat) := unpackCursorV4 0xca365031858c0bc2de02f0111a7c33e01e82f017803c01d826a13401904b8448524012007083411808c002100c10600300006000 0x4ffcd720866a0f5a25480089e3fec4b0003240000a3482109236288e0003270f4813400041c4fec0d27fa6bd3fc3529f19a54f64d180034bc45725a19d92b000694a7f449d3df24a9fc9234f48909ae447d04323d80389eba644d5ae825a00192974d0928006484c9807a3e403532501680020a67f004a0008216cea363d6c9327da480ffa16c000cb040004b1e1e468000b5c000cac115d1740038b233b455000e28cfd4d767d06b33db3559fa1a8bd6c979d2c4bb3f324e9f91214f888ea7b046d3f115e7980aebcbc5700032b2e931556e48a90006545ffe25d00612d74c092b72448a7e00ba0008591f282a8002144c9605a3e302512200c82000467dc4b90422480004a4410cd627da6a900526c74b12e4fb0490003270f1313400041c4fa40d00032b0f132489f51ae4fa0d627ce6a8f0c350000c9c4f984d00030713e50346c511a36289200010913e1044 13 8191 6 63 11 2047 25 33554431
def cc_2_160 : Nat → List (Nat × Nat) := unpackCursorV4 0xe20e20e20b76ae4ac1aa1a81a04a009e167c6606226206206205e25e04c93c8363360360360287188161122047040002 0x142045ea0fa290006d791086b473d356000da94330d3a50069b3e823da0f11cd0748d67a446322b14d89c8a2c3384f400327313a135000c98a7dc0f400107341c035000418c3851b239a6994113409848a20002d7281c268dcc010000cac372c4800010b1417054000cac22111740038b273d455000e28c734d7a25c6bb41934ea0c1a150589767be4b33db255a0a928c6b45740032b312d155000ca8ce9852a61228d22a13d89b89ac0084b9b9424541405d00042c9fc81540010a2246019040808d048d7281c26940e3440005244a011628228a922936c8971ae50408e281e46940d134000c1c50300d1ae48b8001c58000e2a3a591427fa4b13f3254000ca4500c5125d64a8ffb12c000c904bc11b28106d94073607fd0b6000658280c0d80018609fe1ac4fc8d51d2c4b8001a58000d2a35c89400032513ec1240005a45000521eac288e9b46c6b922e4ffc961eb64a9403144000c2450081127dc489400044 12 4095 5 31 11 2047 25 33554431
def cc_2_161 : Nat → List (Nat × Nat) := unpackCursorV4 0xa80550029814e899d013a02681cb8394072802481488190031e05cce39807202da148a58d08190230046000c00180018302c082860402020c0400001 0x2874050650024a1c80c193c05287e4d943e26434d12e285093000147943d128a1e09250e00e0c9c06943a254a1c89250bc0928702780009301cf81a00028f0c9c05942e0205cd92a2e5c15000148841002400051a50d517a8688a4ce325ea1992d2e6495a8644a43a124e000525000291887448430323e00051d00028d862046543112d000c94847c494003242c8a05a5cb02b27e4138e9408466e03e1b381919380b85fe05a24901a08f00b50bc0b000127142e13419202e1ca01305fe07953445fa9822f54b116ea548af524453a882295438d7ea186b7505357a819a9d210d3e8d869b46a34ba289a55404d1e9fa68d4f6345a7a12fd3a097a9c64b74d725aa6992bd2c495a9484a7489252a42127d1d893a8d849b46a23fa2e11f51448f67a02bf3a715b9858abcb6854e4a829f1f814b89e8a3c3a050e0ca27ef9d13b74e89bb7344ce8a025f00812da2709580064a689a24f449125a2009180064859be0bec8805b5ca82bab5014d44409e92e04b3fb0239d2410cde807e50703b1f481b8d980ce87605e64d02da1b81580020a686c04f430025a16811800208459e03e24701b08e80b820804e1988b8001c58000e2a44b91428406b1419354000ca450905125f46a92fc46ca0fa2c506115225c6b8001b58000daa4330d42850471427234000c9c50344d00030714260340005a444ed1b21988b94223588e69aa448c552848289412344a1122e4a011423986a8000b44 15 32767 7 127 11 2047 25 33554431
def cc_2_162 : Nat → List (Nat × Nat) := unpackCursorV4 0xc21c019189008e18c18c08a18a088188086186070b6656415e358358056154121a2001a31a01a0162160122120009000 0x1498000a34a34a2f519d14a8cc6b5465356a299a7518cd368bc68b45d342a3112f518496a8c04ad45f252188923517891481647d45d23d6b809680064a5d1424a00192118181680020a475204a000821a2b1225150930824469456350a2a11a516d17a8b48a5459346a2c1a2d15c96a8aa4ad45324ea2912690308d881646a000a3481a92e491493000347944f13880509a512049289e478001a3074109a00068f201425944712076109203844927a64bd44c25a98912b512c949d0c49c001a4a000d233bf4909ae047c001a3a000d1b35e48ca7522b530c1569168a743a450a02627cdce13280509735b84b689405a00082908f8128002084494032084011a228aa51204b2886030001928a2289200064a2886248001a38a2391a51185b28882c8d8615c8628a635b84f2884031441014 12 4095 5 31 11 2047 25 33554431
def cc_2_163 : Nat → List (Nat × Nat) := unpackCursorV4 0x9418e38838808238208207c345c4404214013e13a23a03a034332118d1610e40c10c00a1081061060041021020001000 0x2930012268001838a3c81a00068f28f6051478024000c9c51ec4d0010068000a3ca3c81451e00929066bd48235aa409ab5200d4881669d47f34da29925518c9268fc48d47f241a3f11b0c448d5d0c27b47d13a000c9c80064e28f826cf0813578389a00064c474207b47a03a00041c80020e28ee06c43f03521f01a00020c4678489470038000d2200244d28de07147034400052251bc51001026947545ea3a22951ccd1a8d668a31224620592280029128c647d45223da390a551c451a8dc09546d046a3212651491728b08a946b354a3192e0cf49128d0688412234a2b1a8519091082449033d35c 12 4095 5 31 11 2047 25 33554431
def cc_2_164 : Nat → List (Nat × Nat) := unpackCursorV4 0xfcbf83f0764ec1d83b06a6d41a83506a0d41a82f35e0bc1782b2560ac0a5d402804c2980b416018a30012801 0x634a4e128a4c124a49028a47824a4e23c761124000c28a47024a4d15ca4c94ca4c13c000d2ca48818a46814a4a25ca49a4ca4923c000d28a48924208024a4793c00052ca47018a46814a51a5ea5125da50a4ea5024da4fa3ea4f23da4ea3c80692da4d92a000d29000d28a4b926a4b125a4a924000d2132e82da4802a000429000428a46026a45825a45024000421a38344a29358a39b54a2cb44a29a3ca44148a43944a43048a4284419e34c000d3878993400043822783418c234000d38787134000438225034000644 11 2047 5 31 10 1023 24 16777215
def cc_2_165 : Nat → List (Nat × Nat) := unpackCursorV4 0x9804c025052808054002000f827c03e01f00f807811a88d005842a095009844c026013008844401e10f003121800618300006000 0xa5f11a52f44d298a69d4c434da6191d53088da9822754bf136a59826ae6c1169780754bb03600052e52e09306008a94b3340a6922f52ad17699a6bc73e35da411ac9cf4d569a26a54d0351a671a85334d3a9966934c9342a631a0d2e8d0067c4bb46125919d92ad2e494696e4934b6241a2a91d52d48da9682ba0019599890aa80065467a829b30d145a5902e80021657320aa000851645824ab581069604b94ad23ca54892529c0a00014894ad25400051a52689729524a949425ca5392a5288db295e6c94ae25ca5612652ac8f29542514a8124a5301452940900014a949a124a4a0140002912932249493028 13 8191 6 63 11 2047 25 33554431
def cc_2_166 : Nat → List (Nat × Nat) := unpackCursorV4 0xd45816e15c0b43682d03726c0d05a0267444804e11c0304508a0102200384700e01062004008008410020002 0xcf0d42998680412238000c9c3d204d0001070481034a5c12a00029100014694e245ea70a29515cd2a9be68d4de256a6912ad37493a9b849b4db23ea6d11ec0404b40032534d9125000c9099940b40010534d8025000410d1588f29ac8d94d5460a6a228528c9b29a44b14af250a2a91e00029729704994cc340a2b1240c608d28ac4754cf23619e1ae5330d300016b94cc34ca651ae52b48e29902694c7038a6009252f80a29802494bd028 11 2047 5 31 11 2047 25 33554431
def cc_2_167 : Nat → List (Nat × Nat) := unpackCursorV4 0xa408eb8e08c18c08c08c08c076b7416866806806806236206206016006006005a327a2412021e1145086061022020001 0x28b069d45d34da6f92d52d495aa0049d4ff24da7f12651f88fa8e647a92f0393a5818d3f09129f68bd4fa452a399a751fcd369f249d4f824da7b92651788fa8b047a5080391b4018d3309529ea8c14d645ca3a228539c9a29444c14de2540005aa53c84d29e2070000a54180a2853a85300032814e445ea5122ed3ccd669e06a273e34da779a49cf4d169006834ee259a769288cf89369d849233b245a2f920cf5457661e2ab3d314d000ca4d3ac514003282c8c05956b828b38c1340010934e9045000420d2c09529704a8000a4400051a10488f0003250ec212400041410400929ce6d94d2364a2b9a653989729ca4994e423ca6512253309506784894e024c 12 4095 5 31 11 2047 25 33554431
def cc_2_168 : Nat → List (Nat × Nat) := unpackCursorV4 0xa22a209479409028e18e08648418408217a47a076243a4013a33a0289280261260260260260168160068060003000000 0x547c9328d04794cc454a8e91c533c8d2a36271518134a8a81c54480d29824a951b244a600a254648d297e2a9518134a8a01c52f891297a289516344a5e12a5454912a282894bb154a8909a535917aa448bb47434da909a55480d1aa3c68b4f525da7092d532495a9a84ab4ba254a3a126d38492aa3848d4d5245a67122519c8fa8b447b51a14aa8b8a3339017573e0ab51304aa8882319a80b686804a33c340a7da2e51d1142a1e4a94e635ca869aa53b89b296e4c946624ca3091e53908e29d84694ab23019e9ae542d1b29aa8c150a26ca3291e54245b2a102c150706ca8303052b8d72a086a94ed26ca5b132517c8f29564714b9234a7211851ccd328b069150225c 12 4095 5 31 11 2047 25 33554431
def cc_2_169 : Nat → List (Nat × Nat) := unpackCursorV4 0x98012c0a5804689880b10021c0c20339967004d419a01330266009c61282250048046c48d80190432006400b8215042a001c70380060208080020000 0xa9f0260002102a842b8000950aa003654fc1907400a84da04445c81a54f40b2a78048000c5c1f71ae1ff0970842099538040a9c8260002562a702a842005caff22fd7d917abe68b75f045aaf5a2bd74515ab968a75c6452ae01afd6f8d6eb706af5b0353ab31a7d580d3a8b869b5aa25fad412dd68496ab204af577256aba129d5bc93eace49d47624dab791fd59c8faacc477560239a80919d3f48ca9ec4633d615f9d50adcc6455e5b82a755f14faad8a6d56452c0032935541477668a2d53c50c00328325513f8fc89dc4fc4de1d426706612f7cf095ba7c49db9e246ce505f64682dae8815d5b00a754c04faa1826d4ec12c00109353a04720f822d4dc10c001082a2303f49801d9fe00dce980666f502f2848158fac09c6d20462d101f12580d848005c10a027523350a91230516cd22a6a4a833d24ca919ae54bd17aa448bb4fb34da999a2d38896a99a4ad532246a98922d1a48fa8b647a66b02da1a812d33095067848952e23ca97a2e5394d22a5a6894f326ca6593252089329c84914ef244a5592053591b2a564d94f215ca640aa53c497298e4a952256ca2d1ac52b0d22a526894f026ca6313252009329564914d0244a7212054a0522a4e289526048a92822548c9529864a951d244a6112a533c8d2a32269516038 15 32767 7 127 11 2047 25 33554431
def cc_2_170 : Nat → List (Nat × Nat) := unpackCursorV4 0xd60d41d40a1a9e19459409028c28c07a97a07a07a07436e36e06e06456405e35c15a15435405214660be043040002000 0x3b98572abc8bd31b45aaaea2b4f69149ae069a001b496b79a28006d05d0c49a001a4978512280069067ae2bd2de15276d0a33a0c5163f42751401367cf8953a8049824409a000849aae02280021045a803a121015aa90a255689700034a0e831547bd0a247504d1db62b955315076a81e55440c2ab0ad1557560000e2e3a88d722844b8eda14caa80a05558172aaa0a1553450aa90a655441300034b155025476c8ae0003172a9c29154d144aa102c10841506146b8000b5021402e048c510003698000a40066026022004030c07954613eaa28993b480f811006493202a3fd013552d17974c8b554a4566762290c0cd340016923023450005a08e849340014924472450005208488536a92294001949000ca4552051aa8e28b544144000ca0b3981795b40a44210461d0022a4c40e8ff206c50a02a1f60130b4807810e02554105ca9c82254f8072a82098000840 12 4095 5 31 11 2047 25 33554431
def cc_2_171 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c39c09c09829809809426b56a06a06626606606416405485215204e24c14824804422ad2242011e11e01c11c006b003 0x1580350abf92855f0172afa4a157c050abd1a855e4942b1e8bd57545dac59af55b8d66b1c6a558d351ac61a8562cd3ab14693588342ac39a0d61497aadc4b3584252ac1928d5888fa8ca47b58115eabf0a955ec17aaf00a557625caba91e51c08c28c68b946b34cab092451cc902ae6271572134ab881c55c00d0630498001a4cab4812002453000149947023c0040a655a4062ac269d45334dab712d55b495862249c31224d00052651648fa8e647b56c12aab589355a80aaad004d45335cab09a65160d028b247833d244a341a251a0d42aca8bd564452ab19ad5588d5aac269d46334d188927103093400149946b23ea2c11e8007172ab42b0eda154 12 4095 5 31 11 2047 25 33554431
def cc_2_172 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0a9398e6090a4090240902228822080a004b920318b124881200801c4701c0610cc120400100000 0x6786814682480005ae565c542b280b959b45cacb0a8564c172b366a0000b48acba2c5659142b28691593340ad023652091a2b3e8c959e460acea2c5671142b346d9599360ac792c55888e2b302d9595160ac90365644182b0c6b94cf350ac10ae5600542afa0b957a050a341a651a08e699e46231835cac492e561894299e6a157f150abc8285158d32a5c499582250 10 1023 4 15 11 2047 25 33554431
def cc_2_173 : Nat → List (Nat × Nat) := unpackCursorV4 0xdcf70d8760d4750b26c0ac6b0ac2b0ac2b08a62084610805f15a5604cd2144501401003c45a14005 0x2b7e6b956e23ca6f9180002d700016b15a046ca30a34567d192b7a8c15bc458adda2856dcd42b744d95b926020911856dd1928ce8b95b635cada91c56348d2b682715b3134ad901c56c40d00016a951f34c0005a856bd1a2b5c8c15a045cad6a2c567d1529008a15ac358ad59aa5694952b1e6c9563348ad492e5624910630468318350209126569d17ab4c8a556334ea331a6d69495ab1e4ab5a424ead1926d6888fa9be46433d35c7730ae00065408500b8000850 10 1023 4 15 11 2047 25 33554431
def cc_2_174 : Nat → List (Nat × Nat) := unpackCursorV4 0xc205b1ad816c0b605b02b0b580ac05602b01580a22ba5dd00e807403611b00bc75c0ae01682b401908c005822c01600a04092001 0x15e045caef9ae5778971dcc2b95d905c000c280003172bb86b95db25caed02e5764142baa6b95d425cae98ae00065408500b95ea45eae622ed7a4d7abd06bb5e735caf312f5794976bc62bd5e215daf08ae0006565dc82ab5dd152000ca88006542bb00bd5d705daeb02e000216484e0ab5d20520004288002142b368b95d035cae78a85738172b94ad95cd564ab222e5730d72b0e4c9575238ac691a0002d51d086a15c445dadda2ad680d7ab946ba88434ea2f9a556f4d191066855ae25dad312d562095ab384ab564249a7d120d2008f6b4c474457239ae491b56788d6b184684562319d60accb7c5467b427a001939ae409a80064c59e20baba305567601e80020e6b8e06a0008310005aa0002d02b8a8d15c4460ad022e570d162b3e8a945f450a349a65708962b824a8318234 13 8191 6 63 11 2047 25 33554431
def cc_2_175 : Nat → List (Nat × Nat) := unpackCursorV4 0xb46b21b20b01a65a60a60a227f27c17a16e66c16c039a3803423023001e91830e50e00e0083080080004000000000000 0xafaa345729182b3e8a95ab354ab29a657049500016b8000b4c19e9a63dd053000328049f04c00042057e05300032815f445eae522ed7f4d1abf868b5a725aac592b57ec91abf448b565239a7d918bbac5340032935f9145000ca090b01340010935f7045000420d740d506304695f556caf52b257d0d72b144c956e23caba9183a14d62b8a8bb5bc455acf9ab57a8d5510669d46134aae19a32210d0ab5e4bb59d255a4111e91588e6b5a46a4572319d68accb8054663627a001939af909a80064c59e40baba40555d301e80020e6be206a000831af022c573d142bb86915ce340ad023657a9162b9a8a159a36cadd13657bc5b2bdc2c15ed06caf60300002d72bc02a15dc05c0005ae5790572bbe2a15db05caea8280003172bbc2a15d4050000e2e5790972bb40b95d3050 12 4095 5 31 11 2047 25 33554431
def cc_2_176 : Nat → List (Nat × Nat) := unpackCursorV4 0xd5217e5aa4b5205a303400e741ce809d01360a0cc41808202fa15f403e80760eea05c81b7836f00de01b80b7006d02aa615402a015400a801343804d 0x162735ab129ab518897ac484bb5bd246b11122d3b08fac4247b02512d000c94d88049400324268b02d000414d87c0940010435a045eae622d567d15abe88a545e34e2061a6d5d496ab4a4ad47e24e189126d1f88fa8bc473459232a35918bb64534003292e83145000ca090801340010923a0045000420d35917aa5e8a547f34da2e9a55164d1a8d668b4a325ea5592d537895a9c84a431224ea3f92690308fa8ba47ad6e12d000c94ba084940032422ff02d0004148e7c0940010430192548a292600068f2c34271022134b0989258688f0003460e8a134000d1e40884b2c242400e612412800c4f8097ac2e4b531f256b0b1290006939d92494e83246000d2135b88f8003474001a366c291947f052a28828d02b13e6e909940884b9ae025b61502d000414849409400104224f019045808d84c4b00034716122346bc0aa4788531ae02786782543ff92600028f2c2025160f124b0681c1a100d2c0804960d13c0004980ea40d000147868402cb01810000293000146960a45eb04a2933d897ac104b4bad256b0392900029388384943a02460005210bfc8f8001474000a3619191958184b4003252125125000c90a4d0128ffc08c69403e1b68191a100b860605b60402c00049c580c4d2c040d960106418782a231c1306060796c445fb5fa2f5af916ed788af6b6453b512295a84d7ed3e6b769835ab491abd9e8d5acf06a767334fb329a7595cd36acc68f560345a351a1d144d0aca64bf64825eb2212dd8f496ac724af62d256b14129d87894aacc48f61d246ab0122d1a88fec3847d45123d9ee8afceb856e63a2af2e115392b0a7c7ec52e28628f0ec14383389fbe804edd4626edd1133b0d897c0804b6c32256001929b0c093d850496c2224600192167982fb23c16d7520aeadb053512027a4cc12cffa08e74e04337b01f942c0ec7de06e36c033b070179a0c0b6c18056000829b05813d814096c0004600082116a80f893406c24802e089013 15 32767 7 127 11 2047 25 33554431
def cc_2_177 : Nat → List (Nat × Nat) := unpackCursorV4 0x9607707607607606496216206206016005e15c15a15a05a05a021d2001e11a21810e50c10c00a1062060022001000000 0x590d17ac848a5460256b1c12ad70c91ac8248b4b923eb2011ec09c4b400325363f125000c909a380b400105363e025000410d8f11b28ce8c163b45ca2b9b45194d92c746b146226cb1c12c58ac9400014b963635c0006280cf4d700014b963845ea30a2ed8dcd7abd06bb5e735c4421acd67cd56c646a4883351b1a9a758d0d36c6668b63234219f12ed2ac9646764ab4db251b18924d8c0906c5e2ba00195998f8aa8006546c5c0ba0008595d682a80021459ee09abaa045b1612e588c970001498000a34b121b658acd92c544a962924ca3091e10488d2c4c4b8000a54b11922588c970001498000a34 12 4095 5 31 11 2047 25 33554431
def cc_2_178 : Nat → List (Nat × Nat) := unpackCursorV4 0x9609229209208e28e08c172d7207207206095e15e05c15c058258056156056052219d161141121085061041021001000 0x59784d2cb607165c244b2d8a259644d2cc88bd663452ab09a35178d16cc448d661245a7b92251fc8fa8a447b65f14ab2e8a3596812acb008d65646cab2a2e519d142caa6d1654358a329aa591c9a2c484c146025400062a58989100014a96232442091ae592853000328145f45eb1222ed948d76ca26ab5a034d4421a4d7f0d1510668365025ab2792cd93095ac9c4a233e24db26925527c92693a49164c24619d922d3909067c029a001949b258a280065059f00babab05567b0268002126c9208a000841b1612a000293000146964736cb1c1b25918952c8a49945f23c19e92258d8910001498000a34 12 4095 5 31 11 2047 25 33554431
def cc_2_179 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a28a08a08626136004e94e04e04e04e04073c23c03443403403023002e12e02c12c02c02820ed0e00a2024020020001 0x5a00942cfe0a167d350b3e12e5a4517a8cc8bb69035eb391acda3cd4ad1c6a368d350b459a75a24d0ad0e4bd68625db26127589490ab4a46d562235b420af5a0454acfc0bd67b052b271b658c0d92cf24b962a254a3312651848f29c84714db234a2f9185584d528a46a1502244b3b8a459d8512cea091674044a2b1a654b88d2cdc25166c124b3501459a0092cdc469667034b3609259a88d2cd0249667028b391ad59c4d5a8ba69d45234da3f1235584916ce046d66f235a7f11a59b44eacd626d66903ab3301b51a0d12a3e489660138b2f09a59700e2cb2069660244 12 4095 5 31 11 2047 25 33554431
def cc_2_180 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8388700e00c01801d9b81700e01c03804d2981111a4302508a0121240404800a3102200308600c000c00000 0x5a28912d184894e0234b4f22f5a7514aca06bd65535db1d1aad89cd4aaea68d563345a3292b5a44956d3849d69b24db4d122d15c90ac4e47b45723ab2a11b5a648d693a469468344b1e2365a5d182d226b1562344a879365a585b2d2a2c169406cb498305158d72d104b968515cb418a85a00172cfa0a0318234a6791b51a08d6d186b968a35cb4412e5a08542cf80a1456340b429285a0cd42d044b967f05c 11 2047 5 31 11 2047 25 33554431
def cc_2_181 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a49a08898618608608608607497407026846616226205c35a15a05815805805235205205204c34c04a11d714414000a 0x146745cb391a6515cd02b6c48946946cb5e9b65914d82bf84d9461268acf932517c982ca24b9633254a2b1a05ad55b28b46a1654348b5d9a256fc912d742916b9144b5c0245adc1128d06896b0244b5689c5aac4d2d500716a403419e126533c8fa8ac47b6b0238b5509a5a9c0e28d06896ad344b5591a5aa84d2d4c0716a8344b539225a98512d4846946945eb5aa2eda74d6ad126ad66334db5a1a55accd1ad6468b6b1344b2112d58c895ad5e48d6ae245a9791f51688f6d582956a914667d82eaec0156d4a0956a3046348816d824096aca8b9663450a329aa5428952d228c9563454b279b658c4d92d404b9646254a2f91e52ac8e293e469461230 12 4095 5 31 11 2047 25 33554431
def cc_2_182 : Nat → List (Nat × Nat) := unpackCursorV4 0xbb017602ec05d80bb016a1ad405a01b401640ac805802b0016002214440086050c020c1c1807f08fe01ec2388a20a240005850b0016002a045400015 0x5b78d72dba6a049f25cb6e1285b6c172db40a03f334c0d10945b5849053c0596d4024b7c1a7dbdcd2edec68f6ef343b76927dbac92edce48f6e6243b7091fa4d88eca8246e698233b700a7db7c52edb228f6d8143a3b89fd9d04eeae026f48513340c89795004aedae24e3701239f2827cec412e64808f2e404392c01fc7f80ee29006f0ef033b6a817db4c0aeda404f6d102383480fbe8806dd4c02edd4013b6781e51ec072d9a0796cb01cb6480a00064e0012268000838b6581a00064e0012268000838b6481a0006922d9c488000948b660a2139817074209871a034b650165b200928f40397fb45fbfca2ddfe115efda8a77ec35fbf31af5f7cd6ef9a6b57cc357be31ab5ef4d4ef546a548434fb0e1a751b0d36f4a4bf7a425bbcb12bde5494ece649766524ab2b924d5bc91eace48d484243a36120d5bc8deace46d61d2359f20afcec056e6462af2e315392b8a7c7f452e28e28f0ee143bc909fbbfc4f6f1e27778813a000c9cddd84e2eea26f769136bb289add084d2e76266001931834097be844add4a24edd312367e02fb24416d7660aeadd053512827a4d412d00208e750043b9b01f90f40f6e6407772603a00041cdc540e2e2406f6fd036b7c81adb400d2d8e06600083137b81794300ac7e204e36e02316b80f894406c24c02e08c013b5aa3058a4d62d8a6a945b340b2913658d0992b404b9461258af412a517c9429f849946745eb5aa2eda78d6ad166ad56534db619a55b08d1ad8268b65625db2192d58d495ac764ab56524db219255b0091ac7848b5e7244a6b11f516c8f4d2405b60a025 15 32767 7 127 11 2047 25 33554431
def cc_2_183 : Nat → List (Nat × Nat) := unpackCursorV4 0xa813d5dd06e416e11588a805402809400a005002801400a003471a00b0858024212009004801440a005002801400a00014000000 0x2dfe07947901cb8892f5c3496ae184ad708252a4292751b4936e0e47d47a23d00051e599852acb0293568146a368a0d5a049aae024b70602db828155c100a6e06051702026b80812dc00092dfc04230934c0005a2113c0d0894068000a3806881a3414d7adf86b4bbc356b7d9a90bfcd38001694000b461821a1108c8f40014723a0235000518dbe84f4003272129135000c98b3f41799260b4bb405656f829288013926c0945410463a882111000f874207a54002e2868150fc80986e00442d801e12980d049c05811c0256f5340b7aa2a5bd08f09024696f3128b790925bc40a2de00496ee34867f1a25bb09318844896ea15c5da8a85ba4172dd00a16e515cb720aa28584b2dc60316e2014 13 8191 6 63 11 2047 25 33554431
def cc_2_184 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c346023011808c0460230100680018a0c0060024312009004802400e107003801c00e005082800e1840c2000820010000000000 0xb91238b90a34000d38b90134000438b8f834b8db5cb8d350b8c95c000d50b8c05c000450b92b4fb9234bb91b47b8f343b8ea4fb8e24bb8ba47b8b243a3d23fb3aa3bab8a37a43233000d4f000d4b000d47000d43000d3f000d3b000d37000d33000d2f000d2b000d27000d2300044f00044b00044700044300043f00043b00043700043300042f00042b00042700042300041f00041b00041700041300074cb8a138b8993422003cb83838b66030b6ea4cb8823cb87828b87024b85a3cb79124b85028b84824000e3c91a124a3c024000e3cab4924a3c024b3393aab4936a3c93ca3d92c 13 8191 6 63 10 1023 24 16777215
def cc_2_185 : Nat → List (Nat × Nat) := unpackCursorV4 0xac4ac0a4490a8c28637e476462a6206205c35065005004844804804043c23823233202e2017000000000000000000000 0xd38b9f934000438004034000d38b9e934000438004034000e48ba02447c295c74314c85b134a3e92c000c48b7f044b9f018b9e014b67934a3c8341faa4c000e3ca3c024000d38004934000c38221034000e3c004a34b9a0282208241fbb5c00074c501a34b9d148b9c944b9c138b9b934b99848220044a3b834000d38b9a134b66834000e48b9aa44b9994cb8394400054021f844b8d34c000d38b98134b85834b90a34000d38b96934b88034a3d934b7f834a3d934a3c834a37a4c000e3ca3c024b2d939a37931b98b5eb97b5ab97356b96352a4334ea3734db34a4ab2d249ab5246a37241ab5236ab8a35b9593db9513a000d39000d38b94936b94135b93934000d31a3b836b8383521f034 12 4095 5 31 10 1023 24 16777215
def cc_2_186 : Nat → List (Nat × Nat) := unpackCursorV4 0x8204101d8cec07603b01c84e40700b801c00e007003801c00e006433201900c80640320168ab405a02b09580ac00740300006000 0x176123c7a411a5d804a2ebe24975e028bae8125d645726502a124812cba99ae5d48d41ee84b9751250ba802e5d3c142e988b174b4507541a65d28132e920801e402cba30125d90d3eec6697762347bae1a1dd6c93eeb4497758247bab921dd588fe3fe476fcc23781a119dd5453eea829774e147ba68a1d1f04fecec277572137a43899c5884bdf962577481276eb091b3fc13d928096bb6047570021a8980fd26e0768020373a9019dd1c0bee8a057744027ba18119be007ca1c0363f40171b8809dd044f2e7e03173d014 13 8191 6 63 11 2047 25 33554431
def cc_2_187 : Nat → List (Nat × Nat) := unpackCursorV4 0xf007803c01e00f00780390dc80954441a20110088044020090008004002000f04780255d2028c144080880000000000000000000 0xbbe35cbbdb50bbd15c000d50bbc85c000c50bc3b4fbc334bbc2b47bbfb43bbf24fbbea4bbbc247bbba43a3ea3fb3ba3bab9a37a44233000d4f000d4b000d47000d43000d3f000d3b000d37000d33000d2f000d2b000d27000d23000c4f000c4b000c47000c43000c3f000c3b000c37000c33000c2f000c2b000c27000c23000c1f000c1b000c17000c13000f4c78493cbb5138ba0130b94038b80834ba924cbb9a3cbb9028bb8824bb723cbaf924bb6828bb6024bba25ebb825abb7a56bb5a52a43a4ea38a4dbb523ea3ea3d000e3cb3594ab2e949ab5946a38941ab5926ab9125b9c82db9482ab9a829b93828b81026b89825b80024b670217899347871340691349f535ebb435a996b56bb3b526b734e000f4a000f466b8b4276e23d000e39741a35000e319f315e9d995a99395697315292994e8ff94a7e614687894278493e74313d7e592e7d192a7539266eb122bb303d00043909483500043116d01d12a019094015047811 13 8191 6 63 10 1023 24 16777215
def cc_2_188 : Nat → List (Nat × Nat) := unpackCursorV4 0xd00c84c80c04c00b84b80b048f18457c474460a6005a34e64e04e04644604603e41171001000e10e00e00e00e00e0007 0x7ba12e5e78952e320516db024000c9c5e704d00030716da03424f92e5e68952ef2051750024000c9c5d3c4d0001071798034bd1a365e89182bf46d9482368acf9b25200d82f406b979f354ad291a5e745b2f362c1778138ba709a5e641b2f2e0c1717038b6c81a56a4912eee29174d144b8b0245b60110003270f0613400041c00200d0001470008234bc881c3c0c0d1d526b8001b4c91991a5e40521e1228947c134b958245c18112f28071793034ba089a00060e2f2206979024cbb51220006901e10288001848b820225decd32edc268001838bc681a5e088d2ee6268001838bc501a5e38d7af186b578b356bc49a95220d3a8e469b66d24ab2f924d5b091a8e448356c236ab991ad1f04daed426af07134b9d01edca80e8003072001838b8281b5c500d6e06068001831bc21a05e11152f06471782234000c9c5e044d0003071780034 12 4095 5 31 11 2047 25 33554431
def cc_2_189 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe4a2ea019e19459408c48c08448408408408407c47c07c07c07447407404394013e13c13c024c186104046040021001 0x28e001046978a038bb601a5ef11b2f888c947445cbd49ae5208d32f84469789148bb58a25f044e2f8026972c048b840225efc0e2f7c068000b540005a200028f2f722517b7124bd98145ec0092f72468f0e134000c1c5ebc0d00034797b7124bd90145eb8092f66468001938bd909a11280d00014797b0124bd78145eb80929066bd7bc35da779a75eecd36cc6493474241bdd11b56788d6b18468f0c13dbdc09d00064e40032717b6136bda89aded04d000326244903dbd881d00020e40010717ad036bd601adeac0d0001062000b44a7e1ae0003152f528b17a8454bd39b65e98d92b406b9482358af29aa5200d42efc271755134b8e81c5b800d2aea689576244bbe8a45d50512e380916df044bbe09c5d4c4d2e360716de034bd0a2e0002d12ef6291752144b8d0245b74112f426a0000c50 12 4095 5 31 11 2047 25 33554431
def cc_2_190 : Nat → List (Nat × Nat) := unpackCursorV4 0xc25c01c00b84b80b04b00b00b00b00a84a80a80a80a04a00a006f95e85c15a1581580580298280242240186104084004 0x16897dc148bed0a25f58122fa6088000a3cbee1a63c4c4d00030717d2034bed12600068f2faa0517d1024beb1a600064e2faa26844f034be992600028f2fa40517d1024a409ab5f2cd569a069d7de34da671a659c892aadc48d7dd236ad691abc444f6fb6274001939000c9c5f644dafb026b7d7134000c9891380f6fa807400083900041c5f400daf9e06b7ce034000418d20cdb2f966b17c4350ab691a5e2c4e2ede26972e038b8601a0002d700016b97c3234be5a2f5209174e7c6bb4ab35939e9aad374d46f946937c9341af292e915c966b3e4aa456251bd3126de7c916ce247556d236be40ae800656665a2aa001951be382e80021657780aa000851be29ae5f0c8d2f866a8000a38bc109c5d7c4d2e420716f2034000c9c00244d000307170a034000d1c00248d2e5a071709034000c9c5db44d0001070008034 12 4095 5 31 11 2047 25 33554431
def cc_2_191 : Nat → List (Nat × Nat) := unpackCursorV4 0xd4039e161a4c0067f02e631b4335036608cc0188231005e08bc016822d0056088848f041e003b027600ec01c8221303e087808d0416082410382000e 0x17ff02c00049c5ff84d068e0d8abc04c18281e622d17f1128b7887457c40a29e14cd7f09c6bb82c35bc101ad61e4d5f0cc6ad854355bca9a7d9e0d2eae868f503343c2992fe14097b09c4bb84d24fc23127610c92ec3c495842247c1c92360b890e91248582c23fc1391f60808f68082bf3b415b9978abcb9c54e4b229f20014b8b58a3c3c850e0d427efa413b75589bb75c4cf03e25f03f12dc0e89580064a703824f817125c070918006485a540bec9505b5df82bab8414d44e09e93804b4158239d4c10cdf207e51003b1fc81b8dc80cf01205e6a402dc0281580020a700804f800025bfe81180020845b603e25501b09500b824004ea566a94d634cbc389c5d904d2e4a0716f8034a7011a5fad1b2f948c948034ca559a45284d129046817fa238bf211a5e18522ec6289724048b7b8225fdd142a6a6d9785138bb109a5c8c0e2dec06952345cbc20a45bd4112f06271760134b9101c5bcc0d00032717f5134000c1c5bc40d2fe6470f48234b9001c5bc00d000327175e13400041c5fc40d2fde470481234bc001c5d740d2feeac97ea46cbe4a3254bd1729046994e4348a6e9a25200d02fec4717c2234bbf8a45d70512fe82717f2134b8f0245bbc112fe00717ee034bf29b45ef0d829026a947534cbc709c5dd04d2e620717110340005aa5fa053000328148045ebde22edfacd66fd46a273e34da509a49cf4d169c86837a725dbd012ad6809348ae4935fa24522b120d9908e68ea4633ea14d000ca4dfa4514003282d0504d000424df9c1140010837c5354bd09a600028e0003270009134000c1c5c3c0d0003470009234b9801c5c380d000327177213400041c00200d0001470008234bc681c5dc40d2fca8d97cb464bd11ae5200d32adc4897e4234bc60a45dc0512fc62717e2134b978245c34112fc20717e0034 15 32767 7 127 11 2047 25 33554431
def cc_2_192 : Nat → List (Nat × Nat) := unpackCursorV4 0xce1c83c23c20c20bc3ba187a8608038008007c27c07827806696606226205e24c94c04c04634033a338136134101a000 0xc0b124c0f23c000e30749134000e3c82092cc0a920761124000428c0d02407492474b25e000e5a000e567a725292da4ec0da4a8b8246c0ca426ba23e000e3a000e366cb2329f615e97415290114a8b614682413e6ec13282092e6b912dc0c02d00042909602500042112c019049011c09944c0b12cc08818000d28c09924000d28c08924000e38c0aa346cf16cc0a15cc0915496094c6b913cc08018c07814c04028353824c03818353014376a6cc06a5cc0625469224c00063cc05928c05124c03038352834c04244c03924bff824c0313c0005301d903400063c35282cbff0200006542080240006341db25e00065a000656242252514a4ec01a4a416a46c01242185a3e00063a00063619d232c0092d000d29096125000d2168485e57105249d04a41604635e03e1b983235282e18282d12b81a095816 12 4095 5 31 10 1023 24 16777215
def cc_2_193 : Nat → List (Nat × Nat) := unpackCursorV4 0xc03c00c00c00ba383c8207a47a07627607607227206e26e05c95a15245205014e14c12161e11e01e01c11c01c00a9005 0x60d88e308026983f0381831a200065230762895a045e44222d1cf515abe88a584135ec1f1a95888d3a8be69b82125ac1e92b0c489368c2492311245a5c920d8a88e6a0846383c14d000ca4c5c051400328325c13d8b689ae0e813400109282d045000420a4ec0e4eaa06383824cc1b11e60cc49306205183624400051a526493306648949324cc189225280d7306e6a94ed26cc1a926517c8f3068251832124c1801460bc0930564b982246cc12a3260b4d930544d982b25400052e00028d30466bd82a35dc149aae0a0d4a8cc69557534619d92b60a49569ba49d46124aae192352ac9088ac47d82823d6ba09680064a5d3424a00192118581680020a477404a000821c1212e609091304c6ad825355c1192f6088976c4e49582124622b91b11588d400146906026c9fe12600068f303c271041134 12 4095 5 31 11 2047 25 33554431
def cc_2_194 : Nat → List (Nat × Nat) := unpackCursorV4 0xc40c21c20c20be2be0be0ba2ba0b819ed9649419216b46a05c75635605605605035004e11ba1811610a6024001000000 0x30bc2b985c450c2d92e6164d430b02b985625cc32a2f619114b09e6bd85235dc3092f61809770be4b982923ec1291ee17457b0b42a585705ec2a8296088da309e6c9826354c1191e00029500016b845645ec2922ed680d369de6935fc345a401a0e08c96b0544b3851256c29128e14491867648ae9614d000ca4bd605140032823b604d000424921c11400108384f356c169aa8cf89588ac4aa000a54c1511f60888f708a4b14a0250ade9220002d1309626984a0381839a0613117b0928a548335e4421ad1cf4d5a9006a54e434ea501a6d9e492695c48231223da6d91c8c448d695646325d14d8b78a2c96c4f4003273848135000c98a4f0124eac082a2903d00041ce11c0d400106383824400051a6114d72c446a962734cb2713661109329c84794a125cb1112460dc903042478000b48 12 4095 5 31 11 2047 25 33554431
def cc_2_195 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0340d0340d02b9a86739c27085a108421080600801d3741d06c9b06c1922bc9118c601800600000 0xc4023661fd18309e6b9825358c3f13661f45b30f82c187b06cc3d03061d89730ea4b986f150c3482861d89730ea4a187115cc370a861b01730d00a187115cc379a861b89730d60b986c15cc3582861a4d430d04b982545ec1422ee1e0d7b0ee6a587425ec3992ee1c89730a249d84f24db1291d60f48db0e02bd86d152c3502f619c14b0c64b986225cc2e0a861641730c66b9862350c2f0ae616c5430b00b9856050 10 1023 4 15 11 2047 25 33554431
def cc_2_196 : Nat → List (Nat × Nat) := unpackCursorV4 0xc4014e769c05380a7014e029415280a5013e1a7c04f809f013e027c04d057250375c68089081200220444008011000200038106020c0000300000000 0xc5822f624d17717e6bd8be35dc5e9ae62e8d6716e6ab8b6352c5a9a8e2ccd431624bd89425dc5892762c09270ce485855241b3d91d55e08db15a2bd8ac15dc558ae000656714e2ab8a4152000ca8800654313e0bd89e05d23002e62689731324a1897238abd11a00064e312c26800083819a01a6248d731226a189015c000ca8003017313869f89b34bc4c1a3e254d0f12849f89324bc47923e1e890ef2e47f69323bac891bd4188cc00329e00194b000ca3800650c00327e00193b000c9b80064cc00325e00192b000c93800648c00109e00084b000423800210c00107e00083b00041b80020cc00105e00082b000413800208c00103e00081b00040b800204f3768bf9b745ec13a2ee8e0d7f46c6bda3235dd0e9ae684cd6ef9a6b3a0e357ae89aae81cd4f4066a59ff351cf11a8677cd3f3b26979d3347ce29a1e70897f37c4bd85025dce1127e6f893b3764979b7249c3c921e19890b0a848379623fb4911dd9e88eab2046f577236a82919e6d057f3482bd99f15dcc20ae65d056c0032b39671577918aae57c54f2922a4001951c9d0a8501453e76a2973311479748a1c9784fe40627717513787a099c1ac4bdf4a256ead1276ec891e4d417f2260bd90f05dc7802e637416c0010b38c905722f82ae30014f13a0a4000851c4702834ac13d92c096bc1047571821a8ac0fd27a07682f0373ab8199be80bca220563fb0271ba0118b7407c4b203612d017049809d6249330886b188c354ad012e53909629064a945f250c26126610491311448988826cc258a6610051309449983f244c1a9a46218d130924b983e254a40126517c922be84894e4240c428a46210513106091882044 15 32767 7 127 11 2047 25 33554431
def cc_2_197 : Nat → List (Nat × Nat) := unpackCursorV4 0xa45229148964a251056eb0d80a4502491288441b0d068341a0d04c241205828140a05005 0x189134c000c9c62f04d317606989235cc4d12e62e45700032a18b805cc491ae62c897315c2b98a5150c5102e59f4922af248957a234c5912761a490acfa4758b42360005ae62c89400014b8001c5cc5792e62b89431420b98aa35cc549a862405731500b98a635cc529a862405731400b8000c5cc5192e62889431420b98a0050 9 511 3 7 11 2047 25 33554431
def cc_2_198 : Nat → List (Nat × Nat) := unpackCursorV4 0xacd23a133c6780e11c0335660cc16b2d05a09d9382704688c1182303e8478881102204408811022031424004 0xc709ae6380d4001a2b8001950c6f82e00021431de8d98ee460c7693600069831d82d80009601d983213bc1531d20998e604461681a63880b31bc04988f01c19e1ae0cf4d431a02b98cd15023302e631414067a6b833c350c678ae63305408ca0b98c4050c6d1ae63585731a62a18a305cc6c1ae2f209731aa2b98d2150c5102e000717001a8a18d625cc6a92811901731860a18d335cc691a800345700032a046305c000c2800071731a04b98cf250c5082e6334d731986a18cb15cc5002e00035b08008d98dc36cc6d9b06364d731ae6a0bc726cc6a0b6634458319c2b98ca150c4f83611881731820a18c535cc621a8630c5700032a18c205cc64236631d18318c4d8001a60c4f0b600025a31822c846106cc489ae62bc57314c2a18a305c 11 2047 4 15 11 2047 25 33554431
def cc_2_199 : Nat → List (Nat × Nat) := unpackCursorV4 0xb005802c01600a23d006801400a0050028013829c04c09250804362971090a4802400c186003000c306003001800030000000000 0xc7fb44c7f25c2b1a54c7e928abe924c7e028c7d8241feb4cc7a15c0d515015002cc79024c8634f572b4b3623472cab43c85a4fc8524bc84247c81a43c8123fc80a3bc80237c7d233c7c94f1bb14b6891472ca143c7c13fc7b93bc4f937c3d933bcc92fb4a12bac9127a83923c7b04fc7a84bc79847c78843a0303f9db03b99903797503392f82f90202b8bb02787a82383601f7d301b7570176ed013c6c044c7282cc70824c4901c278054c6d044c7202cc70024c4881cc65854c7583cc74034c4801cc61054c7503cc73834c7181cc6f81419eb5c19e350c7595c000d50c7505c00045019eb5c19e350c7415c000d50c7385c000450c72b5cc7235000695c000d50c7185c000450 13 8191 6 63 10 1023 24 16777215
def cc_2_200 : Nat → List (Nat × Nat) := unpackCursorV4 0xc405e12f01780b22d902c81505a805402808cdd640b0097043221800c0048624012009003841c00e007003800460200100002000 0x31500a991f03cc8f01a62800700038b991c25cc8d9284cd05731420b8001c5cc8c92e646094322a2b98a105cc8a89f61ac4cacfe25557c126c47a2f62791740018b992535ec7b9aee4d097b2664bb93225cc9792ce4b09572564a592a251c94128649c57b1f02bb92713ec9289ce1a84cb0ae26367e12aabd893648817b2420bb92005cc8e82ce46815722e0a5916051c8a028113c0d00018a042805c00052803541706168ba000c5918422a800314506a6bb912359c889aaa8ccd4476c4ba000a5924592a80029442602ba001959c880aa80065448c40ac3b30552ca827325c12978408cae504251601f24fc0e906006c7590322ca01714480a87f804c37602216f00f096c06825c02c0950125e1896643806321a02990935c47f9a828b493320e488a18128c8309264140a32080498ff230 13 8191 6 63 11 2047 25 33554431
def cc_2_201 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa05502a814055142801400a005002020e087003801c00e00604300180098a3851810c004081820c004082001000020000000000 0x193d35cc9e1a800345731400b8001850ca41a7e51cd2f28868f940343c9f927e4f892f27648f87c243bcd91fda548eeb2a46f508233000ca7800652c00328e001943000c9f80064ec00326e001933000c9780064ac00324e001923000c27800612c00308e001843000c1f80060ec00306e001833000c1780060ac00304e001823000c0f800606c00302e0018130006b664e4db32706c193716cc9b0b063b01a08c40c989e060c4922e62889732480b9919050c5c12a62888f3262051930024c5da2e5650d731464b992e05cc96828624517324c6b98a325cc9182e6460142d0027157d124c9309ce1644c6d0025592912600612e645414324c6a000c15cc4822e6280d732482b9923150 13 8191 6 63 11 2047 25 33554431
def cc_2_202 : Nat → List (Nat × Nat) := unpackCursorV4 0x9449409409409408c48c08c08067466e36e06266205c35c05825805804e54e015d1401401401400e30e00e00e0007000 0x32786b994d15cc8c82e629814327869995b134000c1c65680d2b2e8b993d35cca312e65605732ae0b8001850ca7a2e64f4d732a24b994c15cc8c02e6294142d0649157f244ac011a654493b29e49386f242c2e120da0c8eb2a646c001b5cca8928645417329e8a0001a5c000e2e65349732984a18a105cc48028653917b27c8bb95e35ecae9aee570d732b26b3956355caa9a96550d472a46a195025ec9f92ee54093b29c49386d242c2d120da048eaafc46d94b15eca50aebcbc57322e0bd93605dc8a02e00061671940ab8a4052000c28800614328668194625cca2928650d153284471580234000c9c36484d0003071941034 12 4095 5 31 11 2047 25 33554431
def cc_2_203 : Nat → List (Nat × Nat) := unpackCursorV4 0xba15dab8570ae145a88510a212d9ef37662cc416a2d04ec9c138216420840db0de1a0340680d01a034042808 0x33d35c19e1a865f85700032a191e05c000c2865f0d732f66a197a15c000ca800301700010a197835ccbb9a865d85700032a000c05c000428660d1b33048c198126c000d303a4c591f202a997f14ccbe8a24e104d327625991d06c000c3065e40632ea02833c35c19e9a83ccc5732c82a191c05cc550280cf4d706786a0f3215ccb18a8646c1731520a197135cca68ae65b41732d40a0eb445ccb79ae4ce89732982b996c05ccb482800031600188a196d24ccb61203cac1332c208196a35ccb49a83c945700032a000c05c00042800075b1d668d997336ccb91b065c0d732dc6a133926cca58b63cc45732c02a196b06ccb4030646817314e0a196435ccb19a865885732c20b8001850cb323665951832944d8001a68cb01323cc05b322c0d8001860 11 2047 4 15 11 2047 25 33554431
def cc_2_204 : Nat → List (Nat × Nat) := unpackCursorV4 0x940ca0250128090148024011828c046023011808c046023010068004001e86f407a03d01e80f407a03b089d03c41620614300006 0x99b12ccce028ccd824925928ccc124cc9a5c7efa54cc9128ac1124cc8828cc802475834ccc7038cc68340f402ccc3024ccf34f97634b826b477fd343ccea4fccd24bccca47ccba43ccb23fccaa3bcca237cc7a33cc614f6ee14b9f89477fc943cc593fcc513bca5937c3e933bce92fb4b12bacc127a84923cc484fcc404bcc3847cc284369603f64c03b5e203757303351702f4a002b4188273ad02337d81f28981b1ff0171bb813cb7944c9e92ccbe018cbc014cb8944c9e12ccbd818cbb814cb1154cc013ccbf134cbd018cbb01419eb5c19e350cc015c000d50c8f85c000c50 13 8191 6 63 10 1023 24 16777215
def cc_2_205 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe7ff03f81d4ae80f10f88188fc406202d11584ac05602b01580a425202901384942480a4011828a0c4053ba9c0481a305102022 0x33708bd82345d19d9af0cf8d740016b982634ec279a6e70497b3804a558b23dcdf91ae69857b2a02a592705ec5882966f51b33788c182336ccdc1ae6094d4304c47998a16cc9f0b063dc1b31260c033d25c19e12e653c54324c0b99ba45ecdca2966e0d7b0546bb69134aac79a30cec9788ae4ba000a5cc1691f60948f734a2bd94e152c9282f62c0148003ad99b636ccda9b066045a1e622c994a160c9083662b018327a8b994c25cc9202e62bc1432b04a994c23ccd801466bc0932b68b994d25ccd682e66b01432788b994d25cc9182e62b8142d0a271582124b4289566a049801a4b800d15cc9da2f65291740038b99a535ecc51aee6cc97b3644bb9b125ccd712ce6ac9573544a59a9251cd3928669857b3162bb9a613ecd289ce1c04cb0ba26368412aac0893648817b26e0bb92005cc7682ce33815715a0a58c6051c558283c4c4d00010719a30347730ae0358571ae88ba001c596b9a2a80071462f66bb9a2359cd09aac984d45d2c4ba001a597ad12a8006945e622ace931557fd0a74edc52a66a28d2ec14293009f48184ea2ee26d0f81327fc8973e9c4a9d5e24cddc12209802e80021673400aa00085117000e897006425e02a096011 13 8191 6 63 11 2047 25 33554431
def cc_2_206 : Nat → List (Nat × Nat) := unpackCursorV4 0xe01b8b706d1d83832f15e0b676c2c1cbd8ad08ddbbb06acd417b2f052ca411b2303ac3bc700e00940c401800 0x5a267709233b86a0000a50cef23667751828c06d9482368acf9b252acd833b64719da234cca8b6651c5832020d989b0600005ae67549400018b1946140c4d0206754d7328a2a1899050a412b651855a2b3eac94de560cec1ae675cd433a26819d626ccea13066505732882a190005cc4c028673c8e2b0c4699cd138ce589a67240e338e0694cc450ca18a063fc13067a698412240b4511c664c5300032818fe04c000420673cd72a3a6a199215cca10a863f417312e0a19cd35ca8d9a83f7c5700032a18fc05c000c28672cd72a306a199325c6c912863ec17312c0a19c935ca8a9a866445700032a056305c000428671cd72a246a18fe25c19a12866401732820a19d246ca8e23067451533a06d9689248ce711c56388d331e2d9940160ce609c67284d31f40d9895060ce401c67180d3054ad982d45cce21b6670cd833704b184f250cc58b664fc5831f00d989406019e9ae0cf0d732a22a18b2050 11 2047 4 15 11 2047 25 33554431
def cc_2_207 : Nat → List (Nat × Nat) := unpackCursorV4 0xae0d216901480a40520260d2c192149023851c08e047023811c08e0411a0810408204101d8cec07213901c80dc21b50a0c50000a 0xcee11e0cf4d732982b993c150c5102e6244142f426b94cf234cfe09c67ec4d33f40719f9034a3411c51a08fa8ac47b24c238cfa91a437c5733e22a90c813ccf809a67bc0633dc028a3235ccf61aa28648e33d64699ea138cf489a24041733ce0a872b03ccf201a6780d3f3fc6974d1347a8e1a1e70c93f3784979fd247c3f921e7e08fed2e47768d23acfb91be7d88da9aa46740714f9dc0a5ccec51e5da2879f413fcf989de7c84df3da26706d12f7d4095bad449dbba246d2d04f64c825af2411d5ce0879e803fcf301de7940df3c60666fc02f28a815900409c6f00462e101f12e80d84c405c12e02633c340b461240c608d33c28d96c036ccf01b0562c932c4a48168b238ccb0b665205832040d989c060 13 8191 6 63 11 2047 25 33554431
def cc_2_208 : Nat → List (Nat × Nat) := unpackCursorV4 0xde0ada8b116c40ab1aac0a51a9409f1a7c0991a2ce8519fc67919cc6653994065019406501940601550c4f153424814add2a04a412804028 0x48c02e687c1533a469fa3134bb1b9a3db00d0f38849f9bd24bd03123e20090f46047f50b23bd1591bd8f08ce81029f3b914b99e0a3cbb850f45427fa2713bd1309be8944ce0dc25efa912b75b093b77848da5c09ec9b04b5e5023aba010f44807fa2303bd1001be8780ccdfa05e51602b2010138de408c5c403e25e01b09900b826004f41a689a1b138d0c89a685c0e342a069a1b35cbee1a800345700032a193105c000c286864d72fb46a000d25c000d2864c01731780a1a1735cbeb1a866c05700032a000c05c0004286854d72fa66a000c25c00052866bc1732b40a1a1c46cbef230567cd92f3e6a99fd34cced11a66b85b32b22c1a1a138d0c09a64bc1b31740c1a16038d0a01a000716001a8a15e424cd0612064b81331720815df35cd059a800345700032a192d05c000c2800031600188a15db24cd0512066b41332ae0815d535cd049a866b05700032a000c05c00042852095b2b3a8d9a0636caf49ae6820d433ac4d9a1216cd088b066ac5732ac2a1a1006cd0783064b017316e0a1a0d35cd060ae682c5434140b9a09050d02a365f791a34108c95e836cb4792456109128ca47158e234cd48b665505832540d98b506019e1ae653457327a2a18a305cc490285158902b0c46958625ccd40ae654c5432520b98b4050cdca2f66f117740c6bda0535daf39ae670097b3864bb9c024ecdc924e1dc90b0c848368f23ad0211b66a857b36a2bb9a715ccc10ace5b85572aa2a5965151ca90a864ac17b2700bb92805cc7702ce35c15716c0a58c7051c598285158d21d286803b4340cf022f677516b3ae8ad51c45239f1af52acd6a9bc6ac883352a411a75f78d36f4449b68e24ab4b924da34922b0648d599245a6a920d2008f6d1c47440c239d0111b56788d6b1846840b2319318a6c81c5262f028b0f914193089e80064e740226a00193151b026a50412506408a75b04151981e80020e740006a000831 14 16383 6 63 11 2047 25 33554431
def cc_2_209 : Nat → List (Nat × Nat) := unpackCursorV4 0xad015806b005600a50eb52d3862681303a5e04bc016030a4412042008400080010002000204040008001000102020004000800100020004000010000 0x1a3e02c00049c68f44d06720c9a3c05cd1d82a30f0130616079a8e45fd4622dea2915f5088a7a8335fd3f9af69f0d773766af9b7355c161a9e080d4af4869f69f34bb4c1a556a0d1eb4268d50c343cdd92be9ec95b36e4aba7624fd31927698092ec7a495a5f247d2c923695490e9ae48582c23fd2a11f60808f68122bf3ba15b99e8abcbbc54e4ca29f20914b8be0a3c3ec50e0de27efaa13b75b89bb77c4cf4a625f05412dd2889580064a74a024fa4c125d248918006485a5e0bec9d05b5e582baba414d47009e94304b41b0239d7410cdfc07e51703b20181b8de80cf48c05e6de02dd2201580020a748604fa3f025d1d01180020845c603e25f01b09980b826404e9a08d9a1c368af49b26814d82b16499465240b4811c56148d33642d995d160c9983662f8182b0c4b99ba45ecdea2ee7f4d7b40a6bb4ce35cce092f671097738249d9ba249c3c121619490746e47d690232cd98af66d85773622b9983159cb80aae57854b2cc2a395c150c9a02f64e41772640b98ef059c6c82ae2fc14b1900a38bd05074a9a60ed4d33468298001940441a2f518516a8c08ac73e452b601af6778d6b3b06ad9d2352af49a3567cd16b4049a40b249afd1229030906f4647b63c239acd11ad42c8c62f629a001949d1a8a280065064c827b2081398bc89ac3e84c506a09a000849d19822800210546e07a94203941981a9d700c73aa47959b35cd178a668b850345a099a2c040d1480c68a0053444299a21140 15 32767 7 127 11 2047 25 33554431
def cc_2_210 : Nat → List (Nat × Nat) := unpackCursorV4 0x880c3861c10e085136e1b40d816b0b3154a89a54c0a48d1868c04602208b305802b093149804c01f38f046c63031708b80582016 0x163634c0005a800065234b628873e45eae622d567d1591068a5a5e35ad2e9ab5904d3a8c269a31224da2f9248c449169d8483646239a86918e97053400329317d145000ca0e968134001092839045000420a8f00f506e06ba5824c00051a5370d734ae6a94b7264d2b12651848f30a46bb82835ac131ab60b4d5467c4bd85225da50927517c92ab7a48d4e424222b91f60a08f5ae425a001929749092800648460a05a0008291d9012800208609e4c933f24c000d1e69484e20ac269a4b124d2911e00068c1d34268001a3c82b09669284801dc248262018000d2f3c7c969d264ac001a52933927693c92a2fa48da4e2426b911f00068e800346cd9d2329dd8ad4cf855a0b827cde013282b09735d04b749a05a00082909a01280020844c203209b011d2589600068e3494468d951649c98a635d04f0d924c8bcd24c00051e69204a348e249a4503836f81a68f809348a2780009301dd01a00028f0dbe059a3d02000052e00028d00014bc45c25a1d992b000294947449da4224a41c923690490860a47c000a3a00051b0d188cb48025a00192909a092800648593c0b4bcc05637401f0dec0c8dbe05c30b02d 13 8191 5 31 11 2047 25 33554431
def cc_2_211 : Nat → List (Nat × Nat) := unpackCursorV4 0xf607b03a0f4a2a40520290148090547063030848403e11f00e847403a01d00e806c23601b00d8064232019003651808b0430a006 0x66e0d5b0526aba7e256d3e92ae17c9530a447d82223dc14a2f115d17740c6bd5e835daf39ae5208d66b3e6ab9fd352a681a8d338d430a24bc33e25dc2892760a492704c48582d241a3291d56948db2962bcf3015d7978ae0006565d262ab93b152000ca8800654313e0bc46105d23002e00021647660ab88f0520004288002142d366b1699348aba9a269889629b84a15c3244d3d0a469e45134f0091a770440005a25328d734e4271a70134d3601c69a40d34e4470f48134000c1c69a00d0003479a70128d35814699c0934d8470001938d3589a12040d0001479a69128d34014699c0934ea8b5a7445639f1af5208d6a9026ac883352a559a75370d36d384956a0249ad1123539890462447ba7323aa4f91cd2748e2b4446c311235a72118c99c4f74e2274001939000c9c69bc4db4dc26ba6d134000c98a8f413507008aa3a03dd3501d00020e4001071a66036d3281ae9900d0001063a5824400051a6988d72c826a9631264d3092652ac8f2c4e6b1575354b4d1a45374972c82491a57240 13 8191 6 63 11 2047 25 33554431
def cc_2_212 : Nat → List (Nat × Nat) := unpackCursorV4 0xab035406a40d303a5034a027c34f01803d0001f813f007c04f801d439649260c4c007840f0016102c005800b0016002c003050483090012002400009 0x62a11280d0003698000a4806d822027c040316069a9a13ad4c89b027c0e9ea406c94802a41e81304e053060a8bc000c5a00062b0c3114b53c69aa4034941f1a2ea74d048de49a000a491d9922800290753829da9b14dd4c0a6000652426e28ba97142000ca08006501a520bcaec0522440270ed813528e07483c03628c81510180985cc03c09e012d4a8266a4c070001091a930440004ac6a505509f80d83b605c55701a6a480b352204985345fd2a22f61391775aa6bfad435bd699abeb30d4f59469f5f634dd641a5eb0cd2758468fabd345d5a1a1dea8d075064b7a7f25ad3e12ce70895f37c4ad853253c27128e70891f37c48da7b245bd291fda848eeb5446f50e233a050afcef056e6822af2f1153d588a7bd4053755c296001949d568a3eaa051754a28600194193489fc82c4ee30226f0fd133838097beac4add7224ede112369802fb27c16d79e0aeaeb053d520279218137544096000849d4f823ea5811752008600084151f01fa5140ed07606e75f03337f81794600ac80a04e37c02317280f898c06c26a02e09c013ad39ae589cd42d3c6919d0254b2192453889034ac691a8d344d3a92e6978952904499461248ae612252ac9035166d9a61360a4093651849a2b3e4c94ab260d3a1266974912d3a6b1699348d449a259089629c24a19e1244d440a46a1c51350c091a85044cdc1b26088d830fc4a982845ec1122ed69cd3750468b851256cdc12aea0491b50048b872244 15 32767 7 127 11 2047 25 33554431
def cc_2_213 : Nat → List (Nat × Nat) := unpackCursorV4 0xce09f89e09a29a09629609609609608498408027277206e26836236206205c35c029a2802611c51251010a30a00a0005 0x22111768be8b273d455a31228d7f4d7ab406bbac134ed601a157949748184b359f255205928ea0892b37e48d7a823dad591aeafc5740032b3183155000ca8eaf81740010b283e055000428eaf0d73574469aba3440005245eed1635768a97a736cad01ae6ae48d3570271ab7134d5b01c6ad40d3560090f5504475da3600071727e6489aaf1587ac8aa6acc123564089aa7144d580226abc9700034a0f58154000e2e3d6453354c280f0e13400041c6aac0d1ae48bc001c5a000e2b35d514b55869b26b3498c19a2eaa8d05e6849a001a4974992280069068062bd2f21527ac8a73a5853641a2751821367d60953ae849b55209a00084909b82280021045d003a136015d538a6000696354c4a8f9816c74b0ae4ac84d080e8d8000c5c68d1226a8c1609100a9a95044d518ae000254090e0a8000c5cd508ae6a80540910099a94040 12 4095 5 31 11 2047 25 33554431
def cc_2_214 : Nat → List (Nat × Nat) := unpackCursorV4 0xb5015e1abc05780af01541670720db40027020dc09a8235006a00d401a8035006a00a069381210c40047418e801c0238007000316020802040008000 0x1ae0238d6f91a00064e005e268000838d6f01a6b708e35b6468001938d6d09a00b80d35e2691aef344000d246bb4910001291aeb1443a20362b20170e60099ae803cd7281a6b840b35ba049ad901ce40a2ff1ed1778f28b7c6c45ae46a2bf21d15b9048abc8135fe3f1af71ecd778f269fc7434ee361a6eb3097f5084b79c5257c40929dfb493ed6c4976a2249ad8123d49090ea20483c6723fbd511ef1848ef8b2475c55239e1f91c70f88df86a46dc31235e0911a70188ce91246342515f9de8adcd5c55e5e62a72a314f9070a5c61451e1fe287bfb13f93609eefd04ef7c4274001939def09c6f6c4df78026dbbc135dd189a6e344cc00326307112f7d6895bd8049dbc6246d5e05f6aa02eb28016d7fc0aebe6055576829aa7813d51c09a94904b42e023a104114ec2087b7c03f52201eedd00ef692074000839da281c6d000df62c06db0f035d7981a6b600cc00106270002f28d015924009c6fe0462e901f13280d84e405c140027626244a4022e517d1629468a95a0450d639ac6b04d535ac491acb244c441aa62291b35a46a1ad2464d6322c6b01152b406b94e4358a311aa5200d435a2471ab9234d6809c6b3c4d359c071acd0340005a456b91b29008b9ac9358afe9aa562c953596489abc344d64a2e5eed142bf86a8000b44d63a2f6b1914a9466bc88435a39e9ab5390d4a90069d7bb34dbd4926d6b091690447a40c239ad691a902c8c64d627a001939d6289a80064c548007a000839d6201a80020c69de8d95fd34cd5d9a066fc9100016b9aba234 15 32767 7 127 11 2047 25 33554431
def cc_2_215 : Nat → List (Nat × Nat) := unpackCursorV4 0xa204f0a7813429a04d026812c29604b025808e84601f10f806c43601710b80485240120060c30018006183001800c00018000000 0xd7f818d7f01421ab48d7e340d7c928d7c124d8734fd86b4bd86347d83b43d8324f650a4b3d5a4743fa43d81a3f4a523b3d523760b233d6694fd4294bce3147c41143bf713fb5b93bad8937a92933d8012fd7e92bd7d927d7d123a1304f9df04b9ac04797a04395203f90783b8c3037880033d7b82fd7b02bd7a827d7a02383901f7d701b7b08176f2013d79034d7202cd70024d6e01cd7803cd7182cd6f824d6d81cd7703cd7502cd73824d6d01cd7603cd7482cd73024d7101cd6f01420923818c234000d38d75134000438d7483420923818c234000d38d73934000438d73034d72238d71a34000d38017934000438d71034 13 8191 6 63 10 1023 24 16777215
def cc_2_216 : Nat → List (Nat × Nat) := unpackCursorV4 0xba05912c81640b205902c81544690b401886c0160030016862e21600b005802c01600b005801850a085002800830400200004000 0x1b0913cd6d0966c7c06363c029b1a03cd8c8166c60093612039b3945dd9c22d6cf915b6788abb3b35d5f39aaece8d3508468bb0e25ed9c92eec3493b67049bb3723ed6c91e80028f2d46293511141d99896ecc84ab662253b30128d978936cb8497658249b28121d92816ec880ab642053b20028d8e8136c70097636049b17021000c9c6c544d0894068410024d8911c6c448d020a0687b535e0005ad0002d591566a473234e0005a50002d18e78685b1423d38291c92548d7626463b1013d000c9c84f04d4003262d3205e65082d1eac1595dc0a4a5e04e4a50251ea8118ec4084a4503e39801e9c040b8a380544910261c08110ba80784ce03413a01605100900028f3616251b0a124d848146c20091a66688a5f354d8281c6c100d3604051b01024 13 8191 6 63 11 2047 25 33554431
def cc_2_217 : Nat → List (Nat × Nat) := unpackCursorV4 0x94ca2431988c2602e470381c0c4522814084391c0c460301808840200904020020000000 0xd9fa5cd9ea5c483a5454824401725401724400075400074448385c54804cd9b23cd85124d9a828d9a024d6e23cd85124d92028d8f824d8593cd6d92cd91818d8f014a89340b52148b52239d96a31d9593cd8592cd95018d94814000e3cd93928d93124d84024000e3cd92128d91924d84024 9 511 3 7 10 1023 24 16777215
def cc_2_218 : Nat → List (Nat × Nat) := unpackCursorV4 0xf807c03c09e00f007413a01d00de2ef03781bc0ce467033819c0c42e203101880ba2bc85e00f0078010b08004002001000020000 0xdaf11c6d748d35b4269b1a034dad91c6d688d35b4269b09034daa12600068f36b0251b57124d840126d50d2b6a668d6a6139a8a098ed3c1357d408bb4b03d42281aed448e36a0468001938da789a241c0d369a471b4c234000c9c6d2c4d1520069b6f45ddb722d6dc915b6e08abb4835edb79aeed1cd3b6dc69b6a5249a89920edb08f76d6475b6a239db491c6da08db6ce46bb61234daf918ed704f76b2274001939000c9c6d584db6aa26bb52134000c98ed381757d20abb4a04d422022ec1c0db66e06a7a9034da41a7ed1cd2f68c68fad9343d67127ea1892f39048f883243bf811fdae08eeb6446f526233000ca7800652c00328e001943000c9f80064ec00326e001933000c9780064ac00324e0019230004278002134001096000847000422800210c00107e00083d00041d80020dc00106a00083300041780020ac00104e00082300040f800206c00102e000813432236302d1914fc8b886b4540005a66d108e3686469b42138da089a35541b17ce0c8a8f05c42102a29140f366e071aeb030 13 8191 6 63 11 2047 25 33554431
def cc_2_219 : Nat → List (Nat × Nat) := unpackCursorV4 0xd00c46a8ea049468a58a08a08a08056106005a35a05625224c34c04443c43c03442862232202202202202010ca0c0006 0xe3c017a34dbf928dbf124dbb028523024544b6c6a5b5c00074cdc6248dc5a44dc5238dc4a34dc3148dc1944dc0138dbe934dba848522844d838345f615442394448505c54d84c6ab95c5f595454994c42314448485c54c84c5f515454914c42294448405c54b04cdbc238dbba34000d38dbb134d76034dbdb48dbd344000e48dbca446ab16c5f496454895c422154dba94cd9b94400054048306c60586454e05c4358543d9844db9b5cdb2234da9934db8b5cdb1a34000754db3234000744db2a34daa134d6da34000d38db6934d95834d6da34dad938dac134d85834da884d5f6045da683d423835db325cdb2a4cd6e23cdad128dab924d85024a8ab40b54248a8b240a5f244db334ddb2b4adb2346db1b45b54239db1231da804d5f5845da603d423035a78a5cc2524cd6e23c000d28db0124d9b024 12 4095 5 31 10 1023 24 16777215
def cc_2_220 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa1416804a694111a204407eafc1f83f072ce41c839066c9790a1b62ac3d8780f01682c0580650c018003000 0xdcf13cdce12cdcd124dc9818dc781420923818c234000d38dce134000c38d8c83420923818c234000d38dcd134000c38d8c034dcc238dcba34017934000c38d84834dcaa38dca234000d38dc9934000438017034dc8a38dc8234000d38dc7934000438017034dd0b48dcfb44000e48dcea4487116c96895c86614cdcd93cdcc934dcb12c000c48d8b844dc9018dc7014d78234dc1138dbf934d8583454525c6a6a4cd7923cdc0928dbf124d8502420923818c234dc4138dc2934dbc03852483420923c18c234dc3928dc2124dbb828524024dc4238dc3a34d77134d848346a624c000e3cdc2928dc2124d84024dc1238dc0a34000d38017934000c38523834 11 2047 4 15 10 1023 24 16777215
def cc_2_221 : Nat → List (Nat × Nat) := unpackCursorV4 0xd00e7062c51408a04502281140802bf05f02f807c03e01f00f807c03819c00e007003801c00e0064332019002a81400610300006 0x76112408313489735e000f5a000f568e235286734e000f4a000f4686cb42ddfa3d83aa397b3235ddf231a0695e9df95a89315697a95294214e90814a89294688114293b93e86613d83992e7d812a7b19266f3122dde83d00043909e03500043117601d13401909d815051811000e3cddc128ddb924d6d028d84024a07344942b547a5358dd8b5077cb48dd8340dd783cdd7030dd505c109054dd484c0f9044dd402cdd3824dddb4fddd34bddcb47ddb343ddaa4f9dfa4b8932478cb243dda23f90823b892a379b6a33d6794fd4394bce5147c42143bf913fb5c93bad9937a93933dd992fdd912bdd6927dd61236af84f65104b5ff84757784354f83f4a583b42e8373b1833dd582fdd302bdd2827dd202338101f28e81b2490171c1013dd1134dcc12cdca818dc881487195c96914cdd013cdcb92cdca018dc8014 13 8191 6 63 10 1023 24 16777215
def cc_2_222 : Nat → List (Nat × Nat) := unpackCursorV4 0xad45602b013889c04b0e5812428e1440e2011008804402008f047803c01b0ccc36603301980cc0640a829400a0050022180c2001 0x37c269fbe034bdef9a3ee58d0f5a049fa8824bce6123e21490efe847f6ba23bada11bd4a08cc00329e00194b000ca3800650c00327e00193b000c9b80064cc00325e00192b000c93800648c00309e00184b000c23800610c00307e00183b000c1b80060cc00305e00182b000c13800608c00303e00181b000c0b800604c003699bdd238dee11a49dc4f37a8271b9d130daa81c6c700d37b44b9bc8124da98146f6097378e24802f254de509200bc913792249b54028de991e6edc4937a4051bd1024dcc11e6edc4936b0051b1f024de50ae6f24533770279b9712cdab80c6c78052a306816ab148a8c8a0530091379469bbc934ade41a36f1cd16d56473bc62316ac826afb811552a07a849035a790ae612c533788279bb812cde180c6f080537ac8bbbd545adeca2b6f5d1577764bdbd625dddd1276f549377a847db9623d000d1e5aa4526a2e283bd012dde78956f384a779a251bcc126de5892ef14493782242d5805d5f682aaa5013509008bb8302ddab0156de40a76a4051b1d026da0812ec6c0935da042f0e134 13 8191 6 63 11 2047 25 33554431
def cc_2_223 : Nat → List (Nat × Nat) := unpackCursorV4 0xb405a02a0d18e8c046023011808c04115c90e40700b801b82d816a0b501888b445a02d014889c24e025092808440108000000000 0x147002e234dff09c6ff44d37ec0712700349501b6507cd70003699c05248e02122700c8e3804469bf514893b8a26ed84d36b8091b25044dff81c6ff00d37f0471bf7234dcf09a00060e37ec069bfa348dfc9a26fd49337a8488001a408960a20006123642089bf335cdf89ae0006d50003689b97234de209a00060e37da069b97234ddc09a6d6c0e3648069b9823cddb8926d680a364604951b340b569245ab48e77cc463b9823cde989200060a37c8049bef45ddf722d6fc915b7e08abbe135edf79aeef80d3b7dc69b6ac249a8d120efb08f77d6475bea239df491c6fa08db7ce46bbe5234df1918eed84db7a826b1241346ad02eafbc15552e09a84b045dc301eed640e8003072001838d9101b6d080d7640068001831 13 8191 6 63 11 2047 25 33554431
def cc_2_224 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc07e03f01f02f807c03e01f00ec37603a05d009554a0228b0058003a19d00d066802e19700a0634716109083060c30600300006 0xe0e928e0e124e0d05c279854e0c84c26e844e0c02ce0b82421bb48e0ab40e1834fe17b4be17347e16b43e1624fd44a4bac7247ae4a43e13a3fb5da3bb58a39ac6a37d01233cfb231a1394f9e014b9ac94797b14395293f90893b8c3937881933e1312fe1212be0f927e0f1236b004f65184b60004757804355003f4a603b42f0373b2033e0d82fe0b02be0a027e0982317681f13481b09e817052013e08a3ce07128e06124e05028e0402418c234dcc138ddc134d6e038d85834a4e238e07234000d38017934000c38d95034a4c238e06234000d38017934db0038d94834a49238e05234000d38de1934000438017034a47a38e04234000538017134df2038de1034a4f348e08344a7826cc24a5ca4024ce07a3cdf1948de0944e06928e05924daf848d94044e04828e03824dd0234ddc134e00838dff034dd123cddb924e00028dfe82420923818c234dfc13893c934daf038d9383420923c18c234dfb92893c124dae828d93024e00a38e00234000d3893a134000438017034 13 8191 6 63 10 1023 24 16777215
def cc_2_225 : Nat → List (Nat × Nat) := unpackCursorV4 0xea67503907c80de1e91b3078c3c214085f82fc078194a0a005002800f147023801c00e0070020610008003041800c00600300006 0x1467458a8e228527cd32d664b1520250bdd11e70d88e3820461be7138de589a6d9c0e365c069c3d25cde40926d900a38764b9bc7124db18145308d52a3a499be6128de30926d880a365a048318254de50926d980a0630489bc9124db28145474d028d0491c3845de1ba2d70f115b8748ab6b3349e1c9a0f0c097b8704bbc2f24ee1b926f0d88fb81e47b49d23ce02096efa04ab7f2253be5128de60936f7049778a249b9f1216ad82eafc015553009a84c045dc5816eda00ab6f4053b61028d978136d0c097658049aef02178791a11308d0003271c33134ad01af115cd686766ad5f4352a411a71030d2ad64692311346a681a167dcd0699c681ab925ed4492d563895b10c4a57c224eb5d9255ac8926d6249158d246a949215478906f7447d48023de1a09e80064e5ecc26a00193183b096bec44a5ec824ade7121e1901e80020e492a06a000831383816947c0a492604a38302120911e6e5c4a376e249adb028d850126ae8d12f866a94cf34ce1589c70a84d3852071c28034e128a63df4511e966b1c2335077d1a47088d03842079c20030 13 8191 6 63 11 2047 25 33554431
def cc_2_226 : Nat → List (Nat × Nat) := unpackCursorV4 0x8001fc17e05f417b096a15a015c35604d223400d003400cc13204c803200c803200c023000c003000b822e00b802c08b002c00b002810028 0xe2f1ae1048d508246894c3254a8e92271711778b68b5c5f456e2ea2af150d7b8b86bbc5334ee2d9a6dad09278b4483c2d236e1b11ad6308d380a27bbeb13adfd09cefa44e379e26dbdd135de689a6e844c5ab80babf205554d026a13811771807bb6b03adbd81ceda40e366406db44035d9801a6bc40c5b14461c5802c0004100ca08c35a26bd69935ace71ab60d4d4afec69d65434aada9a352b0d0a8c44bc45725a19d92b517c94a9ba49c40c24a18892352ac90a9c847d49e23d83b89ebec84e5eca26ade813183a89680064a78ae24a00192138401e94800e492806a38403138281680020a78ac04a000821c1b12252b495389a079c4c030e24894712049388c059c45024e2102e0d04153882098315044e2a1a7f14cd2f8a468fc0f343b26927da6492f39c48fc51243d3991fd9508eeb6a46fc50233a140a7cf0452e6b428f2f714395309fc8484ee31026f104133e27897f1384af89624fc4a1236b0827b29012d80208eaf104355081fa5340ed0be06e765033e23817f1100af88604fc4002317700f89ac06c27c02e0a5013 14 16383 6 63 11 2047 25 33554431
def cc_2_227 : Nat → List (Nat × Nat) := unpackCursorV4 0x86c4302142e53710b3a99c0cc1650b2053ac9a14d026813029804c02584e266462c3131880c24e12009004802400d280b0040001 0x11068bdc8045de381ad71dcd678fe6adc80351e3f9a31cf4d16b4049b4ec249afd122d17c9068d24734d62318970a6800652639028a0019413da826800212515c08a00084139a81ea14c0d50a4089c7d456e3d22a9cf8d591066aa000b54e3b9a771bcd36d6a493522241e2e11d70e08db7de275bd613643202ef1f015553a09a851045db781d6ce40db8f06b9c6f56ce392b271e91938ee6d9c53238e1791a6f804e3774269b47038d8681a71e0d500016b8000b44e3822f71dd1778ec8abc7545239e9ab71d8d5510669dc7534da4111ed36c8e6b5a46b4ab23186709e80064e627426a00193156682eafd4154e6407a0008393e301a80020c78e26b9c713445fa02a71cd15b8e48abc7035ee379aea210d1910668a000b44e37124d3849078b6475c37236df709d6f544d9aba0babf305553f026f1b41176dc075b38036e3311c5ee48d000327002f134000c1c6cd40d000347002f234e3289c5edc4d36da071b34034e3211c5ecc8d0003271bd213400041c00b80d000147002e234e3189c5ec04d37da071bd1034bf51b66b18d729c8699c62248bdd12270b48d37d8291bd0144e3589c71a84d36d8091b33044e3481c71a00d3822469c66138e3289a71900e38c60696b4358a909a87188d3386c68949e340a3392c5384942b3c489bea148de70a26da8123662089c6035c 13 8191 5 31 11 2047 25 33554431
def cc_2_228 : Nat → List (Nat × Nat) := unpackCursorV4 0xda01b2075425b9eb4075e16bc05603ac01540a7c5cf809f01380e641a84950008e251c0208641008004fc094172800441888010810c2a04280408001 0x5e4039c9e25ce4e92803dc1705e203873245d00062c9cc51540018a27b535d0005aca2d0d540016a3ca334ee511a4f220d0b90668249925de5092cf27c954e164a214015d000cacf2705540032a288c0563da02ab29812980a08c94f03a43301b1c280b870e0442f001e05400972481511bc088c51034e4d0b60002580f680c88ec05462f02221d0d7111c0b9c9305044682e0006140001ad886946c436a2e301cdb10e66b9c9826ce4b93072585b392a2c088c05ce48828724c9400032a1c9205c0004b472445911160d9ccd45fe65a2f71d117799e6bfcce35ee3f1aef33cd3f99c69dccd34be659a4f234d0f90e685c82341e6512ff3189779884b763d259e5f92bd7449579744a7cb5251d69927ea2892f3a648f887243bfc11fdaf08eeb7046f52a233e5a0aff2c057795c2b6001959e548abc68455794a2a6001951a148a7cf0c52e6b828f2f914395389fc8504ee31426f10613383c097becc4aded224ede9123e5202ff26c1779320b6000859e4a02ba2281579200a60008516b1827b29412d80808eaf204355181fa5380ed0ca06e76603338481794840ac92e04e38502317780f89b406c27e02e0a6013e3ea2e71c916391c6d9c52238e1711a6f7c4e3772269b46038d8601a71808e387a469bf3138ded09a6dcc0e367e0694cc2545fc82271c917b8ea8bbc8c35ee459aef228d738fe69dc7d34db2112cf2249475a449b9d1245e2f91d70f08da7842932f8141df909d6f644db9100ba8570556b1026b00c1176e4075b3e036e2f11c70ec8d37e2271bd8134db881c6cf40d10aa089c7d45ee4022ef218d7b90a6bbc8435ce3b1a771c8d36fee49b5b7245e2e91d70e88da426293105141df809d6f5c4db9060ba862055551026a1841176e0075b3c036e37a3471f51938e68a9c7034ce2a11c70c08d37c2271bbb134da401c6c380d00016a8000b5c 15 32767 7 127 11 2047 25 33554431
def cc_2_229 : Nat → List (Nat × Nat) := unpackCursorV4 0xd20d20d20ca4c24c20c20bc3ba183c7c37c07a176243a4013653603223202e21c91c01c0163103065060060060060003 0x19d535ce5f12e72f45439780a1cb946cb201b472ecd92bca4d8d80230e5c0160002080636461cb945ee44a296984d6b3a86ad64534aadc9a30cf897a9564b54de25622b1290c4893a8be4955bd24620592151848fac8047afb51396f6098c1e84b4003253cb7125000c90948c0e471006270b02d000414f2d8094001042001d6ce578b446b8591dcc2b80f815c13800c43391740038b30cd455000e28c4b8d740036b31cc355000da8bdac9779664b3cb225583d128c6b855a25a2ab3c414a9ae8a348544ea31626d07912e6f589105001740010b3cb105500042889bc064152023ca7154e57936000698225a2c91e71549cd0a246bc5739502a11a315c000ca800075b231a8d935f36ce5693672b098235c2b9ca6150e5583672a81839504a1ca715c000c2800069a394c4c91ad16c0006b672891b39466d9c9a06844603272805700032a042805c 12 4095 5 31 11 2047 25 33554431
def cc_2_230 : Nat → List (Nat × Nat) := unpackCursorV4 0xd111a2033c16486c20f84030805f83bf017e028ce5180a1053815465a68442167c10f801a8932066204c4017031434260434306800b0416002410009 0xa7e45c5371b23044d70001699ce0138e6f89a73701214ea089cdd134e6981a30285939b82980009405668362388190f8c088acd46c436a3271b4d70001698c0906453a81e73480c0003271cd813422781a736517b8da8a4000b5e4439ad1ed0d580016a473034e0005a50002d18e86685cd723d38891c926c8d79ac463cd513d000c9c850c4d4003262ca805a60802b2a04138ed2084a7503e39901e9c3c0b871804427301a0a100b31d01339a6078000948e690a21cec1919060b873204ce85a2ff42117ba088bbccd457e65a2af1e514f8d88a5ccd357e819ab732cd578f269fd0234ee361a6eb5097f5184b79d9257c44929dfe493ed7c4975be247a96121f3f48fef9a47bcfb23be7b91cf3d88df9e446bcef233a6b918d0a857e78a2b736015797d8a9caa053e42c29718e1478840a1f3b84fe52427bcec13b000c9cf3ac4df9ce26bce1133000c98c1f04bdf6e256f6d1276f7091b59c17dac80baca705b60782bb0201555e80a6aa404f4a8025a1a811ced0087cde03f53a01ef36c0ec001073cda037e6a01af3440cc00106270e02f292815926809c7140462f401f13880d850405c154027c7756ce3d22e7330d638fa6a1ccc45ee3822e9cf4d78e7c6ba000b5ce399a771f4d36c864b3cb9251e5182ea1cc1578e08d9ccc45ce3922871ccd339988bdc7745d39e9af2210d740016b9c7a34ee391a6f2881750da0ab4b956ce629345798991dce4b842a25ce640ae00065429048ba456459a40a2a8cf9146b406ba40b359afe1aa8c48d46bcc4ad59f255d45925675891ad7a4755ba2367b58ae80065679922aa0019517db094b7b44849320ba000859e6382a8002144a48052389021e5f12a590d1b398a6d9640360acf93258cc9534ba4895de25ce5e92857509739784a146156cade2366760db2bcc4b9cbb250e618b673085839820d9cc0060 15 32767 7 127 11 2047 25 33554431
def cc_2_231 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc0ea9e62de4de0de0de0af8a83a80a80a427967807616a66055e15835235015004e11ba1a0162160122120047040002 0x2f946c99dd35ca559a673f0922fba489d01138e8009a73fc0e39fc0699dc34ce7891a71b91739f86994da340ad692273e917b8dc8a5a5635aced9ab5fe8d3a9ca68433e25ea3092d51809588ac4a54a124e2061250c4491a9c84854ab23ea6d11ec1fc4b4003253cf9125000c909c440b4001053cf8025000410d36cd32fba479cf0230000c9c73d04d067c6bd5cc35aacf9ab1158d4a90069c40c34a1889a353bcd0b51a4b59da256bf212754b490afba47d48223de7a89e80064e5edc26a001931e7981e80020e493606a000831e7891e53851729b4691cf0344a6593269d497290449928f3649b11ae0006d339da291294144e7309a73b493000348113a144000da64a504f39ca260f1313408589a0006d7a3386b512d356000da94330d38003694001b468709a173a88f60fe472f6e235e74918cf1856a6c22ad29914e8848a14a504fa19c27b07d12e6f809173a00f400107214303500041889d0064158023ce613ce7200c00064e39c8268001a48e7292243605927442b90ce14ce7180c73880539ba050a76024 12 4095 5 31 11 2047 25 33554431
def cc_2_232 : Nat → List (Nat × Nat) := unpackCursorV4 0xe103b8175836a81cf0d9c073806289c5018a03100e200c205820694e5280a3053c15466a7034e009c010c5a18043008600e849314004c00000000000 0x3a3e298001a58e8f12a47b85b225c2b92cb1444322b621f11b00018b8d44344e8d82c22bc153a1e089d1b15c0004a821c851115c0a873504c43a82221c40938f88d8000c5c39a9ac21ccd53a322b9d1815045782674381010e0068001b4c4a981521ec09828c29873045e00062d0003158e668a5d05359e3e1a8a278d340016927b43450005a0f458934e2a49249e245e8a920f45053ba2629bd1214c000ca48514517a22284001941000ca0354c1795ee0a48af04e3da826a5480e90f406c90e05ce878260002563a1c2a891c06c3da82e2b101139028bfd0245ee3da2ef42cd6fa106b5d04359e679abf338d5b9026a7c7b351e679a3f338d1ba0668bad525fd4712de77c95f1164a7d4124fafb126f4fc92fa78493d37247e95922f4a090ec3c4837fb23fb6211ddafc8e6b8046f534233a98118d0ac57e78e2b736415797e8a9f49c53e38c29bd2514b000ca4f49051fa4028bd1d143000ca0caa44fe42e277190137885899c2004bdf72256f711276f8891b5a017d9520b6c1305757b029f47013d15a09bd1a04b000424f45c11fa2008bd0d043000420aaa00fd54a07a95103b43c81ba1bc0d4ed606671302f293815927409c71a0462f601f13a80d851005c15a027ccc464e37a307238d538ea8bdc6f45de3f9ab7330d57a1468dd09345e451a273e88e69c4462a7f03de6c81af33115b8ec8abd07356e831aaf210d5390069dc6f34d43702ef4141578ec8bc88445de3f9af1cf8d778fe69dc76349e399a171e8d06bca4bb461259acf92ad2e494635a2ba0019598968aa80065451160ba0008593da02a80021479008bbc7545ae39a2b71e9154e7c6bdc8035d4421a771d4d368ce49352f241a4011ef03c8ea93e47349d238e1691b56788d6b184694e423186609eee584e8003272001938ddb09b44b04d624826800193156602eb02c154e6809a86b04539801eeb640e8001072000838d8381b1ecc0d4f52068000831 15 32767 7 127 11 2047 25 33554431
def cc_2_233 : Nat → List (Nat × Nat) := unpackCursorV4 0xf607b032ad940ca065032816caae25702b814c4a6053027893c09e04f02588a23500270510a745380990cb065802c0160002c000 0x6b58d7b0886a562934aae11a3528c9788ae4b433b256a721290c4893a8c24955c3246205921517c8fac4247b08212d000c94f4f849400324271502d000414f4f40940010434ec45cb601ae5358d42bf6499d29240b6111c74ec573a742a1d3905ce9c0280006d3345e499d3204ce9682068b8d31ee8299d3104c000c200002d3345a499d3204ce9882068b0d33a5a29800194024f82652011788ae8b433b456a41a2968acd3abd069b5e734c1891a4d67cd16a6668440b341d6592f623094abf649d5a024db6291d5b048e6b8246d533231e9b0a774d4537a682980019497b90a2f4cc508003282001940e9802774bc137a5c09800084924f022f4b0108001082000840e951265884d63a526a965226cad012e61049123248d8001c5ca0c9a274985623922a9d1f144e9312e00069423902a8001c5c8e48a674785021988bc001c5a000e2b433d14a37069a001b498969a28006d07a4649b0822497b9122f4889068482bd2fe1528e48a744b8536430275191136e90826800212428a08a000841 13 8191 6 63 11 2047 25 33554431
def cc_2_234 : Nat → List (Nat × Nat) := unpackCursorV4 0x3dc46 0xae2236517d173582689d40258afd92a74a8913a806b9621350b619a457e8952c864914d6240 6 63 3 7 11 2047 25 33554431
def cur_2 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_2_234 (Nat.sub p 7488)) (cc_2_233 (Nat.sub p 7456)) (Nat.blt p 7488)) (cc_2_232 (Nat.sub p 7424)) (Nat.blt p 7456)) (cc_2_231 (Nat.sub p 7392)) (Nat.blt p 7424)) (cc_2_230 (Nat.sub p 7360)) (Nat.blt p 7392)) (cc_2_229 (Nat.sub p 7328)) (Nat.blt p 7360)) (cc_2_228 (Nat.sub p 7296)) (Nat.blt p 7328)) (cc_2_227 (Nat.sub p 7264)) (Nat.blt p 7296)) (cc_2_226 (Nat.sub p 7232)) (Nat.blt p 7264)) (cc_2_225 (Nat.sub p 7200)) (Nat.blt p 7232)) (cc_2_224 (Nat.sub p 7168)) (Nat.blt p 7200)) (cc_2_223 (Nat.sub p 7136)) (Nat.blt p 7168)) (cc_2_222 (Nat.sub p 7104)) (Nat.blt p 7136)) (cc_2_221 (Nat.sub p 7072)) (Nat.blt p 7104)) (cc_2_220 (Nat.sub p 7040)) (Nat.blt p 7072)) (cc_2_219 (Nat.sub p 7008)) (Nat.blt p 7040)) (cc_2_218 (Nat.sub p 6976)) (Nat.blt p 7008)) (cc_2_217 (Nat.sub p 6944)) (Nat.blt p 6976)) (cc_2_216 (Nat.sub p 6912)) (Nat.blt p 6944)) (cc_2_215 (Nat.sub p 6880)) (Nat.blt p 6912)) (cc_2_214 (Nat.sub p 6848)) (Nat.blt p 6880)) (cc_2_213 (Nat.sub p 6816)) (Nat.blt p 6848)) (cc_2_212 (Nat.sub p 6784)) (Nat.blt p 6816)) (cc_2_211 (Nat.sub p 6752)) (Nat.blt p 6784)) (cc_2_210 (Nat.sub p 6720)) (Nat.blt p 6752)) (cc_2_209 (Nat.sub p 6688)) (Nat.blt p 6720)) (cc_2_208 (Nat.sub p 6656)) (Nat.blt p 6688)) (cc_2_207 (Nat.sub p 6624)) (Nat.blt p 6656)) (cc_2_206 (Nat.sub p 6592)) (Nat.blt p 6624)) (cc_2_205 (Nat.sub p 6560)) (Nat.blt p 6592)) (cc_2_204 (Nat.sub p 6528)) (Nat.blt p 6560)) (cc_2_203 (Nat.sub p 6496)) (Nat.blt p 6528)) (cc_2_202 (Nat.sub p 6464)) (Nat.blt p 6496)) (cc_2_201 (Nat.sub p 6432)) (Nat.blt p 6464)) (cc_2_200 (Nat.sub p 6400)) (Nat.blt p 6432)) (cc_2_199 (Nat.sub p 6368)) (Nat.blt p 6400)) (cc_2_198 (Nat.sub p 6336)) (Nat.blt p 6368)) (cc_2_197 (Nat.sub p 6304)) (Nat.blt p 6336)) (cc_2_196 (Nat.sub p 6272)) (Nat.blt p 6304)) (cc_2_195 (Nat.sub p 6240)) (Nat.blt p 6272)) (cc_2_194 (Nat.sub p 6208)) (Nat.blt p 6240)) (cc_2_193 (Nat.sub p 6176)) (Nat.blt p 6208)) (cc_2_192 (Nat.sub p 6144)) (Nat.blt p 6176)) (cc_2_191 (Nat.sub p 6112)) (Nat.blt p 6144)) (cc_2_190 (Nat.sub p 6080)) (Nat.blt p 6112)) (cc_2_189 (Nat.sub p 6048)) (Nat.blt p 6080)) (cc_2_188 (Nat.sub p 6016)) (Nat.blt p 6048)) (cc_2_187 (Nat.sub p 5984)) (Nat.blt p 6016)) (cc_2_186 (Nat.sub p 5952)) (Nat.blt p 5984)) (cc_2_185 (Nat.sub p 5920)) (Nat.blt p 5952)) (cc_2_184 (Nat.sub p 5888)) (Nat.blt p 5920)) (cc_2_183 (Nat.sub p 5856)) (Nat.blt p 5888)) (cc_2_182 (Nat.sub p 5824)) (Nat.blt p 5856)) (cc_2_181 (Nat.sub p 5792)) (Nat.blt p 5824)) (cc_2_180 (Nat.sub p 5760)) (Nat.blt p 5792)) (cc_2_179 (Nat.sub p 5728)) (Nat.blt p 5760)) (cc_2_178 (Nat.sub p 5696)) (Nat.blt p 5728)) (cc_2_177 (Nat.sub p 5664)) (Nat.blt p 5696)) (cc_2_176 (Nat.sub p 5632)) (Nat.blt p 5664)) (cc_2_175 (Nat.sub p 5600)) (Nat.blt p 5632)) (cc_2_174 (Nat.sub p 5568)) (Nat.blt p 5600)) (cc_2_173 (Nat.sub p 5536)) (Nat.blt p 5568)) (cc_2_172 (Nat.sub p 5504)) (Nat.blt p 5536)) (cc_2_171 (Nat.sub p 5472)) (Nat.blt p 5504)) (cc_2_170 (Nat.sub p 5440)) (Nat.blt p 5472)) (cc_2_169 (Nat.sub p 5408)) (Nat.blt p 5440)) (cc_2_168 (Nat.sub p 5376)) (Nat.blt p 5408)) (cc_2_167 (Nat.sub p 5344)) (Nat.blt p 5376)) (cc_2_166 (Nat.sub p 5312)) (Nat.blt p 5344)) (cc_2_165 (Nat.sub p 5280)) (Nat.blt p 5312)) (cc_2_164 (Nat.sub p 5248)) (Nat.blt p 5280)) (cc_2_163 (Nat.sub p 5216)) (Nat.blt p 5248)) (cc_2_162 (Nat.sub p 5184)) (Nat.blt p 5216)) (cc_2_161 (Nat.sub p 5152)) (Nat.blt p 5184)) (cc_2_160 (Nat.sub p 5120)) (Nat.blt p 5152)) (cc_2_159 (Nat.sub p 5088)) (Nat.blt p 5120)) (cc_2_158 (Nat.sub p 5056)) (Nat.blt p 5088)) (cc_2_157 (Nat.sub p 5024)) (Nat.blt p 5056)) (cc_2_156 (Nat.sub p 4992)) (Nat.blt p 5024)) (cc_2_155 (Nat.sub p 4960)) (Nat.blt p 4992)) (cc_2_154 (Nat.sub p 4928)) (Nat.blt p 4960)) (cc_2_153 (Nat.sub p 4896)) (Nat.blt p 4928)) (cc_2_152 (Nat.sub p 4864)) (Nat.blt p 4896)) (cc_2_151 (Nat.sub p 4832)) (Nat.blt p 4864)) (cc_2_150 (Nat.sub p 4800)) (Nat.blt p 4832)) (cc_2_149 (Nat.sub p 4768)) (Nat.blt p 4800)) (cc_2_148 (Nat.sub p 4736)) (Nat.blt p 4768)) (cc_2_147 (Nat.sub p 4704)) (Nat.blt p 4736)) (cc_2_146 (Nat.sub p 4672)) (Nat.blt p 4704)) (cc_2_145 (Nat.sub p 4640)) (Nat.blt p 4672)) (cc_2_144 (Nat.sub p 4608)) (Nat.blt p 4640)) (cc_2_143 (Nat.sub p 4576)) (Nat.blt p 4608)) (cc_2_142 (Nat.sub p 4544)) (Nat.blt p 4576)) (cc_2_141 (Nat.sub p 4512)) (Nat.blt p 4544)) (cc_2_140 (Nat.sub p 4480)) (Nat.blt p 4512)) (cc_2_139 (Nat.sub p 4448)) (Nat.blt p 4480)) (cc_2_138 (Nat.sub p 4416)) (Nat.blt p 4448)) (cc_2_137 (Nat.sub p 4384)) (Nat.blt p 4416)) (cc_2_136 (Nat.sub p 4352)) (Nat.blt p 4384)) (cc_2_135 (Nat.sub p 4320)) (Nat.blt p 4352)) (cc_2_134 (Nat.sub p 4288)) (Nat.blt p 4320)) (cc_2_133 (Nat.sub p 4256)) (Nat.blt p 4288)) (cc_2_132 (Nat.sub p 4224)) (Nat.blt p 4256)) (cc_2_131 (Nat.sub p 4192)) (Nat.blt p 4224)) (cc_2_130 (Nat.sub p 4160)) (Nat.blt p 4192)) (cc_2_129 (Nat.sub p 4128)) (Nat.blt p 4160)) (cc_2_128 (Nat.sub p 4096)) (Nat.blt p 4128)) (cc_2_127 (Nat.sub p 4064)) (Nat.blt p 4096)) (cc_2_126 (Nat.sub p 4032)) (Nat.blt p 4064)) (cc_2_125 (Nat.sub p 4000)) (Nat.blt p 4032)) (cc_2_124 (Nat.sub p 3968)) (Nat.blt p 4000)) (cc_2_123 (Nat.sub p 3936)) (Nat.blt p 3968)) (cc_2_122 (Nat.sub p 3904)) (Nat.blt p 3936)) (cc_2_121 (Nat.sub p 3872)) (Nat.blt p 3904)) (cc_2_120 (Nat.sub p 3840)) (Nat.blt p 3872)) (cc_2_119 (Nat.sub p 3808)) (Nat.blt p 3840)) (cc_2_118 (Nat.sub p 3776)) (Nat.blt p 3808)) (cc_2_117 (Nat.sub p 3744)) (Nat.blt p 3776)) (cc_2_116 (Nat.sub p 3712)) (Nat.blt p 3744)) (cc_2_115 (Nat.sub p 3680)) (Nat.blt p 3712)) (cc_2_114 (Nat.sub p 3648)) (Nat.blt p 3680)) (cc_2_113 (Nat.sub p 3616)) (Nat.blt p 3648)) (cc_2_112 (Nat.sub p 3584)) (Nat.blt p 3616)) (cc_2_111 (Nat.sub p 3552)) (Nat.blt p 3584)) (cc_2_110 (Nat.sub p 3520)) (Nat.blt p 3552)) (cc_2_109 (Nat.sub p 3488)) (Nat.blt p 3520)) (cc_2_108 (Nat.sub p 3456)) (Nat.blt p 3488)) (cc_2_107 (Nat.sub p 3424)) (Nat.blt p 3456)) (cc_2_106 (Nat.sub p 3392)) (Nat.blt p 3424)) (cc_2_105 (Nat.sub p 3360)) (Nat.blt p 3392)) (cc_2_104 (Nat.sub p 3328)) (Nat.blt p 3360)) (cc_2_103 (Nat.sub p 3296)) (Nat.blt p 3328)) (cc_2_102 (Nat.sub p 3264)) (Nat.blt p 3296)) (cc_2_101 (Nat.sub p 3232)) (Nat.blt p 3264)) (cc_2_100 (Nat.sub p 3200)) (Nat.blt p 3232)) (cc_2_99 (Nat.sub p 3168)) (Nat.blt p 3200)) (cc_2_98 (Nat.sub p 3136)) (Nat.blt p 3168)) (cc_2_97 (Nat.sub p 3104)) (Nat.blt p 3136)) (cc_2_96 (Nat.sub p 3072)) (Nat.blt p 3104)) (cc_2_95 (Nat.sub p 3040)) (Nat.blt p 3072)) (cc_2_94 (Nat.sub p 3008)) (Nat.blt p 3040)) (cc_2_93 (Nat.sub p 2976)) (Nat.blt p 3008)) (cc_2_92 (Nat.sub p 2944)) (Nat.blt p 2976)) (cc_2_91 (Nat.sub p 2912)) (Nat.blt p 2944)) (cc_2_90 (Nat.sub p 2880)) (Nat.blt p 2912)) (cc_2_89 (Nat.sub p 2848)) (Nat.blt p 2880)) (cc_2_88 (Nat.sub p 2816)) (Nat.blt p 2848)) (cc_2_87 (Nat.sub p 2784)) (Nat.blt p 2816)) (cc_2_86 (Nat.sub p 2752)) (Nat.blt p 2784)) (cc_2_85 (Nat.sub p 2720)) (Nat.blt p 2752)) (cc_2_84 (Nat.sub p 2688)) (Nat.blt p 2720)) (cc_2_83 (Nat.sub p 2656)) (Nat.blt p 2688)) (cc_2_82 (Nat.sub p 2624)) (Nat.blt p 2656)) (cc_2_81 (Nat.sub p 2592)) (Nat.blt p 2624)) (cc_2_80 (Nat.sub p 2560)) (Nat.blt p 2592)) (cc_2_79 (Nat.sub p 2528)) (Nat.blt p 2560)) (cc_2_78 (Nat.sub p 2496)) (Nat.blt p 2528)) (cc_2_77 (Nat.sub p 2464)) (Nat.blt p 2496)) (cc_2_76 (Nat.sub p 2432)) (Nat.blt p 2464)) (cc_2_75 (Nat.sub p 2400)) (Nat.blt p 2432)) (cc_2_74 (Nat.sub p 2368)) (Nat.blt p 2400)) (cc_2_73 (Nat.sub p 2336)) (Nat.blt p 2368)) (cc_2_72 (Nat.sub p 2304)) (Nat.blt p 2336)) (cc_2_71 (Nat.sub p 2272)) (Nat.blt p 2304)) (cc_2_70 (Nat.sub p 2240)) (Nat.blt p 2272)) (cc_2_69 (Nat.sub p 2208)) (Nat.blt p 2240)) (cc_2_68 (Nat.sub p 2176)) (Nat.blt p 2208)) (cc_2_67 (Nat.sub p 2144)) (Nat.blt p 2176)) (cc_2_66 (Nat.sub p 2112)) (Nat.blt p 2144)) (cc_2_65 (Nat.sub p 2080)) (Nat.blt p 2112)) (cc_2_64 (Nat.sub p 2048)) (Nat.blt p 2080)) (cc_2_63 (Nat.sub p 2016)) (Nat.blt p 2048)) (cc_2_62 (Nat.sub p 1984)) (Nat.blt p 2016)) (cc_2_61 (Nat.sub p 1952)) (Nat.blt p 1984)) (cc_2_60 (Nat.sub p 1920)) (Nat.blt p 1952)) (cc_2_59 (Nat.sub p 1888)) (Nat.blt p 1920)) (cc_2_58 (Nat.sub p 1856)) (Nat.blt p 1888)) (cc_2_57 (Nat.sub p 1824)) (Nat.blt p 1856)) (cc_2_56 (Nat.sub p 1792)) (Nat.blt p 1824)) (cc_2_55 (Nat.sub p 1760)) (Nat.blt p 1792)) (cc_2_54 (Nat.sub p 1728)) (Nat.blt p 1760)) (cc_2_53 (Nat.sub p 1696)) (Nat.blt p 1728)) (cc_2_52 (Nat.sub p 1664)) (Nat.blt p 1696)) (cc_2_51 (Nat.sub p 1632)) (Nat.blt p 1664)) (cc_2_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_2_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_2_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_2_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_2_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_2_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_2_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_2_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_2_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_2_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_2_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_2_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_2_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_2_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_2_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_2_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_2_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_2_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_2_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_2_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_2_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_2_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_2_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_2_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_2_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_2_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_2_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_2_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_2_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_2_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_2_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_2_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_2_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_2_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_2_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_2_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_2_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_2_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_2_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_2_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_2_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_2_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_2_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_2_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_2_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_2_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_2_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_2_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_2_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_2_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_2_0 p) (Nat.blt p 32)
def f_2 : Nat → Nat × Nat := unpackForestF 0xe86a4fea035ce86a4be9e925e9e825e86a49e9c15ce9c150e9c05ce9c050e86a47e9614ee9614de9614ce96142e9884ce98840e9604ee9604de9604ce9694ce96042e86a45e9524ce94b54e86a43e8694fe9325ce8694be86947e90a4de90a41e9084de86945e8f94ce8f254e86943e8684fe8d95ce8684be8c15ce8c150e86847e88a4de88a41e8894ee8894de8894ce88942e86845e8784ce87154e86843000b4fe68c5fe84b46e84b45e68c5ee82b56e82b55e82855e68c5de68b56e68b4ee7f138e7f134e7f038e7f034e68a3fe7e34ce68a3be7c45ee7c125e7c025e68a39e68a37e7993de7a134e7983de68a35e78a3ce78344e68a33e6893fe76a4ce6893be68937e7423de74231e7403de68935e7313ce71244e72134e71018e71014e68933e6f938e6f934e6883fe6e934e6e14ce6883be68837e6ac5ee6c134e6aa3de6aa31e6a93de68835e6983ce69144e68833000b4be4834fe4834ee4834be6645ee48349e4825fe63955e6415ce63855e4825de62b6ce4825be6016ce60160e6006ce60060e48257e5e25ce5e150e5e050e5db64e48253e5b45ee5c02ce5b125e5b025e48251e4815fe58a59e58a55e58855e4815de57a6ce4815be5526ce55260e5506ce55060e48157e53a50e5395ce53264e48153e4805fe4e34ee4e349e4e259e5015ce4e255e4ea5ce4ea50e4e155e4805de4d16ce4805be4aa6ce4aa60e4a96ce4a960e48057e49250e4905ce48964e48053000b47e4736cd6c457e4435ee4435de4435ce44251e4405dd6c456e41b5ee41b5de41b5ce4185dd6c455d6c35fe3fb51e3fb46d6c35ee3e456e3e055d6c35de3d464d6c34fe3c354e3ac5de3ab55e3ab4dd6c34ee36c56e36c55e38b44e36b5ee36b5de36a49e36845d6c34de34138e34134e34038e34034d6c23fe31938e31934e31838e31834e3134cd6c23be3035ce2d456e2f35ce2d455e2d35de2d34de2d241d6c23ae2c02ce2b125e2b025d6c239e2034fe2034be20347e20243e20233e2012fe2012be2603ce26030e20127e20123e24128e24124e2002fe2282ce22824e2002be20027e2085ce2084ce20023d6c238d6c237e1ea5ce1b456e1da5ce1b455e1b341e1b25de1b24de1b23ed6c236e1913de19934e1903dd6c235e09b4fe09b4be09b47e09b43e09a4fe14138e14134e14038e14034e09a3fe0992fe1294ce0992be10350e10340e1003ce10030e09927e09923e0e128e0e124e0982fe0b85ce0b84ce0b82ce0b824e0982be0ab40e09827e09823d6c234e08a3ce03b44e03a3ce07234e03928e06234e03924e05234e03828e04234e03824d6c233dfe248dfe244dfe238dfe234e00238e00234dfe038dfe938dfe934dfe034d6c13fdfab48dfab44dfb238dfb234dfb034dfaa4cd6c13bdf9b5cdf1c56df8b5cdf1c55df1b5ddf1b4ddf6834df1a3ddf1a3adf1a39df1a38df1a36df1a35df3231df1a34df2024df1a31d6c13adefb4fdefb4bdefb47d6c138dee238dee234d6c137ded25cde0c56dec25cde0c55de0a5dde0a4dde0a3ede8a3cde8828de8824de092dde092ade0929de0928de0926de0925de334dde334ade3346de3345de3231de0924de113cde1018de1014de0921d6c136ddea3dddea31dde83dd6c135dd234fdd234bdd2347ddb928ddb924dd2343dd224fdd223fdd212fdd212bdd7350dd7340dd703cdd7030dd2127dd2123dd202fdd385cdd384cdd382cdd3824dd202bdd2027dd2023d6c134dd1134dc7348dd013cdc7344dcf13cdc7244dce134dc713cdcd134dc7134dcba38dcba34dc712cdc9a38dc9a34dc9934dc7018dc7a38dc7a34dc7934dc7014d6c133dbea48dbea44dbea38dbea34dc3a38dc3a34dbe948dc2128dc2124dbe944dc0a38dc0a34dbe938dbf128dbf124dbe934d6c03fdbab48dbab44dbaa44dbb238dbb234dbb134dba94cd6c03bdb9b5cda5456db8b5cda5455da535dda534ddb6934da523dda523ada5239da5238da5236da5235db134ddb134adb1346db1345db1231da5234db0124da5231daea38daea34da513ddad238dad234da513adab928dab924da5136da5135da9b4ada9b46da5134da7a38da7a34da7934da505dda5a38da5a34da5934da504dd6c03ada334fda334bda3347d6c038da0a38da0a34da0938da0934d6c037d9fa5cd8bc56d9ea5cd8bc55d8bb5dd8bb4dd8ba5dd8ba4dd8ba3ed9a23cd9a028d9a024d8b92dd8b92ad8b929d8b928d8b926d8b925d96a31d8b924d9493cd94818d94814d8b921d93128d93124d8b82dd91928d91924d8b82ad8b829d8b828d8f018d8f014d8b826d8b825d8b824d8c03cd8c02cd8c024d8b821d6c036d8a934d8823dd88231d88a38d88a34d8813dd6c035d7a34fd7a34bd7a347d84128d84124d84028d84024d7a343d7a24fd82038d82034d7a23fd80828d80824d7a12fd7f018d7f014d7a12bd7e340d7a127d7a123d7c128d7c124d7a02fd7a02bd7a027d7a023d6c034d79034d6cb48d7803cd6cb44d7703cd6ca44d7603cd6c944d74934d74834d6c83cd73134d73034d6c834d71238d71234d71034d6c82cd6f238d6f234d6f034d6c824d6d238d6d234d6d134d6c81cd6c033000b43d6b248d4835fd4835bd48357d66c64d66a38d66938d66934d66838d66834d48353d65a44d4834fd64c5cd4834bd6245ed62452d62135d62035d48349d48347d5f34ed5f342d5f15dd5f05dd48345d5e35cd5ac54d5d344d5aa34d5a938d5a934d5a838d5a834d48343d59048d59044d4814fd58044d57a5cd4814bd48147d54b4dd55834d54b41d5484dd48145d5394cd53254d48143d4804fd5195cd4804bd5015cd50150d48047d4bb4dd4bb41d4b94ed4b94dd4c93ad4c936d4b94cd4b942d48045d4a84cd48954d49844d4882cd48824d48043000a4fd1d45fd46b44d1d45bd45b6cd1d457d42b44d42948d42944d42848d42844d1d453d1d35fd40345d40246d40245d1d35ed3ea56d3ea55d1d35dd1d256d3b948d3b944d3b848d3b844d1d24fd3245ad32456d3223ad39238d3213ad38128d32136d32135d32134d35a38d35934d3203ad33928d33828d33824d32036d32035d32034d1d24ed30b5cd30a4cd1d24bd1d247d2d35ad2d356d2d14dd2d944d2d04dd1d246d2c24cd2b354d2b24cd1d243d1d23ed1d12fd2923cd1d12bd1d127d26a4ad26a42d2682dd1d125d2592cd25234d1d123d23928d23924d1d02fd2293cd1d02bd1d027d2024ad20242d2012dd1d025d1f02cd1d934d1d85cd1d854d1d023000a4bc4735fd1ba3ec4735ed19945d1a14cd19845c4735dd0f34bd0f23fd1614cd16140d1604cd16040d0f237d0f13fd14018d14014d0f13bd0f137d0f133d0f03fd0f03bd1094cd10940d0f037d0f854d0f033c4735cd0a46cd0db5cd0a138d0cb5cd0a134d0bb5cd0a038d0ab5cd0a034c4735bd0796cd07960d0786cd07860c47357d04b5cd0495cd04950d0485cd04850d04464c47353d0235ed0235dd02236c47352d00236d00135d00035c47351cf1b4bcf1a47cfc938cfc934cfc838cfc834cf1a3fcf1a37cf1a36cfaa34cf193fcf193bcf1937cf7154cf7134cf7018cf7014cf1933cf4b54cf4a34cf4938cf4934cf183fcf3854cf183bcf1837cf2034cf1833c47350cf046ccf0360c4734fced46cced460cee350ced238ced234c4734bcea35ccea350cea26cceab5ccea260c47347ce346cce3454ce336cce7b5cce3238ce6b5cce3138ce5b5cce3134ce4b5cce3038ce3b5cce3034c47343ce1b6cce1b60c4724fcdfa5ecdfa52cdfa35c4724ecde46ccde460c4724bcdc45ecdc452cdc35ec47249cdab6ccdab60c4715fcd2a5ecd2a5dcd2a5ccd7828cd7824cd2a59cd605ccd6050cd2a55cd2a52cd2a51cd4126cd2a50cd293ecd2939c4715ecd1834cd0359cd0355cd0055c4715dcc2b4fcc2a4fccd828ccd824cc2a4bcc2a47ccc124cc2a43cc2a3fcc2a3bcc2a37cc825ccc8128cc8028cc8024cc2a33cc6838cc6834cc294fcc293fcc293bcc284fcc284bcc2847cc3024cc2843c4715ccbac6ccbac60cbaa6ccc015ccba94ccbf15ccba944cbd35ccbd350cbd15ccba818cbb35ccbb350cbb15ccba814c4715bcb436ccb4360cb8b5ccb435ccb7b5ccb4350cb624ccb6240cb406ccb4b5ccb4b50cb4060c47157cb046ccb0460cb0b5ccb0b50cb095ccb085ccb0264c47153ca535eca535dca535ccad134cad034ca5359cab95ccab85cca5355ca5352ca5351ca9a36ca5350ca8a50ca524eca7c50ca5249ca625cca6250ca515eca515dc47152c9db4fc9db4bca2a5cca2a50c9db47ca0c54ca0a38ca0834c9db43c9da4fc9da4bc9e35cc9e350c9da47c47150c9b36cc9b360c9b16cc9b160c4705fc8a25ec8a25dc8a25cc98028c98024c8a259c9685cc96850c8a255c8a252c8a251c94926c8a250c8a13ec93350c8a139c9195cc91950c8a05ec8a05dc8a05cc8f03cc8f034c8a059c8da5cc8da50c8a055c8c25cc8c250c8a052c8a051c8a93ec8a050c4705ec88359c88355c88155c4705dc86818c86814c78b4fc78a4fc78a4bc84b5cc78a47c82244c82124c82028c82024c78a43c78a3fc78a3bc78a37c7db44c7da5cc7d928c7d828c7d824c78a33c7894fc7893fc7893bc7884fc7884bc7a15cc78847c79024c78843c4705cc6f46cc6f460c6f26cc6f16cc7515cc7505cc6f04cc7395cc7385cc6f044c71b5cc71b50c7185cc6f02cc6fb5cc6fb50c6f85cc6f024c4705bc6536cc65360c6d35cc6535cc6c35cc65350c6aa5cc6aa50c6516cc6935cc69350c65160c67a5cc67a50c6515cc65b5cc65b50c6595cc65150c47057c60c6cc60c60c60a6cc6135cc61350c6115cc6105cc60964c47053c4f35ec4f35dc4f35cc5d934c5d834c4f359c5c15cc5c05cc4f355c4f352c4f351c5a236c4f350c59250c4f24ec4f249c5725cc57250c4f15ec4f15dc4f15cc5435cc54350c5405cc4f155c52b5cc52b50c4f152c5025cc50250c5005cc50050c4f05ec4f05dc47052c47b4fc47b4bc4ca5cc4ca50c47b47c4b238c4b134c47b43c47a4fc47a4bc4835cc48350c4815cc47a47c47050000a47c46354bfec5fc45244bfec5bc4426cbfec57c41344c41148c41144c41048c41044bfec53c3d46cc3d460c3d26cc3d16cc3d160c3d06cc3d060bfeb57c33b5ec33b52c3aa5cc3aa50c33a5ec33a5dc33a5cc3895cc3395ec37350c3725cc33952c3595cc35850c3385ec34350c3425cc33852bfeb56c2ac5ec2ac52c3135cc31350c2aa5ec2aa5dc2aa5cc2f15cc2a95ec2dc50c2da5cc2a952c2c350c2c15cc2a85ec2b25cc2a852bfeb55bfea5fc28a51c28a46bfea5ec27b56bfea5dbfea4fc23c5ec25134c25038c23c52c23935c23835bfea4ec2235cc2224cbfea4bbfea47c1d35ec1f934c1f838c1d352c1d256c1d14dc1d944c1d04dbfea46c1c24cc17b54c1b244c17a4cc17928c19a44c17924c18a44c17828c17824bfea43c16b64bfea3fc15a54c1435dc14255c1423dbfea3ec10b56c10b55c12244c10a5ec10a5dc10a46bfea3dbfe92fc0f23cbfe92bbfe927c0c24ac0d024c0c242c0c02dbfe925c0b12cc07a34c0795cc09924c07954c08924c07818c07814bfe923c0525cc05254c05128c05124bfe82fc03a44c03924c0313cbfe82bbfe827c00a4ac00a42c0092dbfe825bff82cbff134bfe823000a43b63c5fbfd238b63c5bb63c57bf7564bf7238bfa934bf7138bf9a38bf7134bf8834bf7038bf7a38bf7034b63c53b63b5fbf3b59bf3b51bf3945bf414cbf3845b63b5ebf046cbf0234bf0138bf0134bf0038bf0034b63b5bbe734dbe7236bee34cbe713abed24cbe7136be7135be7134beab4cbea934be703abe8a4cbe8828be8824be7036be7035be7034b63b5ab63b57be3c5ebe3b49be3b41be395dbe385db63b56be2b5cbdf464be1b54bdf234bdf138bdf134bdf038bdf034b63b53bd5b5dbd5b4dbd5a36bdca34bd593abdb924bd5936bd5935bd5934bd9234bd9134bd583abd7124bd7028bd7024bd5836bd5835bd5834b63b52bd3458bd3454bd336cbd3364b63a5fb63a5bbcbc6cbcbc60bd0b50bcbb5cbcbb54bcf254bcb96cbce134bcb960bcd254bcb86cbcc034bcb860b63a57b63a53bc9838bc9834b6393fbc8834bc824cb6393bbc4b5ebc6834bc4b5abc4b56bc5034bc4b52b6393abbbb4fbbbb4bbbbb47bc0454bc0238bc0234bc0134bc0034bbbb43bbba4fbbba4bbbcb5cbbcb50bbc95cbbc85cbbba47bbba43b63938b63937bb525ebb8a3cbb8828bb8824bb525abb5256bb623cbb6028bb6024bb5252bb523eb63936bb335abb3352bb303db63935ba1b4fba1b4bba1b47baea3cbae928bae924bae828bae824ba1b43ba1a4fba1a4bbac95cba1a47ba1a43ba1a3fba194fba194bba7b5cba7b50ba7a50ba785cba7850ba1947ba1943ba4c58ba4c50ba484cba4840ba1927ba182fba3024ba182bba1827ba1823b63934ba093cb9e244b9f934b9e018b9e934b9e014b63933b9b948b9b944b9b938b9b934b6383fb99a44b9a134b9994cb6383bb93b5eb98134b93b5ab93b56b96934b93b52b9393db9393ab93936b93935b93934b6383ab8b34fb8b34bb8b347b8fa38b8fa34b8f934b8f834b8b343b8b24fb8b24bb8c35cb8c350b8c15cb8c05cb8b247b8b243b63838b89938b89934b63837b7f25eb8723cb87028b87024b7f25ab7f256b84a3cb84828b84824b7f252b7f23eb7f02db7f02ab7f029b7f028b7f026b7f025b7f024b7f83cb7f021b63836b7d35ab7d352b7d13db63835b68b4fb68b4bb68b47b78454b7823cb78128b78124b78028b78024b68b43b77348b68a4fb7624cb68a4bb7415cb7405cb74050b68a47b68a43b7115cb71154b71018b71014b68a3fb6894fb6894bb6d35cb6d350b6d250b6d05cb6d050b68947b68943b68927b6b124b6882fb6a024b6882bb68827b68823b63834b6783cb64244b6683cb64144b65834b6402cb64834b64024b63833000a3fb62b54b0045fb6034ab60346b60345b60246b0045eb0045bb5eb6cb00457b5bb44b5b948b5b944b5b848b5b844b00453b51c5db51b4ab51b46b51b45b51b44b58238b51a46b51a45b56b44b5194ab55234b55134b51946b53344b53244b53144b5184ab52234b51846b00452b0035fb5025cb0035bb4cc5eb4cc52b4ca4eb4ca4db4ca45b4ca35b0035ab49c60b4996cb49960b4986cb49860b00357b3dc5eb3db5eb3db52b3db51b3db50b4635cb3db4eb4535cb3db42b4425cb3da5eb3da5db42a50b3d95eb41350b4125cb3d952b3fa50b3f850b3d85eb3e350b3e25cb3d852b00356b3ca5cb00353b3a148b3a144b3a048b3a044b0034fb3335ab33356b33236b33235b37234b3313ab36124b33136b35234b3303ab33924b33828b33036b0034eb2c45eb2c452b2c246b2c245b30244b2c14ab2f134b2c146b2da44b2d944b2c04ab2c934b2c046b0034db2a46cb2a368b2a358b0025fb24b5db24b55b24a5ab24a59b24a51b24a4ab24a46b24945b2514cb24845b0025eb22b6cb22a54b22a4cb0025bb1f45eb1f452b1f245b1f23db1f125b1f025b0025ab1d46cb1d45cb1d358b00257b1745eb1735eb1b35cb1734eb1734db17345b17342b17249b17241b1715db1705db00256b1625cb14b64b14a54b14a4cb00253b0fb5ab1325cb0fb56b0fa5db11a5cb0fa45b0fa3db0f925b0f825b00252b00246b0023eb0012fb0d23cb0012bb00127b0aa5ab0aa52b0a82db00125b0992cb09234b00123b07928b07924b0002fb0693cb0002bb00027b0345eb03452b0325ab03252b0312db00025b0202cb00934b0086cb00864b00023000a3ba9bc5fafbb46afbb45afba46afba45afb945afc14cafb845a9bc5eafa56cafa35ca9bc5baf8935af8835a9bc5aaf616caf6160af606caf6060a9bc57ae945eae935eae935dae935cae925eae925daf225cae915eae915dae915caef45caef35caef25cae9152aecb5caeca5caec85caec850ae905eae905dae905cae9b5cae9a5cae995cae9052a9bc56ae735cae7150ae705cae6564ae635ca9bc53ae3b5dae3a36ae3935ae3835a9bc52ae0c68ae0c60ae0c58ae0a58ae0a54a9bb5fadfb5ca9bb5badcc60adcc58adcc50adca6cadca60a9bb57ad8c64ad8b5cad8a38ad8938ad8934ad8838ad8834a9bb53ad5c68ad5c60ad5c58ad5b58ad5b54a9ba5fad4a5ca9ba5bad145ead1452ad1256ad124ead124dad123ea9ba5aac8c6cac8c64ac8c60ac8c58ac8c50acdb50ac8b6cac8b60ac896cacb458acb450ac8960ac9b48ac9b40ac886cac8860a9ba57abc45eabc352abc351abc350abc34eabc349ac4a5cabc342abc341ac3250abc25eabc252abc251ac1250abc15eabfb50abfa50abc152abe250abe050abc05eabcb50abca50abc052a9ba56abaa5cabaa3ca9ba53ab8138ab8134ab8038ab8034a9ba3fab425aab4256ab412aab4126ab402aab4818ab4026a9ba3ea9ba3bab0c5eab0c52ab0b5aab0b56ab0b4ea9ba39a9b94faae45eaae456aae045a9b94daad25ca9b94baaad68aaad60aaa85caaa850a9b947aa8c50aa894caa884caa8254a9b943aa6948aa6944a9b84faa245eaa2456aa214aaa2146aa2145aa293eaa2932aa2144a9b84da9e15caa084ca9e06ca9e064a9f04ca9e02ca9e024a9b84ba9b847a9c84ca9c154a9b843000a37a9aa54a16c5fa98b45a98a46a98a45a16c5ea96c5ca9723ca96b44a16c5ba95a6ca16c57a92b44a92948a92944a92848a92844a16c53a91a54a88c5da88b4aa88b46a8fa4ca88b45a8ea38a88a46a8da44a8894aa8c234a8c134a88946a8a344a8a244a8a144a8884aa89134a88846a16c52a87a54a16b5fa86b54a16b5ba8346ca8326ca8316ca83160a8306ca83060a16b57a82354a16b53a8125ca16b47a7f24ea7f24da7f24ca16b46a7e244a7bc5ea7bc52a7ba4ea7ba4da7ba4ca16b45a7ac60a16a5fa74b59a78934a78838a74b51a74b49a74a59a74a51a74a49a74945a7514ca74845a16a5ea7236ca7225ca7224ca7223ca16a5ba6c45ea6c452a7024ca6c346a6c256a6c24ea6c24da6c23ea6c23da6c125a6c025a16a5aa6a46ca6a460a6a450a16a57a5945ea59352a59351a67a36a59350a5934ea6634ca59349a6535ca59342a63934a63838a59341a5db4ea5db4da5da3aa5da36a5d93aa60124a5d936a5ea34a5e934a5d83aa5d836a59340a59251a5c24ca59249a59241a59236a5915da59b40a5905da16a56a5825ca52b64a52a5ca56a54a52a4ca52a3ca52928a54a54a52924a53a54a52828a52824a16a53a4525ea4525da4524ea4524da4523ea4523da4523ca4e23ca4512aa4c15ca4c14ca4c13ca45126a45125a45124a48a5ca48a4ca48a3ca48924a4502aa4693ca46818a46814a45026a45025a45024a16a52a42948a42944a42848a42844a16a4fa3bb5ea3bb5aa3bb56a3bb52a3ba41a3ba36a3b93aa3b936a3d934a3b83aa3c028a3c024a3b836a16a4ea36c5ea36c52a36b46a3694aa36946a37b44a37944a3684aa36846a16a4da35b54a16a3fa2ec5ea34344a2ec52a2eb5aa2eb56a32244a2eb4da2ea5ea2ea5aa2ea56a2ea52a2ea45a2ea3da16a3ea2945ea29452a29346a29345a2925aa2b350a29256a2a234a2924ea2924da16a3da1692fa27a3ca1692ba16927a2525aa25252a2502da16925a2412ca20a34a2096ca22924a20964a21924a20818a20814a16923a1e26ca1e264a1e128a1e124a1682fa1ca54a1c924a1c13ca1682ba16827a18c5ea18c52a18a5aa18a52a1892da16825a1782ca17134a16823000a339e4b5f9e4b5b9e4b57a13238a13234a130349e4b53a121449e4b4fa1145c9e4b4ba0e45ea0e452a0e239a0e235a0e0359e4b499e4b47a0a34ea0a342a0b854a0a25da0a251a0a05d9e4b45a0935ca06454a06238a06234a07344a06134a060349e4b439e4a5f9e4a5ba0336ca03360a0306c9e4a579e4a53a01144a010449e4a4fa000449ffb5c9e4a4b9fc35e9fc3529fd8349fc24e9fc2469fc0259e4a499e4a479f835d9f83519f824e9f82429f815e9f805d9e4a459f725c9f63549f61249e4a439f2b5c9f48349f2b589f2b549f29349f28349e4a3f9ef3589ef3549f08449ef25c9ef2589ef2549e4a3b9ebc589ebc549ebc509eba589eba549eb94c9e4a379e8a6c9e8a649e8a5c9e8a589e8a549e4a339e484f9e48479e534d9e53419e524d9e52419e484500094f9c1c5f9e32449c1c5b9e226c9c1c579df5649df3489df3449df2449df0449c1c539c1b5f9dda349c1b5b9db46c9db4609db26c9db06c9c1b579c1b539d8a449d89449d88449c1b4f9d79349c1b4b9d5d689d5d609d595c9c1b479d42349d41349c1b439d2b459d29469c1a5e9c19569cec5a9cec569cea499cea419cea399cea359c194e9cab5a9cab569cc8349caa4d9caa419caa399caa319c19469c635a9c63569c88349c624e9c624a9c62469c62429c615e9c193e9c50349c234e9c234a9c23469c23429c225a9c22569c193600094b98035f9bea499bf84c9bea459be84598035d9bdc6c98035b9bba6c9bba609bb86c9803579b9b5c9b9a509b985c9b8c649b88349803539b3a399b3a359b39369b61349b383a9b50249b38369b38359b38349803519b2c6c98034f9b0c6c9b0c609b093498034b9aeb5c9aeb509ae96c9803479ac36c9ac2389ac2349ac03498034398025f9a9b499a9b459a984598025d9a8b6c98025b9a6b6c9a6b609a686c9802579a4b509a4a5c9a485c9a43649802539a224e9a22469a20259802519a146c98024f99f36c99f36099f12498024b99936c99936099d25099925c99c35099925099b14099916c99994c99994099906c98024799826c98024399236c99236499603499236099226c99226099415099213499295c99295099203498023f98f46c98f46098f26c98f26498f26098023b98d46c98d46898d46098023798646c98646098636c98636098626c98985c98626498882498626098625c98734098625498612498023398014f98423598415198014e98005f98135998135598125998125598005d98005700094797f254955c5f97e144955c5b97d16c955c5797a56497a34897a34497a24497a044955c53979254955b5f978134955b5b97546c97546097526c97516c97506c955b57974234955b53972244972144972044955b4f971134955b4b96ed6896ed6096ea5c96e95c955b4796d934955b4396ba5196b95e96b95c955a5696a94695595e966c5e969234966c52966a4d966a45966a39966a3595594e96235e96523496235296224d96224196223d96223596215695594695d35e95d35295d34a95d34695f03495d24e95d24a95d24695d24295593e95c03495634e95634a95a84c95634695634295625e95625295624a95624695603e95682695603c95593600094390d45f90d45b90d45795223895223495203490d45390d35f94e35994e35194e24994f04c94e24594e04590d35e94cc6c94c93490d35b949b4d949a39949a3594993694983590d35a90d357945c5e945b49945b41945a5d945a5194585d90d356944b5c941c64941a38941a34942b5494193494183490d353936b5d936b4d936a3a936a39936a38936a36936a35936a3493c12893c12493693693a23893a23493a13493683a93812893812493802493683693683593683490d35293535893535490d25f93403493324c93324490d25b92fc6c92fc6092fb6c92fb6092f96c92f86c90d25792d25c92d25492d24c92d24490d25392c03490d24f90d24b90d24790d24392913492903490d23f928034927b4c90d23b92035a92535092515c92505c92035692393492383492034e92034292025e92025a92025692025292002590d23990d237918c5e918c5a91d85c918c56918c52918a5a91b25091b05c918a5691a024918a3e918a3291884d90d235917a4c916b4491692490d23391445891445491436c91436490d15f91146c91146091135c911b4091135490d15790d03f90d03790db5a90db5290da3d90da3190d03500093f90c2548e845f8e845b90aa6c8e8457907d64907b48907b44907a449078448e84539062549061548e835f9051348e835b90246c90246090226c90216c90206c8e8357900a349009348e83538ff2448ff0448e834f8fe2348e834b8fd25c8e83478e83438fab518faa518fa95e8e82568f835a8f83568f82398f81368e824e8f535d8f53558f52498f52458f51468e815e8f2b4d8f2b458f2a5d8f2a518e81568e81468eeb4a8eeb468eea5e8eea5a8eea568eea528e813e8ed8448e8b5e8e8b5a8ec05c8e8b568e8b528e8a4a8e8a468e883e8e90268e883c8e813600093b88745f8e3b468e3b458e3a498e3a458e39468e39458e384588745e8e256c8e235c88745b8e02398e02358e003588745a8de26c8de2608de06c8874578d145e8d135e8d135d8d125e8d125d8d125c8d9c5c8d9b5c8d12528d12518d12508d79508d115e8d115d8d4b5c8d4a5c8d495c8d49508d105e8d105d8d105c8d1a5c8d1a508d195c8d10528874568cf35c8cf2508cf05c8ce5648ce35c8874538cab5d8caa398cc03c8caa358ca9368ca8358874528c8c688c8c608c895488735f8c7b5c88735b8c5c588c5c508c596c8873578c335c8c32388c32348c30348873538c14588c14548c115488725f8bed688bed608bea5c8bea5488725b8bb46c8bb4608bb36c8bb3608bb16c8bb06c8872578b65688b65608b625c8b884c8b62548b624c8b73508b62448b612488725388724f8b0b5e8b40348b0b5a8b0b568b0b528b0a5e8b0a528b09368b083588724d8afb5c88724b8add688add608ad85c8872478abc508aba4c8ab84c8ab3548872438a5b5e8a99348a5b528a5a5e8a5a5a8a785c8a5a568a68248a5a528a58258872418a435c8a403488723f8a235c8a23508a212488723b8a024c8a02408a015c88723789f25c88723389bc6889bc6089bc5889bb5889c34089bb5488715f89845e89845289815689814e89813e89812e88715a89446c89446489446089445889445089436c89436088715788db5288db5188db5088db4e88db49890a5c88db4288db4188da5e88da5288da5188d95188715688713f88b25a88b25688b12988713e88704f88845e88845688824988824588704d88704700093788615484245f88513c884a4484245b88396c84245788056488034888034488024488083c88004484245387f15484235f87e13484235b87ac6c87ac6087aa6c87a96c87b05487a86c842357879934842353877a4487803c87784484234f87693484234b87595c842347874a3484234387314e87314c84224686db59871a3486db5186db4986da5d86fb5086da5586da4986e05c86da4584215e868b51868b4986ba34868b41868a5d868a51868a4d868a45868936842156865b5e865b5a865b56865b5286593684214e85fb5a86435085fb5685fb4e85fb4285fa5e85fa5a86105c85fa5685fa5285f94684213e85ab5e85ab5a85d85c85ab5685ab5285aa5a85aa5685aa4e85aa4284213684db4f85913484db4b84db4785623885623485613485603484db4384da4f84da4b852b5c852b5085295c85285c84da4784da4385093485083484da3f84da3b84da3784e92484da3384d936842018842b4f842b4b842b47849c54849a38849a34849934842b43842a4f842a4b84635c84635084615c84605c842a47842a43844934842a3f842a3b842a37842a33842014000933840a58840a547de45f83ea4883ea4483e9447de45b83ca6c83ca6083c96c7de4578393488393448392488392448391448390447de4537de35f7de35b83646c83646083606c7de3577de3538348447de34f7de34b7de3477de3437de25f82fb4982fb4582fa5982fa5182f8457de25e82e36c82e1247de25b82d03482aa4e82aa4682aa3d82a92682a8257de25a7de25782645e82635d82635182624982624182615e82605d7de25682525c8243648241247de25382025d82024e82024682023d82113c8201268200257de25281f0447de24f81735e81d83481735a81735681c03481735281724981724181713681993481703a8188248170368170358170347de24e815b5c8159247de24b810a5e814024810a5a810a56810a52810a3d81193c8109268108257de24a7de24780bc5e80bc5a80bc5680bc5280bb4e80ba3980ba3180b84d7de24680aa4c809b548099247de243804a5e804a5a804a56807024804a52804a4d804a3d8049268048257de24280235880235480226c8022647de15f7fbb457fba4a7fba467fba457fb95d7fb9567fb9557fb94a7fb9467fb9457fc14c7fb8457de15e7f936c7f93607f925c7f92547de1577f81247f525a7f52567f51467f603c7f51367f51267de1527f2b487f2b447f2a5c7f2a547de14f7ed25a7ed2567ed24e7ed2427ef9447ed15e7ee83c7ed1367ed83c7ed1267de14a7eab5c7eab507eaa4c7eaa447de1477e245e7e24527e224e7e224d7e22427e215a7e21567e214e7e214d7e524c7e213e7e213d7e21357e21327e29447e204d7de1467de02f7de0277dea5a7dea527dea4a7dea427de02500092f7dd1547bbc5f7dc1447bbc5b7da36c7da3607da16c7bbc577d73487d73447d72447d71447d70447bbc537d62547bbb5f7bbb5b7d346c7d34607d326c7d306c7bbb577bbb537d12447d10447bbb4f7bbb4b7cfa5c7bbb477bbb437ce1267bba3e7cb3497cb3457cb25d7cb2557cb12e7bb95e7c835d7c98347c83517c824d7c82457bb9567c245e7c6a347c24527c235e7c235a7c4b407c23567c38347c23527c224d7c22457bb94e7bcc5e7bcc5a7bcc567bcc527bcb5e7bea347bcb527bca3d7bca357bc92e7bb9467bb93600092b7b93587b994c7b984c7b93546fa45f7b73487b783c7b73446fa45b7b60547b536c7b53606fa4577b0b487b383c7b0b447b0a487b0a447b09447b12307b08446fa4537af8546fa35f7a8b497a8b457a8a467a8a457a89467a89457a884a7aa9347aa8347a88467a88457a903e7a88446fa35e7a746c7a724c6fa35b7a24597a53447a51447a24517a39347a38347a224e7a22467a20256fa35a7a046c7a04607a006c6fa35779245e79235e79235d79235c79d45c79235279235179235079b25079225e79225d79925c79925079215e79215d79215c795a5c795a5079595c79585c79205e79205d79205c792b5c792b5079295c7920526fa356790c50790a5c78fc6478fa4c6fa35378c45978c45178c25d78c24e78c24678c0256fa35278b0446fa34f78035e78913478903478035a780356786a3478693478683478035278023678023578013678013578013478313478003a7819247818247800367800357800346fa34e77ec5c77ea4c6fa34b77945e77cb4477c94477945277b84477925e77925a7792567792527790256fa34a77756877756077705c6fa34777604476745e76745a767459767458772a5c77295c77285c76745676745276745176745077045076734e76f45076724e76724d76dc5076714e76714d76ac5876ac5076a94c76a84c76704e76704d76903676704c767c58767c507670426fa346765c50765a4c764c54764a4c6fa34375f45e75f45275f25e75f25a75f25676092476082475f25275f24d75f0256fa34275d36875d36075d1546fa25f75c24c6fa25b75746c75746075a45075735875945075735075824075716c75706c6fa25775624c6fa2537533587533507542487531447530446fa24f75224c6fa24b75034875034075015c6fa24774f24c6fa24374c36874c36074c35874c25874c2546fa15f74736c74a35c74a35074736474736074735874735074726c7472606fa1577443587443507443487442487442446fa14f73f35c74245874245073f35473f35073f34873f34073f25c73f2506fa1476fa12f73d84473ab5e73ab5273ab4a73b45073b04c73ab466fa12e6fa03f732b5e732b5a737b5c737b50732b56732b52732b4e732b4a734c58734c50732b46732b4273282673281e6fa03e72db5e730b5c730b5072db5672db4e72ec5872ec5072db4672d92e6fa03d71034f71034b71034772923872923472913872913472903471034371024f72781471024b72635c72635071024772414c72414472401471024371023f72281471023b72145872145071023772001471023371f04471014f71014b71c35c71c35071c25c71c05c71014771014371a23471a03471013f71013b71884c71013771013371694871694471004f71515c71515071004771393871393471003f71214c71214071003771002f71001f71001e6fa03c6fa03770e84470635e70635a70c35c70c35070c05c70635670635270a83470634e70634a70845870845070804c70634670634270612e70603e6fa0326fab4f6fab4b6fab477022387022347021347020346fab436faa4f6faa4b6feb5c6feb506fe95c6fe85c6faa476faa436fc9346fc8346faa3f6faa3b6faa376faa336fa0300009276f91546b545f6f7a446f79446b545b6f536c6f53606f526c6f516c6b54576f23486f23446f22446f21446f20446b54536f11546b535f6f02346b535b6ed46c6ed4606ed26c6ed16c6ed06c6b53576ec2346b53536ea2446ea1446ea0446b534f6e92346b534b6e815c6b53476e72346b53436e60446e5a5c6e43456e42456e41466b525e6e0c5e6e282c6e22346e0c526e0a4d6e094e6b52466df1446df0446d2b5e6d2b526d2b4a6dc4506dc14c6dc04c6d2b466d2a5a6da3506da05c6d2a566d90346d2a4e6d2a426d293e6d293c6d683c6d283e6d314a6d52406d31466d313e6d31326d30266d283c6b52366ceb5d6ceb556ceb496ceb456cea596cea516cea496b515e6c8b5d6cd0346c8b516c8b4d6c8b456c8a516c8a496c8a416c894e6c93506c89366b51566c245a6c24566c235e6c235a6c23566c4a386c48346c23526c22496c22416c22396c21366b514e6bbc5e6bbc5a6bfa506bf85c6bbc566be8346bbc526bbb5a6bbb566bba416bba396bba316b51466b5a5e6b5a5a6b5a566b5a526b5a4e6b5a4a6b5a466b5a426b595e6b59466b59266b513e000923655b5f655b5b6b2b566b2b55655b59655b576afc646afa386afa346af934655b536aab4d6aaa3a6aaa366aa93a6ac9246aa9366aba346aa83a6aa836655b516a9844655b4f6a84606a845c655b4b6a445e6a62346a61346a44526a42396a42356a4135655b496a3350655b4769e34e69e3496a0a346a093469e34269e34169e25d69e25169e15d655b4569d35c69945469923869bb4469923469ab44699134699b44699034655b43655a5f655a5b69636c69636069616c655a57655a53694844655a4f693b5c655a4b69035e69035269193469024e690246690125655a4968f16c655a4768935d68935168924e68924268915e68915d68915c68915268985c68985068905e655a4568825c684b54684a4c686a44684a44685a44684924684824655a4367ec5867ec5467eb5c68213467eb5867eb5468034868034467e93467f34467e834655a3f67a46067a35867a35467a26c67a26467a25c67a25867a254655a3b67346867346067345867795c67345467693467345067335867335467325867325467394467304c655a3767046067025c670258670b40670254655a3365595f65595766e04465594f65594766ab5d66ab5166aa5d66aa5166a94e655945667c58667c54667b5c667b58667b5465593f65fc6865fc6065fc58664a5c664a5065fc5466323866323465fc5065fb58661b4065fb5465f95466004465f84c65593765cb5865cb5465ca5c65ca5865ca5465592f65635865635465a24c65a24465635065625865625465615465694865694465684465603c65592700084f61645f65414461645b65316c616457650b48650b44650a4465094461645361635f64f13461635b64e04464bc6c64d04464bc6064ba6c64b96c61635761635364924464914464904461634f64803461634b64705c616347644b6c644b6464493464483461634364334564304661615e61605663c45a63c45664093463c24d63c24963c24563ea5463c24163c23963c23563c13663c13461604e630b4f63a13463a034630b4b630a4f630a4b63735c63715c63705c630a47630a43635134635034630a3f630a3b630a37631a5c631a54631924631824630a3363093661604c62b35a62b35662e93462b24d62b24162d13462b23d62b23962b23562b231616046628a5c628a5062895c62885c61f34762623862623462613462603461f34361f24f61f24b62335062315c62305c61f24761f24362113462103461f23f61f23b61f23761f23361604461ab5a61ab5661aa4e61aa4a61aa4661b92461aa4261a85e61603e619934616b4e616b4a616b46616b42616a5a616a5661603600084b57cb5f61324961414c61324561314557cb5d611c6c61193457cb5b60fa6c60fa6060f96c57cb5760e35c60e25060dc6457cb5360b23960b23560b13560b03657cb5160a46c57cb4f60846c60846060803457cb4b604c5e604c5d604c52604b4e60483a60483657cb49602b5c602b5060286c57cb475ffc545ffb6c5ffa385ffa345ff93457cb435f3c5d5f3c5a5fcb5c5fca505fc85c5f3c565f3b5e5f3b5d5f3b4e5fa0445f3b4d5f3a3a5f8a5c5f3a365f393a5f71245f39365f52385f52345f51345f383a5f425c5f383657cb4157ca5f5f13495f13455f114557ca5d5efb6c5ef92457ca5b5edb6c5edb605ed96c57ca575ec3505ec25c5ebb6457ca535ea9345e924e5e92465e912557ca515e846c57ca4f5e636c5e63605e602457ca4b5e136c5e13605e42505e125c5e33505e12505e116c5e19405e106c57ca475e026c57ca435da36c5de95c5da3645dd9345da3605da26c5da2605dba505da1345da9505da03457ca3f5d546c5d54605d54505d526c5d715c5d52645d52605d525c5d525457ca3b5d1c6c5d39345d1c685d1c605d1c585d1c5057ca375cb46c5cb4605cb4505cb36c5cb3605cb26c5cd3405cd15c5cb2645cb2605cbb405cb02457ca3357c95f5c325d5c32595c815c5c81505c32555c32515c32495c32415c315d5c31595c425c5c42505c31555c315157c95e5c0b495c0b455c0a495c0a4557c95d5aba4f5bf0245aba4b5aba475bca4c5bc9285bc9245aba435aba3f5bb0245aba3b5aba375b89285b89245b88245aba335ab94f5ab94b5b535c5b525c5b52505b505c5ab9475ab9435b38345ab93f5b28345b224c5ab93b5ab9375ab9335af24c5af2445af0245ab92f5ab92b5ab9275ad0145ab9235ab83f5ab83757c95c57c9575a035d5a99345a03595a7a5c5a7a505a795c5a03555a03515a03495a5a405a54545a03415a025d5a39245a02595a1b5c5a1b505a195c5a02555a02515a015e57c95259334f59334b59e05c59334759d04c59bc5459ba3859ba3459334359324f59324b59835c59835059815c59805c59324759324359613459603459323f59323b59445859445059323759323357c95057c94f59115c59106c57c94758cb6c58cb6458ea3858ea3458cb6058c96c58d05c58c83457c93f588c6c588c68588c60588c58588c5058935058896c57c93758626c58626458626058616c57c92f581b6c581b68581b6058394858196c58283858205c58183c57c92758096c57c84f57d24957d24157d23557d15157d05e57d05257c84e00084757b95455545f57a84455545b57986c55545757734857734457724457714455545357615455535f57503455535b57246c57246057226c57216c57206c55535757113455535356f24456f14456f04455534f56e03455534b56c95c56c85c55534756ab6c56ab6456a834555343567a5156795e56885c56785e56785c555156565b59565b5156584655505e56345e56345256323956323555504e55fb5e55fb5256113455fa4d55fa4155f85655504655ab5e55ab5255ab4a55ab4655c93455aa4e55aa4a55aa4655aa4255503e559934555b4e555b4a555b46555b42555a5e555a52555a4a555a465550360008434aac5f5533465533454aac5e4aac5b4aac5754fd6454fa3854fa3454f9344aac53547b5d547b4554db44547a3a54ca44547a3654793a54aa4454a92454793654923454913454783a5482445478364aac52546c604aab5f542b59545234542b51542a4954394c542a455429454aab5e540c6c5409345408344aab5b53ac5e53ac5253ab4d53aa3953aa3553a93a53a93653a93553a93453b02453a8364aab5a539c504aab57533c5e533b52533b4e533b49536b5c533b42535a34533b41533a5d533a5153395d4aab56532b5c52f46452f23853135452f23452f13452fb5452f0344aab53522b5d522b4d522a3a522a39522a3852b25c52b24c522a36522a35522a34528a38528a3452293a526a4c5269285269245229365229355229345231285231245230285230245228364aab5251fb6c51fb6452093451fb5851fb544aaa5f51ca5c51ca5451d93451ca4c51ca444aaa5b51646c51646051636c51a13451636051935051635c516354517a5451616c516a4c51606c4aaa5751513451424c5142444aaa535131344aaa4f4aaa4b4aaa474aaa435101345100344aaa3f50f34c4aaa3b50745e50745250735a50c35050c05c50735650b03450734e50734250725e50725a50895c5072565072525071254aaa394aaa37500c5e500c5a50495c500c56500c52500a5a502a50500a56500a3e500a3250094d4aaa354ffa4c4fcb444fca6c4fe2344fca644fc9244fc8244aaa334fb3584fb3544aa95f4f846c4f84604f836c4f83604f806c4aa9574aa94f4aa9474f60344aa93f4ee45e4ee4524ee35e4ee35a4f33404ee3564f1a384f1a344ee3524ee23d4ee2394ee2354eea5c4eea544ee2314aa93a4e234f4e234b4e23474e9c544e9a384e9a344e99344e98344e23434e224f4e224b4e635c4e63504e615c4e605c4e22474e22434e41344e40344e223f4e223b4e22374e22334aa9384aa9374e0a444d7b5e4d7b524d7a5e4dea4c4d7a5a4d7a564dc24c4dc1284dc1244d7a524db24c4d792d4d79294d79254d815c4d81544d814c4d79214aa9364d145e4d145a4d525c4d52504d14564d14524d124d4d12414d115e4d205c4d11564d113e4aa9354bbb4f4bbb4b4cda5c4cd95c4cd9504cd85c4bbb474bbb434bba4f4cb8244bba4b4bba474c8a4c4c89284c89244c88244bba434bb94f4bb94b4c4b5c4c4b504c4a5c4c4a504c485c4bb9474bb9434bb93f4bb93b4c204c4bb9374c103c4c0a444bb9334bf24c4bf0244bb92f4bb92b4bb9274bd0144bb9234bb83f4bb8374aa9344b924c4b92484b92444b91444aa92f4b4b484b4b444b4b404b69404b49444b58304b50344b483c4aa9274b04604b04584b04544b036c4b03644b0a484b0a444b01344aa85f4ab46c4ab4604ab4504ab35c4ab3544aca444ab16c4abb504ab1344aa85700083f4a994c4a915445c45f45c45b4a796c45c4574a53484a53444a52444a514445c4534a414c4a31544a305445c35f4a203445c35b49f46c49f46049f26c49f16c49f06c45c35749cb5c49cb5449c93449c83445c35349b24449b14445c34f49a13445c34b49914449895c45c347497c5445c343493b51493b49493b41493a5149395e49395c49385e45c15649293448f35a48f35648f23948f13648f13448f82448f03645c14e48835d48835548825d48825948bb5c48b95c48825548aa4448825148824948915c48824548804645c05e487044477b4f477b4b477b47483a38483a34483934483834477b43482844477a4f477a4b47fb5c47fb5047f95c47f85c477a4747d24c47d24447d12447d024477a4347b93447b834477a3f477a3b47a04c477a37477a3347814147804e47784645c05c472b4d472b45472a5d472a51472a4d472a4947395c472a45472a4145c05646534f46534b46f25c46f25046f15c46f05c46534746ca3846ca3446c93446c83446534346524f46524b46935c46935046915c46905c46524746524346713446703446523f46523b46523746523345c05445c046460b4a460b46460a5e460a5a460a56461124460a5245c03e45cb5e45cb5a45e95c45cb5645cb5245ca4a45ca4645c03600083b3b745f45734645734545724945914c4572454571454570464570453b745e455d6c455b5c3b745b4533454532394532354531353b745a45126c45126045116c3b7457445c5e445b5e445b5d445a5e445a5d445a5c44d35c445a52445a51445a5044a95c44a95044595e44595d44595c44825c44825044595244695044685044585e44585d3b7456444b5c443d64443b5c3b745343fb5d43fb4e43fb4243fa3943fa3543f93543f8363b745243d46843d46043d84c43d0543b735f43835a43835943835143834a43a25043834643804a43884c4380463b735e435d6c435d64435b5c435b4c3b735b43345843435c43345043306c3b735742ed6c431b5c42ed6442ec6442eb5c42ea3842ea3442e9343b735342145d42145a42c35c42c25042145642ab5c42a85c42145542135e42905442135d42134e42134d42123a426a4c42123642113a424a4c424924421136422a38422a3442293442103a421a4c4210363b735241e45841f95c41e45441e84c41e0543b725f41ba5c41ba5441ba4c41ba443b725b41846c41846041836c41836041816c41806c3b725741625c4162544160243b72534151343b724f40cb5e41393440cb5a40cb5641213440cb5241104440ca5e40ca5240c93a40c93640c93540c93440d02840d02440c8363b724d40ab5c40b24c40a9243b724b3b724740924c408b543b7243402c5e402c52402b5e402b52402a5e402a5a40434040415c402a56402a524029253b724140135c4011343b723f3ff35c3ff3503ff0243b723b3fca4c3fca403fd0443fc85c3b72373fba5c3b72333f8c583f9a5c3f9a503f8c543f88543b715f3f646c3f64603f636c3f63603b71573b714f3f035e3f035a3f03563f2a383f2a343f03523f02393f02353f08443f015e3b714d3b71473b713f3ed94c3ed85c3b71373eab5c3eab503eaa5c3eaa543eaa503b712f3e535c3e53583e53503e525c3e52503e515c3e594c3e59403e584c3e503c3b71273e1c683e1c603e1c583e1b603e1b583e1b543b705f3dbc5e3dbc523dbb5e3dbb523db8563db84e3dd8243db83e3dc8263db83c3db82e3b705a3d6c6c3d6c643d6c603d6c583d6c503d6b6c3d6b603d6b503d696c3b70573bf3523bf3513bf3503bf34e3bf3493d325c3bf3423bf3413bf25e3bf2523bf2513d035c3bf24e3cea4c3cea3c3bf2493cda5c3bf2423cca4c3bf2413c624e3c624d3c623e3c623d3c612a3c894c3c893c3c61263c602a3c693c3c68143c60263bf2403bf1513c32503c315c3c31503c31403bf05e3bf05d3c114e3c11423bf05c3bfb503bfa403bf0523b70563be1343b703f3b7b5e3b7b523bc0243b7a5a3b7a563b79293b782a3b78263b78253b814e3b81423b78243b703e0008373b605438c45f3b503c3b494438c45b3b386c38c4573b13483b13443b12443b114438c4533b005438c35f3af03438c35b3ac46c3ac4603ac26c3ac16c3ac06c38c3573aa35c3aa3543aa03438c3533a8a443a894438c34f3a783438c34b3a685c38c3473a54543a513438c3433a384e3a384c38c1463a03593a03513a03493a02493a095c3a024538c05e39bb5d39bb5539bb5139bb4939bb4139ba5d39ba5139b83638c05639745e39745239735e39735a39735639735239713639703638c04e391b5a395b50391b56391b4e391b42391a5e391a5a391a56391a5239184638c03e38cb5e38cb5a38f95c38cb5638cb5238ca5a38ca5638ca4e38ca4238c03600083338b12438a25838a25429545f389124387a48387a4438784429545b38526c38612438526038506c295457380b48380b44383124380a48380a4438193c38094438084429545329535f29535b37dc6c37dc6037d96c29535729535337c14429534f29534b29534729534329525f37635d37635537634937634537625937625137614529525e37436c37412437402429525b36fa4e36fa4636fa3d36f92a36f92636f92536f92436f82629525a36e46c36e46029525736245e36235e36235d36235c36235236a93436235136723a36723636713a36713636703a36703636235036635036234d36234536224936224136215d362a5c362a5036205e29525636125c35e36435e25c35fa5435e25435e12435e024295253352a5d352a4e352a4d352a4c352a4635aa5c352a45352a44359244352a3d357a4c357a4435292a35594c35594435593c35292635292535292435314435301435282629525229524f34c45a34c45634c35e34c35a34c35634e93434c35234c24934c24134c13534c03629524e34a35c34a12434a02429524b34245e34245234225e34792434225a34225634612434225234223d34212a34413c34212634212534212434202629524a29524733b45e33b45a33b45633f13433b45233e34c33b35a33b35633b34e33b23933b23133b14d29524633a24c33735433726c338a4433726433712433702429524333624432745e32745232725e32725d32725c33312432725a33234032725632725533034e33034232725432f12432725232e25432724d32d25432723d32ba5c32ba5432712a32a15c32a15432712632712532712432795432781432702629524232435832435432425832425432405429515f32136c32136032126c32126032106c29515731e34831e34431e24831e24431e04429514f31b35c31b35031b25c31b25031b05c29514729513f29513731902429512f311a5e311a5a316b5c316b50311a5631524c315244311a52311a4e311a4a311a4631225c312254311a4229512a307b4f307b4b30f85c307b4730d23830d23430d13430d034307b43307a4f307a4b30ab5c30ab50307a47307a43307a3f307a3b307a37307a332951282951272fc2322fc15e30513c2fc15a303b5c303b502fc15630194c30194430193c2fc1522fc14e30013c2fc14a2fc1462fd95c2fd9542fd93c2fc1422fc9302fc03e2951262f0b5e2f0b5a2f9b5c2f9b502f0b562f0b522f0b4e2f0b4a2f6c582f6c502f0b462f0b422f49482f48442f095e2f09562f30342f094e2f21402f09462f092e2f083e2951252d8b4f2ef0342d8b4b2d8b472eba382eba342eb9382eb9342eb8342d8b432ea1442ea0442d8a4f2d8a4b2e735c2e73502e715c2e705c2d8a472d8a432e51342e50342d8a3f2d8a3b2e24582e24502e214c2e204c2d8a372e10142d8a332d894f2d894b2deb5c2deb502d89472dd8142d89432d893f2d893b2d89372db0142d89332d882f2d99362d882e2d88272951242d43582d43542d426c2d63502d42642d49482d49442d412429505f2c63592d29342c63512c63452c624a2c62462c62452ce14e2ce14d2ce04e2ce0422c62442c615d2c61562cc3502c61552c614a2c61462c61452c82442c92402c81542c81442c601a2c69442c68442c601629505e2c136c2c13602c125c2c3b502c12542c29442c116c2c1a502c11242950572c00242bca5a2bca562bc9262bc8462bc8362bd0142bc8262950522b83482b83442b825c2b82542b994c2b81442b8a382b812429504f2b71242ad25a2ad2562ad24e2b4a542b49242ad2422ad1262b302e2ad1242b1a442b19442ad05e2aea4a2aea462ae94a2ae9462ae8162ad05c2ad0362ad02629504a2a8b5c2a8b502a8a4c2aaa302a8a442a914c2a91402a89242950472a7a44295c5e295c52295b5e2a5934295b52295a4e295a4d295a422a301429595a2a1a502a1a4c29595629594e29594d29fa4c29593e29593d29593529d15429d01429593229c14c29581a29a04c29a03c29a03429581629581529624e29624229613929613129603e29603229581429504600082f294054251c5f293044251c5b29136c29136029106c251c5728db4828db4428f03c28da4428d94428d844251c5328c954251b5f251b5b28946c28946028a05428926c28916c251b57251b5328783c286a44286944251b4f251b4b28515c251b47284454251b4328135a28135628112628181428102625193e27cb5927cb5127cb4927cb4527ca5d27db5027ca5527c82e25185e277b5d27b134277b51277b49279a34277b41277a4d278350277a45251856272c5e272c52272b5e272b5a272b56274134272b52272a4d272a4525184e26cc5e26cc5a26cc5627013426cc5226cb5e26ea3426cb5226ca3d26ca3526c82e25184625183625cb4f25cb4b269a5c269a5025cb4726723826723426713426703425cb4326604425ca4f25ca4b26335c26335026315c26305c25ca4725ca4326113426103425ca3f25ca3b25f84c25ca3725ca3325d24a25d24625d01625c82e25182c25234f25234b252347258a38258a3425893425883425234325224f25224b255b5c255b5025585c25224725224325403425223f25223b25223725223325182400082b24f35824f94c24f84c24f3541c8c5f24db4824db441c8c5b24c36c24c3601c8c57248b48248b44248a48248a442489442488441c8c531c8b5f243b49243b45243a46243a452439452449342438462438451c8b5e24246c24224c1c8b5b24093424083423f24e23f24623f1251c8b5a23d46c23d46023d16c1c8b5723045e23035e23035d23035c230352230351230350238a5023025e23025d236a5c236a5023015e23015d23015c23435c234350230152231a5c231a5023185c23185023005e23005d23005c1c8b5622f25c22e46422e24c1c8b5322aa5d22aa4e22aa4622aa3e22aa3222a9251c8b522299441c8b4f21f35e22793422783421f35a21f35622523422513422503421f35221f23621f23521f13a21f13621f13521f13422082822082421f03621f03521f0341c8b4e21e14421d45c21d24c1c8b4b217c5e21ab4421a94421a844217c52217a5e217a5a217a56217a522179251c8b4a1c8b4721045e21045a21425c21415c21405c21045621045221034e21024e21024d21014d21004e21004d1c8b4620f24c20e45420e24c1c8b4320545e20c34420c14420545220525e20525a20a34020525620823c20812420802420525220714420524d20523e2052322051251c8b422033682033602030541c8a5f20224c1c8a5b1fe46c1fe4601fe3581fe3501fe16c1fea401fe06c1c8a571fd24c1c8a531f93581f93501faa481faa401f91441f9a481f90441c8a4f1f824c1c8a4b1f63481f63401f605c1c8a471f524c1c8a431f1b581f335c1f33501f1b541f1a581f1a541c895f1ef36c1ef3601ef26c1ef2601c89571eb3581eb3501eb3481eb3441eb2481eba301eb2441c894f1e7b5c1e7b501e7b481e7b401e7a5c1e7a501c89471c893f1e1a5e1e1a5a1e1a561e1a521e1a4e1e1a4a1e1a461e1a421e195e1e19461c893d1c89371c892f1df13c1df04c1c89271dc3681dc3601dc3581dc2581dc2541c885f1d6b6c1da35c1da3501d6b641d6b601d6b581d6b501d6a6c1d6a601d696c1c88571d1b581d1b501d1b481d1a481d3a301d1a441d22381d22301d19441c884f1cdb5c1cdb541cdb501cdb481cdb401cda5c1cda501c88471cc9241c882f1c935e1c93521c934a1c93461c901a1c90161c882e0008271c794c1c705417cc5f1c59441c584417cc5b1c336c1c33601c316c1c306c17cc571c03481c03441c02441c01441c004417cc531bf14c1be85417cb5f1bd93417cb5b1bac6c1bac601baa6c1ba96c1ba86c17cb571b993417cb531b7a441b79441b784417cb4f1b693417cb4b1b59441b505c17cb471b3c541b393417cb431b0b591b0b511b0b451b0a451b084617c95e1acc5e1acc521acb5e1acb521aca4d1ad0341ac84e17c9461ab8441a7b5e1a7b521a7b4a1a984c1a7b461a783e1a80261a783c17c9361a33591a61341a33511a33491a33451a32591a32511a324917c85e198b5d198b51198b491a02381a0134198b41198a5d19e35c19e350198a55198a51198a49198a4119895e19895c19884e19935019924019905c19883617c85618fc5e19713418fc5218fb5e19593418fb5a18fb56193a3819393418fb5218fa4918fa4118fa3918f93618f93419002418f83617c84e18745e18745a18d25018d15c18745618c23418745218735e18a23818a13418735218724d18724518724118723918723117c84617d25e17d25a184b5c184b5017d25618324c18324417d25217d24e17d24a17d24618025c18025417d24217d12617ea4417d05e17d04617d02617c83e00082317b95413c45f17a94413c45b17816c17914017895417806c13c45717534817534417524417514417504413c45317325417315417305413c35f17213413c35b16f46c16f46016f26c16f16c16f06c13c35716e13413c35316c24416c14416c04413c34f16b13413c34b16925c16915c16905c13c34716813413c34316692616682e13c23e162b49162b45162a49163b5c163b50162a4516292e13c15e16035d16035116025d16025113c156159c5a159c56159b5e159b5a159b5615c23815c234159b52159a49159a41159a39159a3513c14e15245e15245a152456156a38156a3415245215235a15534015235615224d15224115223915223115212e13c14614a35a15035015005c14a35614f03414a34e14a34214a25e14a25a14a25614a25214a24e14a24a14a24614a24213c13e14035e14035a147b5c147b5014035614035214034e14034a144c58144c5014034614034214025a142b5014025614024e14024214012e14003e13c13613c93e13c92613c85e13c84613c83613c82613c03e00081f13b0540a445f1392441391441390440a445b13815413726c13706c0a445713603413334813503c1333441332441331441330440a44531320540a435f13112c1302341300340a435b12d46c12d46012d26c12d16c12d06c0a435712b23412b13412b0340a43531292441291441290440a434f12812c1272341270340a434b12605c0a43471242341241341240340a434311fb4512285c11fa4511f946120a3d12083e11f94411f8460a425e11e94411bc5e11bc5211d03411ba4d11b94e11b84e0a424611a94411535e11535211534a11845011814c11534611513e11623611602611513c11503e0a423611035e11035211334411015e11014611013611124811012611004e0a414610cb5910cb5110cb4910cb4510ca4910ca450a405e104b5d10aa3810aa34104b51104b49109134104b41104a5d104a5110495e10494e1063401049361052401048360a40560fdc5e0fdc520fdb5e0fdb5a0fdb56100a38100a340fdb520fda390fda350fd9460fd9360fd8360a404e0f7c5e0f7c5a0f7c560faa380faa340f7c520f7b5e0f91340f7b520f7a4d0f7a410a40460dfb5e0f61240dfb5a0f435c0f43500f415c0dfb560f31240dfb520f21340dfb4e0f11240dfb4a0dfb460ef9240dfb420dfa5e0dfa5a0ed35c0ed3500dfa560eba4c0eba440dfa520dfa4e0dfa4a0dfa460e8a5c0e8a540dfa420e72440e70440df95e0e624c0df9460df9360e224e0e22420e223a0e33400e22360e202e0df9340e103c0df9260e00240df8460a403e0bab4f0dd9340dd8340bab4b0dc8440dc15c0bab470d9a380d9a340d99340d98340bab430baa4f0d801c0d79240baa4b0d535c0d53500d515c0d505c0baa470d2a4c0d2a440d29240d28240baa430d11340d10340baa3f0d001c0cf9240baa3b0baa370cca5c0cca540cc9240cc8240baa330c9a350c99350c98360ca12d0c98340ba94e0c88340c6b4e0c6b420c693d0c683e0ba9360c58340c124e0c12420c123a0c33400c303c0c12360c102e0c19260c102c0ba9260bb24e0bf9240bb2420bb12d0bb1250bda340bb04e0bb0360bb0260bb9380bb0160ba8360a403c0b035e0b035a0b835c0b83500b03560b03520b034e0b034a0b03460b03420b025e0b025a0b335c0b33500b02560b02520b024e0b024a0b02460b02420a40360a4b4f0a4b4b0a4b470ac2380ac2340ac1340ac0340a4b430a4a4f0a4a4b0a8b5c0a8b500a895c0a885c0a4a470a4a430a69340a68340a4a3f0a4a3b0a4a370a4a330a403400081b0a314c0a2a5405845f0a12440a104405845b0a026c05845709d34809d34409d24409d14409d04405845309c14c09b25409b15405835f09a23405835b09746c09746009726c09716c09706c058357095a34095834058353093a4409394409384405834f092a3405834b091944090a5c09095c05834708f23408f03405834308b34908b34508b24908b24508b14608b83408b04605825e08735d08735108725d08725108715e08715c08705e05825607f35e08593407f35a07f356082a38082a3408293408283407f35207f23907f23507f13607f13407f82407f03605824e078c5e078c5a07ba5c07ba5007b95c07b85c078c56078c52078a4d078a4107894e07884e05824606ea5e07712406ea5a06ea56074a4c074a4407492406ea5206ea4e07312406ea4a06ea46070a5c070a5407092406ea4206e92606e92406e82605823e06d84406335e06335a06ab5c06ab5006a95c06a85c06335606335206893406883406334e06334a06645806645006604c06334606334206313e06403c06303e06303c05823606214405f15e06114c05f14606003c05f12605f02605813e058b5e058b5205cb5005c85c05895605b82405893e05a14c05a01405892e05884e05882e05804600081705705400145f055a4405584400145b053a6c05396c05386c001457050b48050b44050a4405094405084400145304f94c04e95404e85400135f04d23404d03400135b04a46c04a46004a26c04a16c04a06c001357048a34048834001353046a4404694404684400134f04523404503400134b04414404315c04305c001347041a3404183400134303fb4503fa4503f84600125e03d45e03d45203d24d03d04e00124603b94403b844035b5e035b52035b4a038c5003894c03884c035b4603593e03593c03583e03602e03583c001236034a4403015e033a4c03014603283c03013603012603102e03012403002600113e029b5902ea34029b51029b49029b45029a5d02c350029a55029a49029a4502a24402982e00105e022b5d022b51022b49027234022b41022a5d022a51022a4d024b50022a4502294e02335002293600105601b45e02123401b45201b35e01b35a01b35601e23801e23401b35201b24d01b24501b23901b23501b13600104e01245e01245a018a5c018a5001245601713401703401245201235e015a3401235201224d01224101223d01223501281401202e001046009a5e009a5a00fb5c00fb50009a56009a52009a4e009a4a009a46009a4200c14400995e00b14c00994600a03c00992600103e001b5e001b5a00635c00635000615c00605c001b56001b52004134004034001b4e001b4a001b46001b4200182e00103600081300001f 13 11
set_option maxHeartbeats 0 in
theorem rc_2 : dagCheckRootsV4 m_2 g_2 ep_2 7490 bds_2 (dagTraceF m_2 s_2 8 f_2) (cur_2 0) s_2 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_0 : treeBlockF 0 32 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_1 : treeBlockF 32 64 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_2 : treeBlockF 64 96 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_3 : treeBlockF 96 128 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_4 : treeBlockF 128 160 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_5 : treeBlockF 160 192 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_6 : treeBlockF 192 224 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_7 : treeBlockF 224 256 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_8 : treeBlockF 256 288 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_9 : treeBlockF 288 320 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_10 : treeBlockF 320 352 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_11 : treeBlockF 352 384 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_12 : treeBlockF 384 416 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_13 : treeBlockF 416 448 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_14 : treeBlockF 448 480 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_15 : treeBlockF 480 512 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_16 : treeBlockF 512 544 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_17 : treeBlockF 544 576 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_18 : treeBlockF 576 608 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_19 : treeBlockF 608 640 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_20 : treeBlockF 640 672 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_21 : treeBlockF 672 704 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_22 : treeBlockF 704 736 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_23 : treeBlockF 736 768 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_24 : treeBlockF 768 800 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_25 : treeBlockF 800 832 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_26 : treeBlockF 832 864 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_27 : treeBlockF 864 896 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_28 : treeBlockF 896 928 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_29 : treeBlockF 928 960 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_30 : treeBlockF 960 992 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_39 : treeBlockF 1248 1280 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_40 : treeBlockF 1280 1312 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_41 : treeBlockF 1312 1344 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_42 : treeBlockF 1344 1376 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_43 : treeBlockF 1376 1408 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_44 : treeBlockF 1408 1440 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_45 : treeBlockF 1440 1472 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_46 : treeBlockF 1472 1504 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_47 : treeBlockF 1504 1536 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_48 : treeBlockF 1536 1568 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_49 : treeBlockF 1568 1600 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_50 : treeBlockF 1600 1632 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_51 : treeBlockF 1632 1664 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_52 : treeBlockF 1664 1696 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_53 : treeBlockF 1696 1728 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_54 : treeBlockF 1728 1760 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_55 : treeBlockF 1760 1792 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_56 : treeBlockF 1792 1824 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_57 : treeBlockF 1824 1856 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_58 : treeBlockF 1856 1888 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_59 : treeBlockF 1888 1920 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_60 : treeBlockF 1920 1952 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_61 : treeBlockF 1952 1984 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_62 : treeBlockF 1984 2016 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_63 : treeBlockF 2016 2048 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_64 : treeBlockF 2048 2080 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_65 : treeBlockF 2080 2112 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_66 : treeBlockF 2112 2144 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_67 : treeBlockF 2144 2176 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_68 : treeBlockF 2176 2208 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_69 : treeBlockF 2208 2240 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_70 : treeBlockF 2240 2272 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_71 : treeBlockF 2272 2304 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_72 : treeBlockF 2304 2336 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_73 : treeBlockF 2336 2368 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_74 : treeBlockF 2368 2400 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_75 : treeBlockF 2400 2432 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_76 : treeBlockF 2432 2464 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_77 : treeBlockF 2464 2496 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_78 : treeBlockF 2496 2528 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_79 : treeBlockF 2528 2560 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_80 : treeBlockF 2560 2592 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_81 : treeBlockF 2592 2624 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_82 : treeBlockF 2624 2656 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_83 : treeBlockF 2656 2688 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_84 : treeBlockF 2688 2720 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_85 : treeBlockF 2720 2752 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_86 : treeBlockF 2752 2784 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_87 : treeBlockF 2784 2816 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_88 : treeBlockF 2816 2848 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_89 : treeBlockF 2848 2880 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_90 : treeBlockF 2880 2912 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_91 : treeBlockF 2912 2944 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_92 : treeBlockF 2944 2976 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_93 : treeBlockF 2976 3008 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_94 : treeBlockF 3008 3040 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_95 : treeBlockF 3040 3072 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_96 : treeBlockF 3072 3104 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_97 : treeBlockF 3104 3136 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_98 : treeBlockF 3136 3168 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_99 : treeBlockF 3168 3200 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_100 : treeBlockF 3200 3232 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_101 : treeBlockF 3232 3264 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_102 : treeBlockF 3264 3296 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_103 : treeBlockF 3296 3328 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_104 : treeBlockF 3328 3360 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_105 : treeBlockF 3360 3392 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_106 : treeBlockF 3392 3424 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_107 : treeBlockF 3424 3456 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_108 : treeBlockF 3456 3488 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_109 : treeBlockF 3488 3520 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_110 : treeBlockF 3520 3552 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_111 : treeBlockF 3552 3584 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_112 : treeBlockF 3584 3616 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_113 : treeBlockF 3616 3648 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_114 : treeBlockF 3648 3680 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_115 : treeBlockF 3680 3712 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_116 : treeBlockF 3712 3744 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_117 : treeBlockF 3744 3776 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_118 : treeBlockF 3776 3808 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_119 : treeBlockF 3808 3840 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_120 : treeBlockF 3840 3872 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_121 : treeBlockF 3872 3904 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_122 : treeBlockF 3904 3936 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_123 : treeBlockF 3936 3968 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_124 : treeBlockF 3968 4000 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_125 : treeBlockF 4000 4032 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_126 : treeBlockF 4032 4064 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_127 : treeBlockF 4064 4096 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_128 : treeBlockF 4096 4128 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_129 : treeBlockF 4128 4160 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_130 : treeBlockF 4160 4192 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_131 : treeBlockF 4192 4224 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_132 : treeBlockF 4224 4256 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_133 : treeBlockF 4256 4288 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_134 : treeBlockF 4288 4320 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_135 : treeBlockF 4320 4352 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_136 : treeBlockF 4352 4384 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_137 : treeBlockF 4384 4416 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_138 : treeBlockF 4416 4448 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_139 : treeBlockF 4448 4480 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_140 : treeBlockF 4480 4512 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_141 : treeBlockF 4512 4544 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_142 : treeBlockF 4544 4576 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_143 : treeBlockF 4576 4608 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_144 : treeBlockF 4608 4640 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_145 : treeBlockF 4640 4672 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_146 : treeBlockF 4672 4704 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_147 : treeBlockF 4704 4736 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_148 : treeBlockF 4736 4768 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_149 : treeBlockF 4768 4800 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_150 : treeBlockF 4800 4832 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_151 : treeBlockF 4832 4864 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_152 : treeBlockF 4864 4896 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_153 : treeBlockF 4896 4928 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_154 : treeBlockF 4928 4960 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_155 : treeBlockF 4960 4992 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_156 : treeBlockF 4992 5024 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_157 : treeBlockF 5024 5056 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_158 : treeBlockF 5056 5088 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_159 : treeBlockF 5088 5120 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_160 : treeBlockF 5120 5152 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_161 : treeBlockF 5152 5184 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_162 : treeBlockF 5184 5216 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_163 : treeBlockF 5216 5248 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_164 : treeBlockF 5248 5280 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_165 : treeBlockF 5280 5312 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_166 : treeBlockF 5312 5344 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_167 : treeBlockF 5344 5376 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_168 : treeBlockF 5376 5408 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_169 : treeBlockF 5408 5440 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_170 : treeBlockF 5440 5472 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_171 : treeBlockF 5472 5504 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_172 : treeBlockF 5504 5536 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_173 : treeBlockF 5536 5568 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_174 : treeBlockF 5568 5600 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_175 : treeBlockF 5600 5632 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_176 : treeBlockF 5632 5664 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_177 : treeBlockF 5664 5696 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_178 : treeBlockF 5696 5728 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_179 : treeBlockF 5728 5760 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_180 : treeBlockF 5760 5792 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_181 : treeBlockF 5792 5824 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_182 : treeBlockF 5824 5856 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_183 : treeBlockF 5856 5888 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_184 : treeBlockF 5888 5920 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_185 : treeBlockF 5920 5952 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_186 : treeBlockF 5952 5984 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_187 : treeBlockF 5984 6016 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_188 : treeBlockF 6016 6048 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_189 : treeBlockF 6048 6080 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_190 : treeBlockF 6080 6112 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_191 : treeBlockF 6112 6144 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_192 : treeBlockF 6144 6176 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_193 : treeBlockF 6176 6208 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_194 : treeBlockF 6208 6240 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_195 : treeBlockF 6240 6272 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_196 : treeBlockF 6272 6304 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_197 : treeBlockF 6304 6336 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_198 : treeBlockF 6336 6368 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_199 : treeBlockF 6368 6400 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_200 : treeBlockF 6400 6432 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_201 : treeBlockF 6432 6464 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_202 : treeBlockF 6464 6496 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_203 : treeBlockF 6496 6528 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_204 : treeBlockF 6528 6560 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_205 : treeBlockF 6560 6592 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_206 : treeBlockF 6592 6624 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_207 : treeBlockF 6624 6656 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_208 : treeBlockF 6656 6688 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_209 : treeBlockF 6688 6720 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_210 : treeBlockF 6720 6752 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_211 : treeBlockF 6752 6784 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_212 : treeBlockF 6784 6816 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_213 : treeBlockF 6816 6848 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_214 : treeBlockF 6848 6880 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_215 : treeBlockF 6880 6912 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_216 : treeBlockF 6912 6944 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_217 : treeBlockF 6944 6976 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_218 : treeBlockF 6976 7008 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_219 : treeBlockF 7008 7040 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_220 : treeBlockF 7040 7072 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_221 : treeBlockF 7072 7104 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_222 : treeBlockF 7104 7136 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_223 : treeBlockF 7136 7168 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_224 : treeBlockF 7168 7200 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_225 : treeBlockF 7200 7232 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_226 : treeBlockF 7232 7264 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_227 : treeBlockF 7264 7296 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_228 : treeBlockF 7296 7328 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_229 : treeBlockF 7328 7360 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_230 : treeBlockF 7360 7392 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_231 : treeBlockF 7392 7424 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_232 : treeBlockF 7424 7456 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_233 : treeBlockF 7456 7488 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_2_234 : treeBlockF 7488 7490 (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) = true := by decide +kernel
theorem nj_2_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_2_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_2_1 h1 h2)
theorem nj_2_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_1 (fun _ h1 h2 => treeBlockF_at nb_2_2 h1 h2)
theorem nj_2_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_2 (fun _ h1 h2 => treeBlockF_at nb_2_3 h1 h2)
theorem nj_2_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_3 (fun _ h1 h2 => treeBlockF_at nb_2_4 h1 h2)
theorem nj_2_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_4 (fun _ h1 h2 => treeBlockF_at nb_2_5 h1 h2)
theorem nj_2_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_5 (fun _ h1 h2 => treeBlockF_at nb_2_6 h1 h2)
theorem nj_2_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_6 (fun _ h1 h2 => treeBlockF_at nb_2_7 h1 h2)
theorem nj_2_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_7 (fun _ h1 h2 => treeBlockF_at nb_2_8 h1 h2)
theorem nj_2_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_8 (fun _ h1 h2 => treeBlockF_at nb_2_9 h1 h2)
theorem nj_2_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_9 (fun _ h1 h2 => treeBlockF_at nb_2_10 h1 h2)
theorem nj_2_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_10 (fun _ h1 h2 => treeBlockF_at nb_2_11 h1 h2)
theorem nj_2_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_11 (fun _ h1 h2 => treeBlockF_at nb_2_12 h1 h2)
theorem nj_2_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_12 (fun _ h1 h2 => treeBlockF_at nb_2_13 h1 h2)
theorem nj_2_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_13 (fun _ h1 h2 => treeBlockF_at nb_2_14 h1 h2)
theorem nj_2_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_14 (fun _ h1 h2 => treeBlockF_at nb_2_15 h1 h2)
theorem nj_2_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_15 (fun _ h1 h2 => treeBlockF_at nb_2_16 h1 h2)
theorem nj_2_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_16 (fun _ h1 h2 => treeBlockF_at nb_2_17 h1 h2)
theorem nj_2_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_17 (fun _ h1 h2 => treeBlockF_at nb_2_18 h1 h2)
theorem nj_2_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_18 (fun _ h1 h2 => treeBlockF_at nb_2_19 h1 h2)
theorem nj_2_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_19 (fun _ h1 h2 => treeBlockF_at nb_2_20 h1 h2)
theorem nj_2_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_20 (fun _ h1 h2 => treeBlockF_at nb_2_21 h1 h2)
theorem nj_2_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_21 (fun _ h1 h2 => treeBlockF_at nb_2_22 h1 h2)
theorem nj_2_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_22 (fun _ h1 h2 => treeBlockF_at nb_2_23 h1 h2)
theorem nj_2_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_23 (fun _ h1 h2 => treeBlockF_at nb_2_24 h1 h2)
theorem nj_2_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_24 (fun _ h1 h2 => treeBlockF_at nb_2_25 h1 h2)
theorem nj_2_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_25 (fun _ h1 h2 => treeBlockF_at nb_2_26 h1 h2)
theorem nj_2_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_26 (fun _ h1 h2 => treeBlockF_at nb_2_27 h1 h2)
theorem nj_2_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_27 (fun _ h1 h2 => treeBlockF_at nb_2_28 h1 h2)
theorem nj_2_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_28 (fun _ h1 h2 => treeBlockF_at nb_2_29 h1 h2)
theorem nj_2_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_29 (fun _ h1 h2 => treeBlockF_at nb_2_30 h1 h2)
theorem nj_2_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_30 (fun _ h1 h2 => treeBlockF_at nb_2_31 h1 h2)
theorem nj_2_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_31 (fun _ h1 h2 => treeBlockF_at nb_2_32 h1 h2)
theorem nj_2_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_32 (fun _ h1 h2 => treeBlockF_at nb_2_33 h1 h2)
theorem nj_2_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_33 (fun _ h1 h2 => treeBlockF_at nb_2_34 h1 h2)
theorem nj_2_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_34 (fun _ h1 h2 => treeBlockF_at nb_2_35 h1 h2)
theorem nj_2_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_35 (fun _ h1 h2 => treeBlockF_at nb_2_36 h1 h2)
theorem nj_2_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_36 (fun _ h1 h2 => treeBlockF_at nb_2_37 h1 h2)
theorem nj_2_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_37 (fun _ h1 h2 => treeBlockF_at nb_2_38 h1 h2)
theorem nj_2_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_38 (fun _ h1 h2 => treeBlockF_at nb_2_39 h1 h2)
theorem nj_2_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_39 (fun _ h1 h2 => treeBlockF_at nb_2_40 h1 h2)
theorem nj_2_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_40 (fun _ h1 h2 => treeBlockF_at nb_2_41 h1 h2)
theorem nj_2_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_41 (fun _ h1 h2 => treeBlockF_at nb_2_42 h1 h2)
theorem nj_2_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_42 (fun _ h1 h2 => treeBlockF_at nb_2_43 h1 h2)
theorem nj_2_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_43 (fun _ h1 h2 => treeBlockF_at nb_2_44 h1 h2)
theorem nj_2_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_44 (fun _ h1 h2 => treeBlockF_at nb_2_45 h1 h2)
theorem nj_2_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_45 (fun _ h1 h2 => treeBlockF_at nb_2_46 h1 h2)
theorem nj_2_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_46 (fun _ h1 h2 => treeBlockF_at nb_2_47 h1 h2)
theorem nj_2_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_47 (fun _ h1 h2 => treeBlockF_at nb_2_48 h1 h2)
theorem nj_2_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_48 (fun _ h1 h2 => treeBlockF_at nb_2_49 h1 h2)
theorem nj_2_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_49 (fun _ h1 h2 => treeBlockF_at nb_2_50 h1 h2)
theorem nj_2_51 : ∀ i, 0 ≤ i → i < 1664 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_50 (fun _ h1 h2 => treeBlockF_at nb_2_51 h1 h2)
theorem nj_2_52 : ∀ i, 0 ≤ i → i < 1696 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_51 (fun _ h1 h2 => treeBlockF_at nb_2_52 h1 h2)
theorem nj_2_53 : ∀ i, 0 ≤ i → i < 1728 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_52 (fun _ h1 h2 => treeBlockF_at nb_2_53 h1 h2)
theorem nj_2_54 : ∀ i, 0 ≤ i → i < 1760 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_53 (fun _ h1 h2 => treeBlockF_at nb_2_54 h1 h2)
theorem nj_2_55 : ∀ i, 0 ≤ i → i < 1792 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_54 (fun _ h1 h2 => treeBlockF_at nb_2_55 h1 h2)
theorem nj_2_56 : ∀ i, 0 ≤ i → i < 1824 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_55 (fun _ h1 h2 => treeBlockF_at nb_2_56 h1 h2)
theorem nj_2_57 : ∀ i, 0 ≤ i → i < 1856 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_56 (fun _ h1 h2 => treeBlockF_at nb_2_57 h1 h2)
theorem nj_2_58 : ∀ i, 0 ≤ i → i < 1888 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_57 (fun _ h1 h2 => treeBlockF_at nb_2_58 h1 h2)
theorem nj_2_59 : ∀ i, 0 ≤ i → i < 1920 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_58 (fun _ h1 h2 => treeBlockF_at nb_2_59 h1 h2)
theorem nj_2_60 : ∀ i, 0 ≤ i → i < 1952 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_59 (fun _ h1 h2 => treeBlockF_at nb_2_60 h1 h2)
theorem nj_2_61 : ∀ i, 0 ≤ i → i < 1984 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_60 (fun _ h1 h2 => treeBlockF_at nb_2_61 h1 h2)
theorem nj_2_62 : ∀ i, 0 ≤ i → i < 2016 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_61 (fun _ h1 h2 => treeBlockF_at nb_2_62 h1 h2)
theorem nj_2_63 : ∀ i, 0 ≤ i → i < 2048 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_62 (fun _ h1 h2 => treeBlockF_at nb_2_63 h1 h2)
theorem nj_2_64 : ∀ i, 0 ≤ i → i < 2080 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_63 (fun _ h1 h2 => treeBlockF_at nb_2_64 h1 h2)
theorem nj_2_65 : ∀ i, 0 ≤ i → i < 2112 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_64 (fun _ h1 h2 => treeBlockF_at nb_2_65 h1 h2)
theorem nj_2_66 : ∀ i, 0 ≤ i → i < 2144 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_65 (fun _ h1 h2 => treeBlockF_at nb_2_66 h1 h2)
theorem nj_2_67 : ∀ i, 0 ≤ i → i < 2176 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_66 (fun _ h1 h2 => treeBlockF_at nb_2_67 h1 h2)
theorem nj_2_68 : ∀ i, 0 ≤ i → i < 2208 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_67 (fun _ h1 h2 => treeBlockF_at nb_2_68 h1 h2)
theorem nj_2_69 : ∀ i, 0 ≤ i → i < 2240 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_68 (fun _ h1 h2 => treeBlockF_at nb_2_69 h1 h2)
theorem nj_2_70 : ∀ i, 0 ≤ i → i < 2272 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_69 (fun _ h1 h2 => treeBlockF_at nb_2_70 h1 h2)
theorem nj_2_71 : ∀ i, 0 ≤ i → i < 2304 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_70 (fun _ h1 h2 => treeBlockF_at nb_2_71 h1 h2)
theorem nj_2_72 : ∀ i, 0 ≤ i → i < 2336 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_71 (fun _ h1 h2 => treeBlockF_at nb_2_72 h1 h2)
theorem nj_2_73 : ∀ i, 0 ≤ i → i < 2368 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_72 (fun _ h1 h2 => treeBlockF_at nb_2_73 h1 h2)
theorem nj_2_74 : ∀ i, 0 ≤ i → i < 2400 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_73 (fun _ h1 h2 => treeBlockF_at nb_2_74 h1 h2)
theorem nj_2_75 : ∀ i, 0 ≤ i → i < 2432 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_74 (fun _ h1 h2 => treeBlockF_at nb_2_75 h1 h2)
theorem nj_2_76 : ∀ i, 0 ≤ i → i < 2464 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_75 (fun _ h1 h2 => treeBlockF_at nb_2_76 h1 h2)
theorem nj_2_77 : ∀ i, 0 ≤ i → i < 2496 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_76 (fun _ h1 h2 => treeBlockF_at nb_2_77 h1 h2)
theorem nj_2_78 : ∀ i, 0 ≤ i → i < 2528 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_77 (fun _ h1 h2 => treeBlockF_at nb_2_78 h1 h2)
theorem nj_2_79 : ∀ i, 0 ≤ i → i < 2560 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_78 (fun _ h1 h2 => treeBlockF_at nb_2_79 h1 h2)
theorem nj_2_80 : ∀ i, 0 ≤ i → i < 2592 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_79 (fun _ h1 h2 => treeBlockF_at nb_2_80 h1 h2)
theorem nj_2_81 : ∀ i, 0 ≤ i → i < 2624 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_80 (fun _ h1 h2 => treeBlockF_at nb_2_81 h1 h2)
theorem nj_2_82 : ∀ i, 0 ≤ i → i < 2656 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_81 (fun _ h1 h2 => treeBlockF_at nb_2_82 h1 h2)
theorem nj_2_83 : ∀ i, 0 ≤ i → i < 2688 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_82 (fun _ h1 h2 => treeBlockF_at nb_2_83 h1 h2)
theorem nj_2_84 : ∀ i, 0 ≤ i → i < 2720 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_83 (fun _ h1 h2 => treeBlockF_at nb_2_84 h1 h2)
theorem nj_2_85 : ∀ i, 0 ≤ i → i < 2752 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_84 (fun _ h1 h2 => treeBlockF_at nb_2_85 h1 h2)
theorem nj_2_86 : ∀ i, 0 ≤ i → i < 2784 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_85 (fun _ h1 h2 => treeBlockF_at nb_2_86 h1 h2)
theorem nj_2_87 : ∀ i, 0 ≤ i → i < 2816 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_86 (fun _ h1 h2 => treeBlockF_at nb_2_87 h1 h2)
theorem nj_2_88 : ∀ i, 0 ≤ i → i < 2848 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_87 (fun _ h1 h2 => treeBlockF_at nb_2_88 h1 h2)
theorem nj_2_89 : ∀ i, 0 ≤ i → i < 2880 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_88 (fun _ h1 h2 => treeBlockF_at nb_2_89 h1 h2)
theorem nj_2_90 : ∀ i, 0 ≤ i → i < 2912 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_89 (fun _ h1 h2 => treeBlockF_at nb_2_90 h1 h2)
theorem nj_2_91 : ∀ i, 0 ≤ i → i < 2944 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_90 (fun _ h1 h2 => treeBlockF_at nb_2_91 h1 h2)
theorem nj_2_92 : ∀ i, 0 ≤ i → i < 2976 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_91 (fun _ h1 h2 => treeBlockF_at nb_2_92 h1 h2)
theorem nj_2_93 : ∀ i, 0 ≤ i → i < 3008 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_92 (fun _ h1 h2 => treeBlockF_at nb_2_93 h1 h2)
theorem nj_2_94 : ∀ i, 0 ≤ i → i < 3040 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_93 (fun _ h1 h2 => treeBlockF_at nb_2_94 h1 h2)
theorem nj_2_95 : ∀ i, 0 ≤ i → i < 3072 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_94 (fun _ h1 h2 => treeBlockF_at nb_2_95 h1 h2)
theorem nj_2_96 : ∀ i, 0 ≤ i → i < 3104 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_95 (fun _ h1 h2 => treeBlockF_at nb_2_96 h1 h2)
theorem nj_2_97 : ∀ i, 0 ≤ i → i < 3136 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_96 (fun _ h1 h2 => treeBlockF_at nb_2_97 h1 h2)
theorem nj_2_98 : ∀ i, 0 ≤ i → i < 3168 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_97 (fun _ h1 h2 => treeBlockF_at nb_2_98 h1 h2)
theorem nj_2_99 : ∀ i, 0 ≤ i → i < 3200 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_98 (fun _ h1 h2 => treeBlockF_at nb_2_99 h1 h2)
theorem nj_2_100 : ∀ i, 0 ≤ i → i < 3232 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_99 (fun _ h1 h2 => treeBlockF_at nb_2_100 h1 h2)
theorem nj_2_101 : ∀ i, 0 ≤ i → i < 3264 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_100 (fun _ h1 h2 => treeBlockF_at nb_2_101 h1 h2)
theorem nj_2_102 : ∀ i, 0 ≤ i → i < 3296 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_101 (fun _ h1 h2 => treeBlockF_at nb_2_102 h1 h2)
theorem nj_2_103 : ∀ i, 0 ≤ i → i < 3328 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_102 (fun _ h1 h2 => treeBlockF_at nb_2_103 h1 h2)
theorem nj_2_104 : ∀ i, 0 ≤ i → i < 3360 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_103 (fun _ h1 h2 => treeBlockF_at nb_2_104 h1 h2)
theorem nj_2_105 : ∀ i, 0 ≤ i → i < 3392 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_104 (fun _ h1 h2 => treeBlockF_at nb_2_105 h1 h2)
theorem nj_2_106 : ∀ i, 0 ≤ i → i < 3424 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_105 (fun _ h1 h2 => treeBlockF_at nb_2_106 h1 h2)
theorem nj_2_107 : ∀ i, 0 ≤ i → i < 3456 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_106 (fun _ h1 h2 => treeBlockF_at nb_2_107 h1 h2)
theorem nj_2_108 : ∀ i, 0 ≤ i → i < 3488 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_107 (fun _ h1 h2 => treeBlockF_at nb_2_108 h1 h2)
theorem nj_2_109 : ∀ i, 0 ≤ i → i < 3520 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_108 (fun _ h1 h2 => treeBlockF_at nb_2_109 h1 h2)
theorem nj_2_110 : ∀ i, 0 ≤ i → i < 3552 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_109 (fun _ h1 h2 => treeBlockF_at nb_2_110 h1 h2)
theorem nj_2_111 : ∀ i, 0 ≤ i → i < 3584 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_110 (fun _ h1 h2 => treeBlockF_at nb_2_111 h1 h2)
theorem nj_2_112 : ∀ i, 0 ≤ i → i < 3616 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_111 (fun _ h1 h2 => treeBlockF_at nb_2_112 h1 h2)
theorem nj_2_113 : ∀ i, 0 ≤ i → i < 3648 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_112 (fun _ h1 h2 => treeBlockF_at nb_2_113 h1 h2)
theorem nj_2_114 : ∀ i, 0 ≤ i → i < 3680 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_113 (fun _ h1 h2 => treeBlockF_at nb_2_114 h1 h2)
theorem nj_2_115 : ∀ i, 0 ≤ i → i < 3712 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_114 (fun _ h1 h2 => treeBlockF_at nb_2_115 h1 h2)
theorem nj_2_116 : ∀ i, 0 ≤ i → i < 3744 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_115 (fun _ h1 h2 => treeBlockF_at nb_2_116 h1 h2)
theorem nj_2_117 : ∀ i, 0 ≤ i → i < 3776 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_116 (fun _ h1 h2 => treeBlockF_at nb_2_117 h1 h2)
theorem nj_2_118 : ∀ i, 0 ≤ i → i < 3808 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_117 (fun _ h1 h2 => treeBlockF_at nb_2_118 h1 h2)
theorem nj_2_119 : ∀ i, 0 ≤ i → i < 3840 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_118 (fun _ h1 h2 => treeBlockF_at nb_2_119 h1 h2)
theorem nj_2_120 : ∀ i, 0 ≤ i → i < 3872 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_119 (fun _ h1 h2 => treeBlockF_at nb_2_120 h1 h2)
theorem nj_2_121 : ∀ i, 0 ≤ i → i < 3904 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_120 (fun _ h1 h2 => treeBlockF_at nb_2_121 h1 h2)
theorem nj_2_122 : ∀ i, 0 ≤ i → i < 3936 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_121 (fun _ h1 h2 => treeBlockF_at nb_2_122 h1 h2)
theorem nj_2_123 : ∀ i, 0 ≤ i → i < 3968 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_122 (fun _ h1 h2 => treeBlockF_at nb_2_123 h1 h2)
theorem nj_2_124 : ∀ i, 0 ≤ i → i < 4000 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_123 (fun _ h1 h2 => treeBlockF_at nb_2_124 h1 h2)
theorem nj_2_125 : ∀ i, 0 ≤ i → i < 4032 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_124 (fun _ h1 h2 => treeBlockF_at nb_2_125 h1 h2)
theorem nj_2_126 : ∀ i, 0 ≤ i → i < 4064 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_125 (fun _ h1 h2 => treeBlockF_at nb_2_126 h1 h2)
theorem nj_2_127 : ∀ i, 0 ≤ i → i < 4096 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_126 (fun _ h1 h2 => treeBlockF_at nb_2_127 h1 h2)
theorem nj_2_128 : ∀ i, 0 ≤ i → i < 4128 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_127 (fun _ h1 h2 => treeBlockF_at nb_2_128 h1 h2)
theorem nj_2_129 : ∀ i, 0 ≤ i → i < 4160 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_128 (fun _ h1 h2 => treeBlockF_at nb_2_129 h1 h2)
theorem nj_2_130 : ∀ i, 0 ≤ i → i < 4192 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_129 (fun _ h1 h2 => treeBlockF_at nb_2_130 h1 h2)
theorem nj_2_131 : ∀ i, 0 ≤ i → i < 4224 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_130 (fun _ h1 h2 => treeBlockF_at nb_2_131 h1 h2)
theorem nj_2_132 : ∀ i, 0 ≤ i → i < 4256 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_131 (fun _ h1 h2 => treeBlockF_at nb_2_132 h1 h2)
theorem nj_2_133 : ∀ i, 0 ≤ i → i < 4288 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_132 (fun _ h1 h2 => treeBlockF_at nb_2_133 h1 h2)
theorem nj_2_134 : ∀ i, 0 ≤ i → i < 4320 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_133 (fun _ h1 h2 => treeBlockF_at nb_2_134 h1 h2)
theorem nj_2_135 : ∀ i, 0 ≤ i → i < 4352 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_134 (fun _ h1 h2 => treeBlockF_at nb_2_135 h1 h2)
theorem nj_2_136 : ∀ i, 0 ≤ i → i < 4384 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_135 (fun _ h1 h2 => treeBlockF_at nb_2_136 h1 h2)
theorem nj_2_137 : ∀ i, 0 ≤ i → i < 4416 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_136 (fun _ h1 h2 => treeBlockF_at nb_2_137 h1 h2)
theorem nj_2_138 : ∀ i, 0 ≤ i → i < 4448 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_137 (fun _ h1 h2 => treeBlockF_at nb_2_138 h1 h2)
theorem nj_2_139 : ∀ i, 0 ≤ i → i < 4480 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_138 (fun _ h1 h2 => treeBlockF_at nb_2_139 h1 h2)
theorem nj_2_140 : ∀ i, 0 ≤ i → i < 4512 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_139 (fun _ h1 h2 => treeBlockF_at nb_2_140 h1 h2)
theorem nj_2_141 : ∀ i, 0 ≤ i → i < 4544 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_140 (fun _ h1 h2 => treeBlockF_at nb_2_141 h1 h2)
theorem nj_2_142 : ∀ i, 0 ≤ i → i < 4576 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_141 (fun _ h1 h2 => treeBlockF_at nb_2_142 h1 h2)
theorem nj_2_143 : ∀ i, 0 ≤ i → i < 4608 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_142 (fun _ h1 h2 => treeBlockF_at nb_2_143 h1 h2)
theorem nj_2_144 : ∀ i, 0 ≤ i → i < 4640 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_143 (fun _ h1 h2 => treeBlockF_at nb_2_144 h1 h2)
theorem nj_2_145 : ∀ i, 0 ≤ i → i < 4672 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_144 (fun _ h1 h2 => treeBlockF_at nb_2_145 h1 h2)
theorem nj_2_146 : ∀ i, 0 ≤ i → i < 4704 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_145 (fun _ h1 h2 => treeBlockF_at nb_2_146 h1 h2)
theorem nj_2_147 : ∀ i, 0 ≤ i → i < 4736 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_146 (fun _ h1 h2 => treeBlockF_at nb_2_147 h1 h2)
theorem nj_2_148 : ∀ i, 0 ≤ i → i < 4768 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_147 (fun _ h1 h2 => treeBlockF_at nb_2_148 h1 h2)
theorem nj_2_149 : ∀ i, 0 ≤ i → i < 4800 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_148 (fun _ h1 h2 => treeBlockF_at nb_2_149 h1 h2)
theorem nj_2_150 : ∀ i, 0 ≤ i → i < 4832 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_149 (fun _ h1 h2 => treeBlockF_at nb_2_150 h1 h2)
theorem nj_2_151 : ∀ i, 0 ≤ i → i < 4864 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_150 (fun _ h1 h2 => treeBlockF_at nb_2_151 h1 h2)
theorem nj_2_152 : ∀ i, 0 ≤ i → i < 4896 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_151 (fun _ h1 h2 => treeBlockF_at nb_2_152 h1 h2)
theorem nj_2_153 : ∀ i, 0 ≤ i → i < 4928 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_152 (fun _ h1 h2 => treeBlockF_at nb_2_153 h1 h2)
theorem nj_2_154 : ∀ i, 0 ≤ i → i < 4960 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_153 (fun _ h1 h2 => treeBlockF_at nb_2_154 h1 h2)
theorem nj_2_155 : ∀ i, 0 ≤ i → i < 4992 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_154 (fun _ h1 h2 => treeBlockF_at nb_2_155 h1 h2)
theorem nj_2_156 : ∀ i, 0 ≤ i → i < 5024 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_155 (fun _ h1 h2 => treeBlockF_at nb_2_156 h1 h2)
theorem nj_2_157 : ∀ i, 0 ≤ i → i < 5056 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_156 (fun _ h1 h2 => treeBlockF_at nb_2_157 h1 h2)
theorem nj_2_158 : ∀ i, 0 ≤ i → i < 5088 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_157 (fun _ h1 h2 => treeBlockF_at nb_2_158 h1 h2)
theorem nj_2_159 : ∀ i, 0 ≤ i → i < 5120 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_158 (fun _ h1 h2 => treeBlockF_at nb_2_159 h1 h2)
theorem nj_2_160 : ∀ i, 0 ≤ i → i < 5152 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_159 (fun _ h1 h2 => treeBlockF_at nb_2_160 h1 h2)
theorem nj_2_161 : ∀ i, 0 ≤ i → i < 5184 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_160 (fun _ h1 h2 => treeBlockF_at nb_2_161 h1 h2)
theorem nj_2_162 : ∀ i, 0 ≤ i → i < 5216 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_161 (fun _ h1 h2 => treeBlockF_at nb_2_162 h1 h2)
theorem nj_2_163 : ∀ i, 0 ≤ i → i < 5248 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_162 (fun _ h1 h2 => treeBlockF_at nb_2_163 h1 h2)
theorem nj_2_164 : ∀ i, 0 ≤ i → i < 5280 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_163 (fun _ h1 h2 => treeBlockF_at nb_2_164 h1 h2)
theorem nj_2_165 : ∀ i, 0 ≤ i → i < 5312 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_164 (fun _ h1 h2 => treeBlockF_at nb_2_165 h1 h2)
theorem nj_2_166 : ∀ i, 0 ≤ i → i < 5344 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_165 (fun _ h1 h2 => treeBlockF_at nb_2_166 h1 h2)
theorem nj_2_167 : ∀ i, 0 ≤ i → i < 5376 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_166 (fun _ h1 h2 => treeBlockF_at nb_2_167 h1 h2)
theorem nj_2_168 : ∀ i, 0 ≤ i → i < 5408 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_167 (fun _ h1 h2 => treeBlockF_at nb_2_168 h1 h2)
theorem nj_2_169 : ∀ i, 0 ≤ i → i < 5440 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_168 (fun _ h1 h2 => treeBlockF_at nb_2_169 h1 h2)
theorem nj_2_170 : ∀ i, 0 ≤ i → i < 5472 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_169 (fun _ h1 h2 => treeBlockF_at nb_2_170 h1 h2)
theorem nj_2_171 : ∀ i, 0 ≤ i → i < 5504 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_170 (fun _ h1 h2 => treeBlockF_at nb_2_171 h1 h2)
theorem nj_2_172 : ∀ i, 0 ≤ i → i < 5536 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_171 (fun _ h1 h2 => treeBlockF_at nb_2_172 h1 h2)
theorem nj_2_173 : ∀ i, 0 ≤ i → i < 5568 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_172 (fun _ h1 h2 => treeBlockF_at nb_2_173 h1 h2)
theorem nj_2_174 : ∀ i, 0 ≤ i → i < 5600 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_173 (fun _ h1 h2 => treeBlockF_at nb_2_174 h1 h2)
theorem nj_2_175 : ∀ i, 0 ≤ i → i < 5632 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_174 (fun _ h1 h2 => treeBlockF_at nb_2_175 h1 h2)
theorem nj_2_176 : ∀ i, 0 ≤ i → i < 5664 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_175 (fun _ h1 h2 => treeBlockF_at nb_2_176 h1 h2)
theorem nj_2_177 : ∀ i, 0 ≤ i → i < 5696 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_176 (fun _ h1 h2 => treeBlockF_at nb_2_177 h1 h2)
theorem nj_2_178 : ∀ i, 0 ≤ i → i < 5728 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_177 (fun _ h1 h2 => treeBlockF_at nb_2_178 h1 h2)
theorem nj_2_179 : ∀ i, 0 ≤ i → i < 5760 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_178 (fun _ h1 h2 => treeBlockF_at nb_2_179 h1 h2)
theorem nj_2_180 : ∀ i, 0 ≤ i → i < 5792 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_179 (fun _ h1 h2 => treeBlockF_at nb_2_180 h1 h2)
theorem nj_2_181 : ∀ i, 0 ≤ i → i < 5824 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_180 (fun _ h1 h2 => treeBlockF_at nb_2_181 h1 h2)
theorem nj_2_182 : ∀ i, 0 ≤ i → i < 5856 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_181 (fun _ h1 h2 => treeBlockF_at nb_2_182 h1 h2)
theorem nj_2_183 : ∀ i, 0 ≤ i → i < 5888 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_182 (fun _ h1 h2 => treeBlockF_at nb_2_183 h1 h2)
theorem nj_2_184 : ∀ i, 0 ≤ i → i < 5920 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_183 (fun _ h1 h2 => treeBlockF_at nb_2_184 h1 h2)
theorem nj_2_185 : ∀ i, 0 ≤ i → i < 5952 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_184 (fun _ h1 h2 => treeBlockF_at nb_2_185 h1 h2)
theorem nj_2_186 : ∀ i, 0 ≤ i → i < 5984 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_185 (fun _ h1 h2 => treeBlockF_at nb_2_186 h1 h2)
theorem nj_2_187 : ∀ i, 0 ≤ i → i < 6016 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_186 (fun _ h1 h2 => treeBlockF_at nb_2_187 h1 h2)
theorem nj_2_188 : ∀ i, 0 ≤ i → i < 6048 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_187 (fun _ h1 h2 => treeBlockF_at nb_2_188 h1 h2)
theorem nj_2_189 : ∀ i, 0 ≤ i → i < 6080 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_188 (fun _ h1 h2 => treeBlockF_at nb_2_189 h1 h2)
theorem nj_2_190 : ∀ i, 0 ≤ i → i < 6112 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_189 (fun _ h1 h2 => treeBlockF_at nb_2_190 h1 h2)
theorem nj_2_191 : ∀ i, 0 ≤ i → i < 6144 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_190 (fun _ h1 h2 => treeBlockF_at nb_2_191 h1 h2)
theorem nj_2_192 : ∀ i, 0 ≤ i → i < 6176 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_191 (fun _ h1 h2 => treeBlockF_at nb_2_192 h1 h2)
theorem nj_2_193 : ∀ i, 0 ≤ i → i < 6208 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_192 (fun _ h1 h2 => treeBlockF_at nb_2_193 h1 h2)
theorem nj_2_194 : ∀ i, 0 ≤ i → i < 6240 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_193 (fun _ h1 h2 => treeBlockF_at nb_2_194 h1 h2)
theorem nj_2_195 : ∀ i, 0 ≤ i → i < 6272 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_194 (fun _ h1 h2 => treeBlockF_at nb_2_195 h1 h2)
theorem nj_2_196 : ∀ i, 0 ≤ i → i < 6304 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_195 (fun _ h1 h2 => treeBlockF_at nb_2_196 h1 h2)
theorem nj_2_197 : ∀ i, 0 ≤ i → i < 6336 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_196 (fun _ h1 h2 => treeBlockF_at nb_2_197 h1 h2)
theorem nj_2_198 : ∀ i, 0 ≤ i → i < 6368 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_197 (fun _ h1 h2 => treeBlockF_at nb_2_198 h1 h2)
theorem nj_2_199 : ∀ i, 0 ≤ i → i < 6400 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_198 (fun _ h1 h2 => treeBlockF_at nb_2_199 h1 h2)
theorem nj_2_200 : ∀ i, 0 ≤ i → i < 6432 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_199 (fun _ h1 h2 => treeBlockF_at nb_2_200 h1 h2)
theorem nj_2_201 : ∀ i, 0 ≤ i → i < 6464 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_200 (fun _ h1 h2 => treeBlockF_at nb_2_201 h1 h2)
theorem nj_2_202 : ∀ i, 0 ≤ i → i < 6496 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_201 (fun _ h1 h2 => treeBlockF_at nb_2_202 h1 h2)
theorem nj_2_203 : ∀ i, 0 ≤ i → i < 6528 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_202 (fun _ h1 h2 => treeBlockF_at nb_2_203 h1 h2)
theorem nj_2_204 : ∀ i, 0 ≤ i → i < 6560 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_203 (fun _ h1 h2 => treeBlockF_at nb_2_204 h1 h2)
theorem nj_2_205 : ∀ i, 0 ≤ i → i < 6592 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_204 (fun _ h1 h2 => treeBlockF_at nb_2_205 h1 h2)
theorem nj_2_206 : ∀ i, 0 ≤ i → i < 6624 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_205 (fun _ h1 h2 => treeBlockF_at nb_2_206 h1 h2)
theorem nj_2_207 : ∀ i, 0 ≤ i → i < 6656 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_206 (fun _ h1 h2 => treeBlockF_at nb_2_207 h1 h2)
theorem nj_2_208 : ∀ i, 0 ≤ i → i < 6688 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_207 (fun _ h1 h2 => treeBlockF_at nb_2_208 h1 h2)
theorem nj_2_209 : ∀ i, 0 ≤ i → i < 6720 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_208 (fun _ h1 h2 => treeBlockF_at nb_2_209 h1 h2)
theorem nj_2_210 : ∀ i, 0 ≤ i → i < 6752 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_209 (fun _ h1 h2 => treeBlockF_at nb_2_210 h1 h2)
theorem nj_2_211 : ∀ i, 0 ≤ i → i < 6784 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_210 (fun _ h1 h2 => treeBlockF_at nb_2_211 h1 h2)
theorem nj_2_212 : ∀ i, 0 ≤ i → i < 6816 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_211 (fun _ h1 h2 => treeBlockF_at nb_2_212 h1 h2)
theorem nj_2_213 : ∀ i, 0 ≤ i → i < 6848 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_212 (fun _ h1 h2 => treeBlockF_at nb_2_213 h1 h2)
theorem nj_2_214 : ∀ i, 0 ≤ i → i < 6880 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_213 (fun _ h1 h2 => treeBlockF_at nb_2_214 h1 h2)
theorem nj_2_215 : ∀ i, 0 ≤ i → i < 6912 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_214 (fun _ h1 h2 => treeBlockF_at nb_2_215 h1 h2)
theorem nj_2_216 : ∀ i, 0 ≤ i → i < 6944 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_215 (fun _ h1 h2 => treeBlockF_at nb_2_216 h1 h2)
theorem nj_2_217 : ∀ i, 0 ≤ i → i < 6976 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_216 (fun _ h1 h2 => treeBlockF_at nb_2_217 h1 h2)
theorem nj_2_218 : ∀ i, 0 ≤ i → i < 7008 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_217 (fun _ h1 h2 => treeBlockF_at nb_2_218 h1 h2)
theorem nj_2_219 : ∀ i, 0 ≤ i → i < 7040 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_218 (fun _ h1 h2 => treeBlockF_at nb_2_219 h1 h2)
theorem nj_2_220 : ∀ i, 0 ≤ i → i < 7072 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_219 (fun _ h1 h2 => treeBlockF_at nb_2_220 h1 h2)
theorem nj_2_221 : ∀ i, 0 ≤ i → i < 7104 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_220 (fun _ h1 h2 => treeBlockF_at nb_2_221 h1 h2)
theorem nj_2_222 : ∀ i, 0 ≤ i → i < 7136 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_221 (fun _ h1 h2 => treeBlockF_at nb_2_222 h1 h2)
theorem nj_2_223 : ∀ i, 0 ≤ i → i < 7168 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_222 (fun _ h1 h2 => treeBlockF_at nb_2_223 h1 h2)
theorem nj_2_224 : ∀ i, 0 ≤ i → i < 7200 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_223 (fun _ h1 h2 => treeBlockF_at nb_2_224 h1 h2)
theorem nj_2_225 : ∀ i, 0 ≤ i → i < 7232 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_224 (fun _ h1 h2 => treeBlockF_at nb_2_225 h1 h2)
theorem nj_2_226 : ∀ i, 0 ≤ i → i < 7264 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_225 (fun _ h1 h2 => treeBlockF_at nb_2_226 h1 h2)
theorem nj_2_227 : ∀ i, 0 ≤ i → i < 7296 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_226 (fun _ h1 h2 => treeBlockF_at nb_2_227 h1 h2)
theorem nj_2_228 : ∀ i, 0 ≤ i → i < 7328 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_227 (fun _ h1 h2 => treeBlockF_at nb_2_228 h1 h2)
theorem nj_2_229 : ∀ i, 0 ≤ i → i < 7360 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_228 (fun _ h1 h2 => treeBlockF_at nb_2_229 h1 h2)
theorem nj_2_230 : ∀ i, 0 ≤ i → i < 7392 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_229 (fun _ h1 h2 => treeBlockF_at nb_2_230 h1 h2)
theorem nj_2_231 : ∀ i, 0 ≤ i → i < 7424 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_230 (fun _ h1 h2 => treeBlockF_at nb_2_231 h1 h2)
theorem nj_2_232 : ∀ i, 0 ≤ i → i < 7456 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_231 (fun _ h1 h2 => treeBlockF_at nb_2_232 h1 h2)
theorem nj_2_233 : ∀ i, 0 ≤ i → i < 7488 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_232 (fun _ h1 h2 => treeBlockF_at nb_2_233 h1 h2)
theorem nj_2_234 : ∀ i, 0 ≤ i → i < 7490 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := block_join nj_2_233 (fun _ h1 h2 => treeBlockF_at nb_2_234 h1 h2)
theorem nc_2 : ∀ i, 0 ≤ i → i < 7490 → (dagCheckNodeV4 m_2 g_2 ep_2 bds_2 7490 (dagTraceF m_2 s_2 8 f_2) cur_2) i = true := nj_2_234
theorem lb_2 : LowerBin m_2 s_2 g_2 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_2 kn_2 sub_2 gl_2 rc_2 nc_2

def g_3 : Nat := 0x11171757111f1f5f
def ep_3 : Nat := 0x808080000064000000e4000060040000e004000060602000e0e0a11121202111010001114145411101050
theorem epk_3 : ep_3 = edgePack fullMask g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 9, g_2)]
theorem kn_3 : KnownBin bds_3 := by
  intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_3 : ∀ b ∈ bds_3, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_3 : ∀ b ∈ bds_3, canon b.1 g_3 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x7f 1 1 1 1 6 63 7 127
def f_3 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_3 : dagCheckRootsV4 fullMask g_3 ep_3 0 bds_3 (dagTraceF fullMask rootStock 7 f_3) (cur_3 0) rootStock 7 = true := by decide +kernel
theorem nc_3 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 fullMask g_3 ep_3 bds_3 0 (dagTraceF fullMask rootStock 7 f_3) cur_3 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_3 : LowerBin fullMask rootStock g_3 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_3 kn_3 sub_3 gl_3 rc_3 nc_3

def wg : List Gate := [⟨GateOp.or, [4, 3]⟩, ⟨GateOp.and, [0, 5]⟩, ⟨GateOp.and, [7, 1]⟩, ⟨GateOp.and, [6, 1]⟩, ⟨GateOp.and, [4, 3]⟩, ⟨GateOp.or, [0, 9]⟩, ⟨GateOp.or, [10, 8]⟩, ⟨GateOp.or, [12, 2]⟩, ⟨GateOp.and, [11, 13]⟩]
theorem wfits : Monotone2 ⟨wg, 14⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 14⟩ (List.ofFn x) = Nat.testBit (4008241320 * 2 ^ 32 + 4007714976) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4008241320 * 2 ^ 32 + 4007714976)) (9 - 1) := by
  rw [show canon fullMask (4008241320 * 2 ^ 32 + 4007714976) = g_3 by decide]
  exact lb_3

end PEqualNP.Outside.L_meta_123308

theorem PEqualNP.Outside.L_meta_123308 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241320 * 2 ^ 32 + 4007714976) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241320 * 2 ^ 32 + 4007714976) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_123308.table2_from_lowerBin (4008241320 * 2 ^ 32 + 4007714976) 9 PEqualNP.Outside.L_meta_123308.root_lb PEqualNP.Outside.L_meta_123308.wg 14 rfl PEqualNP.Outside.L_meta_123308.wfits PEqualNP.Outside.L_meta_123308.weval
