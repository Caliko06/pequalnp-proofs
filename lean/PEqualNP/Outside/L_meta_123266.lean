import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_123266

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

def m_0 : Nat := 0xf000f00
def s_0 : List Nat := [0x5000500, 0x3000300, 0xf00]
def g_0 : Nat := 0x1000700
def ep_0 : Nat := 0x6000000000000000000000000000000000000000000010002000000000001000400
theorem epk_0 : ep_0 = edgePack 0xf000f00 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0xf000f00 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xf000f0000000000
def s_1 : List Nat := [0x500050000000000, 0x300030000000000, 0xf0000000000]
def g_1 : Nat := 0x100070000000000
def ep_1 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040000000000
theorem epk_1 : ep_1 = edgePack 0xf000f0000000000 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xf000f0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xff0000000000
def s_2 : List Nat := [0x550000000000, 0x330000000000, 0xf0000000000]
def g_2 : Nat := 0x170000000000
def ep_2 : Nat := 0x6000000000000001200000000000000140000000000
theorem epk_2 : ep_2 = edgePack 0xff0000000000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xff0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xff000000ff00
def s_3 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_3 : Nat := 0x170000003700
def ep_3 : Nat := 0x200000000000000000000000000000000000000006000000040000001200000032000000140000000400
theorem epk_3 : ep_3 = edgePack 0xff000000ff00 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_3 : KnownBin bds_3 := by
  intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_3 : ∀ b ∈ bds_3, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_3 : ∀ b ∈ bds_3, canon b.1 g_3 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_3, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_3 : Nat → List (Nat × Nat) := fun _ => []
def f_3 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_3 : dagCheckRootsV4 m_3 g_3 ep_3 0 bds_3 (dagTraceF m_3 s_3 4 f_3) (cur_3 0) s_3 4 = true := by decide +kernel
theorem nc_3 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_3 g_3 ep_3 bds_3 0 (dagTraceF m_3 s_3 4 f_3) cur_3 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_3 : LowerBin m_3 s_3 g_3 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_3 kn_3 sub_3 gl_3 rc_3 nc_3

def m_4 : Nat := 0xcccccccc
def s_4 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_4 : Nat := 0x4c04cc
def ep_4 : Nat := 0x48000000000004c00c8000000000008040000000000000000000000000000400400
theorem epk_4 : ep_4 = edgePack 0xcccccccc g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
theorem gl_4 : ∀ b ∈ bds_4, canon b.1 g_4 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_4] at hb
def cc_4_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682b1560ac148a80d009c3382704a2941282314418810861042084108210420748e81d03a0740c901c001 0xf238751a360f1a068b8305ca22a9314488904c44221c080e26852482520108e07460284c1022060f02069ea3fe91df28df7467b13fd49de04deb267512fa495c849df246e03f641db00dd6066982f40159e09cd046601f2c0d8c05c1026000f 11 2047 5 31 10 1023 17 131071
def cc_4_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0a2a0a092898881808080808080646060606044404040404040242020202004 0x3f071f034f014760938461c344d1266690320998840bc9e5c4d2d0316014a1a44ed02607928308ca64451210310014 8 255 3 7 10 1023 17 131071
def cc_4_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_4 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_4_2 (Nat.sub p 64)) (cc_4_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_4_0 p) (Nat.blt p 32)
def f_4 : Nat → Nat × Nat := unpackForestF 0xf838f834063fec28ec24063b0637e3440633053f053bc64cc640c44cc4400537b13cb134b018b0140533052f052b97489740943c94300527814c814480188014052376387634043f683c6834043b04375d440433524c5244042f444c4444042b042739340423041f041b1e481e401e381e300417084c0844083c08340413000f 6 10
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

def m_5 : Nat := 0xf0f0f0f
def s_5 : List Nat := [0x5050505, 0x3030303, 0xf000f, 0xf0f]
def g_5 : Nat := 0x10f070f
def ep_5 : Nat := 0x60000000000000e0008000000000000000000000000010002000000000001000400
theorem epk_5 : ep_5 = edgePack 0xf0f0f0f g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_5 : KnownBin bds_5 := by
  intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_5 : ∀ b ∈ bds_5, 0xf0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_5 : ∀ b ∈ bds_5, canon b.1 g_5 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_5, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_5 : Nat → List (Nat × Nat) := fun _ => []
def f_5 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_5 : dagCheckRootsV4 m_5 g_5 ep_5 0 bds_5 (dagTraceF m_5 s_5 4 f_5) (cur_5 0) s_5 4 = true := by decide +kernel
theorem nc_5 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_5 g_5 ep_5 bds_5 0 (dagTraceF m_5 s_5 4 f_5) cur_5 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_5 : LowerBin m_5 s_5 g_5 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_5 kn_5 sub_5 gl_5 rc_5 nc_5

def m_6 : Nat := 0xf0f0f0f00000000
def s_6 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_6 : Nat := 0x10f070f00000000
def ep_6 : Nat := 0x60000000000000e000800000000000000000000000001000200000000000100040000000000
theorem epk_6 : ep_6 = edgePack 0xf0f0f0f00000000 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_6 : KnownBin bds_6 := by
  intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_6 : ∀ b ∈ bds_6, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_6 : Nat → List (Nat × Nat) := fun _ => []
def f_6 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 m_6 g_6 ep_6 0 bds_6 (dagTraceF m_6 s_6 4 f_6) (cur_6 0) s_6 4 = true := by decide +kernel
theorem nc_6 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_6 g_6 ep_6 bds_6 0 (dagTraceF m_6 s_6 4 f_6) cur_6 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_6 : LowerBin m_6 s_6 g_6 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def m_7 : Nat := 0xff00ff00
def s_7 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_7 : Nat := 0x11003700
def ep_7 : Nat := 0x26000000000000000000000000000000040000000000110032000000000011000400
theorem epk_7 : ep_7 = edgePack 0xff00ff00 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_7 : ∀ b ∈ bds_7, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_7 : Nat → List (Nat × Nat) := fun _ => []
def f_7 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 0 bds_7 (dagTraceF m_7 s_7 4 f_7) (cur_7 0) s_7 4 = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_7 g_7 ep_7 bds_7 0 (dagTraceF m_7 s_7 4 f_7) cur_7 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_7 : LowerBin m_7 s_7 g_7 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xff00ff0000000000
def s_8 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_8 : Nat := 0x1100170000000000
def ep_8 : Nat := 0x600000000000000000000000000000006000000000011001200000000001100140000000000
theorem epk_8 : ep_8 = edgePack 0xff00ff0000000000 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_2
theorem sub_8 : ∀ b ∈ bds_8, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := fun _ => []
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xffff00000000
def s_9 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_9 : Nat := 0x171f00000000
def ep_9 : Nat := 0x8000000000000060e0000000000001210000000000000141000000000
theorem epk_9 : ep_9 = edgePack 0xffff00000000 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_9 : ∀ b ∈ bds_9, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := fun _ => []
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xcccccccccccccccc
def s_10 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_10 : Nat := 0xc040c004c04cc
def ep_10 : Nat := 0x4000c00000040000000480000c0008004c00c8000c040c0008040000000000000000000000040000400400
theorem epk_10 : ep_10 = edgePack 0xcccccccccccccccc g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 6, g_4)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_10 : ∀ b ∈ bds_10, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 6 f_10) (cur_10 0) s_10 6 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 6 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xff00ff00ff00ff00
def s_11 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_11 : Nat := 0x1100170011003700
def ep_11 : Nat := 0x200000000600000026000000000000000000000006000000040011001200110032001100140011000400
theorem epk_11 : ep_11 = edgePack 0xff00ff00ff00ff00 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 5, g_3), (m_7, s_7, 5, g_7), (m_0, s_0, 4, g_0), (m_8, s_8, 5, g_8)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_3
  · exact lb_7
  · exact lb_0
  · exact lb_8
theorem sub_11 : ∀ b ∈ bds_11, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x38e9d1a29d0a0ec701 0x7120e18325052a07140d1c113838710d3dda5a34716867128e19001f 7 127 3 7 10 1023 15 32767
def f_11 : Nat → Nat × Nat := unpackForestF 0x74f3a5d942aa074751c24e0e8601f 3 10
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 9 bds_11 (dagTraceF m_11 s_11 6 f_11) (cur_11 0) s_11 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_11 : treeBlockF 0 9 (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 9 (dagTraceF m_11 s_11 6 f_11) cur_11) = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_11 g_11 ep_11 bds_11 9 (dagTraceF m_11 s_11 6 f_11) cur_11) i = true := fun _ h1 h2 => treeBlockF_at nb_11 h1 h2
theorem lb_11 : LowerBin m_11 s_11 g_11 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xffff0000ffff
def s_12 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_12 : Nat := 0x171f000037ff
def ep_12 : Nat := 0x20e0000000000000000000000008000000c80000060e0000040000001210000032000000141000000400
theorem epk_12 : ep_12 = edgePack 0xffff0000ffff g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 5, g_3), (m_9, s_9, 5, g_9), (m_2, s_2, 4, g_2)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_3
  · exact lb_9
  · exact lb_2
theorem sub_12 : ∀ b ∈ bds_12, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 5 f_12) (cur_12 0) s_12 5 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 5 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xffffffff
def s_13 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_13 : Nat := 0x115f37ff
def ep_13 : Nat := 0x26a000000000004e00c800000000000a040000000000110032000000000011500400
theorem epk_13 : ep_13 = edgePack 0xffffffff g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 6, g_4), (m_5, s_5, 5, g_5), (m_7, s_7, 5, g_7)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_4
  · exact lb_5
  · exact lb_7
theorem sub_13 : ∀ b ∈ bds_13, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 6 f_13) (cur_13 0) s_13 6 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 6 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xffffffff00000000
def s_14 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_14 : Nat := 0x111f171f00000000
def ep_14 : Nat := 0x60000000000000e000800000000000e060e0000000011101210000000001110141000000000
theorem epk_14 : ep_14 = edgePack 0xffffffff00000000 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 5, g_6), (m_8, s_8, 5, g_8), (m_9, s_9, 5, g_9)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_6
  · exact lb_8
  · exact lb_9
theorem sub_14 : ∀ b ∈ bds_14, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 5 f_14) (cur_14 0) s_14 5 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 5 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def g_15 : Nat := 0x111f171f115f37ff
def ep_15 : Nat := 0x4020e000000600000026a0000e0008004e00c8000e060e000a040011101210110032001110141011500400
theorem epk_15 : ep_15 = edgePack fullMask g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 7, g_10), (m_11, s_11, 7, g_11), (m_13, s_13, 7, g_13), (m_12, s_12, 6, g_12), (m_5, s_5, 5, g_5), (m_14, s_14, 6, g_14), (m_9, s_9, 5, g_9), (m_4, s_4, 6, g_4), (m_0, s_0, 4, g_0), (m_3, s_3, 5, g_3), (m_6, s_6, 5, g_6), (m_8, s_8, 5, g_8), (m_2, s_2, 4, g_2), (m_1, s_1, 4, g_1), (m_7, s_7, 5, g_7)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_10
  · exact lb_11
  · exact lb_13
  · exact lb_12
  · exact lb_5
  · exact lb_14
  · exact lb_9
  · exact lb_4
  · exact lb_0
  · exact lb_3
  · exact lb_6
  · exact lb_8
  · exact lb_2
  · exact lb_1
  · exact lb_7
theorem sub_15 : ∀ b ∈ bds_15, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_15_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xf301e603cc078c3e62fcb079607242e481c8076e8edc0db81b703585e9c5d303a507441e298b8354b962fa39f06c1ec6491dc1e942f3824e80318001 0xf02a01d04c03804809cda8025b3004b4d04c2d409059801c9e80493a00926c00e4d41183702006a03e0cc06c18803c2d00785600d09a01a13001c1f00383d0110540220980240f00481d0090680600f00241a01604c00d69a0645a804cb300493a00926c00e49404c3701706a0130cc05418803c2d00785601107c0120e80241b00883200704a01e9180249d00693900726c00e4c40889480e05a0070ac0120e801c1b00382900f48c01a4f40682d0038560090340120d00440a00e24001a4600120d0035a6803a6e0264d400e99809131007a5a0074ac00e90408120003a3e00947400e8e40251c003a3601146400e8c40791800795600725c0301a801c3300483a00706c00e06403e2f807c570094be17896c0252b85925300f49601291c0491e85315f0982ae01e51c044978049270920be0f416c1c82b82f05300f09601e11c1401780482b00904e06808c0a00d80b01700f8be01f15c025af804b5b0096ae012d4c025a5804b470114be02295c03d23804a3f00946e01a57c034ad80695700d2a601a52c034a380493f0092760124dc0249980692b00d24e01217c0242d8048570090a601212c0242380482b00904e01207c0240d80481700902601f5bc03eb3804c6f0098d601319c02631804c5b0098ae022dbc045b3807b5700969e012d1c03537806a6b00d4ce01a98c0352d806a5700949e01292c02523804a4300d47601a8dc024a500486f0090dc0121ac02c350048670090cc01218c02c3100485b00b0b401215c0242b00483b00b0740120dc0241b00482f00905c0120ac01c1500482700704c01208c02c1100481d01203801f5bc03eb3804c6f0118d601319c04631807c5b0098ae022d3803537806a6b00d4ce01a98c0352d806a5700d49e01292c02523806a4300b2940161bc0443700586b00b0d401619c0443300586300b0c401616c02c2d00585700f0ac01613c0442700484b00909401211c0242300584300b0840160bc0341700582b00705401609c01c1300582300b04400f5b801eb6807c5d00f8aa012d74055ac804b550156a202697404d2a80396d0072ca00e56402c1d003812007adc00f5b403e36807c650096da02ada4025b280ab610134da02699401cb080395d0072aa00e4f80549900992a00724c0160e803eb7807d670098de02b1ac0263380ac6300f8b601315c04db7809b6700f6ae022d3c025a3803a6f0074d600e99c01d31803a5b0074ae00e93c01d27003a4b00748e00e90c05521003a3b01347400e8dc01d1b00594a00724400e1bc0303700386b0070d400e19c028330038630070c400e16c01c2d00385700f0ac00e13c0542700384b00709400e11c0242300384300708400e0ec01c1d00383701306c00e07402eb7005d6d00f8da01f19403e2e807c550156d202ad84025ae80ab590096aa02ad4405d3680ba650174ba02e954034b48069610072aa0160e802eb7005d6d00f8da01f19403e2e807c550096da02ada4025b280ab610156b202ad4405d3680ba650174ba02e95401cb680695900d2a201a4f80549900b92a00d24c01618801c3000585200b0940160e803eb7807d670098de02b1ac0263380ac6300f8b601315c05db780bb6700f6ae022d3c025a3803a6f00d4d600e99c03531806a5b0074ae00e93c03527004a4b00748e01a90c05521006a3b01747400e8dc0351b00596200b2b401652801c9500586f0060dc0161ac02c350058670040cc01618c02c3100585b00b0b401615c03c2b00584f01509c01212c0242500484700908c01610c02c2100583b00b0740160dc05c1b00381dc9e8bf87d15f051afdd735bb9a6af634d4e901a5d153479d24bf30c95e23123c2523f81e46efc857dd58adb771576382a6a4452d398a3a5113f4682768904dca789991b12b18e24e31816c6282980784b1840761880e80501b00803300e05601006c0080980003f 15 32767 6 63 11 2047 23 8388607
def cc_15_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b0386dbc2c8b630a3f11c08e0451228110288042120090005f12e09608ac24c5260120827610106103001040420200100004000 0x1ad3638b70396d072cac05883cad079565227c984c8c8950c126070cc0e1943c2d078568a07d100f6101e0483a0906d040d4241a200322e054fc099f00f3001d0d47a128e81d1b0385e700a41e1281c230383e4a0640e0b84c0d038160d4980f5b98ab683c6e0f8daf11b01e3283c62076c4ecd80253683a69074cae8984351e8996d072ca0e1b81c368385e070b2d81481c288784a0708c0e0b920110981a0702ce0d81b8363524c09470cc8c1081e048340d69a0e5b580b536166072ca0e1b81c368785a0f0acd00f8241d0483636064540a990133101e6003a848d01c3203854424c0a85681cab0493a0726c0e065512604834096dcb8d883dad04b560969ab49b81d352c266074c40e9683d2b03a4d56498128f81d1e8893d0926a0e4b44492a906a070cc120e81c1c83836070620e0981c12838340d0981205129b00683c074b01216110262103c 13 8191 5 31 11 2047 19 524287
def cc_15_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xd99d61d22d20d01a75a41a409869809427317017006a36a06816804143e13830f50e00a20a0081061060041021020001 0x4b6e096da12d96d9b107b5a096ac12d34253304a650f4b41e95b0926e024c0947d6c8f4449e849351125a22494241ca70310705b7c0a41c12a0021094d812d7425aaa103c096db6cda825b304b650969a129b8253687a5a0f4ad74936e12604a3eb647a224b44492ae03d0906a0e0b6d01483825360433c55025ae84b5509474128da78ab5712eaa078120d03e2e87c55b06b558d60253684a65094ba22964252a88a511147b3859a70ab0385da80b20e154a82884a6c094bb448f43ca34f2480f8da1f194453704a6d094d8229a42532d2262114c340980252e84a551147b385ba70af07946070da5c1a41c32cd0610d4981a8f6402d038567cadc0f5b41e2e87c55074ba0e96a592cca258074ac12954252a03a510d47a0e5744caac706a070d20e1981c3083856070ab20961b82a4624c090690c8f5082640240 12 4095 5 31 11 2047 19 524287
def cc_15_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xa3028818f4e3428c062c18b022c08b0220388021c187021816f5dbc057615c05700fd83f00fc03f00f423d00e833a00a1203940810008000 0x7e0348456e8326a06a6603a558216e8116a801667f162039557d14e0494a04946731420c93a0c9360681d048190681504811049242a0140495846014771547613435014740140482c7b26a06a6603a4d04a4a04a4603a457a16e7916a78166751627315a721560394e0394d0893a089360492e0492d048290482171016048152b01404d6e04d6d6a45d6f45504b6d04b6504b5904b5108a5d08a550696d069650395d0695903955069510486a048696c066048616c056048550681e0481204d6e04d6d6d46d6746504b6904b6104b5d04b5508a6d08a650396d0696903965069610695d069556c06e0486d6c05e0485904852048510484a640460396c6816004b4466148039446a56e6956a675666556204c5e04b4508a5d08a5508a450395d0695903955069510486a64066048490681e04812bc45fb545704b5fb135b04b57ac353a134b04b479d25f9a2578c24708a3f04a370695f8915b06957851537c14b069470693f0493b04937701330c92b069276e05f0485b6b057048530484b630470482b088270681f0481b068170481304b6404b5d04b55 14 16383 6 63 11 2047 20 1048575
def cc_15_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x8413759b80dc05b9ad81644b205902c81640a665302889440a20500a784d366803308bf05c02c116001500420200100080002000 0x4a5d04a559845da045504b6d04b6504b5d08b5904b5508b519b2669b2560395d0c959039550c9510885d0885a04859048589f056088559e054048519c46d9346504b6d08b6904b6508b6104b5d04b559b26e9b25e8f2460396d0c969039650c9610886d048690886504861048589905404b6c963600396c951609406c04860921480394404c5c04a359856e9756a93566915629046e04b5d08b5904b5508b5104b458f26608a3e0395d0c959039550c951069258e05e0885d8d05c048590885508852048510485008845088252203406a6e03a6d03a65862628325a06a5606a4e7b2420ca3a06a3603966039658115a8b1568a14e0494a04946791420c93a0c9360692e8612d0682d068250681d0481906815048111d03403a6d8626a06a6603a650396e0396d7f15a881568714e0494a04946751420c93a0c9360692e8612d0681d0481906815048110395403c6c 13 8191 5 31 11 2047 20 1048575
def cc_15_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xca0ca0a72a60a60a41a40a40a408508408408215955805805805613133003002c22c02c0263260260241240031020001 0xbb466bb45604b5dc035904b55a33519825dbf255902450395dbe159039557f151841496a05d04859bd05504851ba034bb46ebb45e04b6da636904b65b9361b826d932650396d8116903965b7161b606d04869670650486104a6404c6e04c6d04c65af462ab45a04c5604b6604b65a635ab435604b4eaf34d08a3d08a350393db31390393579131b2036048355c03404a6c04c6daf46a04c6604c6504b6e04b6da335ab035604b4eaf34d08a3d08a350393dae1390393575131ad0360483560034aa15803954a813803934a7034a4034ab46a04c6604c55a936ea636aa5366a336204b5508a3d08a350393da2139039357313107836048350783404c5c 12 4095 5 31 11 2047 20 1048575
def cc_15_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xc101c100bf04bf00bf00b88db880b801aa9baa80aa80a884a880a880a801a28ba280a201a200969796809680879e66434bb5313527141d1400b9008000010000 0x36c8c011688089380341c01e0d1b66bcda235670ad00e5580729cd81420449501e1380d0840682a03c1300e0640d022d82306f237022d15ba4d403a6601d2c80e9240747c03a396e11900e8c5b2460cd16a01cb300e578072b2d715201ca88224e80726c0785e0342901a0e80f06c0382e01c1100e0640d022049480449201a1201a08808814671a3348975a24aa0395601caa8124a81124c0682a680130160640b022ce23001db7354d89a86b403b5601da700ed25a668403b41679a03349580747c0396601cb28125280928c0393e6609e81a1281808c0383e01c190160640b022ca45f64a2b822d7c156b608b57055a982ad2c1168e0395f01cad80e55c072a60394b01ca380e4fc072760393701c9981617c0b0b60585702c2981612c0b08e0583f02c1d8120e80b06e0483602c19c615be2cace08c6f89a3582319e1e8c70c45b0462b80edbc076dc03b6b849b500ed9c076cc03b63831b100ed6dfc6b403b5701dab00ed3c0769c03b4b025a500ed25f669003b4701da300ed0dde68403b416f9a03589580747c0396f01cb5b2c5a8072ce0396601cb180e56c072ae0394f01ca58225280728e0394601ca180e4a40d0d6068630342d81a12c0d0940b0460342180e0f8070760383901c1980e0c80b062c803001c0d80e064070260681103eb781f59c098de0ac6b0263382b18c0f8b604c5705db782ed9c0f6ae08b4f025a381a9bc0d4d606a670353181a96c0d4ae06a4f0252581291c0d48606a3b0351b8165880b2b40594a02c2d8161680b0ae0785602c2782a138090960484a024238121180b0860584202c1d8160e80b06e0b83602c1781a0b80b0560382a02c1380e0980b0460582202c0e81f5bc0face04c6f0563581319c158c607c5b0262b82edbc176ce07b57045a7812d1c0d4de06a6b0353381a98c0d4b606a570352781292c0948e06a430351d81a8dc0b2d40594a02c9101616c0b0b40585703c2b01613c1509c0484b0242501211c0908c0584302c210160ec0b0740583705c1b0160bc0d05c0582b01c1501609c0704c0582302c1101607409adc04d6d03e2e81f154096da04b65025ac822974114aa0696d034b280e5740d2b203955034a88161a80b0b4058580241d01604809adc04d6d03e3681f194096c204b5d025aa8229b4114ca0396d034b480e5940d2c20695d034aa8161880b0c00585202c250120e80fade07d67026378131ac098ce04c630262d81315c116de08b6703dab812d3c0968e06a6f0353581a99c0d4c606a5b0352b81293c0949604a470252181a8ec0d46e0596a02cb1016568092840593a02c95016488090dec406e024358121a8090cec306602431812188090b60485a0242b81e158090760483a0241b8220d80905e0682e0241580e0a80904e03826024118120880903ac1034 16 65535 7 127 11 2047 21 2097151
def cc_15_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x85461408501b586a0d984630d84260057c15f017c05c0d6c15b00d663500c833200bc32f00b422a0ca802a00a80261098024088c11e1401e 0x20aadd0326e8113540499a004c403a557f9270129280948cf12426a0b500e598072aa0684a03c230160a40b042fd45f7e22b81297c094b604a570252981292c0948e0395f01cad80e55c072a60394b01ca380e4ac090b604853024258120b809056048230241100e06c0702603a44750a401a12007488e514801ca201a121c6290039440342400ed60092b00582801db03d0951e64680582802c140231b9f48d408c667ca313e1168118acdc3567b9373d89a9ea4ccf22627892d3c09580749c03a4d698b500e5980729a0494a01ca48225200728c039450249500e4a40d09406849034240221181e08806841034150160a40b0500882602c1080e0640d022db344770ac00e551a42d00895801caa3a84a00d0500496801cb2344561ce4a8e62447289401a0a1c6250068286d1a201ed180d25ad005a01c2b012069da8beec4576c9a33ac97dd24b6e825772129b8892dc248e0395f01cadb3c568072ae0395601ca980e52c0728e0392b0449501a16c0d0a60684b0341581a0a9c004c0682301c0d80e0640702606811 14 16383 6 63 11 2047 21 2097151
def cc_15_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xb802e00a06197b6501901592d640521d4024f0514a43090814104d8b3504d012a28a80290465019006010648141050008302000410100001 0x929350269980949404a46920b748c5aa442cd201628f8ad4785581129c0994d8e89a8224b81125a0884a044230220a4110420c81a02c0c8160601102c05811a62b7d2959c118df4746b04633d1118e828b608c5701d378269ae7e4d403a6704d3302698c134b603a5701d2782292c1149403a470452302690c0746a0996f04cb70265ae742d40996704cb302658e662c40995b930ad02655c132ac0994f04ca702252c0929408947024a302650e38284039350343581a18c0d0b60684b064250501180d0860382b04c1481a08c170420681b02c0c81a04c0b022ee34001db6468da0076c900360829ac3f4d21da680de2548c8b400e5919406003b7c811bc00edd22e6e0fc348761a03240c00749005820751a0012d61f46a003b4c8a9a400ed11ec6811414801ca201a1201506003a4802c103cc8c1ca68004b587c9a800ed322469003b44791a044491220290039440342402a0c00b040e3340025ac3e0d40076990e34801da23c4d021a290039440342402a0c00b070dd35601d3300e996044b50b256851270129280948cf624201cb680e594072520684a098230160a40b0420583801d3700e9b6004b508256839270129280948cf224201cb6b545a8072cc039656a89500e4a40d0941204602c14816084074a904358025aa016160078d805838 14 16383 6 63 11 2047 21 2097151
def cc_15_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xa009c29c09c07ef7e07e07c17a17a07815144e14c14c04a14a04a04244013e13c13c03c00f70c10a1081080080023001 0xc0220160e0132cc09965960ad4f855a7a29c0494a024a348c50a7826a0992e9d8968321282e08c0581902c088160e0190300581c9c935026998132dc0996d950ad4e055a6e29c0494a024a348050a6c26a0992e9a8968321282a08c0c81a02c0c8160626802c0581104caa4c0492602b12e14c024a24b44b00b03009c6c02c0c0160e264add3126a04d3300e8d65e2dd2c16a958b34a8588132ab2914e024a501251a3e2852813504c9749c4b419094078460640d0160640b0300781602c08822490112b005818908aa3cc4d00b03005818 12 4095 5 31 11 2047 21 2097151
def cc_15_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe017c025d3cb01950328065004a0092052402480490092011e0de8a99c733006600b03960028085000a001087210042006838d001a00261c4c00013 0x57917d5d457012d7c0ab5b012d5c0ab5302ad2c04b4702e97c0ba5702e91c08a3f0128dc0395f01a56c0395701a54c0694b00e51c0393f0124ec0393701a4cc0692b00e49c0585f01616c0585701614c0584b01611c0583f0120ec038330160ac0582701607c0381b01204c0482402a580049585601315701c550151530345480715b26a56899803a4d01292804a4600e9140494a5641b95606a5541995106201e1680785600e1380384d0220e8088360120b80482d01a0740581c8815be1c5670131be1b46b01319e1a46386516c04c57850dbe0f367820d5c08b4f012d1c03a6f81c9ae0326a00e99e012667fc98dfe25b00e95c03a4f00e93404a4b01292803a4701291803a450268ec03a377f05bdee16e7a45adde16a77059dce16671058d9e16266c56d8a15a62455d7715600e53c0394e00e5357613b4704e9751375a44d80492f0124b80492d01a1ac0686301a16c0484b1c01281a04601210c0683b00e0ac0a82901a08c0a82101a06d5f01a0160655c018540058068130160454e26800e9900996c5345a0099644a8581321580265f12c1780265d14b17052492003a44026531481480265112314001a1214624800e9100994c514520099444805000684850c92003a44026531421480265111f14001a12009a6e0269b409a654e49893125a02695809a4e49490803a3500e59803965012528049465004d53912d0321281904601606405811 15 32767 7 127 11 2047 22 4194303
def cc_15_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc0bc0ba1ba0ba0b81b809338477c47637607417217207207206856616606603973613413213203203202c32a12a0015 0x2fa2a17a450c42b761d5ab0cacd84562c1233605178076b37f349bf12edb4956f848b7b16abc8b3012566f02920585902c289c80e80f06d1d2440251e026570112780c8280441201a0623a2700492c0640c022050076b00495802c2c00ed81e64696f568b72b000ed40092a005850799305d0dbae66d572366b89b15c0d6ada6ac03b4eb61335ac9581149d1d23eb50b502659809294049460249c8264a4110940884602c1c8160c4110320881102492012562a402964154b189a55c0500f0296826a0353300e9340949404a4601d22d9c5bacc2d565166b10b158456ac02ac0394e01ca68324e81926c0492e024968121280b05204821 12 4095 5 31 11 2047 21 2097151
def cc_15_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xc33802f0d26a0340270ce09833024148090108e00c00801001f0be02e840c708e01c03803206008208410001 0x1c326ae09337005bb7e2dbbe15dc88ad6f455b762abb8154db8a76d45376427b2013ad889b6b44d754269a912ed30969d41283608da201a02c0c8160633e02c05811c00aa6049933a2b99c13cb081401e0900d03197124cc8b665c5632a25805818c18aa6484d00b03005838c00aa6689ab304cd9616eca0b564c59b222c581155c80a763c5363e2758e136c68976304b4e609407846c580d0160640b0300781602c08e04562c003007814024ac60d1530a4897a16402c2460d1830025980138 11 2047 5 31 11 2047 21 2097151
def cc_15_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x9ece2710780401c8d96c345a0d056aa150a8541f8f0782e160b058251209048160a05005 0xc1aa9b44f35e9a6941803c29bc5b36ca66cd3cd7269a84b3480c68414dd2b5b9558ee1d0783602c71b655368ae6cd5479a680b860110a6c16cd7ab9ae5534e9668c18d0029ac56b56ab1d83a0e06da85534e9a6955cd22a80bcf3469a01e5cd08a8088f3401a0161c 9 511 3 7 9 511 19 524287
def cc_15_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b18a07a87817807807807807617607417407407217207203fa3e038338030430030028428026112a0c30c0063041002 0x3d02cddb165ca0ad79c55bcc29de514d9189d7904dbc625de212d3c82508011bc20340581902c0c77c0580b02204a7801d3a7749a3802f9db168e60b0594062aa029d712ceb89c016163a46c1db56ee2ab6f691b70c8cbd945dec22a812db4076d204b6501db0f58d67aa6a3d426db9132f4c977a24aa0396d024b480e594092c3d0159e78a88161a40b0c27803a0f81b7345b3962a9c8134de0b672c592c803154014d80b6720592c60315301402c0c6fc9f3984e9ca164e48ae71c5138c279c512cb10145440900d031ba154d609a012493842d9b9144d5892012563782a9b0134 12 4095 5 31 11 2047 21 2097151
def cc_15_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xf4be83546a0d41a83506a0d41a8350681d01a034066153e98520a21386320600c01041843006008210020002 0x33a4b804a54bc0b20124b00d031fd2780253400e993da2f1bf170f40b259c062b2029c2154026367a95bb7eadbfb46dfd232e21177f28abf8369fb9b0812d74076b204b5501da8fd89b7ea4cb7425dfa12afcc5abe42d3ef166f88b080e577e02b404959024ac7bc558072aa0495102c2c816144f407423036e68b2560053ae2c9831547989a016063da4f9db274f60ae7ac4f3d425966028ab01201a0604208805838f000a75c593c00980581c 11 2047 5 31 11 2047 21 2097151
def cc_15_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xa30500e6111ab8353e99f02f617a0bc85b58d626b03581a06bca5d0ad89682b405a02b8d2d880b40020010004bb24085e428200a 0x1831548784d00581887c5f1941786185d21d1707e85b1d81646085515d0187ac92003a447e05f1d617400e531ea14800e511c514009c1500684802a061c624800e911f717c7545d00394c714520039447a85000684802a0619c24800e9117f16400e5300684802a0600394401249005818016162184680131921726800e991f617c74c5d17416c8585a2151644805800686802e061d216400e512111543cc4d0058180131f2134708485f1231785c85d2101707d45b1d11645b04d00b81800e5117d1540124900585082c5b20a16401606004c6c83918003a6c8349820c16c47c5a16d1648245817c1545ac4d00686002e06003b7400ed71ec25c012951f217c7405d00492c7a84a0049247144800681800e99803a6581893404a4a01291a052457cc5b9fd16d774595c31626685697b15600e5380394d4944e96a1360124b5c312a810498049250124907b04a098118058290160856801a56c0580586000f5ba0056d00f1b803c62012db403b6500e5ba0216d7bc579c11526605297914600e4f80393d0264a80992600e1b80386900e1880586102a1800683a0900d80681a5680580492472497004a548008f1f117c73c5d00492c7144a0049247a848006818 13 8191 5 31 11 2047 22 4194303
def cc_15_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x861d860086008502848184807d0f7c817c806f1b4e424e004b854b804b80488648803b9a3b80309630012f812f012e812e80269005c205010481048000090000 0x4d6e0135b64146d8ed19403b6d012da403b65012d8404b5d012d5408a6d0229940396d7145a40396578c586401598fc5440493e0124c80892a0224980486e0121a40a862012184058600120e8048366545800586065c5223d56e8f15aa3b5668e958804c5e00ed5404b4502297408a558dc56639149012164048510120e8048360160620026a00e99803a4d01292803a4600e915c016e7145a9e81667a858a3715a8d85580394e00e5340893a0224d80392e0124b40484a012118038290120840681a012064058180120580481193d5be4c5670131bc04c6b01319c04c6301316c04c57022dbc08b67022d5c04b4f012d1c03a6f9289ac03a6792098e4625b00e95c03a4f01293803a4d00e91c03a4501290c04a420228ec08a3a00e8dc08a360125be4216e0125ac0496a01259e3e16601258c0496201256c0495a01255e3815600e51c0394600e5140493b0124e8049370224d80492f8d44b80492d0121ac0486301216c0484b0121280484601210c0483b00e0ac0482301206c0481901204c0481100f1b23346800f192264608a916003c7c8a11e003c748c51c00397c8c05c004c6d01319403b6600ed962835a8b8d5804b4e012d2804b46012d0808a3d0228d40396d00e5940394e0125080393d00e4e40393500e4c40892a00e4980484a012118048390120c404c6d01319403b6e00edb62635a8b0d5804b4e012d2804b46012d0808a3d0228d40396d00e5940393d00e4e40393500e4c40484a012118048390120c403b5400e5500393400f1b22a56e0131562936e8a0daa27366898d8803b55012d2808a3d0228d40395500e4f40484a012118048390120c63256f8bd59c03c6f00f1b803c6b8b51a803c6700f19803c638ad18803c5b89516803c5700f15804b6f012dac04b67012d8c04b5b012d5c03b4f00ed3804b4d0229bc08a6702295c03a4f02293403a4700e91404a3f0128dc0396f00e5ac0396700e58c0395b00e55c0394f00e5380394d00e4fc0393e00e4ec0393900e4cc0493200e4c40392b0224a80392700e4980486b01218c0485b00e12c0384900e10c048410120ec0483a0120d8048330120ac0381b00e04c049240160622326800e991fb17c7645d18816c8885a2211646445815e018 16 65535 7 127 11 2047 22 4194303
def cc_15_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xd203a403440e801d0017a4eec15d80ba034c5298053007f4e711cdc0998432026400b031600231246006848d0016082c005800b00002c00000000000 0x3c5401612003c5897d5ba5e56a97559a5c56296d1b803c5e8dcd665a34902697409a550269165716a00e5980395500e514058590161440683a01e0d80396400e55003964960db803b6200ed6a57356800d3803b4d00e8f409a3500e598039650125280494600e4da5613501a1282904600e0e8038360160640581195117e53457012d7c0ab5b012d5c0ab5302ad2c04b4702697c09a5702691c08a3f0128dc0395f00e56c0395700e54c0394b00e51c0393f00e4ec0393700e4cc0392b00e49c0585f01616c0585701614c0584b01611c0583f0120ec058330160ac0582700e06c0381700e04e7056f9b959c04c6f9b11ac04c679a918e6845b01315c03b6f990db803b6b00eda803b67980d9803b6300ed8803b5b00ed6803b57964d5803b4f8d4d3803b4d0269bc09a6702695c08a4f01291c03a3f00e8f403a370268d40396f00e5ae5516a00e59c0396600e58c0395b00e55c0394b0125280394900e51c0394600e50c0394100e4dc0393600e4d40392b00e49c0686b01a18c0685b01212c0684a0a01180484300e0ec0383a0160e65203800e0d80383300e0c40682b00e06c0381900e04c068110161423d16c0125a2501640125819512400e9f24e2709345f0049788ec5d0049709109f2402748008f24b15c0125500492c7144a1a912401248003b7490c9f23f274924570049540124b1ea12878c490049208e49924715c012552371280135b804d6d8f517645455012db404b6500ed7404b5900ed5404b5102297408a559105a64316100e575a915900e555ea151012164048510120e804836 15 32767 7 127 11 2047 22 4194303
def cc_15_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xc022fc1be06f80be02ec3a752981a60294198358776101840592164054155004a292803f2cfc0381ce003800dc1197864019006400160001 0xa04db003b6800ed9279360a00d527f13800e4d0068380125600583860cd527a2340160e27d36e9f0daa7b3669e4d8803b4e00ed3409a3d0268d67616a00e5980394d00e5140393901a1280784601a0e8058390160e0078360160c40396400e59003d6e9dd58803c5e00ed667635102697403a5500e5980396500e57a7515d01a0e80783600f5bc03d6e00f5ae8f56a00f59c03d6600f58e8d56200f17a8836fa18dae823679f8d8c03b5f012d7403b5b00ed6403b5700ed5403b539e0d4409a6f02699c03a5f02697403a5700e95409a3f0268dc0396f00e5ae7416a00e59c0396600e58c0394900e4fc0393b00e4dc0393300e4ac0392701a1ac0686300e16c0385900e14c0585101a0ec0683a01e0d80683301a0ac0381b00e04e5f36c00eda27236400ed825b3549c45a0039649500e26f37c00ede25d37400edc2530389991f26247400ed31c53486dcd1003b409b44e00393402a120068389951f26147400ed31ea348798d1003b409ac4e0039340b81500a84801a0e25a4648dcd226913800e4d00785402a1200683800e4d003d6e00f5b65f45d99d15666369994d8404b5d6dcd6404b557a8d4409a6d02699409a5d0269540396d9605a80396600e5940396400e5765815a00e5640395600e5540395400e544058590161440683a0b40d803d6e00f5b66346d97519404b6d714da404b65798d8662359984d4409a6d02699409a5d0269540396d00e5a40396500e5840395d00e554058690161840683a0b00d803954 14 16383 6 63 11 2047 22 4194303
def cc_15_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c0260497065c0970250394024c19302481900a4007f451f84508c933008618170454215005400d20340081420007041c001180400004000 0x4a091009964a784f0068184a04e29a358012d500585800f1b00583801e11005828a6d5ba9936ea60daa97366a58d8a9534e012d2804b46a50d092823ea4c5a8099660264a40c84a01e118058390160c71856ec511bf1046bc3119f08463c10dbf00367bfcd3efc34700e9befb26bbdc9a803a67bcc99af126300e95403a4f91892c03a477f890c09a3b00e8deee16fb8c5bade16bb585aad3167b1459abf163ad058803955acc53ea914ea9052c0494aa8c51c04946a7c50d8a142a744ed2613aa704de9213601a1ac0686301a12c7c04a01e1180684301a0ec0382b01a08c0681b0160640681301604403b640160e003c6600f1968c36da10d9404b4da40d2404b459f0d0409a4d0269140396d00e5940394901a1a4068610161240584101a0e80783600edb00583800f1b803c6da2cdb683365012d368e349012d167934102693409a4500e5b67716a00e5980396500e590039599dc5280394901a1a4068610161240584101a0e80783600e59003c6400e5928c578a2d5c003d6ca295a003d640135828916800e5928736c00eda003b649f0d800683800f1b003d7c0135e003d74a155c284568a0d58183450 14 16383 6 63 11 2047 22 4194303
def cc_15_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x8608608418408408408218208208206115845425025004e14e04e04e04c14c02542212202202201470e30e00c10c0006 0x57a5b0058715f26aaf1335765baba2db5c955ae0a700952804a8cc89424a89d56e4dab625d5a92d1fc2500f1180583202c11aa0ac31e54004a8803448ab0b200755003ea802c380161c558972b26dd58b6aac1b355ed8a3769cc7b4da551ed5c8d6ad2d55596691ca4b3a50403a6a3e84a01e235540e80587202c3801e1b00b0c6a22895425c0132a54e5f2a62e91c964a949e46e4b1902b802548a84a05445318f4b950a545e0b25404f004a5803418 12 4095 5 31 10 1023 21 2097151
def cc_15_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xf0bd87a0f40e05c03806e19e138270426841006004007c2f05d0ba0702e01c0380700358600a114028050005 0x2e227cb449d2e1164b804f2df12c00e55003c6c01e11005838b48992dd56eb7059ad1165b6c556da14e012528049466505092c13ab644dad812eb5c4b48104a01e1180581901604403d7cb555b2d4268aec5f2d1168b0c582d212cb3d1b005838012db005858b455bac056db411b803c6cb3917804b6dac4da404b65b34d86cc359b2cd46ca26da5c996c925db209540396db1c566c61510161a4058612000e807836b105b2ba27cb0c9d2c2164b044f2c012c 11 2047 5 31 11 2047 22 4194303
def cc_15_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa0aa0a24966960941940750740721720511500465460460387380361322320320320301300300300056021020001000 0x2fe15c01256004954bf454003b7400ed92e627cb1c9d2e1164b7c4b2fa154be55bae726ebbc9b6d4265af898803a55ab49399a2424c48ea9323600e59803965be0556be12d20c12807846bd91b003d6ebc95b403c6ebd51780396ebd05b6e415eaf054803945aac4f9981320264a80992600e1b80386201a0e807836b949f2c6274b08592f213cb004b2f057c00f5b2ef27800e992e2178ae85c2dc164012d90078440160e2bd154b7d5baba56dbb4da6ec361012d76eb359012d56af351ba89b6e9265a64976e8255b9c5aae6169b9059ae5161b9055803955016164058512080e807836b10592d2264 12 4095 5 31 11 2047 22 4194303
def cc_15_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x96011235260248049009200d899b0036006c00c0317812e025c00984128125004a0080290001f023e005848b0016002c0034486010c0018001438005 0xe99803a6500e5b80396daf856b20156c7c539c31424e44eb1e13600e4988604a0c011b7656fdd159f7346fdc51af6f467db918f6845bd9115f6336fd88d9f5c357d6cd3f5834700e9bc03a6dc909af1d26a00e99f5326600e996f125b00e95c03a4f92092c03a477fc90c09a3b00e8dc0396f00e5b80396dd4456eb415ad4055f4a156d2453f3e14ece852c0494ace451c04946cc850d9e142cc04ed3313acbc4df25136c904bf2112ec744b40686b01a18c0685b01a12c8504a0bc1180684301a0ec0382b01a08c0681b01606406813016046f926abd499803a5dc6c96b1a25600e956f016db745aace166b545940395db7456b1915600e554039544c84ea9b13621012807846c5c9a003a640125b316168c545900496000e57004964c4d192ed17cb305d2b114cc48523111446505000684800e5530f57cc385f0049780125d30d1700125b30b24800e912ec17cb2c5d2af14cc285230914464450006848c1c9a003a64ba85f2c9174a645b306168c145912a16001a1a003954c0d5f30217c4b05e297174c045c2e916cb205929514c0225200894447c50006848 15 32767 7 127 11 2047 22 4194303
def cc_15_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xc1dbc2bc0ba1b05aa3aa0a62a60a039e19e08c98c08257e27e07e07457217206a46816616413d434434034001a000000 0x34846ed1d18b4645ad1515803b6e012da804b6600ed8b4435ad0cd59ea34e6d4d372b23dd088d71f16ad0459a491497245040393d78c4e4039357144c48704a0d011b4003a0160e405838cfc0d805831ce05133c12ccf05333d25c0129524317ccec4f1ea12c6dc57004948cdc50336154ce0531b614ccd8511ba12c6b04b1b525ccdc951c323c7c45f335164cd05133313c0124b0068184d89113923c0265f33113c01a06136138c784b003d60012d732d3504b4540058500160e32a2543cc8d0330440160a00685801a140f324000edbb2e35acb0d5b2b34e012d2804b46ca4d0b2826ec9c95b262464d88fb1e16a026598099390264a40c84a0c8118058390160c40682900edf003b7400e9d00397c00e9b803a6d00e99722262bc896803a5600e93a002420268e803a3600e59803965b0056b231567985380494a012519c51420264e80993600e4bb2212d01a1283104601606405811 12 4095 5 31 11 2047 22 4194303
def cc_15_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xa80a6192a8858808617c57a17a07a07624d54c04444024003c23a13a03a01720c50a10a00a00a0043040040021020001 0x4c04b361678d819c003a6cd7c9835e16c4a85a32c164d745832713401a1832b14c02252008944480500068483cc4d35a15c01256004954d645432613400e5500682a0dc09803d6ec895b403c6e00f18b5735dd58d540396ed545b75416c00e5780395daf052b4b146d044f9c11320264a80992600e1b80386201a0e836036ae4992be23cb945f35213cae45632012c60cd500583860d14003d6ed3d1bab945e012d7744359012d574e351d34d174c25dcb09572016ad2c59ac0159b08524058590161448803a01e0db3d1586d454004944c7c4b006848cf056003b6c6544e00583800e97005a3c 12 4095 5 31 11 2047 22 4194303
def cc_15_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xc201800ad855b00b601680a1d69dcc37086e00d8096892d005608ac0148220123e047c00f011d023a00485890012001e0c2038185020204000408001 0xdf91b00a8600135f003d7800f5d383570e095a381560dfd1f00395cdf45400a87000e5b37a160ded17f7945702ad7c0ab5b02ad5c0ab5302ad2c0ab4702697c09a5702691c09a3f0268dc0395f00e56c0395700e54c0394b00e51c0393f00e4f80393b00e4dc0393302a4c80392b0264a80392700e4980585b01615c0585301612c058470160fc0583b0120e8058370120d8058330160ac0582700e06c0381700e04c03d6f00f5bb2156d00f1bc03c6eea51b7a146c00f19c03c6500f18b9f45fe6d15c03b6f012db403b6b00eda403b6700ed9403b63e60d879335fe3cd6f8b357e20d4f8434bdf0d1c03a6f0269b403a6700e99409a5f02695c09a470268fc09a3700e5bc0396e00e5b40395f00e5780395b00e56403953d4c5480395100e52ef314a00e51c0394600e4fc0393e00e4ec0393700e4ce0113200e4ac0992a00e49c0392600e1b80386b00e1a40386300e18805861de01800685b01a14c0684b01a0ec0683a0e40d80683301a0ac0381b00e04f5226800e9900396cd3c5537517cd5c9d33b26800e9900396c7a85a0039640125834814c0125137214401a12356264dc05f33324800e9134715c0125500394c012520039447a85000684800e5919512465c4b36d47cdb11d36b24800e9134615c0125534414cda8523691446445000684860c553661340160636716c0125a004964d945834d154d1453004944cc49a003a6400e5b32813401a1a00997c00e5512d124 15 32767 7 127 11 2047 22 4194303
def cc_15_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xc41c40c02b65b60b418398017c27c07826c66a16a06a054b5405405213cb3a13622a62622222010e90e00a2062060003 0x39d160e751b37a060b019e39e46c00e5f39c170de418005a3ce451ab8d466012db9c536a7a0d9804b62e14d6b9a35600ed3803b4d0268f409a3500e5340394500e4f40393900e4d40393101a1283a04601a0e8058390160e3990360160c404930e5456003954e551b00a860e5d5f39647cd5c5839415800e5500a87001a0e39257c0131f391470012df003b7800edd1c5370e404e00393402a1c00683802a18003e7c0139e003e747a19c38e46c012db38d36000e5f38c170d585400a86001a0e0039540161438a57ce24df00393c7044c00a87001a0e003b5401a0e00395401614005838e1d5f38637c00ede003b74e14dc00393c6604c00a87001a0e004c6c02a1838056c02a1838046000f1637e140 12 4095 5 31 11 2047 22 4194303
def cc_15_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xd60b9e1f3c06701ce01901b2006283c1098202fc15f01bd037a02f405e01a927520254a27c64d047054dc09b8033086404c80188130020ea41808006 0x3c025c01295240174efc4f1c512c00e97204250814901e615c012523bb140104113bc14c794973bb2547405d3ba13c0124b0068184f091009974ee04f1392485008e13c13801a10003d68016140058380160a005a3c00ed9bb535aed0d5bb334e012d2804b46ec8d0bb1266ec09593c23e0264e4099290321283f046ebc0f8058390320c8058310160c003a6dc889a803a6600e9940396e00e5b6df15aeb4559b714e012528049467a85080993a0264d80392ec884b40684a0f811805819016047f056ffbd59fee46ffb51afec467fad18fe645bf8915fe136ff80d9fdb357f68d3fd634700e9bfd226e00e9b403a6700e99724263c7498afb25bbdc96803a579d095803a4f95493a4a24b00e91e0724380c90809a3b4fc8e803a3732c8d80396700e59803965f4056ed615af3c55fca156f2453fc114eef852c0494aef451c04946ee450dde142edc4ed3a13aed84dfae136c904bfac12ec744b40686b01a18c0685b01a12c8904a0f41180684301a0ec0382b01a08c0681b0160640681301604403b540160e2c056ac651bb9e46600f15804b5dea8d6404b55e14d4787349dfcd1409a5d02695409a4500e5740394900e514058590161440684901a0e807836e744b38046ce9d1937e14800e51006838e9097006838ea116ed0457c6514f9635fe48d6f8e357e28d4fa634fe94d2fa3347e88d0c09a5f02695c09a4f02691c09a3f0268dc0395f00e56c0395700e54c0394f00e51c0394300e4fc0393b00e4dc0393300e4ac0392701a16c0685301a12c0684301a0ec0683a0f00d80683301a0ac0381b00e04ef6158e815f31947c00e572bc150bd45237b070 15 32767 7 127 11 2047 22 4194303
def cc_15_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xd01ce1ce0b6ca87a61a60a609a69a09819807af7a07436e36e06c16c06c04d03c83c03c038238038038036103a001000 0x3a544c0563df678f799c13126800e990cd234f745b12c168ed0593dc160f2c553b013401a18003a4c494903b314c0225200894448c5000684801249003a5cf64943d815c01256004954f5c54048044c895b803d6d00f177d5455f50d6403b5100e97409a5500e5980396500e55bd3155d505500683a11c0dadb264b1c5d3d113caf89a2f8258b6c5600583800f59bce466b6d17804b5df18d6404b55f34d47cc25ded0957cb245b7c566e11490161640585122c0e80783681894003a4c70c903c0158794540049441101500684800ed90058380168f3c846af1d19804b6e00eda803b66012d8bc635af14d59c534e794d37b323df108d64b1497b05040393d6a44e4039357a84c48a04a11411842044f0c0e8058390160e3c20360160c7bc144 12 4095 5 31 11 2047 22 4194303
def cc_15_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xb4032c7a5804a0294012606284c50089031202240408841807c0ce429a84320652248440e841c0236046c00d01111220043c08780090c0a100420001 0x5a3c8028dd001189fe22d3f44563806dc012da8025b31ea3627f66b4ffcd5801da7003b4d01347a0268d5ea0b500396600729a00e51401c9e80393900726a00e4c40342504b04609408801a0e802c1c8058387fc06c0160c401c9a0058383322a8ff11a002632003b6c7f66d0fe8d9001db03f913800726801a0e0026323f75787ecae000f5b1faab4004d64007ac0fd0da0025b2003d6f758adc00f5b606a37c0b4670078be00f17401e2bc0845580c6df014dae021b3c023630076be00ed7401dadbfd3590076ae012d5401da9803b517f0696fccd1c04d37809a670074be00e97401d2b809a5501348e0268fc04d1b80396b7a42d400e5a401cb38039660072c600e58401cab8039560072aa00e52c01ca380393f00727600e4dc01c9980392b00724e01a1ac0343180385b00b0b200e14c01c2880684b00d07601a0e82481b00683300d05600e06c01c09803c5c5f429001614001d362be2605f24b0fc45916e8ac003a7c7a24e000e5d1e70aa2042680074c8e24591dd124003a447902b801255001ca600494800728871450003424003a7c77e4e000e5f0024bc00397438a2e0f1c530024a2003a4c386480e5c51003424003a640072d865c4c1f523e3e9474007498668901e30a63e81487ce2886505000342400492400b0b000e9b1f29303e416c0092d0012591f18b0003a6c2724c002659003434003a7c7704e000e5d1d889a003954 15 32767 7 127 11 2047 23 8388607
def cc_15_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x983e600980224f890218386021808602180773dd817601d80634cbb52d04a442900a0128009c116445800e203020b0428101240010000000 0x131b402632804b660096cb060d6a101ab004b4e00727b07c4e401c9abd71310090940121180241c8048310098da013194025b7004b6d82c6b5074d58025a700393d83827200e4d5ac89880484a00908c0120e402418c1a1580072a80161600262ac1936e8306d505cd9a0b1b1004b5500949c00e4f60a89c8039355fa26201212802423004839009062012561ec935009a6600949401291a098b73d716a8242ccd645897e8ad41115600729c0124b80249680484a00908c0120a40241080481900902308d5be10ab3804c6f0098dc0131ae0f235004c670098cc01318e0da31004c5b8288b401315c0262b004b6f0096d6012d9c025b1804b5b0096ae0129380251f00996f7ac2d602659dac0b1afc15b0132ae01253c01ca680494b00929201251c01ca28049438202820124fc0249d8049370092660121ac0243180485b009096012124024218048410090760120e80241b00483300903601204d5e8aa2df5688148c903856001caa40c57c00b070b7d5a401e3740a45e0096dafecda4025b2c093610134da02699401cb2bd515a0072ac00e51402c3480586100d07401e0d801eb6004d68380ac800f582009b4004b6480e2b000e551b81b20068386e4af870855200234004c640076d87a8da0025b2003b6080627000e4d00341c003954 14 16383 6 63 11 2047 23 8388607
def cc_15_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xb902915a402900a40290090524008e0a3808e022848a0224189022408901d547405cc173017955e01780427023a080010404000040000000 0x4c6d0098ca022d98045b2c3335a8826ac022d3a201a6c2a25687e46c00e4f61f09c8039352462620221280442300d83a00b0720160e00441b0058310098da013194045b7008b6d8626b50f0d58045a743b34d87446c00e4f61c89c8039352402620221280442300d83a00b0720160e00441b00583186e2b000e5521a9a64341380072680160e002c1c004c5586c6dd0ccdaa191b34313620116aa022d3a181a6c2f23600727b0b84e401c9a91f13101109401e11806c1d00583900b07001e0d802c18808a5401b0a10b11b8045af004b5d0096ab0acd48025a2c2a26a0114cc0129540452280392d00724a01e17802c2c80d85200b0a202a1400441d00783601105401e09a1422fc274570096be022d6c025ab808b53011696012d1c034af80695b00d2ae01a54c034a580694700d27e0124ec0249b80693300b0be01616c02c2b80585300b09601611c02c0f80581b00b02e01604e222b7c425670098de0231ac02633808c630118b601315c045b7808b6e0116d70f4da8045b3808b660116c70e0d88045adc2d35a0116ae022d5a1492b004a4600946c0265bded0b58099676b62c6bfc56c04cab80894f00929601251c044a180893f00727a0224ec0449c80893700726a0224cc8e09880886b0110c601e16c0242580884a01108c01210c0441d80883a00b0730980e00441b00883300b0620220a40440d8088130098d90911a0026324164600098f90611e00263a422470 14 16383 6 63 11 2047 23 8388607
def cc_15_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xb506d01a24a8809a225069402500920a4027c51f007b05ec07b01ec07b01d857601d027401d00614d19b0ee0341071818101140400004000 0x22fa360078348ca8dd19517a3222cc624528c28a3180dba2f1af42a2698ba4c20229740452a808a350072da00e59403c2744904211e05401e09804d361272600072c80265522d89a00786c0190c002e06093934009a641ae46800e5b003c3600c86025a2c001618003c220058388b0adc0269b9af931009a4e41a48400e8d62b8b73dc16a8ac2ccd7458a2a8a700494a00928c82450804c9712712d01909401e11802c0c8058118a60a8022db2281b000696c89e2c11381b2260a40069448a4add1455aa26ab344b5628948dc022d7406dac808b5501b6a2022d162493300da3e00d2ba032564034aa80c95100d24a0220e80441b008b5f0156b6022d5c055a980aa3e00d2be01a56c034ab80695300d27e01a4ec0349b80693300b0be01616c02c2b80585300b07e0160ec0241d00583700906c0160cc02c0f80581b00b02e01604e602b7cba56e96ead72cd5aa572b3c97566920ac722158a40237008b6f8f46d6022d9e389b1808b5f0096bb1bcd6e169ac808b570096ab1b8d4e331a8808b458b84cd0a48f804cb7bdb16b0132ced7058c04caf80395d8b42b649856404cab8039558b22a715054404c9f80893b01126e8204cc6b09280786b00f0c601e17803c2d80585900f0a712014802c28c4705000f0762300e803c1b00783300f03601e04c02c1c008b6c88a6d0022d92189b042c2548500700160e0045be4333780116e910cdc21381c008844 14 16383 6 63 11 2047 23 8388607
def cc_15_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xa009e19a29a084b8408027e17e07457407217205ac5a04a83a83813803613413402e32e0036020020020001000000000 0xb0800135a002c2847f6788fcce00231523e9b64333688f86c91acd823d9aa42a23c0150c002e0e23a1b2004b5400b0800135821a9a800395c8ec2a00161423a2304796788f0ce00131b236a3047736c8626d11d4d92341b04733548e446802a18005c1c008c6c8608c0012d90045aa47023400f0d803618005c1c4304680118c8023150025b642b24c00f0d803618005c1c43534400b0710d4d823489c00393400b0700231ba36a31004c558d86dd1acdaa351b346836201169d0c0d34044a4a0e14100727b19c4e401c9aa0913101109401e11806c1d00583900b07001e0d802c18c6336c 12 4095 5 31 11 2047 23 8388607
def cc_15_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xd40c67c60c03c00c00b8481c8008008007a37a07626496216205e25c15c0582561297280261260260260241240031001 0x250ab64a046c93e6d9278d8001cb600786c9320c120d1784a81d0078360156d9268d80034b649916095aadd2495b65623748245e9566dc012db4025b64333690096cb2a4d8a541b0ca636094a4dd2885b801cb680396c2582d200e5964e8b149c1619362c001e1b802c34c9806200b0c20161804981d00783692c8d9254d824a0b000785c8980a12399f249b3a48457c9248d91849d2488a400994400f0d912c18002c2c00784400b07000e5104901d00783626069923d1ba47236c7e3698f06c2012d36469a4804b458d0683188999ef0b4b6016100729b23052a458a4c8a14891228c00e51401ca235d14100b0920161044881d00783690e8a920c582432354854699048cd2111864122b004b5d0096ab17899a4092b42c23e2642931605046f09280784e8940842400e803c1b004b54 12 4095 5 31 11 2047 23 8388607
def cc_15_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xc61c60c60c609f49c19828a78057e17e059358050450048430c2c22a12052001460e30e00a20a00a00a0005000000000 0xb0712e15ba472b6cbf4560096bb2f8d64025aac313518ca4cd2f495801caecbc1590072aa4a85465d82d00585900b0b001e15802c2889803a00f06d259190980a4003944972cf92b59d242abe4b846c8c84e801e1b228830004b6c86a6c000e5b0968b000586000b0712195ba5b2334ad4658fe6d31e4d84025a6cb534900968b1acd05ef8b4b6116100729b2d052401ca2bdc14100b0920161044b81d007836954ad125558003c2e450050942ad125158003c2e44f05091eaf92b55a249ab04b247c0116f92c4dc25813e00997c95e2e002e1c003c2e44d0509546c1284582500b043556c9482d927c5800243600a860954ad8012db2518b649e16000f0d92681804b02400784400b07129c0e803c1b12d56c9484d928c98003c36006860 12 4095 5 31 11 2047 23 8388607
def cc_15_38 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a02680980a4868b1e2c08b01c997201c806c19a436901a406805a00680180860018006001608531540350013c1403c23808002000020000 0x26f2364dd27c0118f91011c0025ba008b649aa46802e0e22023c008c740118c8012df0025b60520440170700131b66b235008c660098ca012db8025b6cd035a9b26ac022d3a201a6c5d25601129284c50401c9ecd813900726a8404c4044250088460a00880360e802c1c80583801106c0160c40263e4d64700096e8012d926a91a00b8380116f8012db005c1c0058380118c9348df2199bc4d13749a06e133cdb2671b200b8388ca69b330d140452e808a559960953281184d81504e0260134f84ec9c001cba0099647622684ec9e004d3a00397c00b070ee09a804d3300396e6022b531855a628a700494a00928c84050804c9713b12d01909413411802c0c8058119d08df3951b670a33c974659be8bf37115c045b7804b6d9b66d70f4da4045b3804b659b46c735cd84045af808b5d9a86b6022d5c045aacd335399a696022d1e649374c925e8b848c0265bc01cb6cc816b2742d202659c01cb2cc71639882c202657df00ad8099576c42a6c0052c04ca380993f0112760224dd0789980b86b00b0d202e18c02c3080b85b0170a601e12c0441d89a03a09806c0220cc04c0d80b813972af12395c25b2b24c24649824c802e1a003c2e452050 14 16383 6 63 11 2047 23 8388607
def cc_15_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xd003400cd0f340ca0f241be2ee45b902dc2a44e7089b066c08b422c08b01b5e6d01b015b4487a1e0c7411d0038f0e003800d041480404004 0x9fa2b000e55002c2c4fb1380072680160e002c34008c74a008d00131927f9be4fe3749f86d93e8da27c9b24313600150d002e0e004d361352600072c80321a27603205504400b0700269b99893130725a0134ac0269390b92100396660c2b53d855a7a8a700494a00928c85850804c9713512d01909415011802c0c80581126a4d002699004cbe00396c6502680321a27583200b81800f0a93c917678a2a808b6d0116ca022d7406dac808b5501b6a332c99a6592b00695d0192b201a554064a880883a01106d3bd17e7722b808b5f0156b6022d5c055a980ab4b01168e01a57c034ad80695700d2a601a52c034a380693f00d27601a4dc0349980584b00b08e0160fc02c1d80483a00b06e0120d802c1980581f00b03601605c02c0980685c0178ba01717003da6807b450094da0129940452e804a4d01149201291404520cca16699428c026136760248098459d60834511be89233d0f45f9748bb43915e8522a808b6f0116db424dac045b3808b65a106c6022d7c025aed0735ba066b2022d5c025aad013538706a33e0d2c045a3cc92669924ac0265bdf08b58099676c62c602657c01caecf715b9e82b202655c01caacf31532662a2c1052c04ca380993f0112760224dd0a09980b86b0170c602e16e7802d0058599da0b13a815805c2980585100f0960220ec4e81d05303601106602606c05c09cac4748ca4b918091002c1c4de4669588ac012d76739ac804b559a06a200e576730ac8039556022a2c0c52402c2c80585113807401e0da502364e457c9588d8022df2719b84dd27c0132f93885c005c3845f2549c0af92091d23292e45e244 14 16383 6 63 11 2047 23 8388607
def cc_15_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xc54f101aa6aa80aa0280a9f067c08c4d538510d4404f093c04f01207441110043050c0343cc04291c8482100840210021908000080000000 0x98cc013194025b6804b6500969202293404522bf716d7042ca00e5368f8a48039457c62820121a4024308048490090820120e80241b00496c0098dc0131b4025b6d1b36a0096cc012d968d9a5004b490114aa02293404522bf616d7022ca00e5368e8a48039456ca2820121a40243080a84a009092016120024230048410090740120d8026b751b5620098bc012d98025b2804b5ea346ba0229140541d0048360092b0f949a9be933004a4a00948d4605b9f18b55171666ca2c400e5380449d00893600925c0124b4024250048460090520120840240c804811009ade0135b8026b5d1e56a009ace013598026b1d1c5620098bc012dbc025b5d1936a0096ce012d98025b1804b490114de02299c0252f808a5d0094ae01295404522804a3f00946efcc5bdf10b5b7c1676c82c601257c01cae80495b0092b201255c01caa804953a2c2a20124fc0249d8049370092660224ac0449380486b0090c601216c0242c8048530090a20120ec0241d0048360090660120ac0240d804813a1a8c94409527783451357c9dc0b14455f25fa32465264a204a93c81a003c3200b85897e8b93309527882c00785400b0712fd1ba86a2f004b6d9f46d2012d96861b0ccc2560072dac185a401cb2d0b16100b0d20161845001d0078360096e8022d900543400b838a0c8d0013190025be004b6ca0446802a1a005c1c008c7c0118d90ed180025ba004b6401b0d002219005c1c008c6e0098da0131968323150045a0118ac012d98025b2cfa35aa0a6ac022d3a1d9a680894943028200e4f68209c80393542c2620221280442300d83a00b0720160e00441b0058318768d0023190045be004b6ca044680361a00443200b838 14 16383 6 63 11 2047 23 8388607
def cc_15_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xa412882a20260a980258291164408f0a3427a4dd457501d017401b086c01b006a09a806a019c367019c0660598066019415738edc01e8001 0xa7427000e4d00341c00783400d07001e0d29f1be53d3744b46c94f0d711b9a653914800728801a12003c2200a838a746d94c84d29c92618c24000728949412003c2219516000b0c000ed2002c183f926e6d64c49a4938ce12114323a21a46d4dc5b9f40b55361666d42c400e518a109d53513646e25c6304b45102500784600b032016044c69a600393ca6226001a0e003c1a53213c3184914c4910bf8b253015c00729948c12003c2200a818a5a2b001a5529589c006934a5406949c0d29200a52e46a0158cc013156961b752936aa506cd498d88025aa80da3d01b46a01a4f69289c806935a46262012d7c055ad804b570156a602e97c05d2b808a3f00946e01a57c034ad80695700d2a601a4fc0249d80493700d26601a4ac0349380585f00b0b601615c02c2980582b00b04e01607c02c0d80581700b0260131bec6235d8946a0098cf61d19ac2a31804c55b026df5dcdbab79b5d6236aac06cf564d9aa99b1d463620096ab3e09be66933808a4f00948f5108fe1691ed43237a7e46afe05bdf30b5b841676d02c69a053c024a58049474322874ec4fc01c9ed3813ba682734cc4dc01c9ad2f1333142625044ac8609380786b00f0c601212c5082500784600908601e0ee9101d005839a4207001e0d803c1980583100f05601e06c03c09804964 14 16383 6 63 11 2047 23 8388607
def cc_15_42 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa1aa0aa0a81a808338208017e17e07836886806806616226016005e15c15c05c05c05c03543402671e41e01e01e000f 0x2af89c005868abcadd5515b4025b6d5d359ab86a356c9b668932cfe25d99c4aa00e5b5f40b4803965ab42c2fa4565b60a880586900b0c22940e803c1b55836ca9a6d86544e001c9a005838a9c8f955d1d2ab1b255535caa869949812003c2200a838aa26d865c56001caa54d354a9a6d80160e2a9235550466a9e6dd538db6a61aad4b34ea9469b0c48f6a491a80393da9027200e4d4c88988a304a00f08d51c0e802c1c80583800f06c0160c402632008b64a8a6b90bc91006c24007844015070012d921791e00d83800f0680131567e1b754236a9a26cd504d880452742f23e00727a5084e401c9ad4013101109401e11802c1c805831 12 4095 5 31 11 2047 23 8388607
def cc_15_43 : Nat → List (Nat × Nat) := unpackCursorV4 0xb61b60b60b41b40b02ae17ba7627607607417406c468254a5405215015005005004654604223c33c03820d60c0006000 0xa9a6a800e5505501d00783632e8b95cd5baa72b6d8036aafe6d35f4d9abf1b0d7d3560096ab3fc9b667932cfc25daf84aafa85a5b68b080395daf62b55e8566bc8ac5781560072aa00e551b50a880585900b0a22a40e803c1b558364ae42700160e2b91b655f364a5607001e0d00341c007834aec8f95791d2ba9b257435cae66995c44e2b809a52904800f08802a0e2b489c005838abe6c95a4d5001c9a56403800f0682a00e803c1b19523c00d05001e092b209c006934adc6cd578d96b69aad6c34ead669b0cc8f6b511a80393dad027559c4e6b309c56513600726a00e4d0ca0988a604a00f08d58c0e802c1c80583800f06c0160c6b0a3454f37cabc6d155cd829401c007834 12 4095 5 31 11 2047 23 8388607
def cc_15_44 : Nat → List (Nat × Nat) := unpackCursorV4 0xcd019a03281dc91b9017202493c9009201240240148009001200240046837a266f0cb4516802d0040348000a8b15001c1c38006020a0402240008000 0x59e154b3a26965405002636da046a0158cc013194025b7004b6db446b5684d58055a75a034d01b47a0368d40349ed9f13900d26b6704c40242559a45fb328ae012d7c055ad804b570156a602ad2c025a380ba5f0174ae02e91c0451f804a3700d2be01a56c034ab80695300d29601a51c0349f80493b00926e01a4cc0349580692700b0be01616c0242980584b00b08e0160fc0241d80583300b05601609c02c0f80581b00b02e01604ecb12659523cb220a801a0f2c8012004c6db2e8d401319802632804b4a0094dc0129b403d2d007a5600949d65c9340551e805a3c01125a022496ca016d93029b2404b63c086e62b7dca5670098de0131b6dea35db646a0098cf71d19802632d8545b0098ae012dbc025b7004b6db8a6b7518d6ae21abdbe356b7a69f6e8d3adb1a6d0826f9a64cf1c495c04527804a47b6a47f0e08f6da11bdb12358042defac5adc40b3b6e1636102b69f855d350a780494b00928e86850ed809f80393db5c2776ac4e6d509b803935b462666784c4a209590f1270150d602a18c03c2d80484b1580941641180242180a83bb360740160e6cc01c58e0360150660160c40441580a81b0150260135d0026b257f47caba8e95d4d92b99a60ab05800f0a802a1200541c58046eb088db585196a9231004c550096cc012d96c59aad5234da5c09401e11ac501d007836009add6195b4025b758836dafa6bd540d48025a2808a5d0114aa02a0e80241b57e47cab88e9558d92c31ae55434c01509002a0e29681c00783400d05001e092c223c004c64aec6f1538dc2b71b2583168b042c94b00e003c1a551354 15 32767 7 127 11 2047 23 8388607
def cc_15_45 : Nat → List (Nat × Nat) := unpackCursorV4 0x929c4a624112070cb801bc2de0645ae9d648b20580a2ccf507813729b80d4437a1628b004c62600f207802c802a0008000000000 0x4d6eb868dd53117adc9b55c2366aa86b3558d26e092ec752558e648a00e575850ac803955b7e2a2a0051402c2c80585116007401e0d8026be004d740098e8012df05782c05b05401509002a0e00241a004c6e0098da013196dda3158645a0098ac012d98025b2d5435ab786ac012d3add9a6808a3d01146a00e4f4f189c80393538a2620121280242300a83a0090720160e00241b00483100968801319802632804b6e0096db548d6adc9ab004b46b700956dc11ad001d5970360098f8022df2831ae43a24401b0900221100541c004b7c8744780360e00441a0f31340098da013194025b75b335a8ea6ac022d3a8113747225601149d0e88f801c9e94513900726b6c84c48889280884a01108c0160e402c18a6537c8006b87a8d32d78a400394400d0916501100541c5a9134b5e49869890001ca259f048b2608800ed2002c1840326e6664c4c2c9693f92b26b24e38c4845188e88811b00496e0072d400e598024b130a15ab5a2ac79853801ca500394638a2845144ead609b1ea12e34c25a2b81282d02300581900b0226a4d3001c9e5a813000d0716480d2d38aa5a913cb4a2486a04e2d389a59e038b2206869c4e2d289a59d038b20068698922d41221f717cb4c2c8d1c57001ca65a4134b3809163c1100540c007834 13 8191 5 31 11 2047 23 8388607
def cc_15_46 : Nat → List (Nat × Nat) := unpackCursorV4 0xf501e60bcc07980f301e20b70acbc597010a4a100c08381010201f423e80653043107028e001a043008600068b0d000c1c0820100020004000800002 0x5df254bbc4797681300341e004c6e0098da013196dba31007c5a0098ac012d2802533004a6500f4b401e958025275b724d01547a0168f004496808925bba05b7700a6ed812dd9021c10adf81d59c02637e0446e0098da01319c02632dbd463b6c8c563116ec4a2d004c57a328ac012d9c025b3004b65c006b7588d6aff9abdfb356b7a69f7e4d3adb1a6d0926f9a84cf1e895c04527804a47bf047f0f48f6fb91bdf423580a2defb45adc78b3b711636202b6a1855d360a780494b00928e86c50ef909f80393dbe02777b44e6f609b803935bd22667784c4a38959131270150d602a18c03c2d80484b1620941781180242180a83bbc60740160e6f001c5d80360150660160c40441580a81b0150275515aae9233004c560096ba012d140452e808a5501148a00e576eb0ac80395561a2a2c3c5240242c8048510090920120e80241b005848ba8af8012d72a81a8554678ba48d8012df2e89b83bf26a7184cc0129280252300396e38a2d47a059801cb130d15ab9e2ac00e538024a50049460072840224e80449b00492e00925a0121280242300482900904201206402408804d6f009add6e95b402637dd546d0098ce013196e9a2fdd04570096de012db8025b6804b5f0096bc012d6c025ac804b53b8e6a4012d44025a5d8734a00968e012d1802537808a6d0094ce0129940452f808a5d0114ae02295404523804a3f00946e0125bc01cb680496b0092d201259c01cb2804963b9c2c301057df60adb8b1576de2a6c3052d410a380493f0092760124dc0249980892b01124e0121ac024348048630090c201216c0242980484b0090760120e80241b00483300905601206c02409dc64680098c8012db2e19aa59a038b966f96640e00541c004834009add6ed5b4025b75c936db906d8012d78025aed5034ab8468c02a0e80241b54c464aa48b95f8df2e31ae5a204800f08802a0e2a61ac5b934cb4207001e0d0c18aa5c0134 15 32767 7 127 11 2047 23 8388607
def cc_15_47 : Nat → List (Nat × Nat) := unpackCursorV4 0xbb02ec0bb02a91aa024d78c1e20488022007745d426c25ac16615980640931847151c04604f883e00ec33b00ec03a049d327009c0009c000 0x1359aff23356d45eae66b35d4d26fe92ec7c2558f648a00e575890ac803955bf82a2c4c52402c2c80585116807401e0d802636dbb46a0098cc013194025b7004b6dae66b57e8d58025a75bb34d01147a0228d401c9e9a913900726a7a84c4024250048460150740120e402c1c0048360090620131d0045ba4d635c87e4880361200442200a8380096e90fc8f006c1c0088340098da013194025b35f635a8f86ac022d3a6a933008a4e87e47c00e4f4a409c803935bea2620221280442300583900b06201a0e2ef81a262374be66c8e44d70e29a65f114800728801a122ee82200a838bd62697c4930f1120003944bca09177011001da40058307744d4e40999369271eb2422924744508d801cb700496a0092cc00e589890ad5ef15636e29c00e52801ca31ea1422902757b84d8e28971e212d16609417c11802c0c8058113c669800e4f2f5098006838bb60697ac4f0f11245ea2443ac2e8f2057001ca65e4048bb208802a062f409c00693400f06977805005637004c6d0098cb6e118ac522d00ac560096cc012d96f39ad5e635601569d6e0d3406d1e80da3500d27b7944e40349ade413100909578917ef0a2b804b5f0156b6012d5c055a980ab4b00968e02e97c05d2b80ba4701147e0128dc034af80695b00d2ae01a54c034a580694700d27e0124ec0249b80693300d25601a49c0242d80585700b0a601612c02c2380583f0090760160cc02c1580582700b03e01606c02c0b805813 14 16383 6 63 11 2047 23 8388607
def cc_15_48 : Nat → List (Nat × Nat) := unpackCursorV4 0xf603e01bc007683ed01da03708ee00bc417802f005e00bc017012e005c0095472a0254038252a8c5400982108521003e0848689000f061a081440005 0x1544d52b9ab461a464c3c6b0012d530a8b460d164c38af9850563060aa5735690098dd869178025b2e0635a0096ac012d1404536808a650072dac585a401cb2e191610090d20121840241d00483680e4dc8109a9ca13333b26262e4b4a2495802527004a4a00948c0129080451d008a363802dc00e5a801cb31ea16262c2b585c55801ca700494a00928c00e5080449d00893600925c0124b4024250048460090520120840240c804811c262a8cf05330909a00a818c2a8bf85115c025af804b5b0096ae012d4c025a5804b470114be02295c04523804a3f00946e7c057d020adb94157c222a784052f078a380493f0092760124dc0249980892b01124e01216c0242980484b0090760120e80241b00483300905601206c02409803c5f0078b600f15c01e29e0d35fc186ae00ed3c01da3804a5f0094b601295c02529803a4f00749600e91c01d21804a3b00946e02257c044ab80394f00728e0224dc024978049270090b601214c01c2700384b00708600e1080241d80482b0090540120980241180481b009adf7e55b8026b6e1d46fc368ce01317c0262e804c57c308aa012daf021b5004b690096ce012d98025b1804b610096ae012d58025aa804b4b00968e0229bc04536808a670114ca01297c0252e804a570114aa02291c0251f804a3780c2defb85adc98b3b731630092be00e574024ad80495ac2c2b3838560024ab8049560072ab82c550024a9804951628296a2051c0249f80493b00926e0124cc044958089270090d601218c0242d8048590090a60121440242580483b0090740120d80241980482b00903601204c02636552460c126c97880e00263e6034700096e97f8d52f081c00a8380090696ed5b8026b6804c5dc0c8aa012d98025b2804b56c0a6ab720d50024ad0049560150740120dab49aa5e803800f06801a0e003c1a56d464aba6e980cd730109c601134bce09001e1100541c552468b168b15b4d62f301c007834 15 32767 7 127 11 2047 23 8388607
def cc_15_49 : Nat → List (Nat × Nat) := unpackCursorV4 0x9802192840a10084020438101c8f7201c807201c807105c40682594364058c15d197405b095465501540520d3844e013024c012433550035 0xc068d5745198025b755434ead669b10c8f72011a80393dc7e27200e4d50e8988b904a00f08d8f80e802c1c80583800f06c0160c71da3e4a5274c7427000e4d002c1c63b45e0096db8e4da4025b2c4336194a4cd37495801cb6e381690072ca52c58402c3480586117007401e0da41a3663657c9bc8f92091b31a9be63437094a4d98cc5f3190b86310705b0cf98b85e001cba6281645a42c0b755f31713e2d72700072e98b4591e70aa00396cc4e2c0b019f315abe39e47c0072d98985831503839d46cc502d989c183122be2d7278c4c4e800e5f0ca89c005838009691888d0002c1862456e7a24d4e70999271252302460072dd88c538024a500494643a28452c4eb1089b2c012e5ae25a2dc12803c2300782900f04201606402c08e4e46ec9c8bd934dbc025b6e4736bac46d3914d9c025b2e41363c7a6c386cd7f039addd0357b946a78f09bf1b936e3026792e4cb44897e6e12bc4223f84246f8bc5bc01cb6e2c16b5ac2d38a459c01cb2e25163c402c302c57df78adb9b1576e82a69b84fd2609da2f1374382665284ac8b09380786b00b0d201e18c02c3080785b00f0a601e0ec5a81d00783600f06601e0ac03c0d807813 14 16383 6 63 11 2047 23 8388607
def cc_15_50 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f0204e8005ec57a05d457309c815f4d7c059196405805600531473716184c31204480120048012002880a00145050010104000040000000 0x12d76229ac804b55cbe6a34409ba5e92f00395d29a2b200e5572f0a880585900b0a22fc0e803c1b003964cb8af8b7d5b20522a65a1680072c994c5532d1362b52606364b000e5916e8ac00784400b0700160c2071373522624e249c88c908a711d1192360072cd960538024a50049464442845344eb2b89b2df12e56a25a2f812803c2300581900b022ad95b18ca3600395cca42a0c685232a83065315c56a4d1948993288be00396c69e2a993919b2722b61d36fc106d774cd9ee61b1e7135f0096bb9b8d6f351ace693570096ab990d4ea31a8d1426f9be4cf98497e5d12ee60257cba4ab2009162211fc2323781a2defc05adcf8b3b76163cb62be00e5772c8ade56159ca82ae00e557280a9ab41516302929c04fd2789da321374402665304ac8c09380786b00f0c601e16c02c2c80785300b0a201e0ec5e01d00783600f06601e0ac03c0d807813c764db2089956e8b4e2416117607401e0dab633e64c3780096e9910d932623e56b4700096e992cd92ff1aa64a138c922699200e2aa33e64657cba48f8012db3219b064436cad68f190d1d0025be642038 14 16383 6 63 11 2047 23 8388607
def cc_15_51 : Nat → List (Nat × Nat) := unpackCursorV4 0x310620c4151e90d20949282504a04e480d001e13c07809312024029021802 0x67457cae6ad9869153381b4004b64ce62b19c8553341aa67046ca948c0012d933781c61e46eb8c8c4012d9ab99a754a34d88a47b9b48d401c9ee6c13900726a8884c460025007846cd60740160e402c1c00783600b06352d5b0025ae667350cd06b95291a333a3266637c0096d970cd533281c66357ca1a8a92f49933102c48246497a4b920491003c22005838 11 2047 5 31 11 2047 23 8388607
def cur_15 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_15_51 (Nat.sub p 1632)) (cc_15_50 (Nat.sub p 1600)) (Nat.blt p 1632)) (cc_15_49 (Nat.sub p 1568)) (Nat.blt p 1600)) (cc_15_48 (Nat.sub p 1536)) (Nat.blt p 1568)) (cc_15_47 (Nat.sub p 1504)) (Nat.blt p 1536)) (cc_15_46 (Nat.sub p 1472)) (Nat.blt p 1504)) (cc_15_45 (Nat.sub p 1440)) (Nat.blt p 1472)) (cc_15_44 (Nat.sub p 1408)) (Nat.blt p 1440)) (cc_15_43 (Nat.sub p 1376)) (Nat.blt p 1408)) (cc_15_42 (Nat.sub p 1344)) (Nat.blt p 1376)) (cc_15_41 (Nat.sub p 1312)) (Nat.blt p 1344)) (cc_15_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_15_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_15_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_15_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_15_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_15_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_15_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_15_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_15_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_15_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_15_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_15_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_15_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_15_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_15_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_15_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_15_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_15_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_15_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_15_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_15_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_15_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_15_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_15_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_15_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_15_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_15_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_15_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_15_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_15_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_15_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_15_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_15_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_15_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_15_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_15_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_15_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_15_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_15_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_15_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_15_0 p) (Nat.blt p 32)
def f_15 : Nat → Nat × Nat := unpackForestF 0x33957cce456339154ca0d7f37c6ccde0e32835bcd68d735939cd60eb28359ca0d5f3435cccb19332b7ccca0e328353cc55f331058ca097f28257cbcd472f151ca09572e57cca057f2d26cca056f2b94ecae4db28159caa18328157ca657328a64ca25f32815300317f1045ec40dbf2447cc90d9324138c904d324038c40daf2357cc40d9f2236cc851d321038c40d8f1f235c7c4e71f03ac40d871026fc7117b1d138c70da71c169c409b718d7cc62df318b70c625f318970c621c310267c405bf16a7cc5a5931016bc555f315070c4059f1396cc4e18313274c4058f10d6ec4253b11340c424db1016100315f0f358c171bf0e57cc1719f0cc5ec3258705c55c2e55b05959c1f17f07c57c2455309134c1e54f0794bc1e51f05958c18d7f06357c1655000b5fc12d92ec56fbb159f02c55c0ad56ec46ec02d7300938c024d2ec35bbb0d5efe466bf8976fe151bb0d5afd356bb0d3aec23fbb08defab5abea4c6ec235be6d92ec13fbe2932ec13bbdc55af7136bb04e6ec137bd64f2f5244bb04cef4138bc8d6af2356bc84e6f2131bb00eaf0c5fbc315eec038bbc952ef23cbb20b6ec829bb2096ed04cbb2086ec036002d6eeb159b9d1b6ea57cb9d17ee8c6cba2dc2e7457b9e55ae7161002d5ec756fb96df2c7567b90db6e436cb1d19ae335cb1cd6ec7357b7f1badfb66b7e976e0134b7e546c7356b1cd3eddb56b76d36c734eb6ed5adb84ab6e11ac734db1c8fec7237b64d6ad9131b1c8d6c713fb5e932c713bb5855ad6136b1c4e6c7137b524f2d2244b4e4d2d2164b4a4d2d2134b1c4cece35ab38d5ace34db384e6ce954b3a4d2ce131b1c0eaccc5fb3315ec7038b1e936caa4cb2a8f2c782db1e0a6c7825b20152c8024b1e086c7036002d4e90c6bb14d56c503aa431aac436da4319ac335ca4318ec1478b045a2c1164a42dbebc36aaf0da6bc361af0d5abc255af056abc159af0562bc156a42dbab847cae0d92b835cae0d32b936cae04e2b8134a42daeb1b66ac6d56b1b4eac6d36b1a35ad2d52b193aac64e6b1938ac64dab2138ac60ea90b6aac31a290b67abe4e2ad56eab4d66ad351ab49b6ad161a42d9aac36caa91d2aa364aa8d72aa34ca42d8ea3c6aaa2db2a3c66a8edbaa3b6da9adb2a3b55a8ed3aa3b4da8e8d6a3939a8e0ea90b62a8ad7290a3fa428dea036aa80d8aa0131a428d69e37ca78dd29e35ca424fe9d36ca729329093ba6a5ba9a966a6a4da90939a424de9913ca609129815ca424ce91c6aa5a56291b6ea544e295034a46daa91b66a4e0d291b62a464e692014a464c69083aa420e000b4ba3e5268b56aa3a5268b562a3558a8d35da2cdaa8b96ea2e59a8b151002d1e7546fa275f275467a215f2882549d517e75457a1717a85b61a16586754559d4dae753639d4d6e82462a08d5a821399d4d66812349d4d4e7cc689f2df27cb749fa5627cb6c9f64e27cb689f2d927534b9d456e7a9569ea53a751599d454e78c5d9e31567505a9dd17e774579d4162758499d61067505600297e6246f9ccd66731599891b67157c9c4dc27117098919e7057c98917e6ec6c9ba9f262457988dae623639b0d5a6c139988d866ac709aa8d26235b988d4e6737c99cdd26737099cdb267364988d2e6534599412a6504698897a6216b98858e6295698a53a6216100295e60c6498299223d6f97715a5db5997695a5d95997616a23d6e9719f25c46c88f5ae5a466968d265a14988f5aa57c7c95edc257a7c95e5c223d679315ba4c46e930dba5556c930d8a4c36194e0ea4c3609309ba51a6c9469824c16e93d5b24f46c93cdb24f36093058a4c1619305824cb609325824c06288f59a4a46c928d824a1609239d248c6c92252223d639131ba44c6d912d264494a9125264494891251a23d6290f15240c6a9031a640c6190658240c5690295a23c6e8f79e23de708f6db23db648f6d5223b6b8e59e2396708e4db23b1508e4d923a4608e4d523923488ed8e3823488ed6e23b538cf18a33b6e8cedaa33b668d24e233b628ce4e623b518bb17a2ec598c6db22ec528bb1462eb6e8bf1b22eb5e8ba98623a668b64d22395b88e54e2ad6e8aa5ba2a9668aa53a239518a615224d6e8935aa2736089c5822706c89359a2614889358a24c6e89299a2385288e14000a4788ada21356f886dc21356787cd5a1f34d87c8da1f13984cdaa1cb56872d361ca368724e61336286e5621736e868d321a13885cdaa1736685cd8a1734d85c8da1713984cd6a1546e854d4a1526a84c95a13c5f84f15e130380028fe124688215be1147082159e0fb5683e4e60846a838d5a0e13982118a0d15882adba0ab6a82ad9a0ab6282a4e60845a8225ba0896682255a081410028de071587e71be0657c7e719e04c5e812d85f9c5580e561f9b6f7e6dadf9b678064e1f9b637fd1b9ff4627fcd59ff0367e6d65fcc687f2da1fcb647f24e1f9b4b7e95e1fa5707e95a1fa3687e6d1c0095f7e2591d656f75959dd646f7591add646775918df3c7c7cf1d1f39487ce511d645b7c6981f196c7c6581d6457758dbdd63677b99e1ee6707b85b1ee160758d5dd634f7ae941eb95c7ae541d63477a7155e9b597a6555d626e7a24f1d615b75855de5c66796d45e5a5d796915d615675853de146a785199e135a784d59e12357840e9e1036758539dfa5c77e4f1d614b75851dde14c774951dd13c75850ddc13c7584edd613775ed69d7b5675ed39d7b4275e999d7a5675e0f9d613675a559d612e00256dd53596f11b5d145b74f191d134f744d2dd225c744d1dd13436f11b1d057c6f117dce46c73b1b1ce1706f115dccb567320d9bc3617295f1ca47c72b1b1ca1586f0d7dc857c7211c1c81386f0d6dc646c718d81c61706f0d5dc4d7c712df1bc35370b5f1c2b7c70adc1bc34b6fb5c1bed686fb581c04606fb1f1bf46c6fa541bc3476f317dbd1606f315dbc06000255d8ed6f6ea5f18ed6763b1bdb914463b1adb817c63b19d8ec636d31f1b4c746d2921b49486d25118ec5b6ca5b1b31346ca5818ec5763adbd8eb676bb9e1aee706ba981ae96c6ba5818eb5763ad3dac95c6b25418eb476a8d75aa3556a85b5aa16c63a999a913c63a56d8e9576971b9a5b51696d15a5a5d6965998e95663a53d9fc6e67f1899fc5a67f1599fb5a67ed599fa3567e5999f83a67e0d98e94e6769719e14c6764f18e94b63a51d9c14c6669519b144666591999446664f18e9436624f18e93b63a4dd9335a65ad419335664cd399525464cd099326e64c9599324663a4d98e92f6445599112d63a4b98f15663c5398f13663a4b4009536329698ca566325594956e62a9a18a96862a5914946f623191889486225114946b61b5f18697c61a5c149467612921849486125114946360a9a18296860a5914936f6035f18097c6025c149367524d3d7e95c5fa541493475249ad7d1545f15b97c1555249a97b46c5e91797a16d5249997913c52498d77d7c5de9e14916f5c8da5723615c8d657226d5c8995722555c85a9721695c8585721565245b96fa7c5be5916f93c5be4b14916b5af5b96b9665ae5556b94e5ae4d96b92e5ae4b54916a5a95b16a26852459d6912c58d5b96346e59f1b16345e58cd856335958cd456326d58c9756325558c565631515245996216c5809d1601645804f16012c52458d5aa6a57a5b15aa6656a5b95a96d56a5555a94e56a4d95a92e56a4b54916252453d5536e554da955366554d89552355545a95625c5545995503a52453952a5c54a5f15297454a4f14914b52451d5114c5409515013c52450d4f13c5244ed491375275b94d358526db949b6a526d9949b62526d3949b425265a94913600252d483494e95a9473494e958944d785135c144d685125a13a36f50edb13a36b5075c141d685075813a3674fedb13fb544fe4e13a3634f2db93cb6a4f2d993d2344f2d893a3514eb5893ab514ea5753a16a00251d38b644e25a12956f4dedf1295674da4e12946b4d64e1294634d24e12945b4cb15532b694cad852936e4c31b530b594c2d45293664b55b92d56a4b55992d5624b51b92d3494a4d592b36e4acd592b1354a45a929c5f4a715d290380024fd2816446b5bd26a7049a5f11ad674965711aa6b4925711aa6348e5711aa5b487155219694865851a96e47f1b51f95947e5451a9664735b91cd6a4735991cd624725251a95646c5691b15646a4b80093b4671a112d6f4611c11817044b59d1735644b1a91635644b1891356e44cdb91336a44cd991336244b168009374429a110968442590a856f43a5f10f13443a5c0a85672a11aca84632a116d0ac6842a9a10a96842a590a836f4211c10817c422551081702a0d9d04c604129810496c4145b105164412580a83572a09ad0224d408915021262a09a90116d2a09990023c2a098ca825b3fa9e0a816f3df1b4f7c653df154f7b693ded84f7a6d3de994f7a553de5a8f79693de584f795a3de558a816e3d49f0f515c3d44f0f512c2a05acef9663be558ef94e3be534ef9363be4b8ef92d3be068f004c3be058a816a3ba9a0a816739f5b8e7c6d39f174e7c553ae4e0e7b5939ed44e7a6d39e974e936039e954e795939e544a816639a5b0e2a74396590e296438a570e416438a510e293c38a4b0a816333e9a8e116c33e998cf96e33e5b4cf95d33e558de16c33e554dc95a372558cf95433e538db15433e534d995c366550cf93d33e4d8d716c35c570d715433e4d4d595a356558cf93433e4b8d395434e4d0cf92d346570d19543464d0cf81a340150d003433e058a8162338570ce13c2a056cc5a6a3325b0c5a6632e560c596e32a4b0c596a316598c9134316588c594e316534c59363164b8c592d316068a815a2a055cbc56e2f15a8bc56630a910bc562307180bc4662f1178c01382f0d24bc25d2fa540bc2452f05a8bd4502f0598bc1492a0558a813b2a04dcb536e2d4da8b53662d4d88b535a2dd5a0b75602d4d58b52662d4958b516a2a04d8b026a2c05b8b016a2c0598b19542c64d0b01622c0568b01562a0068aec5f2bb15ca80182a29a8a8a662a21b8ab84c2ae070a886a2a2198a90542a40d0a901c2a2188a80160024cca6a6829a5a08e56f2965c08e567290920a41482391aca2a4828a5208e463284920a114823916ca01352389a89d9562765389d9352764b48e16a2689a89a1562685389a1352684b49a01623858893d6e24e9a89815824e5b89694c25a4b09396a24e5989396224e5389393524e4b48e15a23a9a88e96e23a5a88e9662425508e96223a5688e95623a4d48e1420024ac8cb682325a06456f22edc064567228d208a1481911ac883482209108814819118c86b4821a5206445b2149588524e190da883a5620e938643621ff5b8823581fe9b87fa6a1fe9987fa621fe9386435a1f917c7e457190d207846a1e11887845a1e09b87826a1e099879a541e68d0782621e096878256190d08771581c117c704571c097c751281c096c702571ca95072a441ca4a0702531c64a07024b1c091c70026190d006bc6e1ae9a86ba321b4d786d2351ae8c06c2301ae54864256198d886635a198d086825d1a095468026198d00672301989586613d1905a864c5f19315c6403000249c0085b00214c6186e1861980083b1820d05eb5917a9545e95917a15431c5f16d1785d03416cd845b26d16c5845b06d0c715c593561644e4590360c6d6c56b5615ad345693915a0d831b531451a855158144db85393814e0d05136a144d9852034144d88511390c6d2c4f45513c1584f0540c697c4dc6d13697831a5713215046d6e11b5a84a3601285804a06c11b5984914811b58846c6e11a9984685e11a17031a471145584514e0c656c4315610c5384312d0c654c3ed6e0fa9a83e96e0fa5a83e9660fa5883f0340fa5383194b0e29a83896e0e25a8389660ec5503b1340e25883a0140e2568389560e2058319330df1543185f0d91b43605e0c615c3256e0c95a8341600c9598331480c9588320660c611c0083a0be9342fa4c0be0a405a5b0b49342d24c0b48f42d02901694c2a35a0ae4b82a3580aa0f02a05901657c26a620a28f426a6009e9202695e09a184059570949642525801617c2425807c5b82324c07c0f81f03d0868f41f03c07c0d42024007c0981f01e01616c1d46c074d801d26101615c1bb6006e1b01816606a9301803e0668c0180260600781801d01614c14b620529b814a660529301524c0521a80582f036da80d96a04ad800d9660361b81084c0420f00d86a0361980e0540381300e0240361880582302a5a80c03c02a1a80b04c02a1880581b0189a8062620224a4062400188c006a4001a8c00606a01605c00836012070008330020ac0286e00a1980081b0041b80106600204c0003f 11 11
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 fullMask g_15 ep_15 1653 bds_15 (dagTraceF fullMask rootStock 9 f_15) (cur_15 0) rootStock 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_22 : treeBlockF 704 736 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_23 : treeBlockF 736 768 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_24 : treeBlockF 768 800 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_25 : treeBlockF 800 832 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_26 : treeBlockF 832 864 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_27 : treeBlockF 864 896 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_28 : treeBlockF 896 928 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_29 : treeBlockF 928 960 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_30 : treeBlockF 960 992 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_31 : treeBlockF 992 1024 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_32 : treeBlockF 1024 1056 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_33 : treeBlockF 1056 1088 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_34 : treeBlockF 1088 1120 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_35 : treeBlockF 1120 1152 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_36 : treeBlockF 1152 1184 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_37 : treeBlockF 1184 1216 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_38 : treeBlockF 1216 1248 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_39 : treeBlockF 1248 1280 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_40 : treeBlockF 1280 1312 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_41 : treeBlockF 1312 1344 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_42 : treeBlockF 1344 1376 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_43 : treeBlockF 1376 1408 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_44 : treeBlockF 1408 1440 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_45 : treeBlockF 1440 1472 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_46 : treeBlockF 1472 1504 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_47 : treeBlockF 1504 1536 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_48 : treeBlockF 1536 1568 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_49 : treeBlockF 1568 1600 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_50 : treeBlockF 1600 1632 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_51 : treeBlockF 1632 1653 (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) = true := by decide +kernel
theorem nj_15_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_15_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_15_1 h1 h2)
theorem nj_15_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_1 (fun _ h1 h2 => treeBlockF_at nb_15_2 h1 h2)
theorem nj_15_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_2 (fun _ h1 h2 => treeBlockF_at nb_15_3 h1 h2)
theorem nj_15_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_3 (fun _ h1 h2 => treeBlockF_at nb_15_4 h1 h2)
theorem nj_15_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_4 (fun _ h1 h2 => treeBlockF_at nb_15_5 h1 h2)
theorem nj_15_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_5 (fun _ h1 h2 => treeBlockF_at nb_15_6 h1 h2)
theorem nj_15_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_6 (fun _ h1 h2 => treeBlockF_at nb_15_7 h1 h2)
theorem nj_15_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_7 (fun _ h1 h2 => treeBlockF_at nb_15_8 h1 h2)
theorem nj_15_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_8 (fun _ h1 h2 => treeBlockF_at nb_15_9 h1 h2)
theorem nj_15_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_9 (fun _ h1 h2 => treeBlockF_at nb_15_10 h1 h2)
theorem nj_15_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_10 (fun _ h1 h2 => treeBlockF_at nb_15_11 h1 h2)
theorem nj_15_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_11 (fun _ h1 h2 => treeBlockF_at nb_15_12 h1 h2)
theorem nj_15_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_12 (fun _ h1 h2 => treeBlockF_at nb_15_13 h1 h2)
theorem nj_15_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_13 (fun _ h1 h2 => treeBlockF_at nb_15_14 h1 h2)
theorem nj_15_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_14 (fun _ h1 h2 => treeBlockF_at nb_15_15 h1 h2)
theorem nj_15_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_15 (fun _ h1 h2 => treeBlockF_at nb_15_16 h1 h2)
theorem nj_15_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_16 (fun _ h1 h2 => treeBlockF_at nb_15_17 h1 h2)
theorem nj_15_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_17 (fun _ h1 h2 => treeBlockF_at nb_15_18 h1 h2)
theorem nj_15_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_18 (fun _ h1 h2 => treeBlockF_at nb_15_19 h1 h2)
theorem nj_15_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_19 (fun _ h1 h2 => treeBlockF_at nb_15_20 h1 h2)
theorem nj_15_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_20 (fun _ h1 h2 => treeBlockF_at nb_15_21 h1 h2)
theorem nj_15_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_21 (fun _ h1 h2 => treeBlockF_at nb_15_22 h1 h2)
theorem nj_15_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_22 (fun _ h1 h2 => treeBlockF_at nb_15_23 h1 h2)
theorem nj_15_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_23 (fun _ h1 h2 => treeBlockF_at nb_15_24 h1 h2)
theorem nj_15_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_24 (fun _ h1 h2 => treeBlockF_at nb_15_25 h1 h2)
theorem nj_15_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_25 (fun _ h1 h2 => treeBlockF_at nb_15_26 h1 h2)
theorem nj_15_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_26 (fun _ h1 h2 => treeBlockF_at nb_15_27 h1 h2)
theorem nj_15_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_27 (fun _ h1 h2 => treeBlockF_at nb_15_28 h1 h2)
theorem nj_15_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_28 (fun _ h1 h2 => treeBlockF_at nb_15_29 h1 h2)
theorem nj_15_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_29 (fun _ h1 h2 => treeBlockF_at nb_15_30 h1 h2)
theorem nj_15_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_30 (fun _ h1 h2 => treeBlockF_at nb_15_31 h1 h2)
theorem nj_15_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_31 (fun _ h1 h2 => treeBlockF_at nb_15_32 h1 h2)
theorem nj_15_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_32 (fun _ h1 h2 => treeBlockF_at nb_15_33 h1 h2)
theorem nj_15_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_33 (fun _ h1 h2 => treeBlockF_at nb_15_34 h1 h2)
theorem nj_15_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_34 (fun _ h1 h2 => treeBlockF_at nb_15_35 h1 h2)
theorem nj_15_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_35 (fun _ h1 h2 => treeBlockF_at nb_15_36 h1 h2)
theorem nj_15_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_36 (fun _ h1 h2 => treeBlockF_at nb_15_37 h1 h2)
theorem nj_15_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_37 (fun _ h1 h2 => treeBlockF_at nb_15_38 h1 h2)
theorem nj_15_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_38 (fun _ h1 h2 => treeBlockF_at nb_15_39 h1 h2)
theorem nj_15_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_39 (fun _ h1 h2 => treeBlockF_at nb_15_40 h1 h2)
theorem nj_15_41 : ∀ i, 0 ≤ i → i < 1344 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_40 (fun _ h1 h2 => treeBlockF_at nb_15_41 h1 h2)
theorem nj_15_42 : ∀ i, 0 ≤ i → i < 1376 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_41 (fun _ h1 h2 => treeBlockF_at nb_15_42 h1 h2)
theorem nj_15_43 : ∀ i, 0 ≤ i → i < 1408 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_42 (fun _ h1 h2 => treeBlockF_at nb_15_43 h1 h2)
theorem nj_15_44 : ∀ i, 0 ≤ i → i < 1440 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_43 (fun _ h1 h2 => treeBlockF_at nb_15_44 h1 h2)
theorem nj_15_45 : ∀ i, 0 ≤ i → i < 1472 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_44 (fun _ h1 h2 => treeBlockF_at nb_15_45 h1 h2)
theorem nj_15_46 : ∀ i, 0 ≤ i → i < 1504 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_45 (fun _ h1 h2 => treeBlockF_at nb_15_46 h1 h2)
theorem nj_15_47 : ∀ i, 0 ≤ i → i < 1536 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_46 (fun _ h1 h2 => treeBlockF_at nb_15_47 h1 h2)
theorem nj_15_48 : ∀ i, 0 ≤ i → i < 1568 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_47 (fun _ h1 h2 => treeBlockF_at nb_15_48 h1 h2)
theorem nj_15_49 : ∀ i, 0 ≤ i → i < 1600 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_48 (fun _ h1 h2 => treeBlockF_at nb_15_49 h1 h2)
theorem nj_15_50 : ∀ i, 0 ≤ i → i < 1632 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_49 (fun _ h1 h2 => treeBlockF_at nb_15_50 h1 h2)
theorem nj_15_51 : ∀ i, 0 ≤ i → i < 1653 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := block_join nj_15_50 (fun _ h1 h2 => treeBlockF_at nb_15_51 h1 h2)
theorem nc_15 : ∀ i, 0 ≤ i → i < 1653 → (dagCheckNodeV4 fullMask g_15 ep_15 bds_15 1653 (dagTraceF fullMask rootStock 9 f_15) cur_15) i = true := nj_15_51
theorem lb_15 : LowerBin fullMask rootStock g_15 10 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def wg : List Gate := [⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [4, 3]⟩, ⟨GateOp.and, [1, 3]⟩, ⟨GateOp.and, [0, 4]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.and, [11, 10]⟩, ⟨GateOp.or, [11, 0]⟩, ⟨GateOp.and, [13, 8]⟩, ⟨GateOp.and, [6, 12]⟩, ⟨GateOp.or, [14, 15]⟩]
theorem wfits : Monotone2 ⟨wg, 16⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 16⟩ (List.ofFn x) = Nat.testBit (4007717088 * 2 ^ 32 + 4003514368) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4007717088 * 2 ^ 32 + 4003514368)) (11 - 1) := by
  rw [show canon fullMask (4007717088 * 2 ^ 32 + 4003514368) = g_15 by decide]
  exact lb_15

end PEqualNP.Outside.L_meta_123266

theorem PEqualNP.Outside.L_meta_123266 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717088 * 2 ^ 32 + 4003514368) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717088 * 2 ^ 32 + 4003514368) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_123266.table2_from_lowerBin (4007717088 * 2 ^ 32 + 4003514368) 11 PEqualNP.Outside.L_meta_123266.root_lb PEqualNP.Outside.L_meta_123266.wg 16 rfl PEqualNP.Outside.L_meta_123266.wfits PEqualNP.Outside.L_meta_123266.weval
