import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88269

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

def m_1 : Nat := 0xc0c00000c0c0
def s_1 : List Nat := [0x404000004040, 0xc0000000c0, 0xc0c0]
def g_1 : Nat := 0x40000040c0
def ep_1 : Nat := 0x408000000000000000000000004000000080000000000000000000000000000000000000004000004000
theorem epk_1 : ep_1 = edgePack 0xc0c00000c0c0 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xc0c00000c0c0 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0x4444444400000000
def s_2 : List Nat := [0x404040400000000, 0x44004400000000, 0x444400000000]
def g_2 : Nat := 0x4044400000000
def ep_2 : Nat := 0x440000000000004004000000000000404000000000000000000000000000000000000000000
theorem epk_2 : ep_2 = edgePack 0x4444444400000000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0x4444444400000000 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xf0f000000000000
def s_3 : List Nat := [0x505000000000000, 0x303000000000000, 0xf000000000000]
def g_3 : Nat := 0x107000000000000
def ep_3 : Nat := 0x6000000000000000000000000000001020000000000000104000000000000
theorem epk_3 : ep_3 = edgePack 0xf0f000000000000 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xf0f000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xff0000
def s_4 : List Nat := [0x550000, 0x330000, 0xf0000]
def g_4 : Nat := 0x170000
def ep_4 : Nat := 0x6000000000000001200000000000000140000
theorem epk_4 : ep_4 = edgePack 0xff0000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xff0000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xff000000000000
def s_5 : List Nat := [0x55000000000000, 0x33000000000000, 0xf000000000000]
def g_5 : Nat := 0x17000000000000
def ep_5 : Nat := 0x600000000000000120000000000000014000000000000
theorem epk_5 : ep_5 = edgePack 0xff000000000000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0x4444444444444444
def s_6 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_6 : Nat := 0x4044404044444
def ep_6 : Nat := 0x400400000000440000040400004004000000000000404000404000000000000000000000000000000000000
theorem epk_6 : ep_6 = edgePack 0x4444444444444444 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_6 : KnownBin bds_6 := by
  intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_6 : ∀ b ∈ bds_6, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_6 : ∀ b ∈ bds_6, canon b.1 g_6 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_6, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_6 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_6 : dagCheckRootsV4 m_6 g_6 ep_6 0 bds_6 (dagTraceF m_6 s_6 4 f_6) (cur_6 0) s_6 4 = true := by decide +kernel
theorem nc_6 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_6 g_6 ep_6 bds_6 0 (dagTraceF m_6 s_6 4 f_6) cur_6 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_6 : LowerBin m_6 s_6 g_6 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_6 kn_6 sub_6 gl_6 rc_6 nc_6

def m_7 : Nat := 0xc0c0c0c0c0c0c0c
def s_7 : List Nat := [0x404040404040404, 0xc000c000c000c, 0xc0c00000c0c, 0xc0c0c0c]
def g_7 : Nat := 0x404040404040c
def ep_7 : Nat := 0x400000800000400000000080004000000000008000000000000000000000000000000000004040404040400
theorem epk_7 : ep_7 = edgePack 0xc0c0c0c0c0c0c0c g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xc0c0c0c0c0c0c0c &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_7] at hb
def cc_7_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_7_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_7_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_7 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_7_2 (Nat.sub p 64)) (cc_7_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_7_0 p) (Nat.blt p 32)
def f_7 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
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

def m_8 : Nat := 0xc0c0c0c0c0c0c0c0
def s_8 : List Nat := [0x4040404040404040, 0xc000c000c000c0, 0xc0c00000c0c0, 0xc0c0c0c0]
def g_8 : Nat := 0x40000040c0
def ep_8 : Nat := 0x408000000040000040c00000004000000080000000000000000000000000000000000000004000004000
theorem epk_8 : ep_8 = edgePack 0xc0c0c0c0c0c0c0c0 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_8 : ∀ b ∈ bds_8, 0xc0c0c0c0c0c0c0c0 &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0x5500550055005500
def s_9 : List Nat := [0x1100110011001100, 0x500050005000500, 0x550000005500, 0x55005500]
def g_9 : Nat := 0x1100150015005500
def ep_9 : Nat := 0x400400000000400000040000000000000000000000004000400000011001000100000000000000000000000
theorem epk_9 : ep_9 = edgePack 0x5500550055005500 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_9 : ∀ b ∈ bds_9, 0x5500550055005500 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xcc00cc00cc00cc00
def s_10 : List Nat := [0x4400440044004400, 0xc000c000c000c00, 0xcc000000cc00, 0xcc00cc00]
def g_10 : Nat := 0x40004004400
def ep_10 : Nat := 0x400400000000400000040000000000000000000000004000400000000000000000000000000040004004400
theorem epk_10 : ep_10 = edgePack 0xcc00cc00cc00cc00 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_10 : ∀ b ∈ bds_10, 0xcc00cc00cc00cc00 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xcccc0000cccc
def s_11 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_11 : Nat := 0x444000044cc
def ep_11 : Nat := 0x408800000000000000000000004000000088000004000000000000000000000000000000044400004400
theorem epk_11 : ep_11 = edgePack 0xcccc0000cccc g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_11 : ∀ b ∈ bds_11, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xf0f00000f0f0
def s_12 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_12 : Nat := 0x1050000050f0
def ep_12 : Nat := 0x40a0000000000000000000000040000000a0000000000000000000001000000000000000105000005000
theorem epk_12 : ep_12 = edgePack 0xf0f00000f0f0 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_12 : ∀ b ∈ bds_12, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xf0f00000f0f0000
def s_13 : List Nat := [0x505000005050000, 0x303000003030000, 0xf0000000f0000, 0xf0f0000]
def g_13 : Nat := 0x107000005070000
def ep_13 : Nat := 0x400000000000000000000000006000000020000000000000000000001020000000200000104000005040000
theorem epk_13 : ep_13 = edgePack 0xf0f00000f0f0000 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_13 : ∀ b ∈ bds_13, 0xf0f00000f0f0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0x5555555500000000
def s_14 : List Nat := [0x1111111100000000, 0x505050500000000, 0x55005500000000, 0x555500000000]
def g_14 : Nat := 0x1115155500000000
def ep_14 : Nat := 0x440000000000004004000000000000404000000000011101000000000000000000000000000
theorem epk_14 : ep_14 = edgePack 0x5555555500000000 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_14 : ∀ b ∈ bds_14, 0x5555555500000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xcccccccc00000000
def s_15 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_15 : Nat := 0x4044400000000
def ep_15 : Nat := 0x440000000000004004000000000000404000000000000000000000000000004044400000000
theorem epk_15 : ep_15 = edgePack 0xcccccccc00000000 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_15 : ∀ b ∈ bds_15, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xf0f0f0f00000000
def s_16 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_16 : Nat := 0x107050700000000
def ep_16 : Nat := 0x400000000000006000200000000000000000000000001020002000000000104050400000000
theorem epk_16 : ep_16 = edgePack 0xf0f0f0f00000000 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_16 : ∀ b ∈ bds_16, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xff00ff
def s_17 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_17 : Nat := 0x1700ff
def ep_17 : Nat := 0xe80000000000000000000000000006000000000000001200000000000000140000
theorem epk_17 : ep_17 = edgePack 0xff00ff g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_17 : ∀ b ∈ bds_17, 0xff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xff00ff00000000
def s_18 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_18 : Nat := 0x17005700000000
def ep_18 : Nat := 0x40000000000000000000000000000600020000000000120002000000000014005400000000
theorem epk_18 : ep_18 = edgePack 0xff00ff00000000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_18 : ∀ b ∈ bds_18, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xffff0000
def s_19 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_19 : Nat := 0x15170000
def ep_19 : Nat := 0x20000000000000406000000000000101200000000000015140000
theorem epk_19 : ep_19 = edgePack 0xffff0000 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_19 : ∀ b ∈ bds_19, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xffff00000000
def s_20 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_20 : Nat := 0x155700000000
def ep_20 : Nat := 0x4200000000000004020000000000001002000000000000155400000000
theorem epk_20 : ep_20 = edgePack 0xffff00000000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_20 : KnownBin bds_20 := by intro b hb; simp [bds_20] at hb
theorem sub_20 : ∀ b ∈ bds_20, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_20] at hb
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_20] at hb
def cc_20_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_20_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_20_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_20 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_20_2 (Nat.sub p 64)) (cc_20_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_20_0 p) (Nat.blt p 32)
def f_20 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 64 bds_20 (dagTraceF m_20 s_20 5 f_20) (cur_20 0) s_20 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_0 : treeBlockF 0 32 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 64 (dagTraceF m_20 s_20 5 f_20) cur_20) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_20_1 : treeBlockF 32 64 (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 64 (dagTraceF m_20 s_20 5 f_20) cur_20) = true := by decide +kernel
theorem nj_20_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 64 (dagTraceF m_20 s_20 5 f_20) cur_20) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_20_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_20_1 h1 h2)
theorem nc_20 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_20 g_20 ep_20 bds_20 64 (dagTraceF m_20 s_20 5 f_20) cur_20) i = true := nj_20_1
theorem lb_20 : LowerBin m_20 s_20 g_20 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xffff000000000000
def s_21 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_21 : Nat := 0x1117000000000000
def ep_21 : Nat := 0x6000000000000000600000000000011120000000000001114000000000000
theorem epk_21 : ep_21 = edgePack 0xffff000000000000 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_21 : ∀ b ∈ bds_21, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0x5555555555555555
def s_22 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_22 : Nat := 0x1115155515155555
def ep_22 : Nat := 0x400400000000440000040400004004000000000000404000404000011101000101000000000000000000000
theorem epk_22 : ep_22 = edgePack 0x5555555555555555 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 5, g_6)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_22 : ∀ b ∈ bds_22, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 5 f_22) (cur_22 0) s_22 5 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 5 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xcccccccccccccccc
def s_23 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_23 : Nat := 0x40444040444cc
def ep_23 : Nat := 0x400408800000440000040c80004004000000088000404000404000000000000000000000004044404044400
theorem epk_23 : ep_23 = edgePack 0xcccccccccccccccc g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 6, g_7), (m_6, s_6, 5, g_6), (m_10, s_10, 5, g_10), (m_11, s_11, 5, g_11), (m_0, s_0, 4, g_0), (m_15, s_15, 5, g_15), (m_8, s_8, 5, g_8), (m_2, s_2, 4, g_2), (m_1, s_1, 4, g_1)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_7
  · exact lb_6
  · exact lb_10
  · exact lb_11
  · exact lb_0
  · exact lb_15
  · exact lb_8
  · exact lb_2
  · exact lb_1
theorem sub_23 : ∀ b ∈ bds_23, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_23_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xd201d181d180c29ec280c280c280be09bd02bd00b80a92cb92018c8b8c80850f840283028281741d5f2a5e025d025d00501a500050004f02411c15d700aa0001 0x1f03400a1202145e0231482035e078d4808b4e022d0803a3d00e8d41d15e006568019560705480694e0025280094601a5080393600e4d40292e00e4a80392600a4881a03d0580d40382e00e0880501d00a0641901500a0441a24800a90002a3c0648e003a3400a8c01813800e4d0058100024f00281800a9300524800e91002a400588e002a3000e530151400160c00302c00317c2a45e01f16c00c5702314c08c520a4d7c07b5b01ed5c25353022d3c00b4b002d1c08b4300e97c03a5e00e96c01a5a00e95c01a5600e94c2225200e93c03a4e00292c00a4a00291c00a4600e90c06a4200e8fc02a3e00e8ec1b23a00e8dc03a3600e8cc02a3200e57c0395b00e55c0395300e53c0094b00251c0394300e4fc0393b00e4dc0393300e4bc0392e00e4b40785f01616c0785701614c0884f00212c0084701610c1703f0160ec140370160cc0382f00e0b80202d00e07c0381e00e06c0381900e04c0381201604400844038510059280484900885c0021500284c0201100502c00a0a00282401608003b4402297000a54034510039340164a0101240221700085400a1300704400a0b0058280240900282000e4f00281800e8d00281000a4a007c5e01f14807b5e01ed4806b4e01ad0807a5a01e95805a3e0168f40795e01e5480393d00e4d40e1290344840185a0061580584d0161140c03e0160f40282e0160a4028220160840282000c0780581d01ad3c07b4e01ad2c06b4701ad0c06b4201e93c07a4b01e91c07a4301a8fc06a3b01a8dc06a3300e53c0794b00e51c0794300e4fc0693b0024dc0693300e4bc0892b00e49c0892301613c0584b01611c058430160fc0583b0020dc038330160bc0582b01609c0582301607c0381b00e05c0581301a530009440024f00581801f17807c5201ed7801b5a006d5807b5201ad3800b4a002d1806b4201e96807a560168f805a3d00a4f40513900a4d4091310204a40712100a0f40383900a0d4038310160a40582100a0f00282c01f17807c5201e5780195a0065580795201a5380094a0025180694200a4f80513a0104d80293200e4b80592d01e17805852022138058420160e80303600e0a80382900e0980582100e0580381500317c07c5e01f16c00c5701f14c07c5201ed7c07b5b01ed5c07b53022d3c00b4b002d1c08b4300e97c07a5e01e96c03a5701e94c07a5200e93c00a4b00291c08a4300e8fc1123b00e8dc0f23301657c0795e01656c0595701654c0595201653c0894e00252c0094701650c059420164fc0593b0164e80593702c4d8059330164bc0592d00e4ac0392a00e49c039260164940585f01e1780585b00616805857006158058530161480584f01a1380584d0281300084b0021280084700211805845002110058430161080583f00a0f80583b0160e8058370180d80583300a0c80582f0080b80582d00e07c0381e00e07400b4f944d3a4f34b002d1e4a343914d0a4424f90492e3724789090e1f23f0028ec00a378748ce1714f84c52e0d1477f450de313f0024ec009377104cdc012f67c4ad9812765048d8504f5f412d660474dc10d2a03f0020ec008374a00cd1c02f42c0aca30271f808c2f01f0ac06c1301700404c0001f 16 65535 7 127 11 2047 22 4194303
def cc_23_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd880d703d18bd082cf03ce02cd81cc03cc00cc00ca83c982c980c901ba1e91d17bac68a652ac2a511f161c061b811b801905140a1381110500a1008000010000 0xa307c2400a0c01d263f24005298145201ca20294005278f44d02c1c058300b0400a0f0141638350050780a0b01c220282c05078e11402d1a0283c052780e0f0140a0293c050300a0f1da2f3a452726bcdcd4835a706b420f4b41e9582d1f05a3d6c27c0e4f41c9ab513268252cc4840c2d018560507c0e0f4141e03835050640a0b990168282c6204a0a0882c0f0581d018bff51783e2d80c57118a7f114bd9af87b5b0f6afdcd4c45a780b4b0168e22d0c1d2f87a5b074afd894c1d2780a4b0148e2290c1d1ff523b0746fd08cf98aff015e0f2b6065683cab81956dc2a7a854844a78694e012960252804a380946112861a50b489f8293ecc277744eae09bd11369a2660a4c82c978592e0b25a1e17e582f0585b0f0ae1614e28290884f1109c0212c04238584311085080fc2c1dc003a7806ec00d82c198382b07054160a41c13838260b046160841c0b838160702a02d3c25a704b4b0168e12d0c25a102a4f054960a91c152182a3f01476028dc15198394f0729c0e52c1ca383943092840e4fc049d80937072660a4bc149582927052461213c24258484709086160fc041d808370b0660a0bc141582827050460e07c1c0d83817070261f1783e2907b5e036b406d583da906b4e0169402d1835a107a5e0f4b41e9583d2908a4e0149402918452103a3e0747a0e4f4149c83935052620e4b41c9483925072420a0f42c1c828350b062160b42c14858250b0420e0781c0900b4f0f69c1ed2c05a387b430f6841e93c3d2587a470f486228fc051d80a37114660e53c1ca583947072860e4fc049d80937072660e4bc1c9583927072461613c2c25858470b086160fc041d808370b066160bc2c15858270b0460e07c1c0f0381b0702e0e04c1c0900c5f0f8bc1f16c062b87c530f8a41ed7c3dad87b570f6a622d3c05a580b47116860e97c1d2f03a5b074ae0e94c3d2903a4f014960291c1d2183a3f074760e8dc1d198595f0b2b61655c2ca98594f012960251c2ca18593f0b276164dc2c998392f0725c164b41c9383925072460e4881c2f8785e070b6061681c2b81856070a60e1481c278684e0109602128042380846070860e1081c1f8283e0707ab80f01c1d8383a0706eb40d81c1aac034070660a0c81c13838260704a0e07c2c0f0381d0f8bc031741d2f01a5a034ac1e948052700a4a0148c02908151f2123a0746c0a8c81c970392d0705c1e0b41c0f0381907024160441d2e04a58074a870941011c02a300502006560f89c02930052409c0800d34242603c4900a900151e28238074680a8c02c1c26034072680ed4005a406b4003260060c03e2f07c590f8a423144462807b59486a20e9741d2a8395e072ba1a53804a5009460d2840a4f8e09d2313605264064b81c9503926032441e1743c2a8382e070520e0882c108781d030321e0540c0881944 16 65535 7 127 11 2047 19 524287
def cc_23_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa1148c22cd1608b0458228312189044061850a1840b471a00cc26412e9d702879401a0010006ca36010d48024001748b040a8002 0x17c0b0040e6545ec88a5885780cad01956c22a41a53804a5009460d284104daa09a8912ec025b78058c80a8294ca82713c4c02c2403844620680a0a00d245602401278f84b0049e00944b68bd6914ac9af01b5a036ad60d4835a700b4a0168c1ad0ab92f55252014940291aa11f0523d0527a164e4149a85931a6253484841c1e828390706a0a0c61816bd02501289404f0149e00818054993c91044ae0095488278144b2700a0581c0b8bc171743daf07b520d6921ad05c92687a450729a1e5283ca303945980ba061680c2b078550709a061280c2303845030880a0b814110581e0b03a120f01416028200f69c1ed0a48974812203094061182417028220b03c160743e2f07c52032b406558149f029320b25c164b43c2f0585d0d09c161082c1e8583a9406c160d6381a0382a0704d180582c0a80924884700e8d014a64314405278144e01c9a0293006068160703e2f07c520f6bc1ed480cad019560527c0a4c82c970592d0f0bc161483427058420606c160d41c15038268202c16055f11a00924 13 8191 5 31 11 2047 19 524287
def cc_23_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xc3a14e721d03f097d02f805e41b8096614ba25485a58749049004b8d1681270c4c04980128113241a183008581060a0c001010200030206000018000 0xc5f04c5e04c5b00c5704c5304c5202b5f04b5e02b5b02b5702b5302b5202b4f00b4b00b4702b4304a5f04a5b04a5704a53a124f00a4b00a479d24302a3f02a3b02a3702a330495f0495e0495b0495704953049520594f0094b00947059430293f0293d0293b0293a029370293605935851340592f0592b05927059230285f0485e0285b0185a028570185602853028520284f0684e0084b0084a008470084602843028420283f0283e0283d0282f7f02e0282b0282a028270382602823028220281f0581e0281d07c5e00c5d0795e0195a01956079520094e0094a00946009420293e6513a5b136029320592e0592d0785e078520084a008460783a3b0360382a058290382605821038160381500c5e00c5d07a5908a5108a4a08a460795e0195a01956079520694e0894a08946069420293e6413a5a136029320592e0592d0785e078520684e068420783a3a0360382a05829038260582103816038155915c0495804954611500293c571343905c05850078380193c028280283c560340282c0294c551440293c7a138791340293007848058387803408d607126c01a6405a3c0192c059280192407920058186f01402a4c532440292c05928029240512034044058186701402a4c522440895c009540512c02928059240292033044058184e014079686d160019540592c4c06c0385c058500195c018500095407c5e6d45d07b5e07b5200b4d06b4900b4506b415924d02a497224502a4107959711510194d0594901945059410785d078550384d0184903845018410581905811008186d26c07a6405a3c0793c0192c6f014009540081c07c5e07c520795e6d15d0694e0094a00946069420293e6113a6c136029320792e0792d05829058216b0160781568148029400413432044058380383450134008186824c542443f13c0292c670146315c01954633503e234009245f024 15 32767 7 127 11 2047 20 1048575
def cc_23_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x8801fc97f01f817d05f407b09ec07b01e817809d437501d017305c817201b066c01b006a09a8064199005c20b6f2d00b402d00b402130021 0x2a4ca024494144059289f1240682c028289e024028209c03400b440283899034962409713c9513402828820248401c920148c1308b13004b589035000b488f3408a1208e03c8c2408b2308a2348914c009448302c8101c0281004b4e04b420194a019460292e0292d870198101100b4f04b4e04b4b00b4704b4304b4204a4f04a4e04a4b04a4704a4304a429b23f00a3b00a379a2330494f0494b04947049439813f0093b00937941339312f9112b8d127881230284f0284b0184a0284701846028430283f0083b00837028330282f8602e0282d0281f8001e0281b02817028130281204b4e04b4204a4e04a428412e831220184a018468202e810220281e0281d04c5e04c5204b5e02b5202a3e02a320495e0195a01956049520694e0094a00946069420293e0293a02936029320292e0292d0485e048520283d0283a02836058358003405829058210381d058190381505811 14 16383 6 63 11 2047 20 1048575
def cc_23_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xf803e617c80f900f005a0833816583c0177c0aec1dc82b8036a0ed405a80b501680658f4b009405142a240c3826a3ace0d78485540902041c0408001 0x9445f22801a53001288059340140a002511768a00694c64a2f31d1498c4bcc22526092730090970474ab2365f8af006568032acbd152034a72f05340d2980094a004a32e851401288069420149f0164e80b26c02932028971804b47e05a150250140e80e0640502a038110049217c090be260008300141000e9317048002a3001ca601452007288059400141e00a0c00b030b701401c9e016061646a00393c02c0c00e5100b030058185922800a0d00b0300581c5aa2f2d1149666bcb1352035a701ad096047c03a3d01d1aabc8c8032b40195602c9f00e4f4072780393502c9900a4b80525a0485a0242b00a0f80507a3402e070112b80680b032058185680b0160440147002938029a600ed200768805b405392600e4f156260aa04c02c2000a080050500393c02c0c013178098a404b5e025a901ad380d68404a5e0252900e8f40746a0195a00cab00a5340528aa813e0149ea9c4b80525a0485a0242b00a0f80507a3302e0681100a0780b032028120140880a0400148006a3001420002d600d6a000b4c005a4002d100568002a4852922016080018bf0a45e0262d80315e088a6fe4527e9afbecd78096b601b5a025ab806d59f26a6f1352781a781ad380169600b4a005a3802d19de68606b420252f80a96c0f4b404a5703d2b00a94dda49e00a4b0052380a90c0b47e05a3e02d1eba057c092b604957700a9b6c53c01296009476b8a1b584fc0727ad413b2e89cb444dc0726acb1335c89880a4bd6c256ac1295489380a48d4c2420785f0242d812168090ae0485602c29a9013c010960084702c2180a0fc0507c0283d0141780a0b80b056058290141180a0880b042850201e00f8c00780b0361401702c0982c04932048981340342e00215007098028485102200a1012a26895134 15 32767 7 127 11 2047 21 2097151
def cc_23_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xca38cb0954da634866ac49754e459b3035a68e910a11420750e090c20038868885100200400800880c410802 0x94c03a400584002a300293006b5c00b5403b4cdf348de34403b4002a48dd2440393cc113005848dc04498020970309603001b58d935003b40009309502000c5806c5003a4cc0240da14c06948d814406940940300924c02a3c05a34d514803944b01389303005828028243601cce124d524c60240039443d13491030b70140394cd0140900300394ccf1408f03004c68d346000c58d24500534c1624c0393ccd130aa04c8d0208c0308b030d0350cf340ce13c8a0208902060248cd244af238cc15c009540394c0593802930880303502c0281c058100094cca14400b40c525001958be1500694cc8144c5450c423401924c3024009440092400b4c06b40 11 2047 4 15 11 2047 20 1048575
def cc_23_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xd8a7408ce0ac5dad1280d9d0e7019b06195840a10083054f04d19244460cf493b08e813808d8229348871e107801d0464415104440140001 0xc5e0062e812d78036b404b5900dac006d58096a4fa3517a9a801ad3a0669501346035a1006968034ac04a4a801230168f80947a04959738a880e4f4c82720393563898ad04a4092420185a00c2b01e129fe08c0283e0141e80a0b80b05202822024108120807403c07812025b43d0d80036a807a5402d1e0121500507804820034a6002510098bcf445d025af012d480169a06b49005a281ad04034b401a5603d230129140729afc14901ca2984505662520492100c2d0061580908c04845014170160a40504404821024100e40780f02405b4c00d2600a13009060fa5607a2360131900f6c805b4c00d260068f00b46804864014260120c003050028240052c002910090600584001520012d29ee68c00a4a005230068f40f46ab213902498bcc4a57c2420784a7b02300a0f80b07202832024188120c003054048261c00f01e048014a80483079a28013178098b204c527c228bd5140096ba01b5a00dab012d54094bcf425d035270029280148c06a4200d1f0068f40947404a3603d1a8168d00346404959730a8ac44e4092620392d7909480e4957a2420785d00c2d006158090aa0283e02c1c80a0c80906204830014168060a803052048260141280a090030423701e03c09002d600d6a000b44529223b81113604006c5c0062a0029313406006a400051800a4c0016b006b50005a6002d200168805b4002c243b81100504006a4c00522006570074a0058500152000a500076b8ec358759aa00ed40054b0ea25401c9e3184c009240058587482a0120800f02003a4c629200128c1ca298be1400241801e08009480039340242001e081ca8a003b50005a401ad000326005a3000c983104800b060c31300141800a08003020e756000e3439918007498c224002518390530c2290e31445e8a000a4f1c42680483003c10016061c202806a4c 14 16383 6 63 11 2047 21 2097151
def cc_23_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xaf80ab88835183007f087f007f007b087a817a8077867780730973006e895f1f5e815e804ea0265114a314011400120410830f03071006020600040402040004 0xad223c68806a5c0052a01a9300149000a440052000317c098bc04c5b0062b81314c098a402b5f015ad80ad68056ae04b56015a980ad3c0169600b47015a180a97c094bc02a5b00d2d00a95c034ac02a530152900a93c0d49c00a4b0052500291c0148c02a430152100a8fc0547c02a3d024af81256c092ae04953928a780252c0128f221430149f80a4ee40272029370149980a4c40525e0292d01495c7c4a40524e039250149180a484090be0485e0242d81215c090a6048528e82780212c0108e058430141d80a0e80b072028370141b00a0cc05062028270141343c0948403e0581b0b80b81604c0b2911b1440342e0021500d09800848004220021000b291191440342e00215007098058488c02200e1000d07802a4c8b12201a0b00b0511502402c100164a226248a70448701e00e0d00a0580382801c12016080054611114c02ca0010130070900384402c204340b00704804c5e02629012d78036b401b56025a901ad380169400b46035a100a968094ac05a3e0151e80e4f40a2720393504898a9c4a4052420485a0242b00a0f80507a0282e02c1480a08805042028200180f0160480124807c5e03e2901ed780f6a407a5e03d290029280148d0e23a8691b01e578032b40195603ca901a5380129400946034a100a4f80a27404136014990164b80b25a0583d02c1a8160a40b0420381d0140c80e0540502200c5f03e2f01316c018ae07c5303e29012d7c0f6bc02b5b025ab80ad4c0f6a51a34f005a5802d1c0568607a5f0252d81295c0f4a71724f0052580291e2848602a3f8911dc408dc054660595f024ad812568092ae0495602ca981653c012960094702ca180a4fc0527c0593d02c9b8164d4052660293202c979004b80b2560592702c918164880b0be0785e0242d806168090ae0185602c298161480b09e0684e004258021280108e0084602c218161080b06f0f03602c1a8160be1805c0582b01c1501609c0704c0582302c1100a07c0503c0281d0262f003174096bc01b5a00dab012d480169c00b4a005a3002d08034b401a56005250029180b47c04a3d01c9e9944e40726ac91315a894812484030b401856004250021180507c0283d014170160a40504404821024100ec0780f02401a4c005a8006d000727908130035200168c00b06006a400151800a4c001ad801b687c1b001ad70016b000b54035a801ad321269107344035a000a9220c4880584882822012080034b000a5000e2c00314007299021407b9280169000d460058407b12800a9000d46002940 16 65535 7 127 11 2047 21 2097151
def cc_23_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xfd82fd80fa86e2b0e201e200d51aabd3aa8299a29686960194839088908090018f818f808f017f2057cf489e224d220022001e081e001d811a861a0110140020 0x1402409f9184f88d27a298009442401600a0700b02000b4f03da7006d2c0168e07b4303da101e93c0349601a4703d21d308fc0147600a37a591981e53c032960194703ca1d244fc0127600937a4099d1c4be8a257411279e09181613c030960184a00c238061180b0860583f0041d8020dc0b0660482f024170060ac0b04e0582302c1101607c8e03c0581b02c0b81604c0b0240181803e2f01f1480f4bc07a52005250029180f2bc0195a00cab01e5480d29c0094a004a301a5080527d3a13a9c89b00a4c80b25c0592d02c148160840703a0181901c0a806044018be07c5e00e2d80315c0f8a607c52025af806d6c036ae04b53b19a7802d2c0168e04b4303d2f80696c034ae07a53b012780292c0148f5e2430251fd6c8eeae46e04a3302caf816574032b60195a00cab8065580b2aa0594f004a580251c0b2860493f0249f0164ec0b26e04933024990164bc8a25c0592b02c9381648c0b2440585f03c2f0161740b09e0684e004258021280108e0084602c218161080907e0283e02c1ed500f00b0760583a02c1bd380d80b06b3b0340241980a0c80b05f3802e02c1580e0a80b04e0382602c118160880303e0181e00c0e802d300308006c5e0362e802d78016b206b52005a881ad400169c00b4d005a6002d240168a05b42005a0cc093405493362450152080e5341129203945044a081a4f40126a0785d03c2a8021340309200845004208020e40b0620881e03c094c0d70096b004b54035a800a8e25c468008480151c4b48d00127002b48961a201a9300549133244015200160a2640480283800da44b4092608bc01c5a00e2b4bd148016bc06b52005a6802d240168a00b419712f4b09480d49c06a4d0051f0028c80729a0894901ca28225040d27a00935044968224940109a008490042280a1063c05aa50250440f022048018be00c5e0062d80315c018a606c52035afcd4d780d6b601b5a035ab806d580d6a606b52005a7802d380b69b3425f03d2d81e95e624a600a4f0052580291c0148606a3f0351e81a8ec0547206a379591a81a8cc054620895f03cad81e55c112a60094f034a680252c0128e00945004a181a4fc0727a0693b0449c81a4dc0726a06933034988224bc11256089270449181e17c0b0b60785702c2980212c01094008490042380211801086058410041b8020d80106b1d02f02c15a9009c0b0460881f0440f01606c1102e05813044090031780d8a407b5e00dad006d580f6a400b4e005a5002d180168407a5a03d2b0029380148405a3e02d1e80e4f41127203935044988224a4112420283d0041c8020d4010620582902c108220780b02400c5f0062f00316c018ae00c530362901ed7c0f6b607b5703da9802d3c0169600b47005a181e97c0f4b607a5703d2980293c0149600a47005218228fc1147608a370451981657c0b2b60595702ca980253c0b29a0094b004a500251c0128c0094502c9f8164ec0b26e0593302c978224b80b2560592702c918164880b0be0785e02c2d8061680b0ae0185602c298161480109e0084e02c268160fc0507c0583b02c1d0160de5206c05833014190160bc1105c0582b01c1501609c0704c0582302c1100207c0103c0081d015a449cd100d4b800a5401d2600a9224c48802a400341400a4f00d2712413401498016062460280292c0262f013148096bc02b52035a700ad080547a03a3500cad0065580526d211350149700a4b4090bc048520141b29c0d40b032058110262f013148094bc04a52005250029180547c02a32024af006568032ac04952034a70025280128c069420149f00a4e80526c029320149700a4b4090bc048520141d00a0d88805a180250280e80e0643202a03811 16 65535 7 127 11 2047 21 2097151
def cc_23_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x921a44190061c986061418405e8a7a01e8050a93434911183460104512bc480100840010003820e002c30b0024208041c107000070000000 0xaa8265201100d05805828af8120160828c0680293c024a60164a2ba2480284ca88224e80b00b0515c02402c1000e0d28404802a3000e34569182b229805940ac02600e12007088058400141e53c0d00169e04b4e00da5802d1c0968604b420152780692c0348e02a430151f8028ec0146e02a33024a780652c0328e04943ab09f8024ec0126f551330149780a4ac0524e029230242780612c0308e0484302c1f8020ec0106e058330141780a0ac0504e0182302c0f81606c0b02e058130051c0160e29a06950234034a60025100b2680393c02c0c518050036b005a30a80905080f00b06004c5e02629012d78036b401b56025a901ad380169400b46035a1012978034b401a560252954c9380149400a46025210168f80947a0393d9d09c80e4d6a42620492da8894d3c494092420185a00c2b00a0f80507a018390141a8120c80306201830014170120b4090580582902c1280a08809042048202500f016048030714d03402c1c5280d00b050048242480e0060628c029401309f898006d62886a000b48a19a04f84828407801830 14 16383 6 63 11 2047 21 2097151
def cc_23_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xf29eca51b52aa02a892e742a6028600060005f02482e4702470047004700420a420041023f833e823e803e803d03370c0ad90a010981058805010500000a0000 0x7178038a401a5a00d2b0128f8094640195e00cad006558032a40694e004a50025180d2840293e0249d0124d8052640192e00c96806178030a40483a0241b0160a40b0420381d02c0c80e0540b02200c5f00e2f00716c018ae01c5300e29006d7c036b601b5700da9812d3c0169600b47025a180697c034b601a5700d29e0c93c0149600a47c01218128fc0947604a370251980657c032bc0595d00cab806554032a60195202ca780252c0128e059430249f8124ec09274049370249b0124cc0b25e0592b02c9381648c030ae0185600c2a80613c0d09c0184dbf82600212c010940084700423006114010880184300c210060fc0507c0183b00c1d0060dc0906c0183300c190060befc05c0182b00c1500609c0704c0182300c1100607c0b03c0181d005a7802d380369601b4700da1802d080349e01a4b00d2380690c0947e04a3b0251b8128cc0329e0194b00ca380650c0d27e0693b0349b81a4cc0925e0492b0249381248c0309e0184b00c2380610c0d07e0083b0341b8160cc0905e0482b0241381208c0f03e0581b03c0b81604c0369e01b4b00da3806d0c0149e01a4e00d2580291c0348601a420051f8128ec0146e04a3300ca780652c0328e019430249f8124ec0926e04933b90978024ac0124f6e12300c2780612c0308e018430241f8120ec0906e0483303c178020ac0104e0582303c0f81606c0f02e05813005a7806d380369600b4700da1806d080349e01a4b00d2380690c0547e00a3b0051b80a8cc0329e0194b00ca380650ee227e0093b0049bdb44cc0525e0292b0149380a48c0309e0184e00c2580611c030860184203c1f8020ec0106e058330141780a0ac05054028270141300a08c0f03e0581b03c0b81604c0369e01b4b00da3806d0c0149e01a4e00d2580291c0348601a420051f80e8ec0146e03a3300ca780652c0328e0194301c9f80e4ec0726e03933024978024ac0124e0492300c2780612c0308e0184301c1f80e0ec0706e0383303c178020ac0104e058230240f81206c0902e0481300e2f007148034bc01a5a00d2b00694ae049c00a4a005235b09080947c04a3a0251b0128c8032bc0195a00cab0065480d29c0094a004a301a5080527c0493a0249b00a4c80325c0192d00c2f006148090740483603c168160a40f04a0582103c0e80e0640f02a0381102c0c5d80500169e01b4e00da5802d1c0368601b4200d2780692c0348e01a430251f8028ec0146e04a3300ca780652c0328e01943bb89f8024ec0126f75133024978124ac0924e0492300c27806138030960184700c218061080f07e0083b0041b8160cc0905e0482b0241501209c0904c0482303c0f81606c0f02e05813005a6002500018d806c60b99b6006da0036c803b60b91365c4980072d97016002c0c5a80500124805818b480a002d30012996a250b48a801a140018d806c60b71b65b4d80074d96c260b58b60065a0032c80696002c0c5a0050038be01c5e00e2e802d7c036bc00b5d005ae006d6c036b200b57005aa806d4c036a406b51be1a8002d3c0369c01b4b005a3806d0c0368401a5f00d2f012976f64b801a5b00d2c80695c034aa01a5300d2900a946f44a001a4f00d2580691c0348604a3f0051d8028dc094660195f00caf00e576f22b80195b00cac80655c032aa0195300ca95e0546e82a00194f00ca580651c032876f13f0049d8024dece2660492f0249581249c092460185f00c2f01e1740309e0184e00c25806124030860184202c2081e0fc010760083702c198120bc090560482a02413812098090460781f02c0d81e05c0b0274d0240051c016522ca2880684c02c245901100b0800283ca981a5280900b291621440342e0021500709805848b082200e102ac07949034 16 65535 7 127 11 2047 21 2097151
def cc_23_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xfb16f885e821e800e781d89eb34b9e2a901c831a57d7578057015406540053814f884f804d844d804d0148894880480145061dcf1d011a06198119011508002a 0x262f003174076bc01b5a00dab012d480169c00b4a005a3002d080747c04a3d0149f00a4f40525c039290149100e4873607a0383901c1a8160c4074a000a48035200068c00324004c5e0262c813148118a208c50025ae812d54074bc03a5d035270029280148c06a4200d1f0128e80946c01a3201cae80e5540527c039390149900e4c40525a0192901492806484090b35a051c40168160a73a04a058210152466d178118a59a35e00dad006d5b106a406b4e005a5002d180d6840523d0151c8108d4054620293d01c9c80a4d4072620392901c90e1c17ab20a40884e0442100e0d80706b1102a5501300e0680702c00c5fcf22f01316c018ae08c530462900ed7c076bc03b5b00dad00ed5c036ac03b53ce1a900ed3c0769c00b4b005a5002d1c0168c03b43035a101297c054b604a570152982293c0149600a470152180e8fc0747d9623d01caf80e56c072ae0395301ca780252c0128e039430149f80a4f80527a0292f0149700e4ac07252029230149100e4870c0be0485b0242bd5c14c1109e0084b0042382210c0707f9903d01c1d80e0e40706e0383501c198160c40505f1002b5481380a08c0703e0381b01c0b80e04c0969e04b4e025a5812d1c0968604b420152780a92c0548e02a430151f80a8ec0146e02a3301ca781252c0728e0494301c9f81a4ec0126e069330149780a4ac0524e029230242781212c0908e048430341f81a0ec0d06e068330141780a0ac0504e028230440f80e06c0702e088130262f013148096bc02b52045a700ad080547c02a3d01d1a80a8c8092bc0195a00cab0125480d29c0094a004a301a5080526c039350149700a4b40507aa70350280e8160643202a058110262f013148092bc0195a00cab0125480d29c0094a004a301a5080527c0293a0149b00a4c80a25c0392a01c93024488090b4048560141f00a0c89c05c100220140f00a074018be04c5e0262d80315c098a604c52015af812d78056b602b57015a980ad480569e08b4e005a5802d1c0568602b4201d2f812978094b603a57025298129480749e00a4b0052382290c0547e02a3d0151d80a8e80546e02a3601d1a80a57c092bc0295b00cad00a55c032ac02953014a900a53c0d29c0294dcb8a600252c0129400947004a300a5140128802943014a100a4fc0527c0293d01497e584b80525a0485f0242d81215c090a60884f0042580211c110860283f0141e80a0ec0506ea6035014199d00bc07056038270781180a07c0503a0281b02c0c80a05f2a02a0281301408806923266b806b5803daa01ad400b0719203400d240031700d8a19035c01dac01ed50076a005838c781a6345700d2b007954034a8006121666b802b50c58ae01e5600f2a8611500241e0160631402801a4401dae01ed60076a988350c381e0160c00b8be05c5e02e2e802d7c0f6bc01b5b005ab81ed4c0f6a400b4f005a681ed2c0d69200b47005a281ed0c0d68204a5f00d2d80695c094a607a4f7d92681292c0549207a4703d2281290c054839123f0051d8028dc094660795f00cad80655c0f2a60794f01ca681e52c0f2920794701ca281e50cd42838e13f0049d8024df182660492fc4895e1849c092460185b00c2d016164030ae0185602c298161440308e0184600c2281e0fc010760083702c198120bc0905c0582b03c1381208c090440781f2580f01606c0f02e0581303c09002d100d0b80085401c260061230808801840034260025100b251821240342e0021500d05801828c08120060800169e00b4e00da5806d1c0368600b4200d2780692c0348e01a430251f8128ec0946e04a3300ca780652c0328e019430349f81a4ec0d26e06933024978124ac0924e0492300c2780612c0308e0184302c1f8160ec0106e05833024178120ac0904e0482302c0f81606c0b02e05813 16 65535 7 127 11 2047 21 2097151
def cc_23_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x87207a997a80790379007900740a6995648a6401608760015f02521a51814e864e014d814d804492420541813e863b863b803b803b012d1c2d002c0228870051 0x18bc00c5d025af012d480d69c04b420252c8229441149408a460151f00e8f40746a02a32024af006568032ac04952034a70225281128c0694201c9b00e4d40525c0292d0241ead00d4c803a05819d280a816044058bc02c5d025af012d480969206b4101d268129280948c03a45da8ae806568032ac0495501ca68065280328c0394500ca200a4b80525ab304d024228160640b0220793c02c0c0160400969c04b42dd0976e4488030940184603c170160880503c0281d0262f013148096bc02b5d035a700ad080547a03a3500cad0065580526dbc1350149700a4b40507a0283a0141b6ec0d7700680581902c08823583664d801a640151e00a533602880192c01494006490092400292cda9b600ed70056a004968d70b0006550052580095400d20006530098bdae45d025af012d480169a06b49005a281ad04094ba04a5501d268069240748a01a41024acecc5440329a0294900ca280a5040525c02922c58268161276408a058410049e6b89b0094c802a3cd80a20124f003258009540049e013178098a402a3e0151901257b5c2ba0694e004a50025180d28404936d689a8124b80925a6101d02c0ceb00540b022531445c09e0164b3520505e024d100a2b851352258059200142600e1103204802a4c01d220164b15a0885e01cd080800a4f34c8bda5452c58af006568032ada4152034a70025280128c069420149f00e4e80726c029320149700e4a80724c02922c502f57414801094008468981d2dc0d8ce05c120222f00f01407401089a201c02c94684490110b800854040224380f00a05800c5fdfa2f01316c018ae08c53df229012d7f7a6bc02b5b025ab80ad4f6e6a408b4f045a7002d2c0168e02b43045a100e97c094b603a57db12980e93c0149600a470452180a8fc0547c03a3d01d1b80e8d40546602a32da0afec4578092b60195a024ab80655b5e2a7ab152044a781a538012960094a004a3802518112860694201c9b80e4d80726a0292f0149700a4b7120be0485b0242bd6c14c1109e0084b0042382210c0507f2003d8901dad80dd5806a028333a81780e0ac0704e11023d500f9740775003605819d380be8c0574002605811 16 65535 7 127 11 2047 21 2097151
def cc_23_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc02dc00db02d50cd500d500d500d206d200d004d000ce04bf1ebf00bf00bd83bd01bd00bd00bb83bb01ac1eac00aa83aa019b1e75cb5fac4ca636ac0e51001c 0x16b80095c0149e7304d0018d806c6001d3677c983bc2d80196800cb201a58005279cb134ee8367701800527806938ed09a00a4c3b2071d8034005ae006573ac0b805850005a6750930054800194c0362f01b174016bc00b59035a9002d440d6a000b4e005a6802d300169200b4501da1002d07a249a02a49ea92280a904112b208951004a68025240328a0094101c9e8024d71a09a05849e98228161040d46805828e801201a9300d4a1cd150e602801a8d0018bc06c52e89af006d68036adcf352005a7002d280168c00b42e712d72c9580149c00a420351f01a8f40729a009450149e8024e40126a00931044948224879407a058396c01a8160c62c052a00210149e7204d00d028068140062f01b1480749a00a45c68af006568032adc7152004a70025280128c009420149f7184e9b026c029320049700e4a80124c00922c102d5a01580109c008429181f27c0c81105c088220340f01a074018be00c5e0062d80315c018a606c52f11aff80d6fb66afd7353005a7802d2c0168e00b4301d2f82296c074ae08a530052780e9340149600a4a005238029180148a03a3f0451d80e8dc114660695fe90af01a56c032b40695700cab01a54c0d2a40094f004a700e5340d27e0293e0349d81a4e80d26fc91360349980a4c80125e0092e00496e3017f000b767057af02980213c010960084700421c880fe28076d70374e8198220bc07056038270441181a07c0d03a0681b02c0c81a05f8a02a0681302c08802d3c0969c04b4b005a3812d0c0968402a4f0152580a91c0548602a3f0051d8028dc054660394f01ca700e52c0728e03943024a100e4fc012760093701c9980a4bc05256029270149181213c0909604847024218160fc010760083702c1980a0bc05056028270141180e07c070360381701c09813178098a404a5e00d2d006958094a406a4e005250029180d48402a3e0151d00a8d805464039390149880e4b4072520392501c90812178090b4048560242902213801094008460442100a0f805074028360141900a0b80505a0381e01c0d00e0580702400b4f025a7012d2c0168e04b43025a100a93c0549602a470152180a8fc0147600a370151981253c0929604947024a18224fc01276009370449980a4bc05256029270149180e13c070960384701c2180e0fc010760083701c1980a0bc05056038290141380a08c050420381f01c0d80e05c0702600c5f0262f01316c018ae04c530262900ad7c056b602b57015a980ad3c0169600b47015a180a97c094bc02a5b00d2d00a95c034ac02a530152900a93c0d49c00a4b0052500291c0148c02a430152100a8fc0547c02a3d01caf80e578072b60395701ca98125480729e0094b004a380e50c052760293a01c9c80a4dc0526c029330149880a49c0524c039250242f81216c090ae048530442780212c0108e088430141f80a0ec0506e028330141780a0b4050560282a02c14f0c0a00504e02826e1012f04090050460282101c0f80e06c0702e038130262f003174096bc04b52005a5002d180547c03a3d01d1a80a8c8092bc0195a00cab0125480129c0094a004a30025080726c039350149700a4b40907ab50353280e8160674c02a05811 16 65535 7 127 11 2047 21 2097151
def cc_23_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c2173527202710260225c085b8158865782578057805780528a5280528051824c8a4c804c804c014c004b814b803d9c3d803d802f9c084f0604058101880003 0x7c5e01f1480395e0065680195600e5480694e0025280094601a5080293e7fc4e8e313600a4c80192e00e4a80592900e4980192201e4840192001e178078520021280084601e0e8e10361bc0b80582901e088058211ac0780781d00317e0c45e00716c08c5900315c08c5382d14808c5182914004b5f006d6c01b57012d4c08b4f002d2c00b47012d0c03a5f00e97401a5b00696801a5700695803a5500e93c00a4b00291c08a4300e8fc04a3e6d88ec03a370128cc04a3200e57c0395e00e5740894f01a5380094b002528009470025180894301a5080493f00a4fa0813b6ac4ea061378104d80493300a4c80192f0064b80192d01e17c0185b00615c0785302213c0084b00211c078430120fc0783b3800dc048331d80bc0382b01e0a40382701e08c0782180807c6a01d01e06c0581980005dfe01501e04c05811002d3001940002d300194000f17803c5d002d7800b5901ad4800b5101ad4000b4e002d3400b4c002d2400b4501ad0800b417b493402a497f091402a4101a8f400a3500e5740395500253401949002514009410024e403931640134058497ec1140584101a0f40083500317006c507b4d7003b58012d5003b5000a8e1eb234002d1006a5c00295003a4c006921f824400690000b4c00250000c6c01b181f636c006da001b6400ed800396c7d4581f406c7cc18002a387a88d002b487a4d1006a5c00295003a4c00a921f124400a901f00287bc09001b487a8091ed45e00716801c567b114800b5e01ad4800b4d002d2400b45002d05eb25e7a494803a4e00e93400a3e0028c80094d0025240094500a5040392d00e495e804d016124de0450161052702d37409400c5e01b1499035e006d6801b56798d4800b4e002d2800b46002d09e523d00a8e4de23500a8c40093d0024e40093500e4c58f05e5881480084e0021080383e00e0f51902a3700980381a00e05800c5f00317800c5b00315c00c5301b14803b5f7e8d7803b5b006d6803b57006d5803b5300ed4800b4f002d3803b4d7e497df725b7c895dee25300293c06a4d00292c00a4700291400a4300e8fc03a3d00e8ec02a3900e8dde723500e8cc02a3100e57c0395b00e55c0395300252c0094a002524009470025180094300e504009370024d80093500e4bc0392b00e49c0392363817d8305b5bc15d6005300213c0684d00212c008470021140084300e0fc0383d00e0ec0583900e0dde403500e0cc038314940bd1702b36c09ca102300e07c0381b00e05c03813744570049580125500695000291006b5c002d500294c7385100193c01a4e1e11340064c00293c7344d000924 16 65535 7 127 11 2047 22 4194303
def cc_23_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xe7cf6a53736399b00c550e2a02f44352cf9fd34aaaa383af3526e96320a964589d2a439616f5c9a3a3a261157888043e0c1d040cc3866001242088102c300e10000e0000 0xc5e01314804a5e00696801a5601294800a4e00292800a4600290800a3e00a8e800a360028c80893900a4c40392d0224a4039250224840485a0121580084e0021080283e00a0c80282e00a0b40881e02204800c5f00317800c5b00315c00c5301314802b5f00ad6c02b5700ad4c00b4f00ad3400b4b002d2800b47002d1800b4500a97c04a5e00a96c01a5a00a95c01a5600a94c02a5200293c00a4e00a93400a3f0028f800a3d01257c0495b01255c0495300253c0094b00251c0094300a4fc0293b0224e40293700a4cc0293100a4bc0292d00a4ac0892900a49c0392500a48c0292101217c0485b01215c0485300213c0084b00211c0084300a0fc0283b00a0dc0283300a0bc0282d00a0ac0582900a09e1e02500a08c0282102207c0881b02205c0881300717803c5d006d7800b5d002d3400b49002d1400b4100e93402a4901291402a410065680195900655803951006518019450024e80093600e4b80492200e1340584901e1140384100e0640781100717404c5900715404c51002d7406b59002d5406b51012d3804b4200e97803a5d01293804a420228f804a3200e5780195d006570029590065540295200a5440292e00e4b40392500a48a1b05d016164eb0550161440482d3a809407c5e00716801c5601f14807b5e01ed4800b4d01ad2400b4501ad061924d00a924eb24500a9040394e0065340194c00e524019450165080394101e1780785200e1380384d0220f80783201e0a8e902600e0680381900e0580581100f17e1445e00f17400b5f870d7801b5b002d5c08b53022d4800b4f002d3403b4b01ad2400b47002d1403b4300ed0404a5f00696c01a5701294c03a4f00e93403a4b00a92403a4786891403a4300a90408a3f0028ec00a370128cc0195b0065680395900655c0195600e54c0395100651c019460065140393f0024ec0093700e4cc0392f00e4b80392b00e49c039230124880785f00616c0185701e14c0384f00e1340384b016124038478601140384300e1040883f0020ec0083701e0cc0482f01e0ace802701208c0381f00e06c0381900e05c0381301e04404b4f012d2c04b47012d0c03a4f02292c03a4701a90c03a3f0128ec03a370128cc01947022518019450064fc0193b0064dc019330064bc0892e0064b40684f01e12c0784701a10c0483f0120ec048370120cc0782f00e0ac0382701e08c0181f00606c0181700604c00b4f002d3801b4b006d1c01b43002d0801a4f00692c01a4700690c04a3f0128ec04a370128cc0194f00652c0194700650c0393f01a4ec0093701a4cc0392f0124ac0392701248c0184f00612c0184700610c0683f01a0ec0683701a0cc0482f0120ac0482701208c0781f00e06c0381701e04c01c5e00716401c5202314408c5000e97401a5a00695801a5500e8f804a320065780395d01a5380094a0025180694200a4f80493a0124d8029320064b80192d00e0a40782101e0740581901e0540581100317c01c5e00716c01c5900315c01c5300714808c5185914001b5f006d6c01b57006d4c04b4f002d2c00b47012d0c01a5f00697803a5d00695c01a5500694c01a5200e93c00a4b00291c08a4300e8fc04a3b00e8dc04a3300655c019560065540194f01a5380194d8545300094b0025280094700251801945002510019430065080193f00a4f80193b0064e8019370124d8019330064c80192f8504b80192d00617c0185b00615c0185301e13c0084b00211c078430120fc0483b0120dc0483301e0bc0382b00e09c0782300607c0181d00606c0581900605c0781500604c01811002d3c00b4e006d2c01b47006d0c00b4200693c01a4b00691c01a430128fc04a3b0128dc04a3300653c0194b0065240194700650c0394100e4fc0093b00e4dc0393300e4bc0392b00e49c0392300613c0184b00611c0184301a0fc0683b01a0dc068330120bc0482b01209c0482300e07c0381b00e05c03813006d3c01b4b006d1c01b4300293c01a4e00692c00a4700690c01a420028fc04a3b0028dc04a3300653c0194b00651c0194300e4fc0393b00e4dc0393300e4bc0092b00249c0392300613c0184b00611c018430120fc0483b0120dc0483301e0bc0082b00209c0782300e07c0381b00e05c03813002d3c01b4e006d2c00b47006d0c01b4200693c01a4b00691c01a4300a8fc00a3b0028dc02a3300653c0194e00652c0194700650c0194200e4fc0093b0024dc0393300a4bc0292b00a49c0292300613c0184b00611c0184301e0fc0083b0020dc0783300a0bc0282b00a09c0282300e07c0381b00e05c03813006d3c01b4b006d1c01b4300293c07a4b00291c07a430028fc01a3e0068ec00a370068cc01a3201253c0494b01251c049430064fc0193b0064dc019330124bc0092b00249c0492300e13c0384b00e11c038430060fc0183b0060dc0183300e0bc0082b00209c0382300e07c0381b00e05c03813002d3c01b4e006d2c00b47006d0c01b4200693c01a4b00691c01a430128fc00a3b0028dc04a3300653c0194e00652c0194700650c0194200e4fc0093b0024dc0393300e4bc0392b00e49c0392300613c0184b00611c018430160fc0083b0020dc058330120bc0482b01209c0482300e07c0381b00e05c0381300717c01c5e00717400b5f006d7800b5d002d7001b5b006d6400b57002d5401b53006d4806b51848d4000b4f006d3801b4b002d1c01b43006d0801a5f00697804a5d84497001a5b00696401a5700695401a5300694802a5184094001a4f00692c01a4700690c04a3f0028ec00a370128cc0195f0065780395d00653c0194e00652c0194900650c0194200e5040393f0024ec0093700e4cc0392f00e4ac0392700e48c0185f0061780785d83c1700185b0061640185700615401853006148058518381400184f00612c0184700610c0783f0020ec0083701e0cc0482f0120ac0482701208c0381f00e06c0381700e04c01c5e00317408c5c00e97401a5a00695801a5500292800a460128f804a320065780395d0025380094a0025180094200a4f80493a0124d8029320064b80192d01e0a40782101e0740581901e0540581100317800c5d012d7401b59006d5404b5100e97401a5a00696401a5800695801a5502292808a460128f804a320065780395d00e5380094a0025180694200a4f80493a0124d8029320064b80192d01e174018590061540785101e0a40782101e0740581901e0540581101ad3c04b4b022d1c04b4300e93c08a4b02292803a4702291806a4300e8fc04a3e0228ec03a370128cc04a3200e53c0094b00252808947002518069430124fe0913b81c4dc049330064bc0192e0064b40684f01e12c0884701a10c0483f01e0ece70370120cc0882f00e0ac0782900e09c0782301e0860301f01e06e0101701e04c0493c82558004a4c6b4911b316c0124f00292c00a93001a400128c00493081d58002a4c00690004a3000a531ad1380124c004c5e01314803b5e006d6801b5600ed4806b4e002d2800b4601ad0804a5e01294800a4a002919ad23e0128f40293e00a4f40193900a4d4049320064c40193000a4b9b012900a488049218140f40583938c0d4058310120b4e202501e4f2035601c45b00793c0164b0078281ac09003a380068c00783001e0420156000e8e001a300164b0078301ac07007810 17 131071 7 127 11 2047 22 4194303
def cc_23_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xa1d450e028701428295d745aa9ff5cd3596980318696254af044bd7a5a092d0095034a0124e0526028f8747c023e011d048e8045c31cec094a649021c110de044f40004f 0x1c5e00714801b5e006d4801a5e00696801a56006949f524e00292800a4677c90802a3e0128e804a3600a8c80195e006568019560065480694e0025280094601a5080293e0124e80493600a4c80192e0064b40483d01e0d40782d01e0a40782501e0840781d016064078150160440293c8f04d000b4f006d3801b4b002d1c01b43006d0801a4f00693801a4b00691c01a4300690804a3f0028ec00a3700a8cc0194f00652c0194700650e3d13f0024ec009378ec4cc0292f0124ac0492700a48c0184f00612c0184700610c0783f0020ec0083701e0cc0282f0120b40482b01209c0782500a08c0781f01e06c0781701e04c01b4f006d2c01b47006d0c00a4f01e92c00a4701e90c00a3f0068f801a3b0028dc01a330068c80494f00a52c0494700a50c0193f0064ec019370064cc0492f0024ac0092700a48c0784f01e12c0784701e10c0183f0060ec018370060cdf402f0020ac0082777408c0281f01206c0481700a04c00b4f006d3801b4b002d1c01b43006d0801a4f00693801a4b00691c01a4300690804a3f0028ec00a3700a8cc0194f00652c0194700650df313f0024ec009377704cc0292f0124ac0492700a48c0184f00612c0184700610c0583f0020ec008370160cc0282f0120b40482b01209c0582500a08c0581f01606c0581701604c01c5f00717801c5d002d7c01b5e002d7400b5c006d6c01b59002d5c00b55006d4c01b5201ad4640350002d3c01b4e006d2c00b47006d0c01b4200697c01a5e01297401a4f00693801a4b00692401a4300690802a410128fc00a3b0028dc02a3300657c0195e00e5763f15c00656c0195900655c0195500654c019528f85463a15000653c0194b00651c019437c84fc0093b0024dddb13300a4bc0492b01249c0292300617c0185e01e1763905c00616c0185900615c0185500614c018520161463805000613c0184b00611c0184301e0fc0083b0020dc0783300a0bc0482d0120ac0482701e0940282301e07c0781b01e05c0781301317804c5201297804a5200292800a4600a8f802a320125780195a0065580495201a5380094a002518069420064f80293a00a4d80193200a4b80292d1e8074058198d805405811002d3c04b4e006d2c00b47012d0c04b4200a93c01a4b00691c02a4300a8fc00a3b0028dc02a3301253c0194b00651c049437c04fc0093b0024ddd913300a4bc0292b00a49c0292301213c0184b00611c048430160fc0083b0020dc0583300a0bc0282b00a09c0182301607c0581b01605c0581301a5300094409c0900281401317804c52006d6801b5601297801a5a00695804a5201a93800a4a00291806a420068f802a3a0168e402a360068c802a310068c1bb13900a4c40392d1e84a4039258cc4840485e006168018560121493204e0021280084601e1080283e00a0e80583901e0e00283600a0c80283100a0c00282e00a0b47801e01e0682601601e04801a384b48d00293c01e4d1ba0380060f0560348a8042290200069622d2500029222c24007c8e001a308a00422a1408a44c1b91388a04922704c0021100583800a0c000b4f012d3801b4b002d1c04b43012d0802a4f00692c01a4a00691c01a4600a90c02a3f0028ec00a3700a8cc0494f00652c0194701250e3113f0024ec009378c04cc0192f00a4ac0792900a49c0292300a4840484f00612c0184701210def03f0020ec008377600cc0282f00a0adb802900a09c0282300a0862f01f8b806e2b01789804c00c5f01317801c5b00315c04c5301314802b5f00ad7401b5b006d6801b57006d5802b5500ad3c00b4b002d1c02b4300a97c04a5e00a97402a4f01a93800a4b00292800a4700291802a4300a90801a3f0068f801a3d01257c0195b00655c049537b853c0094b00251dd714300a4fc0293b6dc4e40293700a4cc0293100a4bc0292d00a4ae3512900a49c0392500a48c0292101217c0185b00615c048534c413c0084b00211c0784300a0fc0283b01e0e40283700a0cc0283100a0bc0282d00a0ac0282a0160a63402800a09c028268c80962502400a08c028211dc07c0781b09405c07813002d3001a4001317806c5d002d7800b59012d4800b5101ad4000b4e002d3400b4c002d2400b4500ad0800b4101297404a5500293401a4900291400a410028e402a3100e5340894900e5140894101a4f4009350224a40492164c1340584988c1140584100a8e000c5e01b1499335e006d6801b56884d4800b4e002d2800b46002d0800a3d0028e400a3500a8c40694d0025140393d0224e4039350224c4089290224859205e5941480084e0021080683e01a0f51b02a3b80980881a02205800c5f00317800c5b00315c00c5301b14806b5f888d7804b5b006d6804b57006d5806b5301ad4800b4f002d3802b4d01297c02a5b01295c02a5300292c00a4a00292400a4700291800a4300a90400a370028d800a3502257c0495b01255c0895300253c0694d00252c009470025140094301a4fc0393d01a4ec0893901a4dc0393501a4cc0693100a4bc0892b0224a40892700a48c0892164417c0485b01215d6305300213c0084b00211c0084301a0fc0683d01a0ec0583901a0de2003501a0cc0583100a0bd1a02b3b409c0282302207c0881b02205c08813 17 131071 7 127 11 2047 22 4194303
def cc_23_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x5729e9053224c91004428e2100ff23696cb4a018540c2805950278a4ed9e61aa294f0a9442a54002a 0x2d3e5034e002d3404a4f00692c01a4701290c00a3f0028ec00a370028ce1c14f00652c0194783050c0093f0024ec009370024cc0492f6fc4ad9e12701248c0784f00612c0184701e10c0083f0020ec008370020cc0482f01e0ad0a02701208c7d01f01e06c2a01701e04c00b4f002d3800b4d00693c01a4b00691c01a430128fc04a3b0128dc04a3300653c0194b0065240194700650c0894101a4fc0693b01a4dc069330124bc0492b01249c0492300613c0184b00611c0184301a0fc0683b01a0dc068330120bc0482b01209c0482301e07c0781b01e05c0781300317c00c5e00317400c5700315400c5300714800b57002d5800b55002d3c00b4e006d365034c00697c01a5b00695c01a5300293c00a4b00291c00a430068fc01a3d0068ec02a390068dc04a350068cc01a3100657c0195b0065640195700654c0895100253c0094b00251c009430064fc0193d0064ec089390064dc039350064cc019310124bc0492b01249c0492300617c0185b00615c0185300213c0084b00211c008430060fc0183d0060ec058390060dc078350060cc018310120bc0482b01209c0482301e07c0781b01e05c0781300317804c52002d7801b5a002d5800b52002d3800b4a002d2400b46002d0804b41006d0004a5e01294800a4e00292400a4200a90406a3e0128f40694d0025140393d0224e4039350224c40492d0224964e03d0160e5070350160c40482d41809400c5e01b14800b5e006d6800b56002d4800b4e002d2800b49002d1800b4201ad0401b409308f402a3941c8d402a3101a5340094500e4f40893900e4d40893101e17807852002138008490021080584101a0f80683d01e0a90502601e0680881600317c00c5e00317400c5c00316c01c5a00315c00c5600315400b5f002d7800b5d002d3c00b4e006d3404a5f00696c01a5701294c00a4f01a93400a4b00292400a4700291400a4301290406a3f01a8f404a3b00a8e406a379348d404a3300a8c40895f00656c0895900655c089530225440094f01a5340094b002524009470025140094301a5040693f00e4f40693b0224e40693700e4d40693301a4c40492f0224ac0892701248c0785f00616c0185701e14c0084f01a1340084b002124008470021140084301a1040683f01a0f40683b0160e40683792c0d4068330160c40482f01e0ad0402701208c0881f01e06c0881701e04c00c5e00716801c5600314800b5e002d7402b4e00ad3404a5e01294806a4e01293406a3e00a8e404a3200a8c4049590225440394d022524039450225040693d0224d40492d0224964904d016125010450161040482d40009400c5e00716801c5600314800b5e002d7405b4e016d364724d00a9250124500a904079590225440394d022524039450225040693d0224d40785e01e1480684e01a1340683e0160e4068320160c40782a3fc0980781a02205800b4f002d3800b4d01293c01a4b00691c04a4301a8fc04a3b9208dc04a3302253c0194b8585240194782c50e0a14101a4fc0893b0224dc069330124bdbe12b02249c0492301e13c0184b00611c0784301a0fc0783b9180dc068330120bc0782b3f809c048231f007c0781b02205c0781300b17c02c5e00b17400b5f012d7801b5b002d5c04b53012d4800b4f002d3404b4b012d2400b47002d1404b4301ad0401a5b00696802a5900695c01a5600a94c02a5100691c01a4600691404a3f0028ec00a3700a8cc0495f00656c0195701254c0494f00e5340494b0125240494700e514049436ac505f913f0024ec009377884cc0292f0124adbd12901249c029230124840485f00616c0185701214c0484f3ec1340484b01212404847012114048430161053403f0020ec0083701e0cc0282f0120ac0782901209c028230120847b01f01e06c2901701e04c00b4f002d3801b4b006d1c01b43002d0801a4f00692c01a4700690c02a3f00a8ec00a3700a8cc0194f00652c0194700650c0693f01a4ec0693701a4cc0292f00a4ac0292700a48c0184f00612c0184700610c0683f01a0ec0683701a0cc0282f00a0ac0282700a08c0781f01e06c0781701e04c01c5e00714801b5e006d4801a5a00695802a3e00a8c80195e006568019560065480694e0025280094601a5080293e00a4e80293600a4c80192e0064b40283d01e0d40782901e0840781d0160640781501604400c5f00717801c5b00315c01c5300714801b5f006d7802b5d006d5c01b55006d4c01b5200ad3c00b4b002d1c02b4300695c01a5600695401a4f01a93801a4d90c93000a4b00292800a4700291801a4500291001a4300690801a3f00a8f801a3d00657c0195b00655c019537dc53c0094b00251de014300a4fc0293b00a4dc029330064bc0192d0064ae4212900649c0392500648c0192100617c0185b00615c0185301e13c0084b00211c0784300a0fc0283d00a0ec0283701e0d4028330060bc0182d0060ac0582900609c0782500608c0182101e07c0781b01e05c07813002d3c00b4e006d2c01b47006d0c00b4200693c01a4b00691c01a430128fc00a3b0128dc02a3300653c0194b00651c0194301a4fc0693b01a4dc0693300a4bc0492b01249c0292300613c0184b00611c0184301a0fc0683b01a0dc0683300a0bc0482b01209c0282301e07c0781b01e05c07813006d3c01b4b006d1c01b4300293c03a4b00291c03a430028fc01a3e0068ec00a370068cc01a3200e53c0294b00e51c029430064fc0193b0064dc019330124bc0092b00249c0292300e13c0384b00e11c038430060fc0183b0060dc0183301e0bc0082b00209c0782300a07c0481b01205c02813 17 131071 7 127 11 2047 22 4194303
def cur_23 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_23_18 (Nat.sub p 576)) (cc_23_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_23_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_23_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_23_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_23_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_23_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_23_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_23_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_23_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_23_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_23_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_23_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_23_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_23_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_23_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_23_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_23_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_23_0 p) (Nat.blt p 32)
def f_23 : Nat → Nat × Nat := unpackForestF 0x169d2834c005a5c9c0f64b46b2623d92c1a802d0e4909b2323791d26c8c0dc0168400a4f909264844a4014971c3508e0ae4705463b27f1e1348ec99c70542380b91c05000523c6c05625253128288cc90c4a0962627f131338980fc4c06e2c4a1162408980bc52502292611392489c2644c04e2504800a4388c22c40d7a216a5100350051fc3c094014670c35e86c2ec309161949b0c045004a7c29142142990a12e004a5c1cd420e4b9072508382e41c1400128eff45e7fa293fd14209ac0ff13b81eb03fc4de0507aff13680eb03fc07e01ac0ff0177fc9d3fc05401286fda457ec22bc8d79e44befc2447912dbe6db1f32c0f986c7cc303c895def488f78287bc123c894de88bcf44527a12f3d4091e84a4f404d7911abcad49e547af20350049fb8ad7de1268e2b5b771303b85b1dc0d8ee060715abbb04d1d8070ec034715a9bac171d348aea24c74c22b8a579ca6bce8024729a9394969cc2a0e60507292b3940f5c526ce4134718a938c4e9c502a0093370414382095c10480092f6822f341149a06bcdc1356e01ab724b9b9244dc034681a934094db56d8d015f6c8a8b64115a02bcd8144680a9b58575ac26ad6015680a934007da9258d001b6800bb49179a48a4d21526800ab44071a1248d001300495b331799d04accb5266a2f334d799907a00927654a632a4b99502a00923649ae3240d18647ec7b5c63c1a30c4fd8d2b8c3133628ae31405186256c3b5061c1e30c49c0109ec20445f927b0249181048bf2435f8262fc0b801096b3b5059d2e2ce941672b8b39515d49faec05175266b39505c1b62e09b1704c0b816059c9fad0db1686c0b42605a0b62d2941692a0b401459c9980211d64288b20444e1a7ac2511610889c24f57c1227090d5c248ae0244e11dab118158298ac04c4e11baaa4fd552669c03c53d2729e4c54f252a812053c92a700d94d0689e23f4f119a940d13c27e9e1334f097a8c0513c256a1350509a02840f13c24e9fa404fd1827a8d13d2989e1234e01a2724e93926c9c02e00421a6c9152b6bc95a5f4c9222640912b4a69645e4b2292589792d048962524ad1a8020fd2906c00833499a224c9111d29e9193448c0a23a50d2126a8e93947494a3cd111d09e0082f46ca2218d3d182888c04443127a2a911150488624344c922188ed11298862374301b21a8e90d46c8602e004159491790569084130415a220a91105088524533fda5204500ff68c7fa463fc23149148a46be7e149291af1f5580a46a6794513d9a31ec118f28a07925d3ce281e44a4a46a45234f291a19dc110a449e74b583a5aa1d2950e90a85215f386b01c3180e58a07094c384a21c24d0e102852153371a41b8d10dc4886e044290a79b0530d96a06c144290a19484fcd54985213b34a301a5140a426e67350339a019c4f0cc4886615c29099994510ba8bc641442ea29174978c38a061a3430c12174948ba49c5d2422e8af17d140ba2a45d14d2ee28174514a42625ba402dc0a1484acad8bc56c522b5af165140ad6a456a3e2b51915a068ad02c521292a898154130a424e5393e29c97148484a54885204f004139441107f49e4f2442789213c0907f4864e0342191f90c8cc990684313f2549e12c9009526843133218979240508625647350239a011c0f08624e45a4022d181128d0892984312321c0c90c0b87f2684092e204911020b881044400341fc1700208c308bc184520c1af8f04e0782683c0340c1a986094c30476182330c0af8e2914712a21815e1bc0a06054c6b2ba359361ac0b0605483027e33a4c19c0a0604ec5e8bc2f45218da80bc5785e2a42f12d17c160bc058302741813714a2f0a5148526bc293521492f0ac090524a42923e148948a44843026c2813c1392209c050302662605d0c02f08c0d84825c241221181a08c058300a421a3810ca20600fc4102c1803a0f52007c4803d268180370c62f063148316bc1c4500c5a90624f831264189290c4908620b43104a180360040f8580f02c06c160340040d829178146be1323809c1004c0d0146a611b5108c9b0289481c8bc0e35e07c1a038d481c2bc0e1520511d030920184700c1380501f82a8e0152800a0370040b8244900247608124009198184a40c2420603e0089b004130072620392901c908040d8032740193600c1b0040b8010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 594 bds_23 (dagTraceF m_23 s_23 8 f_23) (cur_23 0) s_23 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_0 : treeBlockF 0 32 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_1 : treeBlockF 32 64 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_2 : treeBlockF 64 96 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_3 : treeBlockF 96 128 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_4 : treeBlockF 128 160 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_5 : treeBlockF 160 192 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_6 : treeBlockF 192 224 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_7 : treeBlockF 224 256 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_8 : treeBlockF 256 288 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_9 : treeBlockF 288 320 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_10 : treeBlockF 320 352 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_11 : treeBlockF 352 384 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_12 : treeBlockF 384 416 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_13 : treeBlockF 416 448 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_14 : treeBlockF 448 480 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_15 : treeBlockF 480 512 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_16 : treeBlockF 512 544 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_17 : treeBlockF 544 576 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_18 : treeBlockF 576 594 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) = true := by decide +kernel
theorem nj_23_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_23_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_23_1 h1 h2)
theorem nj_23_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) i = true := block_join nj_23_1 (fun _ h1 h2 => treeBlockF_at nb_23_2 h1 h2)
theorem nj_23_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) i = true := block_join nj_23_2 (fun _ h1 h2 => treeBlockF_at nb_23_3 h1 h2)
theorem nj_23_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) i = true := block_join nj_23_3 (fun _ h1 h2 => treeBlockF_at nb_23_4 h1 h2)
theorem nj_23_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) i = true := block_join nj_23_4 (fun _ h1 h2 => treeBlockF_at nb_23_5 h1 h2)
theorem nj_23_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) i = true := block_join nj_23_5 (fun _ h1 h2 => treeBlockF_at nb_23_6 h1 h2)
theorem nj_23_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) i = true := block_join nj_23_6 (fun _ h1 h2 => treeBlockF_at nb_23_7 h1 h2)
theorem nj_23_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) i = true := block_join nj_23_7 (fun _ h1 h2 => treeBlockF_at nb_23_8 h1 h2)
theorem nj_23_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) i = true := block_join nj_23_8 (fun _ h1 h2 => treeBlockF_at nb_23_9 h1 h2)
theorem nj_23_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) i = true := block_join nj_23_9 (fun _ h1 h2 => treeBlockF_at nb_23_10 h1 h2)
theorem nj_23_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) i = true := block_join nj_23_10 (fun _ h1 h2 => treeBlockF_at nb_23_11 h1 h2)
theorem nj_23_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) i = true := block_join nj_23_11 (fun _ h1 h2 => treeBlockF_at nb_23_12 h1 h2)
theorem nj_23_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) i = true := block_join nj_23_12 (fun _ h1 h2 => treeBlockF_at nb_23_13 h1 h2)
theorem nj_23_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) i = true := block_join nj_23_13 (fun _ h1 h2 => treeBlockF_at nb_23_14 h1 h2)
theorem nj_23_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) i = true := block_join nj_23_14 (fun _ h1 h2 => treeBlockF_at nb_23_15 h1 h2)
theorem nj_23_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) i = true := block_join nj_23_15 (fun _ h1 h2 => treeBlockF_at nb_23_16 h1 h2)
theorem nj_23_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) i = true := block_join nj_23_16 (fun _ h1 h2 => treeBlockF_at nb_23_17 h1 h2)
theorem nj_23_18 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) i = true := block_join nj_23_17 (fun _ h1 h2 => treeBlockF_at nb_23_18 h1 h2)
theorem nc_23 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 594 (dagTraceF m_23 s_23 8 f_23) cur_23) i = true := nj_23_18
theorem lb_23 : LowerBin m_23 s_23 g_23 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xf0f0f0f0f0f0f0f
def s_24 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_24 : Nat := 0x10705070507050f
def ep_24 : Nat := 0x40000080000040000000008000600020002000a000000000000000001020002000200000104050405040500
theorem epk_24 : ep_24 = edgePack 0xf0f0f0f0f0f0f0f g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 6, g_7), (m_13, s_13, 5, g_13), (m_16, s_16, 5, g_16), (m_3, s_3, 4, g_3)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_7
  · exact lb_13
  · exact lb_16
  · exact lb_3
theorem sub_24 : ∀ b ∈ bds_24, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_24_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x910a3c28e063808c0a2c18b022c0861614185021407f19f425b896c05b016c05b016c05615580560140650013c14f013424b08b5e01b0001 0x58d0509a09924028a00592006940d9240b0b801930612200d281724808090069e0063a00c6c285284ca30043a0086c16510060c0f35a1d6ac38978692d0ca56164a40193803250064600c84058f80b1e8054a00a8c074b40e9500d2901a502a4980e928912401a42221780a290044a0088c050e80a1c8103602862040980a128141a0382c1ad7003a80615c01aa016170032604a4402c68034a020920202402ca00894006280053c018301ed7839ad05356076a401d3803a50074600e840c968152b0163e02c7a0152802a301d3d01a72074d406988145a030ac0112802230103e0287a040b80a1481422028420307806090074f00e9601d1c03a1ce24f93496f491d4d218063f00c76018dc0319a714f01a969051c06a18053f00a76014e8029b8053600a66724bc06959512701a464a13c0a258f84702886010fc021d8043a0086e010d802198802f028560209c0a1180c1f028360705c06098001f 14 16383 6 63 10 1023 19 524287
def cc_24_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00a7c19f027c09919de27701dc07701dc07701c857201c806c19b006b05ac069099c2497924049012404414a1c28009c126048842008020 0x1a8a20281805258f0929d9230093a0126c020e8041b4735a8c6ad1497a192d422567e4a402938052500a4601484068f80d1ebe15e032a40252804a30193a03272ac4d80c98ab1260324a0212804230382d070540a0a414143d0260704ae809014108181d0702ad8d7005a83515c680b80a14005263224403468b4490141431024034a0b494014280093c05030e0d79b9ad33356606a402d3805a500b4601684bc969712b01a3e0347a0656960ab0094a0128cac4f80c9eab12e03252064880c908084a0108c0e0f4141c83835050620a0640c08a835c016a09c5700ca80b05c058bc0b17405a680b490168a02d047926a92494c48a589041ca6819490728a06504049d00936050b40a165002b028514008c0a114041d008362205c0a0880c0f018120804806d70051e80a35010540209805ae01850058bc0b17405ae80b59016aa02d45212e9a259144aa8c94510af0395d422b8065641caa83952032a206540049d00936400bc0a175002702849050840a104041d00836050540c098140d03816 14 16383 6 63 11 2047 19 524287
def cc_24_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b022c086161808602180801a00080020007a195a4560158056014453570d403404c823104b440d802c20908201080018205041400500005 0x2932f12203928ba2481009004a65b144ac2780a4b2d00c59014ac49554918049d0093601074020dba1aee735af06add8d57a92f7425d0149c02934052600a4a0148dcc917512200a42d247d9c8f404a5009467e25b944a80c9481928c624d88496f892019210109402118b016dc02a050520a0a2c01357025a80480a08689ae00b506a2b940170142801c5e038ba02d3405a480b4501682e09369124cf2457e482065680caccb156032a32c5180ca28093a0126cf84b80c910384d050920e11414208083a0106c0a0640c08ad124016b80a140162e00a4d0148a020a8041301c5e038ba02d7405ac80b55016a334976192cb3255984a32c5780caecb14e03292065080ca08093a0126c064a960934a05e070bb24170142c83855070a40a14414280083a0106c060741c0a81a347806806541d81201a480505110091a8ae00a4c82488b4490141440024 14 16383 6 63 11 2047 19 524287
def cc_24_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe25f02f816855d62e01508a8050128013047c73e01f00f807c03c09e00f007412a41500a804442200c146001860c00600300006 0xa4d00a450082a008267d35c00b507c15c039500b05c8a45e6945d9235e00b5d8c35c00b5900b5500b5200b5100b5000b4d00b458b25e7525d8b24e8a249782427624100a3a00a368815e8715d8615c01959331558415201951019500093a009364612d2e1258005e7f05d7e05c028590a0557b05202851028500083a008361d02d050257925c7123460124550247725c7024400a54722447225c00a4c6823c66128641245e0285b0246c0246c0247224d6824a71246702456f13a6e1366d03a6b0366824400a34611245602400a4c662442d124038285a0240094c641446113c0192c5d018590146124a602460093a009360083a00836 13 8191 6 63 11 2047 20 1048575
def cc_24_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xd00cc299a9619419408868807c67c07c041e3653413403403213202a42812612601c51c01441400a50a00a00a0005000 0x9e14c019409645e7445d00b5d00b5500b4d00b4900b4500b419b25a9a2598b256742518b246982453814d019499f145019410093a009360f04d028499d045028410083a0083679244772549935c00b503515c019500b05c0285000a4c97244019282d12402828040249b35e9a35d8a3556735200b4a00b46982568a25500a4e00a4a00a4600a429623e6723d0094a009464713d2f1354312d0192995125019210084a008461e03d060351a02d02829940250282100b5c8915c851508305c7d0508f03c8f03c9113e901328e03e8d03200b5c00a5c01c5c8925c00a508205c7c05000a4d00a450082a008268535c00b503515c8105c0385002c5c8325c00a508205c81050 12 4095 5 31 11 2047 20 1048575
def cc_24_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x82 0xa04c02c0 4 15 2 3 7 127 16 65535
def cur_24 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_24_5 (Nat.sub p 160)) (cc_24_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_24_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_24_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_24_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_24_0 p) (Nat.blt p 32)
def f_24 : Nat → Nat × Nat := unpackForestF 0x2804c9d516794c9d114064f94d7a535d99d72525697912523e9449650250192def5e8d4fa35328f0f2343e8d0c9ef5c7b939ee4989971ed5e7b575ed5c85d71ed5281972045c81141ec5e7b175ec5c7cd71f15c7b148064779971535677971535554979525d54915ae4d6b919ae456b4e9ad366b0e9b0246b0d95244548f9a244548f59a44544a991445449951256092982465449176445d491502a59511641859051502654095564a5591950240190d3e4950d71405c4f914054f49975265149539245e4917005473ad68eb563a97910243a968ea564091100243a948e95e3a098ee4a3b918e824014bcaf5e2bd68d35c34570d05c2bd58c64431090af522b968ae562d940ad562b4b80527269249f5c275709a450113c825d20944815e20570804e0111c475a11d58465e1b490465a119585e44174904652114984d4a13518452411178042f02d780b5a0bd702d5c0b1700b5608910212402d480a5a02958125002158082e0109c001f 8 10
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 161 bds_24 (dagTraceF m_24 s_24 7 f_24) (cur_24 0) s_24 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_0 : treeBlockF 0 32 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 161 (dagTraceF m_24 s_24 7 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_1 : treeBlockF 32 64 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 161 (dagTraceF m_24 s_24 7 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_2 : treeBlockF 64 96 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 161 (dagTraceF m_24 s_24 7 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_3 : treeBlockF 96 128 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 161 (dagTraceF m_24 s_24 7 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_4 : treeBlockF 128 160 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 161 (dagTraceF m_24 s_24 7 f_24) cur_24) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24_5 : treeBlockF 160 161 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 161 (dagTraceF m_24 s_24 7 f_24) cur_24) = true := by decide +kernel
theorem nj_24_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 161 (dagTraceF m_24 s_24 7 f_24) cur_24) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_24_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_24_1 h1 h2)
theorem nj_24_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 161 (dagTraceF m_24 s_24 7 f_24) cur_24) i = true := block_join nj_24_1 (fun _ h1 h2 => treeBlockF_at nb_24_2 h1 h2)
theorem nj_24_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 161 (dagTraceF m_24 s_24 7 f_24) cur_24) i = true := block_join nj_24_2 (fun _ h1 h2 => treeBlockF_at nb_24_3 h1 h2)
theorem nj_24_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 161 (dagTraceF m_24 s_24 7 f_24) cur_24) i = true := block_join nj_24_3 (fun _ h1 h2 => treeBlockF_at nb_24_4 h1 h2)
theorem nj_24_5 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 161 (dagTraceF m_24 s_24 7 f_24) cur_24) i = true := block_join nj_24_4 (fun _ h1 h2 => treeBlockF_at nb_24_5 h1 h2)
theorem nc_24 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 161 (dagTraceF m_24 s_24 7 f_24) cur_24) i = true := nj_24_5
theorem lb_24 : LowerBin m_24 s_24 g_24 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xf0f0f0f0f0f0f0f0
def s_25 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_25 : Nat := 0x10101050101050f0
def ep_25 : Nat := 0x40a000000040000040e000000040000000a0000000000000000010101000101000001010105010105000
theorem epk_25 : ep_25 = edgePack 0xf0f0f0f0f0f0f0f0 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_12, s_12, 5, g_12)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_8
  · exact lb_12
theorem sub_25 : ∀ b ∈ bds_25, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_25_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x960490a481240920490218d0c086042060050008003e09f00f807c03e01c0ce007003705a84d406a03405886c40600af040dc001 0x1931e488e35c03a803571b2a0d05c64282c0417050a82402262411106b807503d2e1c9401ab869502890160f090681820069e0a4c020401920089a01d3e069c074b03a381d0c0e84fa4f7525b091d4486063f031d818dc0c660d4f06a58351c1a86053f029d814dc0a660d2f0695834a41a4e0d230690a613d109660472021810fc0876043702198e0bc6056202704118307c183c0c1b060b8304c1824001f 13 8191 6 63 10 1023 17 131071
def cc_25_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x30 0x74e74dd29d21c1ec12 3 7 3 7 10 1023 12 4095
def cur_25 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_25_1 (Nat.sub p 32)) (cc_25_0 p) (Nat.blt p 32)
def f_25 : Nat → Nat × Nat := unpackForestF 0x74e0c9fe910325e75ccaa191732280647a8516042a120643089f2110225b75c6cb8d941aa804474878a48121a0443085e10aca9804271a4024d0211801f 5 10
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 33 bds_25 (dagTraceF m_25 s_25 6 f_25) (cur_25 0) s_25 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_0 : treeBlockF 0 32 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 33 (dagTraceF m_25 s_25 6 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_1 : treeBlockF 32 33 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 33 (dagTraceF m_25 s_25 6 f_25) cur_25) = true := by decide +kernel
theorem nj_25_1 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 33 (dagTraceF m_25 s_25 6 f_25) cur_25) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_25_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_25_1 h1 h2)
theorem nc_25 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 33 (dagTraceF m_25 s_25 6 f_25) cur_25) i = true := nj_25_1
theorem lb_25 : LowerBin m_25 s_25 g_25 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xff00ff00ff00ff
def s_26 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_26 : Nat := 0x170057001700ff
def ep_26 : Nat := 0xa800000040000000e80000000000000000000600020006000000120002001200000014005400140000
theorem epk_26 : ep_26 = edgePack 0xff00ff00ff00ff g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 5, g_17), (m_4, s_4, 4, g_4), (m_18, s_18, 5, g_18)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_17
  · exact lb_4
  · exact lb_18
theorem sub_26 : ∀ b ∈ bds_26, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x124292049024811c28e047023810467e13f01f80fc07a13d01e80f406e33701b80d816a0b501a80d016802d1c0d8001 0x14480444ca5cc250b238aa340d38a1341438043414480444835c7b506a4c62440d2859241428042432302244223433442a5c1a540d28112414280424db4fd34bbb479b43924f8a4b724752434a3f423b3a370a330d4f0d4b0d470d430d3f0d3b0d370d330d2f0d2b0d270d23044f044b144a044704460443043f043b04370433042f042b04270423041f041e041b041704130c12001f 13 8191 6 63 10 1023 16 65535
def f_26 : Nat → Nat × Nat := unpackForestF 0xe9e1d2f12e62500e8f48e291a51340e86193c325bf5c7ea0191d7262e445a48190c31f863b0c6e2d1052e123414a82490319801f 5 10
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 28 bds_26 (dagTraceF m_26 s_26 6 f_26) (cur_26 0) s_26 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26 : treeBlockF 0 28 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 28 (dagTraceF m_26 s_26 6 f_26) cur_26) = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 28 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 28 (dagTraceF m_26 s_26 6 f_26) cur_26) i = true := fun _ h1 h2 => treeBlockF_at nb_26 h1 h2
theorem lb_26 : LowerBin m_26 s_26 g_26 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xff00ff00ff00ff00
def s_27 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_27 : Nat := 0x1100150015005500
def ep_27 : Nat := 0x400400000000400000040000000000000000000000004000400000011001000100000001100150015005500
theorem epk_27 : ep_27 = edgePack 0xff00ff00ff00ff00 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_9
theorem sub_27 : ∀ b ∈ bds_27, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 5 f_27) (cur_27 0) s_27 5 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 5 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xffff0000ffff
def s_28 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_28 : Nat := 0x1557000055ff
def ep_28 : Nat := 0x40a8000000000000000000000042000000aa000004020000000000001002000000000000155400005500
theorem epk_28 : ep_28 = edgePack 0xffff0000ffff g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_20, s_20, 6, g_20), (m_12, s_12, 5, g_12), (m_11, s_11, 5, g_11), (m_1, s_1, 4, g_1)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_20
  · exact lb_12
  · exact lb_11
  · exact lb_1
theorem sub_28 : ∀ b ∈ bds_28, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_28_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x910a3c28d0a3018c022828906240890210583060c08301f465b896c05b016c05b016c05615580560140650013824e013414b08b5e01b0001 0x185100a9e09a4401a4803940489a00d4802a9834510312e0154c172880c4d0020c0b01402a982652848a30043d0086a010b402128f35e01ea403d280fa30ea5a1c4ac038f8071e8123501c643657864ad0c156152a4055380ea68154c03a940751850a28894402a84034d8089a80d2e01a5a0113402228043d0086a01074020c80415008221ad700ba80625c0b0b8011400b2604a44064680349002140402402ea00c94007280154c00a781ed7839ad05356076a405d380fa501f4602e8403968152b0164e01c84048f8071e8215a032ac034f8069e80d2e022520348806908044d0088a010f4021c8043500862010b40212ce34f02e972cd1c0ba1c8a4f01c971691c07218163f01c76078dc0719c314f7d296c851cf4a18153f2e2763e4dc0a9980d2f102560249c06918044f008960111c02218043f0087a010ec021b8043500866010bc02168042b0084e0109402118041f008360105c02098001f 14 16383 6 63 10 1023 19 524287
def cc_28_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a219a4640988260097c15f017425c057005c015c5560558056014062e88b802e00b802e00b802914a4029008c6230084221008011e0801e 0x238a6c614a8a28d10516181ec20358205afc096f12ecd25ac44ad80956f8af5e15d0529d7453414a63314ab828d6c516c8a2029420327d5c4f40c9e1513aac26d4c4d6889a01932a025d344b40426808450107a020d4040e8081a0103202062400b008157c0280204558a20193c624680a49015a83012405290064f1c09a2b35c48288064f1a89a0081868028064f188a5301460107a020d4041680825788bc0b14815a683b45764b4e8958152702a4d4048a0a909c8af3715a6c2accc54814a3201450327c0e4f40c9e0393a0726cc84d5789a019320525c0a4b40426808450107a020d4040e808190102a0204559ae2a25c034a0a4170042824344034709c8d0149a008384c06890d400d2802b5001298064f16a2f2c45a508ac9514815ad233564069c0ad341d2681a490748a069040d1c81a31442b48455814a70294d0527c804e41499029310109a021240422808410107a020d4041680825 14 16383 6 63 11 2047 19 524287
def cc_28_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd556a126903d9e0cd64321909e4c1b8d068341309048241202e10080402010048201001 0x3548e0a245101e795534010c4c0501699613ca89a4f4b004312c149ea55a518047a02350116808941e9961440c9a008625029554ca8a201cf272580218920a4e52a928c023d011a808b4044b3d449c9a00c9230291c5c98264b112507924348c160087200490034 9 511 3 7 9 511 17 131071
def cc_28_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xf235b7ab0b580a424d16681340902c8022091007e2be05e82f407a03d01e80e056e0b701b80d816c032103581800420200004000 0x294c241440193c06134008187f0148525e8425d702554d2523b24a222461d23a0423682156701550294e3714a81146029420193e1913a80136019327e12e4d12d0084d008450083d008350082d008250081d00819008150081102b5c7825c732506f05c008500083d008350082d008252b35c7725c03a506e05c0085001b5c7825c772506d05c008500083d008350082d008257335c03b500c25c6c05c0085000b5c0095c00c5c6f25c6e2506d15c6c1506814c6814c6a24e692426714e661427045e5045d7c35e7b35d7a35c02b59283557935202b5102b507625e7525d7425c01a590a2557225201a5101a507115e5f15d7114e7014962142601413a13a211361c12a031266b05e0085d6505c00859008550085200851008500084d008450083d008350082d008250081d008156315c5a13452124450146115c44014 13 8191 6 63 11 2047 20 1048575
def cc_28_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xb802cc59772542940640490023c16f81bc06f01bc06a1539c4d0524447091c046049a02600902240088208681c1060418000180000000000 0x2b34c9f24c01a409e04c0084002c5e02c5d02b5a02b599b35602b519b34602b4503a4d01a4903a4501a4101a3901a312d14da01499d145331413c139029310084d0084900845008410083d008350082d0082500b5c01a5001c5c0084d008450082d008252414402c5e02c5d9b35e02b5d9b34e02b4902b4202b419a25e03a5d9925c01a5903a5503a5201a5101a5002a3d03a359815d3715928155971510293d231350085d0085900855008510083d008350082d008259434c02b400c24c9304c0084001c5e01c5d03b4d02b4903b4502b4101a5a01a598e25601a518e24601a4502a3e01a320f14d9514992145151411e129019210084d0084900845008410083d008350082d0082502b5c0083d008350082d0082500b5c02a500613401c5e01c5d9035e03b5d8f35c02b5903b5503b5202b5102b508e25e01a5d8e24e01a4901a4201a4101a3a03a368d15d191590a1558c1510192d051250085d0085900855008510083d008350082d008258a25c01a508835c02b507e45e5e45d2d34d02b498934502b410f24d01a498724501a418515a84159711565e15171146821450085d008550084d0084900845008410083d008350082d0082563144611542b35c02b500c25c01a508305c00850 14 16383 6 63 11 2047 20 1048575
def cc_28_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_28 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_28_5 (Nat.sub p 160)) (cc_28_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_28_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_28_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_28_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_28_0 p) (Nat.blt p 32)
def f_28 : Nat → Nat × Nat := unpackForestF 0x4e9499e4993c13274a280b4f9769d2e97a5d2e4b95d972a202d1e48a4c9b4c93099245140527c635e8c6b91893a30aec61510148f149721da2c435c8748a0253df92f3f25d830b8fc559f8a33f1367f028fc4b804a5b2b5e656bacad7195a93ba5c774a0ca979952eb2a5c736b8ca94994a7329496c4b8d8941b0ae36150650bccc93999213414c6629ccc509942e00947632b87c95984ae1f2553e2bc7c574f8a69f1463e28ab4518f8a22c1443e27a7c4d950a62a1443e26aa4518f89a1f12e4e2889c4d0f896a484c49088920f1241a1f0163f29a7e528fca31f9453f07a7e0d4fc16a00343f04a7c05004a197c5e2f4b45e958bcaf1c1342f2b45e558d09a1a0142f2a45e4d4c0a5181462f268024ec822f1045a296b852970a42e10456264684c0d0822912350206ac4056880ab101390126e22d78452d08a56112bc3451044ad08956162882c05044a908945122942451844a20092b026bc04d682dae05a5c0b0b804d58212204024026a40c940092b0115a022ac044a404938001f 8 11
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 161 bds_28 (dagTraceF m_28 s_28 7 f_28) (cur_28 0) s_28 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_0 : treeBlockF 0 32 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 161 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_1 : treeBlockF 32 64 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 161 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_2 : treeBlockF 64 96 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 161 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_3 : treeBlockF 96 128 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 161 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_4 : treeBlockF 128 160 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 161 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_5 : treeBlockF 160 161 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 161 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
theorem nj_28_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 161 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_28_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_28_1 h1 h2)
theorem nj_28_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 161 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_1 (fun _ h1 h2 => treeBlockF_at nb_28_2 h1 h2)
theorem nj_28_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 161 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_2 (fun _ h1 h2 => treeBlockF_at nb_28_3 h1 h2)
theorem nj_28_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 161 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_3 (fun _ h1 h2 => treeBlockF_at nb_28_4 h1 h2)
theorem nj_28_5 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 161 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_4 (fun _ h1 h2 => treeBlockF_at nb_28_5 h1 h2)
theorem nc_28 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 161 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := nj_28_5
theorem lb_28 : LowerBin m_28 s_28 g_28 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xffff0000ffff0000
def s_29 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_29 : Nat := 0x1117000015170000
def ep_29 : Nat := 0x400000000000000000000000006000000020000000600000406000011120000101200001114000015140000
theorem epk_29 : ep_29 = edgePack 0xffff0000ffff0000 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 5, g_13), (m_19, s_19, 5, g_19), (m_4, s_4, 4, g_4), (m_21, s_21, 5, g_21)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_13
  · exact lb_19
  · exact lb_4
  · exact lb_21
theorem sub_29 : ∀ b ∈ bds_29, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x2084fc27e03f01c8ce4072033180e4001 0x3130e201c3818681971928155c52a03170e281a380c6844e0a9a1c3818690d3dda5a3471686193c32586470c8618fc31d86370c66553caa595472a8654fca9d95372a6614bc297052b0a4e148c2910c4f189c312c6238c43388430fc61d9c3a186e30d8619842f085c10ac21384230844307c60d941a182e3058609801f 13 8191 6 63 10 1023 15 32767
def f_29 : Nat → Nat × Nat := unpackForestF 0x74f3a5d942aa074751c24e0e8601f 3 10
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 9 bds_29 (dagTraceF m_29 s_29 6 f_29) (cur_29 0) s_29 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29 : treeBlockF 0 9 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 9 (dagTraceF m_29 s_29 6 f_29) cur_29) = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 9 (dagTraceF m_29 s_29 6 f_29) cur_29) i = true := fun _ h1 h2 => treeBlockF_at nb_29 h1 h2
theorem lb_29 : LowerBin m_29 s_29 g_29 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xffffffff
def s_30 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_30 : Nat := 0x151755ff
def ep_30 : Nat := 0x40e800000000000200aa000000000406000000000000101200000000000015145500
theorem epk_30 : ep_30 = edgePack 0xffffffff g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 5, g_17), (m_19, s_19, 5, g_19)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_17
  · exact lb_19
theorem sub_30 : ∀ b ∈ bds_30, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_30_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e04f027813819814c02601300980461a30110288044022010c182141020810408203b19d80ec0740b905c80e016a1af180dc001 0xe024ea5cda50ca38c234b93805340c38b034a148054480348b5c7b506a4c6244592805240c2850242a30202422342b440c281824054605450c3d0c350c2d0c25fb4ff34bd347ab439a4f924b72474a43423f3a3b32371233054f054b094a054705460543053f053b05370533052f052b052705230c4f0c4b0c470c430c3f0c3d0c3b0c370c350c330c2f0c2d0c2b0c270c250c23041f041b04170413001f 13 8191 6 63 10 1023 16 65535
def cc_30_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x82 0x81480344 4 15 2 3 9 511 16 65535
def cur_30 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_30_1 (Nat.sub p 32)) (cc_30_0 p) (Nat.blt p 32)
def f_30 : Nat → Nat × Nat := unpackForestF 0x8148074f074b6e5c70246e5007475a385a345938583407435148064f064b3f5c40343f5006472a4c2a44292828240643063f063b06370f4412340c240633054a001f 6 10
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 33 bds_30 (dagTraceF m_30 s_30 6 f_30) (cur_30 0) s_30 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_0 : treeBlockF 0 32 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 33 (dagTraceF m_30 s_30 6 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_1 : treeBlockF 32 33 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 33 (dagTraceF m_30 s_30 6 f_30) cur_30) = true := by decide +kernel
theorem nj_30_1 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 33 (dagTraceF m_30 s_30 6 f_30) cur_30) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_30_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_30_1 h1 h2)
theorem nc_30 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 33 (dagTraceF m_30 s_30 6 f_30) cur_30) i = true := nj_30_1
theorem lb_30 : LowerBin m_30 s_30 g_30 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xffffffff00000000
def s_31 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_31 : Nat := 0x1117155700000000
def ep_31 : Nat := 0x440000000000006004200000000000604020000000011121002000000001114155400000000
theorem epk_31 : ep_31 = edgePack 0xffffffff00000000 g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_20, s_20, 6, g_20), (m_15, s_15, 5, g_15), (m_16, s_16, 5, g_16), (m_18, s_18, 5, g_18), (m_14, s_14, 5, g_14), (m_2, s_2, 4, g_2), (m_21, s_21, 5, g_21), (m_3, s_3, 4, g_3)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_20
  · exact lb_15
  · exact lb_16
  · exact lb_18
  · exact lb_14
  · exact lb_2
  · exact lb_21
  · exact lb_3
theorem sub_31 : ∀ b ∈ bds_31, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x25c0449c8900f479e80361c6c00ba797012d825a04b2096012c005608aa095011fe92b522da40360001 0x56ba4b5a15ab0ad54369c1b42152f0a974349c5a4a2d2306908547c4a3d149cb04c4725b41291c929848410bc48522c2502118105a0829041282084b8bc1c5225ad0ad58369c1b4d15a286d08b4bc4a5a252b16948348c2a450d1f068f45272b1311c96c84a4724a5121042f16148309408460416820a4104a08211d2e9296874ac3a550d2706908747ca2321caf0e574329c594a2ca30650a027c293a149b184c8725c492d042f12148b0940846040e82064102a08112e2f0714894b43a560d2706934748a1a421d1f248c8b2bc495a24ab16548328c3945709f0a4e8526c51320c97064b410bc58520c2502118103a0819040a82044746839341d1a064d054682924151a06490109868400ca61c510d0300814340c02050d090084415af30d4966942b461d2f2894924943a461d1e8a8e8546c2a35151a2057892b4495630a906538a29441460ca10a4f8727a292e149682178f0a4784a0423020e410620829041082074f0340819340c02058102a0814040892d3c36964b470da18a93c94962a472521868fcb4762a370d198e53c9296394724a1864fcb27639370c998e4bc525629273c918213c109c084d0c1f960ecb07458372c1b060ccd05e282b14139a08cd03e381b1c0b9a04c369e1b4b0da386d0c549e4a4b15239690c347e1a3b0d1b868cc729e494b1ca39650c327e193b0c9b864cc725e292b14939e48cb09e584e24259211cb0865842041b820d8106a682f14158a09cd046681f1c0d8e05cd0265b4f0da592d1c36862a4f25258a91e64861a3f891d8a8dc3466394f24a58e51de286193f689d8e4dc3266392f14958a49c6246084f04270212c108e08431021020fc1076103a041b820d81066082f04158209c1046081f040d8205c1026001f 15 32767 6 63 11 2047 17 131071
def f_31 : Nat → Nat × Nat := unpackForestF 0x51290c8724a431dc13e0a86e4f829d935226944948925115e3a8845488a511460a46110821d001f 5 10
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 21 bds_31 (dagTraceF m_31 s_31 7 f_31) (cur_31 0) s_31 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31 : treeBlockF 0 21 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 21 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 21 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 21 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := fun _ h1 h2 => treeBlockF_at nb_31 h1 h2
theorem lb_31 : LowerBin m_31 s_31 g_31 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0x6666666666666666
def s_32 : List Nat := [0x2222222222222222, 0x606060606060606, 0x66006600660066, 0x666600006666, 0x66666666]
def g_32 : Nat := 0x6044604064466
def ep_32 : Nat := 0x400402000000440000040600006004200020022000604020406000000000000000000000000000000000000
theorem epk_32 : ep_32 = edgePack 0x6666666666666666 g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 5, g_6), (m_2, s_2, 4, g_2), (m_0, s_0, 4, g_0)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_6
  · exact lb_2
  · exact lb_0
theorem sub_32 : ∀ b ∈ bds_32, 0x6666666666666666 &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_32_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x860a14169719835e217805c097005c017005c015c555095405501540550144451014014f053034b052c04b01281470d1c04508a5c01a0001 0x1f144140340283c2724a262460095e0195a01956009522514e2414a23146221420293e2113a20136029320192e0192d0185a018561e04e018420183a1d0360182a018290202601821020160181501a3c0093c0303c0c24a0a2460184a080460302e01829018220182100b5c193541645800c501524c02a401404c01924070141035800b500f3480e3400c258060340a15801940050340613406048081580714005034032580082c00a5e01a5a1b2591a25801a5600a5201a5100a501824e1724a132461224202a3e1123a0d23602a320b14a091460192e0192d0184a040460202e0182d0201e01819018120181100b4fbc34bb834700b4300a4f02a4b02a4700a43b223f02a3bad23702a330094fa914ba4147009439f13f9413b731375d1330292f5312b44127029230084f0184b01847008433e03f0183b37037018330282f0182b28027018231c01f0181b01017018130001f 14 16383 6 63 11 2047 20 1048575
def cc_32_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa38a20a209e29e09a298161c6006006006006005845805614e44c14c04c04a14430dc0a1062041040021001000000000 0xb5e036b406d5805a901b4e0369ad88f4151cc3235054630853608a29813d80272fc4d510988184a03092e01180c20b80360306a780780c09019440e02806d00280a00a4c018bc071680e2b00c520369c06d35e92682a496248a0a905e0a6a41492628aec505d09eb9135030b406159c0270184d7007c060e40c190183103054a40980c0d04016688b00314198a63214056068c04a178922a044050480a091580a02a40544600a50005af01b5a036ac02d49b1a73534a6268cb8d08052f00a520347c068f5689ea11391a26ab04c4042f0085203094a4118141f0183d0505c060a40c11018213a03c060480c92018403e078064e0a02607014 12 4095 5 31 11 2047 19 524287
def cc_32_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc049188e18c18a18818808618608228205385205205205205204854613e43e03e03c13823613600b60a0081042021001 0xc427b844eb009b5f135d249b9892b89236f245012bdb056b58ab00952d429da4534149f5513ad026c0a4cb38976612d4403b940680c0c81818c802d8c056f00a018119e2680a4901520029389e49806062b00a5c34e056856c92ad12302a3e0547b188d415190095e052b40a55804a95914eb02955c51aa8a1029368c26a0a4b81496a101d03033500540c08d0458018a13c932702601840920692051014920182898049240501520482300127802d7815ad02b56016a548d3a89a54d34696685188f8151eca14a8e28c0a4f8149e8292e8c2520a4881490c503d03072340d40c1881b44030807c0700ca61404c 12 4095 5 31 11 2047 19 524287
def cc_32_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x84042021010807a2bd01e80f407a03d01c0a4282000e087003021800c00408200100060830018008103040060000000000000000 0x7e4587d45001b4c7c14c7b1407745801c507624c752401404c00c5e9345a92459914588e45600c528c45100c507f34e6734d8924e8824d8724c02a494d2458524202a4102a408415a811568014e6a14d8013e7f139711326f1315a12a471267a04e7904d7804c01849130457404201841018404103d390352601d090157214c600147014c5f0140293c6e134018186d01400944620140092461014070146204c6102c0181c 13 8191 6 63 11 2047 20 1048575
def cc_32_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e18e08c18a18a08a07e67e07a27a047a4603c53c03c03c03253202852802801e51e01e01e01450e30e00c1044021001 0x92472134701448d45800c504f24c02a401404c0184001818070149e25a9d2569c24e9b24d7f245662425b23a4a2360095e9a15a9915600952981467f1450293e5813a97136029329612e6612d2702d0b0252401d01819950150181100b5c8b25c862507e05c770508d45c9025c02a508f05c018508d35c8a25c02a507d05c018508b4588a45002a4c7c04c760408645802c504f24c7b04c7504000c5002a40018408302400b5082250029300183000a4c0094c 12 4095 5 31 11 2047 20 1048575
def cc_32_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd02e83a262841a1028408962240890224084161006e59b416d01b406d0165458055c15604da03600d413110c01166858016005801600016 0x8d358be03c0183000c5e00c5dbb45500c5200b56bb35500b4e00b4d02a4902a4102a3d02a3902a3502a31ac15900951a313dbf139bd1356c1310183d01839018350183100b5cbb45e00c5d00b5e00b5d00b4ebb34900b4200b4102a5d02a5902a5502a5100a4d02a4502a3902a31ba15d9a1598e155b91510185d018590185501851b635800b504f23cb503c0183000b5e02b5a02b5600b5202b4e02b4d02a4a02a49b124602a41b123602a355213db7139b4135551315c129029213603d01839b30350183100a4c00c5e02c5a02c5600c5202b4e02b4db124e02a4db123e02a3902a3202a31b014d581494d145af141ae04d0184931045018418d144009388d458ac45900c5100b5d02b5500a5e00a5da525500a529e24a8424602a3e02a3200956a5155ab14e9a14aaa1466c1420293e0293a02936029320092e0092d018590085101829018210181d01819018150181183034821440093401838a70340095ca545e00c5da835da33598e355a635102a5d02a5902a5502a510095e0095d0094ea514900942009419d13a811360292e029220185d018590185501851018190181100b5ea335aa235600b529634e6934d5223d02a39a123502a319c14a9b149801466914180136981354204d3a0451803d01839a003501831 14 16383 6 63 11 2047 20 1048575
def cc_32_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_32 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_32_6 (Nat.sub p 192)) (cc_32_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_32_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_32_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_32_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_32_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_32_0 p) (Nat.blt p 32)
def f_32 : Nat → Nat × Nat := unpackForestF 0xbd2737c0f2f49a80b4bb969372576e4a880b47b32736ad62d41e59935b306a028feb91f5714dae2835c134051bd5459aa29d5451804a5d2b5da70694ad4694a480947a06b540d5a811ad00350127f2a96a552b4aa4e9549b2a56a54ab4a9469526d2a4ba540a8093b748b4e9165d22c47a5c8f0b8e915a35ae3a4518a8b115141d1273a24d744990d161d1213a15a8304904941d0ab3a13e74272f7161ee283d94c7b280e8139d026ba04c758b0ea931d5203a0420126ee453179233814c5e48ada4d1b40a2f15a5e2acbc53978a6af1365e25cbc4b5780d2f0165e02abe4f57c9d2f9365f26abc0500499aa34e54494a891950a72a14a5428cac05150a12a015012568ad3915a5274584e4989c13115a326024456848a529240a242304528c8a4a5141e809273f46a7e534fca29f9393f26a020fce1269c14d38282704f4e09a9c03e0106e52d38a5a5194583229864500a5a3179282f24852d08a49e949312b028548c0a423008271d4943a91874a70e94a1d28c3a508749d0e9361f2883a138741b0081f024b20496065aa0124e024942916051260a04c0248c04908091d073580e6901cd00091b06258022941456008a302958052800c120141a01046034b004078040b8001f 8 11
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 192 bds_32 (dagTraceF m_32 s_32 7 f_32) (cur_32 0) s_32 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_0 : treeBlockF 0 32 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 192 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_1 : treeBlockF 32 64 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 192 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_2 : treeBlockF 64 96 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 192 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_3 : treeBlockF 96 128 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 192 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_4 : treeBlockF 128 160 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 192 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32_5 : treeBlockF 160 192 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 192 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
theorem nj_32_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 192 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_32_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_32_1 h1 h2)
theorem nj_32_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 192 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_1 (fun _ h1 h2 => treeBlockF_at nb_32_2 h1 h2)
theorem nj_32_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 192 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_2 (fun _ h1 h2 => treeBlockF_at nb_32_3 h1 h2)
theorem nj_32_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 192 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_3 (fun _ h1 h2 => treeBlockF_at nb_32_4 h1 h2)
theorem nj_32_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 192 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := block_join nj_32_4 (fun _ h1 h2 => treeBlockF_at nb_32_5 h1 h2)
theorem nc_32 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 192 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := nj_32_5
theorem lb_32 : LowerBin m_32 s_32 g_32 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0x55aa55aa55aa55aa
def s_33 : List Nat := [0xaa00aa00aa00aa, 0x1122112211221122, 0x50a050a050a050a, 0x55aa000055aa, 0x55aa55aa]
def g_33 : Nat := 0x11021502150255aa
def ep_33 : Nat := 0x40040a800000400000040a80000000000000000000204020402000011021002100200000000000000000000
theorem epk_33 : ep_33 = edgePack 0x55aa55aa55aa55aa g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_0, s_0, 4, g_0)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_9
  · exact lb_0
theorem sub_33 : ∀ b ∈ bds_33, 0x55aa55aa55aa55aa &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_33_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xe807403a01bc5da16d03603b00d806b0728d940ca06503281805c006003001800c006002d0d680b40580ac01600ac129b40d0001 0xc5c0f0540e84c0043c0e0340c8440b0340c8140b0140d12400c5c0c0540b84c0a8440803400c5c098540904c0884408034069240605c058540504c048440043c019240042401924004143525a34a563424e332423223a31a363095a2f9562e94e2d9422c93a2b9360292d0112a2a926299252312400c5e2205d00c5c1f85a1f0561e0551d85400c521d04e1b04d1a84c1884a17046148450f8440d8420043e0a03d0043c0783a070360403503834004320302e0282d0201e0101d00f4fb5b4bb134700f4300e4f0064b00e4700643aca3f0063ba9a370063300d4fa714ba414700d43a113f9a93b90937891330052f8412b7f1270052300c4f7c84b7904700c437483f6e03b628375b0330042f5602b50827004234901f3f81b36017008130001f 13 8191 6 63 10 1023 20 1048575
def cc_33_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa828289a208822088220719c0701c0701755c1704d11244110404a62809124090240902048020008 0xac34642cf524065cdc4ca844603c2c34e524e05cdc54cc445c3c2834065cd054cc44023cc834c140993cbc40843cac44582cac14b524b05ca854744c543c24348c348c34a14a9d46993e9532904a8846843e8032 10 1023 4 15 9 511 16 65535
def cc_33_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa42639824290222881f37c1e1781d1741d0741b26c1a1681a068191641902f8b0158501405014005 0x2f14c9a4f10844b84917814b44900414924d2c124010b2b02ca80b28a40a05327124948c2914a9e51a693e984ca592a9249a284d7a115c83d5a0d4d02d1a096401e8e076292486151c04c581100c3c180d21854841320844010f20034 10 1023 4 15 10 1023 18 262143
def cc_33_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x9419409219018658417e37e07e07e07a27817617607416e36a26623d53c03442a52432402022001c21631600e40a2005 0x29020a20428010fad73e350f697006509e0427010018e3ca349a043b14cea1326020960825010e2d23834092040042c06070042c060700e5efc96bd2560394bc24eee92ba246e6908063ee48eb7a36018cb692e084b7702e0c0b7701eda066a812a60463010d64914044010f00c249e5530144031313834010b2f14c9a4f13044ce4918024ca4900424924d2c124010b3112448110043c030511824010727954c05100c4c440d0042c 12 4095 5 31 10 1023 18 262143
def cc_33_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9008e18c18c08c08c08c08a188188088086153a5205014e14e04e04c14a148148048048046144144044044042134701a 0x30258ea130062e3a834008780357a80ad4f95601aa53c53a74a54e1469b284014fa689d4c93600a65004b81496cc05a970ad2c13a54214a03a9306d160aa2814b702605042dc05a040a80c5c76068010f1580a2a0242f038ec5300c0801924018b88615074261984400878200d2452d482568f49d1c90a351d462368b25d144b5b49281122018bd1216a202b00c528709d0c12a1423420420087d060ea081b004328104cda096000f0101d 12 4095 5 31 10 1023 19 524287
def cc_33_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa0aa0a81a80a80a42a40a217767607607607607607606e46e06a23f63e03e03e03e03a23a0381361322301018000000 0x4442f040b8040020a5e14db72958451b00a2ca92e5b2440317afc2d5f056018a57a13af0268043eaf075760d802195d02e84055720986c115c01eb703a03172c82a5882cb00480108168080053e00a7b444d402994a12e5924403178062d00c56018a56a13ad02559846af084010da881ad702e830555a0983c110041e0083b52532a0a00042410268208c160080043c01ebc03d6807ab00f52ab69d54d2a9da353342a247c018f6949ecd1396f26b484c40296d19250087c010f402175102900844010864c0f2b812 12 4095 5 31 10 1023 19 524287
def cc_33_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x9809806d66c06c06c06c06446406216206205e25a24e64e04c14a14a04814804424404023e107c060060022020001000 0xe815ae7156e614ee514dc6145b71420185ee305ae205601852e1046c60450083eb403ae003600832df02e8602ade02631022dd01eb701dda25c00a50d915cd81503024c7614cc804ccf24c33144cf13d25135cc04aca046c803ec4032cf14033340cc14001b50ca03000a4cc80400084c01c5edb45ad745601c52c634eb834dd624d00a49a724500a41d514ed414dd314c9d14974145d2142d1141d0140ce13dcd135cb05ac9056c704ebd04dc703ec6039c2032c0031c4140c304cc104c 12 4095 5 31 11 2047 20 1048575
def cc_33_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xc78c41c40c40c028da8c08a188186182280149c4804804804424404214013e10f80c10c00a1081080042040002000000 0x6d78036b401b5600da941cd3a0c69503346811a14048f80147a0093e0049e8024ba022520092200490c000f5060726f0357f8188020b54604a8c019318088060e0030406201000caf006575e62aa01952740a532c5180127c009324c097184488030acf30557e82738c129f808cbf0420041f0060e80306c008327d8172240a9f404c3f02200c0f0060740306801844218aa10d140c00200085c79a2f007175f06baf13596b9aabdcd44034ba00a5900d2a802945ec2baa01593d0aabd45440329af414500c2f0061740309cf304900c21006105ce074c9036004170020892e03c5f0120e9a2178041da0801d14c3a826006d79e26b4f035600da9374d397869aab23d0051cbbc8d401462ee14d760a29e04f5d6272ea1354d898b98129ca092c70465e020b1c0d9c206a9601e2e80900605186068c10440041e3900d0ec29830140 12 4095 5 31 11 2047 21 2097151
def cc_33_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xf05e03b0f60ec1d83a0f40e81c87906e286d08210420841082103a4740d885b0a0140280500620c010410801 0x9014c8f8408e94c005440052418120338208c24d8aa4a8f2468e24500d5e8d95a8d15600d528c94e8c14d0053e8593a8b936005328b12e8a92d47029330214d81d8a019898150d81100d5c87154868188601400520328200063e0063d80a350063200d5e00d5a00d5600d528894e8814a879468594200536809350052e0052d46829320214d01d8501984815078118284c820400053c0053408034 11 2047 5 31 10 1023 20 1048575
def cc_33_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x9619609229208e28e08e08e08e06366206206206205a45a05815425024e14c14c04c048244244044044038601c000000 0x8e8a20024f27a2687504c1782050496a804ad3f24e9f126cac9162a4840195e9e0ad4ec558032a53a146958a28024fa2027539136004994e04ba2a25a9d01d9b80ccd8054620233325c005284c8172620a12504000da84900c00149923040004a60bcd32462987504c768a60cc1124a295241469189f47c4c9da07a2003500e2f4d116a608ac01c52959a7458d365e49a00a49819228029065c2b52d156960a74645365827d2b1398f0994704c65409d2904d94026218124e808b2704293020c88101d807acd035 12 4095 5 31 11 2047 21 2097151
def cc_33_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e147023811c08c139e5c44e207103881c40b38580ac01600ac23cd1e00ec27413909c047383801c00e006c234102c0084040001 0xb001e57c0c2b82795b13000e2f007148036bc01b5a00dab006d480169c00b4d00d2f0029480149400a490052456091801483582360051ac1c4f6c22735e13585898aac0f6ba0735a03557818802d300149801c5e00e2d007158038a401b5e00da9002d380169a00a5a00d2b5609380149b5823e0051c8028c8014635714d880a4c0c516ac2835504d5a024a9c116a80820193800c901ac080034bc01a5da592a80694a824952e2460051f0028c8032ad4b155a90a74f052aa228d1b1420049f0064e80326c0093200c970064b5220526a0215000ed400669e02a3f01100c9a002570032a843054a5a2f0071769a6bb47359981aad30d44034ba00a5900d2a802944032bc0195d00ca752c5240328401941a009d4b44d80125c00922a502ea24164f40ab4905100c26bd011520032690110e8261d84f0036bd4735aa31ab006d4a7069d1834d8391e8028e68a46a00a319f8a54f85265828d181419609b4e84d5dc09ace0453c01ed100e68606a840314780c9a00440324920134 13 8191 5 31 11 2047 21 2097151
def cc_33_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208208207e27e07e07e07a24b846240340034634034034034001a000000000 0x17203cb88185b84f2da26001c5e00e2eda9154038a401b56b51aa806d380369a01a5d00d2a8029240148201a3d0051c8068d4014634713db989cdc04d636262f103db781cdb00d57e06200b5cb412e003172d06b801a5c005250069180347d6823900d190068c6d48bc01c5d00daf006d740369d6a34900da1006d06d24bc01a5db392e002964034aa01a52005288029400147200a31b30aecf0566602ab65151b202eb8c165ae0ab63051 12 4095 5 31 11 2047 21 2097151
def cur_33 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_33_11 (Nat.sub p 352)) (cc_33_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_33_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_33_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_33_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_33_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_33_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_33_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_33_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_33_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_33_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_33_0 p) (Nat.blt p 32)
def f_33 : Nat → Nat × Nat := unpackForestF 0xb6139b883cb8830b6135b6039b693cb6930b603500b4bb1b49b1a5eb4239b1a5cb195db1951b185db185100b47ad139af83caf830ad135ad039ad93cad930ad03500a3faa23eaa14daa141aa04daa04100a37a794ea7946a7819a78150094ba4b5da4b51a4949a485da485100947a1b5aa1b56a1a35a1839a18350093f9b25a9b2569b24e9b24d9e9349b15a9b1569b1469b1369b12e9b0199b0150093b9145a98a5c9885c98850914569124d9115a911569113e911399104e9104d9104c91042910419194a919469193e91040009378f94c8f84089a468e94c89a458995a899568994e8994d899368992e8992d8981989815009338494e8494a849468615486018860148494284819848150092b7fb4e7fb4a8204c820407fb467fb427f9297f83d7f831009277d04e7d0467d02e7d0260084b79b5d79b517995d799517994579849008477535a75356752357514d768407514575139751350083f6e95a6e9566e94e6e94d720346e85a6e8566e8466e8366e82e6e8266e81e0083b6345a6c25c6c15c6c150634566324d6314e6314d6314c631426314163140679406313d63135661406305a6503063056640406303e6303900837619406184c5b9466084c5b9455b85a5b8565b84e5b84d5b8365b82e5b8265b81e5b81d008335684e5684a56846580545802c58024568425682e568260082b5134e5134a5414c5414051346513425113d511315112551029008274995a499564994e4994a49946499424993a499364985a498564984e498424983a498360081f4025a402564024e402424023a402364012e4012d4005a400564004e4004a40046400424003a40036400264001e0081b36a5a3db5c3db503da5c36a563ca3436a4e36a4a3a94c3a84c36a4636a4236a3a383483834036a363681e3681900817359240125a012560124e3392401242329240123a01236311240115a30144011562f14c0114e2e124011422d1240113a2c124011362b02c011262a02c011252394a282402814c23946271242393e239322392a25230239262381e2381d01124229240105d200542004c20044200340105a010561e92401055010540104e1b9241b85c1b8540104d0104c1905419044190340104a179401784001046151241505c1581415054010451014a101461013e101321004a11834100461003e10032010440e0540e04c0e034010420a9240c8140a8540a84c0b0140a8440103d080540804c08044080340103a01036049240485c048540484c0484401035010340102e0102d0101e019240101d008130001f 9 11
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 372 bds_33 (dagTraceF m_33 s_33 7 f_33) (cur_33 0) s_33 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_0 : treeBlockF 0 32 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 372 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_1 : treeBlockF 32 64 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 372 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_2 : treeBlockF 64 96 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 372 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_3 : treeBlockF 96 128 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 372 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_4 : treeBlockF 128 160 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 372 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_5 : treeBlockF 160 192 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 372 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_6 : treeBlockF 192 224 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 372 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_7 : treeBlockF 224 256 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 372 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_8 : treeBlockF 256 288 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 372 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_9 : treeBlockF 288 320 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 372 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_10 : treeBlockF 320 352 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 372 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_11 : treeBlockF 352 372 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 372 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
theorem nj_33_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 372 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_33_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_33_1 h1 h2)
theorem nj_33_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 372 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_1 (fun _ h1 h2 => treeBlockF_at nb_33_2 h1 h2)
theorem nj_33_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 372 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_2 (fun _ h1 h2 => treeBlockF_at nb_33_3 h1 h2)
theorem nj_33_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 372 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_3 (fun _ h1 h2 => treeBlockF_at nb_33_4 h1 h2)
theorem nj_33_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 372 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_4 (fun _ h1 h2 => treeBlockF_at nb_33_5 h1 h2)
theorem nj_33_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 372 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_5 (fun _ h1 h2 => treeBlockF_at nb_33_6 h1 h2)
theorem nj_33_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 372 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_6 (fun _ h1 h2 => treeBlockF_at nb_33_7 h1 h2)
theorem nj_33_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 372 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_7 (fun _ h1 h2 => treeBlockF_at nb_33_8 h1 h2)
theorem nj_33_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 372 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_8 (fun _ h1 h2 => treeBlockF_at nb_33_9 h1 h2)
theorem nj_33_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 372 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_9 (fun _ h1 h2 => treeBlockF_at nb_33_10 h1 h2)
theorem nj_33_11 : ∀ i, 0 ≤ i → i < 372 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 372 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_10 (fun _ h1 h2 => treeBlockF_at nb_33_11 h1 h2)
theorem nc_33 : ∀ i, 0 ≤ i → i < 372 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 372 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := nj_33_11
theorem lb_33 : LowerBin m_33 s_33 g_33 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0xff0000ffff0000ff
def s_34 : List Nat := [0x5500005555000055, 0x3300003333000033, 0xf00000f0f00000f, 0xff000000ff, 0xff0000ff]
def g_34 : Nat := 0x11000057150000ff
def ep_34 : Nat := 0x40000a800000000000000000000000000000000000000020400000011000002100000001100005415000000
theorem epk_34 : ep_34 = edgePack 0xff0000ffff0000ff g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_34 : KnownBin bds_34 := by intro b hb; simp [bds_34] at hb
theorem sub_34 : ∀ b ∈ bds_34, 0xff0000ffff0000ff &&& b.1 = b.1 := by intro b hb; simp [bds_34] at hb
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_34] at hb
def cc_34_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xd20690320b900c416203101880c405d16e81740b80dc02e016c1ae25702b815c0ae0570290b480a20d1028814409e129980d0001 0x1085c0401500f84c03c1100e8340360c00882c0321700c05402e1300b0440120f0099300200d00a03a0240d80882e01e0880685c0181500584c0141100483c006090020540060503715e0da5483614a0d45183493e0ce4c80312d0044a8321260c44943085e0c01742f85c0b21682b0560aa154248540841482004e07a1341d04c06812819846060114178440521081403e0460f41103c0380e80d03602a0d4070340100c80382e00c0b40281e0040767634f9bad2e67b47948d0e4aa4f90e92e382478bc90e2723f86c8ee10a377e68cdf214f7a252dd794770850db013f67e4ed8e9375fa4cd7212f5704ad409274ac48d2404f45a12d0d84741010cf703f3b00ecd303730a0ccb582f2960ac910271be08c5d81f13806c3881700204c0001f 13 8191 6 63 10 1023 22 4194303
def cc_34_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd8b5b0b0a2a0a0a0a0a07d787878555050505050502d28282828280500000000 0x3f5cf95374494f1734f0ebb36e573854dd1363cd4d325cc552c4c90f1634b972d54b132b3ca8d275c995254c9111d34 8 255 3 7 7 127 14 16383
def cc_34_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8822088220881d5741d068d46501314c1304c1214812044510404882008020080200800982000800 0x2f0a9744cb8225b0f2d0696050a6265710240b8f84c6222260f0c068101ca89c504c268692d20a6275210a88753c369c174c08820352816902e471323089143c881a43071d8890438 10 1023 4 15 9 511 17 131071
def cc_34_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c08c08828048008007c27c07c07827807427213fa3c13c03633222c32822041c21a11431211200c30c00a10a0005000 0x1f49e3a03c7a094ec119d017330227a460f20b1dca83b12074460060b00c164ca5e984b52495a452946a4e8c4950e91a192142a3e84475048e6051c3fa367e464f88c5ed183912e0525af0169d42b3982e0705ae6079c80cb201262022a8111c124298546f088ae151600a2885414068820514022098246b4809e150ec1e090244e0a8220d13422341444c0a8360512c22332304a0a8ca0b18c162f0543f098641109c1e0c834 12 4095 5 31 10 1023 19 524287
def cc_34_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc54993b2604c0889102204408811022030a584b01602c040c80100200400800841001843006008210020002 0x7d238832304805c5e0542c04c370440903c1d034ba15ab9156b812eb712d7212502122b405eaf05aae056ad052ac04eab04aa8046a5042a403ea303aa20369f0329e026720259d01e0201d9b2489a2449735c963509525c942509305c77014902388f2348e0348b4588a4508924c882408323c8313c7d23c8003c 11 2047 5 31 11 2047 20 1048575
def cc_34_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc3782e0a9a4c290510a01400800d19a0340680d010520040080100200400610c018018c3004108010020002 0x800497a11378af6e95ad82ada654b40a76694acc28d9650b289f6393ac626d8a4ca74970312dc30bd8414b04255f846be07d780cae0155b8297304c0c085cc0b4f01543028de171940a31824b64916a9110c245984cb2089620f2c01a2c01caa499529029c1e530344103836072842650044 11 2047 5 31 10 1023 19 524287
def cc_34_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8b8b8b8b8b895909090906d6868535050424040404040322928281a11101002 0x1b8d736da86d25cd94a1261735ca66b144d5279a84d1dc0a69238d14691c0d33c9e67134c929990512001e6224893088f205301204704c 8 255 3 7 10 1023 19 524287
def cc_34_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x860c302102fc3781bc01e00ec17603b01d02e80720b901c80e40720390159cac05602b01406a0050026093009024802401104022 0x7f8447a8247ea407b23c7e2307584c7303c7081c7c2407a8247993c7ca4a7ba467b23e7a23279129789217804a778467302d7082a77026768255e81e340127584c7503c7481c730440183441a300d820708440181490b5a8f3568e34e8d3428ba398b2318a95a8a1567293d7013a89136881355e12e339228685e8485a84056818528104e8084d8004c7f04a7d8467d04576044740427383e7283d7202e4f82a71826040227101e7001d 13 8191 6 63 10 1023 20 1048575
def cc_34_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xebe8dad1bbb1b09b8a7a71706260525050424040402b28282828280c08010000 0x903508f85c7b8347b0448e8347a8348d9347e0447e834798348ca4c790448c0247884441824780448701477834770448983c768448883c87a48870488604c858448503c8384c830448282c820247f844 8 255 3 7 10 1023 20 1048575
def cc_34_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8590320621bc5782f05c1b05602b0d60a83502815009c338260cc094318a304608c108a00be10f808800800 0xa01389f9349e24c98a34938249c0349ca489b8489aa3c99a3c98a40930340e93496a3c958340ea309503093a40931340193c0183ca435ea3b5aa1356a0b529f34e9eb4a9db469d3429b25e9a2529924a9824691a3e7123d9793d639393f935971319612d949259404a928469203e7383d9202e9182989022880217c844878347c034 11 2047 5 31 10 1023 20 1048575
def cc_34_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8588700de1bc1782c1d80ac3506a0540a0538660cc0981286310fc1c0380510811002004008000800000000 0xb0240afa3c8982488834a5244ad04cac8449c8348701c74838aa05ca98549e24c988343ea387584c7f844b535ab4356b3b4eb2b42b1a39b1231b094aaf146ae93eae13d9193570132ad85eac05aab856ab052aa84ea904aa8846a8042a783691835a702e5182aa68260e022a601e7001da5244a48449ca34a335ca2b50a215ca1950 11 2047 5 31 10 1023 20 1048575
def cc_34_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xe41c83906c3d43a0730e60c83887105e2bc1782c1d61ac15069097e282500810c21802084004204200400000 0xbeb5cbe3508525087a3c752387ea3c9382404a348c23cba030b914cb89440493c4003cb7034a495cc1b5ec1352c0b4ac0346bfa5ebf25abda56bd252bca4ebc24abba46bb242a623e72a3dba93db99354292db8129b792562921b685ab6056ae83aae039920367283192026a78255f01e348129a834b4b50a505caf9449e034b313499834b224c3e8249682474814 11 2047 5 31 10 1023 20 1048575
def cc_34_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8178ef05e0bc1782f05e0a8b502815009c3382704839012024040480100200400784360600820c210410801 0xd004ccf83ccf034cd83ccd034cc82ccc024cb81c01844c703498834c704c7503cc381cc703dc383ac6836c6035c383401814ca14dc314ad2146d1145d085ece85ace056cb052ca84eca04dc983ec903dc883ca803ac8036c7835c583474032c502e5282ac482614822c401ec301d8fa44c204885234752348ea4ca4844 11 2047 5 31 10 1023 20 1048575
def cc_34_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x8264101f84f42780ba09c82e01700350da80d40641b105880c40600ad0d680b405a02a0d482a0109204001040800010000000000 0x1c234ee01a16f48f5e846bb813dda09aec412b5408d6002adf813300078d6025bd240af8143fcd024c0488e034d99220dc511e6468f3230dc1206dc8d36c07037340da1186cc4c35e049af130d89206c00f35c049ac350d59a06a84c0064980304ceaa2f75116b9e8adce452e61af720d4b4e69d8834de39277189378a499782499d922f1090b86483be240de11eeec8d77429acd149438a2ee45076a27bb2135d682d6a415b5009d9504dd401f69c0e748065a2031af0154940997e03c6a012d2826634093460998c034 13 8191 6 63 11 2047 21 2097151
def cc_34_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xe41c8390720d87a09ad340680c0970ae05c0b8170264444880f11c134268092101200400708640c018011001 0xee238eda30208207503c98834f615af5956f514ef494dd3945c3142b093a941366092e36122f305ef185af1056f0852f0046d3845ef83ea903aef0367f032ee82e5582aed0261a022ec81ec301deba48eb244e6b44e9a5ce9250e895ce8150d5854d6034e6b48e12307c230e0930e0240e5a34e5134e48387ea4c9e24cdeb4c7fa44b0038938247c234e09347a934 11 2047 5 31 10 1023 20 1048575
def cc_34_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc198330660b8b686d0581b01602a1540a8150271ce0374680b116028248490120186300600630c018011001 0x1fe2387f48d1fc1387ec4d1ac0343acd10eb24c0b0d11f52340b0531f213c7c44d20745e81114a0335e808d69ff3567e8d49d934e650d35f924d7e09153e23d7dc8e5f62355d88c5f414d7cc5148d13d7c04e5ef13532c4c5ea04a7a4125a8046650105a80367800d5ed03465c051a503468c111e824879c91197048734111e503c7900d13c24c3f4900e9028 11 2047 5 31 11 2047 22 4194303
def cc_34_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x9409028e157c5605415405214e24c14c04c04c04824804804804804804233a43810d60c00c00c0063060060060060003 0xcd721e13800c1721c45e8291762c35d808d65cf3558a4d462825d5f89654225589c9462615d374564921558845462014d87c5161d05e8581761d04e8701261904285c105eb03a6a40d96c02e450088b901a1d405a1a05c8601710f2485289100305484c932122408348e20c230160081a004c7341110a03c4e40d0030148545760915a86455a171553084b86d12285817a1505d850139e104a844119960428400f95603a83c0d9030328380b8ad02a82c0984202282807a0901d680d12062348144d1a035080497200250 12 4095 5 31 11 2047 22 4194303
def cc_34_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xec3ec0ec0ec0ec0e03e00d82d80d80cc3cc0c81b84b41b40b402e22c02c02c02031c11c01c01c01c01c01c0046040001 0x6801323a03c8d40d23b04c8e8111390344380c16e02c8d8132350444280f2330347b40e9ae0365b80ba3202210c0624615e9145761c155824549ec14a6b45196d13e4544c8ba12a1e049a440568701564304e9081364004c78c12a3f0468f81163d04467410a3c03e8e40f63803c5600ea370368d00d6310344240ca3002e2bc0aa2f02616408a2e01e8240762b2388a88d1ac0345241105e1548945322414488c4f2221341dc0505e450 12 4095 6 63 11 2047 22 4194303
def cc_34_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xa009e19e09e09a298198096163a6206205e25e05645415405405215205014e14c115c1401020e10e00a2043040002000 0xc4d25c14c96c5100312420c4c27e35e9f4d4a7c34a9e8d1a5d23d9648ea782369d48d67415e9cc56a6f1569a454a6714e99452a6414697c50a5e13e9744f65a12e9644b5620394580c4c501d960066570150200454a2448781124704a878118c401e1c00490f35c1211524c0501205709305c8b917a1545d754d3655349950d15fa3415209365324a9489265124894091a4f2459389117a2419345764b1552645364a149924514d314191816a4505987415a1505187411a4404530c0786e01291c9221a044860151b004465c0e1cd0448ec0f2360349040e9b0036 12 4095 5 31 11 2047 22 4194303
def cc_34_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xa299919089888180807270707070705b58585858583530292821202020202004 0x2802893f8489c09a4d04d27b2993c93c9dc9e4ec0c2726b938b509c1284dc5326d2893613c9ac0c4d4052684713313c98cae4c45526103130014 8 255 3 7 10 1023 21 2097151
def cc_34_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a08438408028007e17837617416e36c16c06c06826806615c55c05c05a15815805615605415215205013ca01e000000 0x14fb50a79285140829c4714482004c905348f2880614c82400c9e50c082962980193ca14180368f2854784003c4ac122e84f12a2694804ca3c2203a0d28c04945a4004c1250e0928627808024a352551491a8947d44232a1494cec4868407b418355d01681e096b56bd5a35aab9ab55ad4aa969d5434aa8da3544d0aa04b54ea56a6d2753090a9547d2d23da5c9f4bc4f69725d4a9299e0914ea4869407d4983da481e1460e47f06b48832a3818d040c17305a94825 12 4095 5 31 10 1023 21 2097151
def cc_34_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xd41a0721640c818853f2604c0889102204408811022030a584b01602c040c708e01c0380700640c018011001 0x25c14c2000f01b0301f44e2e235eb84d4ae034ab7cd1ade23eb748f6952359648cadc15eb6456ad8156b4c54ace14eb34536c214cb0452ac0146afc516be144af450abc136a544d6bb12e9644b56303945c0c4c701dae8066b9015070046b7048ad8112b335cac8d42b125cac0172af050a788d2ac234aac0e2aa034a708d2a7458a99142a504ca90102a123ca340c28b020 11 2047 5 31 11 2047 22 4194303
def cc_34_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x9062288220882027c5f07c1f07c1a564590641814d512441013c4f03c0e1380e0380d10e81204001 0x13c924b18a64ee4d2db2996d144ac52e5ae532d62894f134b540c5a8052d004968134b21245a4912ac46968838b3c1a4b65129626966024b2c1c588092c42496524eb25215908eac746d6312da5892d8a0eac306cb202946410cb65129c2692e14c 10 1023 4 15 10 1023 21 2097151
def cc_34_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a26f66c16c06826616606226206205c35c05c05c05c05255205205205205015005004a348148015a1210c3082042002 0x300138bfc4c31b45ec6514b0624dc0892b17246c549171415ec4c56b0f156c2054b0714ec185370513eaf44eb0413697c4cb0312ec084b4cb01dc04066fe0150a40466c234becd428025c9ec8d266234be00926c248bd8122f5044bcc932f22449c08f2f1028bc0092662409a08f2e9028ba00900903cbf0d6afa356be4d3af7342bd097aef25abb895aed252bb093aeb24aba891ae7242aec8fa5d23db784eadd139a5c4da5d131a5c49abc1255d40f52c0352140b6e6029b940949f021b2c4f2b1144b284f2e3048b24532a1134b205329a134ab0532d213c 12 4095 5 31 11 2047 22 4194303
def cc_34_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xc86b71602a15409893024148088510220440881101c3380700e01c0380700830840c21803002200200000000 0x37044c800f31f034cf917b3d45acdd15b32452cc0d6b2d356c88d3b0334dcb0936eb249a8c9172b241ca88e728231c9c56b25156c9053b0714dc904fb22139c5c4cb15131c84134ab04921c1171e0417cc0f5b2035c705131a244c485131814cc5853312350c4497310250c385330d13cc304d30b12cc28063090149a08e2ac2341040e08e03400c5126613ca704d003124 11 2047 5 31 11 2047 22 4194303
def cc_34_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8a8a8a8a8a8a8858080808056504948483a3130292821202019111002000000 0x19e35cced2e674943390b99c050cbda266c8e33546993134cd01c6660d33169997b50cb9284b6d125b49994824c99a8006930032999193c 8 255 3 7 10 1023 21 2097151
def cc_34_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xd4390f10e20c03786d1581b01602a1521a414829052090b2024044288110210c20748e81c0b80700e01c001c 0xd244b35e244cc45134813cc2c4935b350c604d316144d1c4f30b148d584f355134cf0d732f144d484f351134d400634f014c8c5129c134d244d34a34ed20d0b4713dc8c4d66613cd7d17b5d452d7096b5a256d6493b5824dc8891702242d5c57b5415ad4c55b4e152d3451b22145d304fb4b13dd184f2c113ad144db44135d0c4d265132d084bb0212d33407741019d0005434011 11 2047 5 31 11 2047 22 4194303
def cc_34_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e0470238108584042021010808403d15e02f00741370db80dc0681b209900b845c02e01586a424e127013809034802400144002 0x31234cdfc8e37e234df40e37c034de48e378234c984d377038dd80d36c34497091373024ab08d36a038d940d26824cda40a364024970d036c238db08fac72327d40b5b7025da88e3692342380d1b61440b01303c03d6d80d44123cd944a364124e0d16b81456e00d7b7b35ade8d5b75352d08d3b0634ddd092772241aa48f77123adc08e76f238db88db6d235dac8d2e7231d6452b58149c9051b06141c904db4d1357d0135b50452340f76803ad9c0e766038d8c0db62035d840d0a5031cf05134a13c 13 8191 6 63 11 2047 22 4194303
def cc_34_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xe05e00e00e00e00cc5cc0cc0cc0c42c40c40c40c40b05b00b00b00b00b00b009869809809809021200c10c0042001000 0x1d014ce7ca253c4d392031c5814e6ca67345126c279c8818e280a72c51003249ca14ce4ca27244f3912683b814e1c2e71a1338c089c583ce281a0860738729bc3145ea52ef2a96bad4add5a55ea8af752577a829dd394de98a669c52ba528dd2145e88a261050ba127dcf13de749e5a64eb9c26dcc935e609a4d24cb9725dca92d34c0ef2006b8f033c7018e240b7100578502821011c39a2638d73824a187348 12 4095 6 63 10 1023 21 2097151
def cc_34_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a0c5022811408a040160010008004002001000762b909b844e426011088803c21e00d08680205100080010c0800010000000000 0xc5705845cef4973bc250eec573ba150ed8d73b5350ed0973b325024c1724c15c1781524c04d148117be45ee5d177d035ef3cd77ce35cdecd6737355f34d4bcc351f28d43c725ef18977c525cbbc966ae255f0894bc1251f00943bf15eea8577bf14eef8527ad142eac5075a13ac944dbb905eee0177b705c2bc16492055ec814bb1051ec01424b04d87c117ae15ce8c4d3ac15ce1805003154e1c0532f144e804f39b134e500638d014c385339f13ce684d39612ce4c0638c014e5852ba3146 13 8191 6 63 11 2047 22 4194303
def cc_34_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xf81f0392f20e41c83906e2c4d88310620bc4cd942a80500794d11a02c4580b00c5180300600c004a08010001 0x3e0471efa34c2c9c7bc0e3dd069ec83cf601861c5332f2893613ca789a08606077029ea138f4c987c697be24bbdf255e55296b892b2748df0956ef8aafb853b54295ed946c4ca17b44fad9275eb9369cc997ac4bb9525a6e81df540cfa4054590238935cf252e788943bd0b9db050cf1ae790973c34a1de05ced4286b652326269ad93af2c9b4e0d73c94b9e4250eec2e768143c46b9e1b50ac52e774173b30a001b5c 11 2047 5 31 10 1023 21 2097151
def cc_34_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xb21d902c81601ae0d702b815c0ae0570249c9e24e027013809424a025012808c246023011808c03c29e0042c1c10c08018000000 0x1fa4605980e08d8183fc03435e270ff4d39fd9a13fa24e7f2484fe08f5fb91d3f62367ea46a5984a4df890b7303d65206abe00b54c812c2045e83c8a506cd7a0d1a940734d80a695060d1a0b1a2c1525e8244b503c95a0492940824e80e49b0188fa0291eb7214d65028abdc4f54c09aae712d80825300c4952f8909650392340625d80b601015401029800050ffc099ff012bf40241d0042fc4971f81283ed35c7d86a0120171f50263e90447d0078f9c0d1eb22f3a945d67c69afc8d25f79a2b7534156a49afb8925f5922aed2417c62b4f88565df8ab3a915177e28cf845152682ea2005513209af98125f28228ad04175c288eb05519e1ae3123505624b89c09404982e058050 13 8191 6 63 11 2047 23 8388607
def cc_34_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xebe8e1cbbab8aaa89a9898988a88887a78787878785550424032222019181803 0x8229120f9447f6090d782483a9120e0487f4092082347f20920ca4c7ec0920ba4c7ea0920a02882609208b508209420723c81a4a2061248160a205024006911fc0240068d1fb8244b85313313c24e091fc14c7ee4f07492c 8 255 3 7 10 1023 22 4194303
def cc_34_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xa209e29c19c09c096394194059e5805805425405405405024e14e04c14c04c04a14624414214014004003c205c021001 0xe902824e04896c5113411843b02c8740403a80f226a2f44a4528926b511cd5a231a744534d84c68b014d0a2112f44125a8804ad0fc94a1f12342624587a47d0148f5ba0a6b2a1455c02729f04c575896c3c12987224a994484c081e9320352f005b0e00a61b8128fe02186a0910d0112189ae43025c8564690b49321501242b3508524a000c930019262ac2441fe0884c40d219a2f43245a85e8ad0b914a131a740634d8584b50a095a1392740824d84e47d0988e60c11941623184a29ab04525518a2c241415be2529e84861182695204927608b088104fc01e9bb03530005a4c0095fe8123fc014 12 4095 5 31 11 2047 23 8388607
def cc_34_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xdb5b0350e81d01a0340680bcb782d1581ac3582a0d21378604c0180284484900e2182284500a008608400800 0x8d2d7632b5a8dad5a35b558a6d3a0d3428d497a34a5d8d093a1fa4a8ce91a04a428cc8fa32a3d5c24e53e9315da4b6321298c2495349213040f49a0352f40b6300298be09481821822d321825c8568d22d1388b24d22c0388ae0d2182448aa12216a345384d07584c2788f22eb5e8b8d6a2db568acd4a1eb4e80ed362a25e8a694a2324a88a92613a4680e90613a3687c8d55493d8a44e62893557a4c57c92d536494fc84d3781149f03d8a00e6278352a00c4b382923808618a44898d122594481c8d22435083a9720ca3482e91207248888122218448208f218b5c 11 2047 5 31 10 1023 22 4194303
def cc_34_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xf81f03d0e6ac8390310e01b47606c0561a83500cf180300508a01211c4304600a11402044008010008c00800 0x23e89247a24e8de4851208ea3f91b2fb12d53e24b1f80ea3e01b1690292400431e00e23c8124782400066b91e89423b81c00325c53c2685289523aa2f46645d90c6bd214d76421ae45c35985e6ab20cd4a401a8c7b3508ec4bd1a89763b1274752498da4851ac9062391d4282368e82bab64565570aac731515f425aa744963902e9580592840ab1c4144b401491e0218de6a11b89723612e10e04829208800c952081200032344e046118c0b23101010a03c 11 2047 5 31 11 2047 23 8388607
def cc_34_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc0ba1b05b00ae19aa9819809805de5c05825615225015005005005004a34a04a048115a1211201200e20e00c1025001 0x9c01218413c26e2692781324e82213903446604925092a3b92345523e838464b8c4a53f890c9b03d93406a6100b51901290e34c91c8bd1a5176199a6ca334994468b158d064992d4922598ec4ad1a49463b1234912458a847d06c8c95a8a6ca114994028ab4c50571094a7e12129009b27c12a4e024c9904893008d25c1164b02215604130605a4d8096371224940488d84a90c4d72089a840e23891a2992305113609e10f2309266bd248d763a9aac653528926950b0d1a4892b47525592049d10492a4792341224291c47d1948f57e09eaa01355de25b22c4a645092a731212d40724840c4bf016c8902991004a424086089ae43135c8f44b90a84d2241244292448564692080e24081a47d024 12 4095 5 31 11 2047 23 8388607
def cc_34_37 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e04a165012809404a0220d0438204102002e087003801c00e00662b109784bc05e02f01780a855402a0024c1000608300102002 0x12fc8e25f11a3261349600712a40d25b12630b23c9742512e4492578144a8024624680d785218d0a04b514096c6952d0d19af11cbcb23189627307c4c50281e9ca0359644712c48d25809c4af134358068724510d002624103d39206a65c8f2558944aa1249520512a00926422ecc645a9988ad329156649af4c835d98e69d318d3625124c1e2418ac47b3148ea6211ccc323898446d3048d66011a4092316ba292c64505ba89ecbd13a9782732ec4e25c09b4b7135966268c204c5020269c80453f407b2b80ea5681ccac03894e06d2980d65281a1960318604b8ac49323b922149044 13 8191 6 63 11 2047 23 8388607
def cc_34_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xa627b67627417217207206e26e06e066466064164064031a3002e12832802612602412402021651601600c5082004000 0x4e023c9be4613ad17a7522ecdb45598c8a53a4d5a6d9aace834e98c69b1708f67391cce6235824462e0c535980a2b7b13d9c62733884d589898a0203d9c20733780d4ce81880335c9aa4a000cd720822e4d535c8604b9354d3a669a138213d65c26acbc5126da2f4c745d9b86bd324d766e1a74db349998685328d066d12f4d925d9b04b91049661792acd72529ac4a3350942698aeb5415966e2ab348545c089eb2d1359a20ba78c164e782acd005196a269338d72669284b41349966b800cd50019a24b61348564692fc4e25d09a4b20389560690388f25f0944b91249620512a8092089a044c2488984731fc8c50301e9cb035 12 4095 5 31 11 2047 23 8388607
def cc_34_39 : Nat → List (Nat × Nat) := unpackCursorV4 0x3005e1bc1782f05e0bc1516a05409c7380dd1812c2488330600c01803000300000000000 0x862698cf0d327a9264f42409e60993c8100e68224f003c9de0693a117a6422eceb35a9d46b3370d5a641a8cdc3469d268b0cc9367c124cf724587e4831348e610118b3e14d9ec2933c4515a70a0b5f13963626275413677024ced0453c208281c0f4e601acce3449966a90c09720812840e238856468c2c4e19309a197038358068c385327289e4e4134 11 2047 5 31 11 2047 23 8388607
def cur_34 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_34_39 (Nat.sub p 1248)) (cc_34_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_34_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_34_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_34_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_34_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_34_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_34_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_34_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_34_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_34_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_34_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_34_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_34_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_34_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_34_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_34_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_34_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_34_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_34_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_34_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_34_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_34_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_34_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_34_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_34_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_34_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_34_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_34_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_34_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_34_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_34_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_34_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_34_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_34_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_34_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_34_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_34_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_34_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_34_0 p) (Nat.blt p 32)
def f_34 : Nat → Nat × Nat := unpackForestF 0x276a499da916769499e4932792409e4132790409da5167783c9de0d2768499da11400b4f9bd17a6f45d9bcd5a6f34e9bc8e66f2359c84f2721349bc4e66f1359bc0e66fa3c9be8c26f035002d2e6834e9a0d266825e9a09766825c9a094a682519aad3a682509a0576681519a017668051002d1e66b5c99a94252c56996d7252c5594ad7a52b5d94ad3a52b4d94a8ea52a3994a8e252a3694a8d652a3497c8e25f23494a4ea5293994a4e25c9289724925293694a4d65a34a96a5025a34694a4d257a3895e8d25793895e4d25283a94a0e6528389504a2541249500a25402494a0da5283594a0d000b4392cd264b34592c5264b14592c12a4e84c93a1124b0499340f64d03592c1224b04692c1164b04400293e4a048910d7a4435d91095a4424e91091a4423e918532461449104a6441259100a64402500292e38b5e8e2d7638b5c8e2d4a408389020d238b518f88da3e03a8fa4923e0368e2d423ba508f20923c2408ee0e238a4e8e29263895d8e25463885d8e214400a478dcd423725c8bed5a3625c8bed562fa5e8be9762fa4e8be91a2fa3e8be8f62f9298c40b2310208be4962f8298be09400a4389ed7a27b5a89ed5a2b9388ae4d22b8388ae0d227b528aa12227a5e89e94a2793989e4d62783989e0d400a3f86f17a25b448965121bc5286ed6a2435086ed5a1bb4e86ed36218488861121ba5e86e96a1ba5686e94a1ba4686e8fa1b9298740b21d02086e4961b82986e09400a3b8681221a04484517a1145a860d721825c84515a1145285a9321125a852d4215024852942112568448fa1123984453611141844136110410028ddfa45e83e511fa4528389120e0487e8d79fa352832931fa34682e931fa3457e897a09828826091fa25a820d42082507e895a0523c8144a2051248140a2050247e8949fa24e7e8935fa23e7e88f5fa1297e8495fa02a7e80a5fa0287e8099fa0257ead39fe0347ead09faa4e7ea909faa3d7ea8e9faa367ea8d5fa0240028cdf2b497e0971f82507cad15f2a497d8d71f63507ca915f384c7ce111f383c7ce0d1f28497ca1140094f7a4979e925d7a4559eea387ba8d1ee8387ba0d1e914e7a4519e913e7b00f1ec0307a44d9e912e7a4065e99387a64c1e901500252dd835e760d75d835c760d49d83517964d9d8350790971e4250760979d825d760971e1b5c786d41d8252760945d8250760539d8149774971dd250774571dd150760179d805d760171d9b5c766d41d9a5c766941d8052760145d805000251dd715c70a959d615c70a955c295e70a575c294e70a535c294c70a519c2945746519c294470a4f9cf94c73e511c293d70a4f1c2936734531cd14470a4d5c293470a4b9cb14470a4b5c894c722511c893c7224d1c281a70a065c2818714131c50447140f1c503470a059c281570c535c314570a050009436c3169c12506c3159b0b5e6f88e1be2346f80e1be0346c2d69b0b566ec8e1bb2346ec0e1bb0346c2d49b0a496e6091b0a416c28e9b0a396c28e1b0a366c28d5b623e6c28d1b4a386d28d1b083a6c20e5b08386c84a1b21246c20d9b08356c20d00093f681179af244681149a025a6b6d41a0256680939a024d680579aa93c6aa4d1a015a680559a793c69e4d1a781869e051a0152680519a013e6804f5a3b4e6924d1a3b4268e4f5a013c6804d9a01356804d1a012e680065a00150024ed8f45e63d1699c35c6709719c2506701719c05063d15999a386668d1998386660d18f452662d318f35a65cd419725063cd598f24d63c9058f2396520918f23163c5699335063c5598f13e6464f18f13963c1358f83c63e0d18f0410024dd8e1445fd1798d2445fd1498c14c5fc9198b14c5fc9157f15e5fc56988350620971882505fc5598494c6124f1849346124b1848186120517f1525fc5397f14d5fc4f97f1365fc4b97f12d5fc0657f9385fe4c17f0150024cd72b5a5f6d4172b565cad397c0245cad097a8485ea11172a5e5e0931782445e00a1780245ca96972a565ca94972a4e5ca92972a465d00a1740245ca909728295ca0940092f5c61215cb5e572d495cb4a572d195ca3e5728f55c95e5b45316d1445725695c9565a85316a1445a80616a01457254967a4459e0e16813459e0d15c94e572535660245960e161a4e58690961a3a5868d96192d5860e9621245860d95c94c5725295c9465725155c9445725095c9365724b95c8195720540092b56c1215b044504d794135a55ed7157b5055e9715785c55e14141356504d49552345540e155034504d394134a5491615245054813152040504d19413425428f14125a53cd414f2505049594e2385049394ca3c532091412425044b94b14c5044a54103e5040f54103c5040c94784c51e111410315069294602451690141a465068f941a3250e0914313c5064a54183d5060d54103000249d3f9444fe1212bb5e4aed492bb4a4f65312bb464f24f12ba364ec4f13b0304ae8d52b95e4ae5693835c4e0d41382504ae5593514c4d45113513c4d4061350144ae549342384ae5393313c4ae5292b9464c0571301544c0061300144ae5092b93e4ae4f52d94c4b65112b92e4ae4b52b8194ae05400923492d2524b4549292924a4949292124a4649291524a4449257526050492555249494925140084f48e9211715e45c5751705645c1391704d4820e91704c45c1191704545c1111703e4741311d04445c0f51703c45c0d91a84c46a111170354660d11902245c0d11702e45c0991701e00212d0e35d4548e115234438d450e25d4389450e15d444531111444444f1111344385450e14d4385150f1384381390e04900211d0d05c4125590c05c4125550485e4121750484e424931092404121190483e4120d90482e4188e1062304120990481e412074008433df17902a3440a4d0f7c523ded78f7b5a400971002503ded58fda383f68d0fd9383f64d0f7b523de934f7a453de8e4f7a353ea8d0f794d3de514f893c3e24d0f79393de4d40083f3da0d0ec95a3b2558ec94e3b2534f3a483ce910ec85e3c80f0f20343b2168ec8563b2148ec8463b20f8ec8363b20b8eda383b68c0ec8263b20780083b3ac920eb24434f178d3c5a3a0970e82503a0570e815034f158d3c5239ad20d3b5e3928d0e49343920e0d3b5234e938d3a4d34e930d3a4234e904dfb4e3824d0dfb4237e098d3a4037a900d3a3d34e8d4d394d34e504db24036c8d0db03834e4f4d9a303664c0d393535c900d703c35e4c0d702434e168d5350354d00d513034e158d383e34e0e40083734a130c3146346130c314530c178cf04c33c0f0cf03430c168c305632e0f0cb83432e0b0cb82432e070c305230c138c304d30c0f8c303d30c0f0c303630c0d4c603d3180d8c603530c0d0c302e30c098c301e30e0d0c301d0020ccc20482d8d78b63522d8d28b63462d8978b625a2f8d70be3502d8958b62522d8938b624a2d8918b62422d84f4ba0302d84d4b894c2e2510b61292d8494b70342d8168b60560020bca635a2d2d40a6356298d38b3134298d08b224c2988e4a6231298528afa402be8f0a61462984f8a613d298178ac84c2b2110a605a298158a6052298138a985c2a6150a604a298118a60422980d8a602e298098a601e0020aca4a4429211091b5e246d68a1b5c286d40a195c28654091b56246d489f93827e4d091b4e246d289e24c246d1891b4226e9209c03426e12091a5e26a8f091a522668f091a4a26290091a462464f49193125a8f09192d2560d0950302464949184a24c900931342461189182e2460a4008271c0d688fb5023e1707035623a0d07034e2364d0703422309308c0241c08e4702311c0568701562260f0701362220f07013521c920870481c01788504c2141108503c1c016870056208130820442080b0820241c01487004e1c01347004c1fe1107004a1f89007e2301c0118700451da9287c2401da91876a3e1ea09076a321e64f0769291da4847684a1da118768261da094700441d21307483c1d2070700421c00f8730441c00f47002e1c00987001e1c21107001d00208c5e15e1785686cb5c1b2d406ca5c1b29405e1561a85306a1441a84f06a13417854868a381a28d05e14e19c4f0671341785285e1461785085e13e190530641441784e85e1361784c8622481781785e052178128602401781185e03e17a1105e03200207c4e95a13a5584e92e13a4b45aa4816a9104e85e160130580441600f05803413a1684e85613a1484e84e13a12854a4c1529004e84614c0f05303413a1084e83e13a0e84e8361401305004413a0c84e82613a0780081b1349204d2440e49783925a126d7049b5012697049a50126170392560e49484723811c8d0470340e49383924a11116044450110930442400e4918392420e48f83923a1064f0392390e48e04003c0e48d8392320fa4f0392310e48c03ca300f20b03905a0ec5403b1200e41583a2300e40783901900205c37a480de1100115e0045480114a0d6900011460044f8341440044c832a300ca0b0011260c60b0011250041780105d0041702d0540b41302d0440b40f02d0340041682b8500ae100010560041542a138094138250420940e8281300940d82502e09a0d025022096480250160041502185c086130218440860f021834086070010520820e00104e07c1701f0540041341d83a0760d80104c06a1701a85406a1101a83c06a0d00104a0041181885c062150010450041101505c0541501504c0540f0150340041080103e04817012054048130120440040f40103c03a1700e85403a1300e84403a0d00103a0360c00103602c1700b05402c1300b0440040d40783a0264c00783601e0b80803401e0880103401217004854012130048440120f0010320040b80102d004078018540060500101d00204c0001f 11 11
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 1273 bds_34 (dagTraceF m_34 s_34 7 f_34) (cur_34 0) s_34 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_0 : treeBlockF 0 32 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_1 : treeBlockF 32 64 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_2 : treeBlockF 64 96 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_3 : treeBlockF 96 128 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_4 : treeBlockF 128 160 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_5 : treeBlockF 160 192 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_6 : treeBlockF 192 224 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_7 : treeBlockF 224 256 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_8 : treeBlockF 256 288 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_9 : treeBlockF 288 320 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_10 : treeBlockF 320 352 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_11 : treeBlockF 352 384 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_12 : treeBlockF 384 416 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_13 : treeBlockF 416 448 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_14 : treeBlockF 448 480 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_15 : treeBlockF 480 512 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_16 : treeBlockF 512 544 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_17 : treeBlockF 544 576 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_18 : treeBlockF 576 608 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_19 : treeBlockF 608 640 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_20 : treeBlockF 640 672 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_21 : treeBlockF 672 704 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_22 : treeBlockF 704 736 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_23 : treeBlockF 736 768 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_24 : treeBlockF 768 800 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_25 : treeBlockF 800 832 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_26 : treeBlockF 832 864 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_27 : treeBlockF 864 896 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_28 : treeBlockF 896 928 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_29 : treeBlockF 928 960 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_30 : treeBlockF 960 992 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_39 : treeBlockF 1248 1273 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
theorem nj_34_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_34_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_34_1 h1 h2)
theorem nj_34_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_1 (fun _ h1 h2 => treeBlockF_at nb_34_2 h1 h2)
theorem nj_34_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_2 (fun _ h1 h2 => treeBlockF_at nb_34_3 h1 h2)
theorem nj_34_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_3 (fun _ h1 h2 => treeBlockF_at nb_34_4 h1 h2)
theorem nj_34_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_4 (fun _ h1 h2 => treeBlockF_at nb_34_5 h1 h2)
theorem nj_34_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_5 (fun _ h1 h2 => treeBlockF_at nb_34_6 h1 h2)
theorem nj_34_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_6 (fun _ h1 h2 => treeBlockF_at nb_34_7 h1 h2)
theorem nj_34_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_7 (fun _ h1 h2 => treeBlockF_at nb_34_8 h1 h2)
theorem nj_34_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_8 (fun _ h1 h2 => treeBlockF_at nb_34_9 h1 h2)
theorem nj_34_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_9 (fun _ h1 h2 => treeBlockF_at nb_34_10 h1 h2)
theorem nj_34_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_10 (fun _ h1 h2 => treeBlockF_at nb_34_11 h1 h2)
theorem nj_34_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_11 (fun _ h1 h2 => treeBlockF_at nb_34_12 h1 h2)
theorem nj_34_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_12 (fun _ h1 h2 => treeBlockF_at nb_34_13 h1 h2)
theorem nj_34_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_13 (fun _ h1 h2 => treeBlockF_at nb_34_14 h1 h2)
theorem nj_34_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_14 (fun _ h1 h2 => treeBlockF_at nb_34_15 h1 h2)
theorem nj_34_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_15 (fun _ h1 h2 => treeBlockF_at nb_34_16 h1 h2)
theorem nj_34_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_16 (fun _ h1 h2 => treeBlockF_at nb_34_17 h1 h2)
theorem nj_34_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_17 (fun _ h1 h2 => treeBlockF_at nb_34_18 h1 h2)
theorem nj_34_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_18 (fun _ h1 h2 => treeBlockF_at nb_34_19 h1 h2)
theorem nj_34_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_19 (fun _ h1 h2 => treeBlockF_at nb_34_20 h1 h2)
theorem nj_34_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_20 (fun _ h1 h2 => treeBlockF_at nb_34_21 h1 h2)
theorem nj_34_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_21 (fun _ h1 h2 => treeBlockF_at nb_34_22 h1 h2)
theorem nj_34_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_22 (fun _ h1 h2 => treeBlockF_at nb_34_23 h1 h2)
theorem nj_34_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_23 (fun _ h1 h2 => treeBlockF_at nb_34_24 h1 h2)
theorem nj_34_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_24 (fun _ h1 h2 => treeBlockF_at nb_34_25 h1 h2)
theorem nj_34_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_25 (fun _ h1 h2 => treeBlockF_at nb_34_26 h1 h2)
theorem nj_34_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_26 (fun _ h1 h2 => treeBlockF_at nb_34_27 h1 h2)
theorem nj_34_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_27 (fun _ h1 h2 => treeBlockF_at nb_34_28 h1 h2)
theorem nj_34_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_28 (fun _ h1 h2 => treeBlockF_at nb_34_29 h1 h2)
theorem nj_34_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_29 (fun _ h1 h2 => treeBlockF_at nb_34_30 h1 h2)
theorem nj_34_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_30 (fun _ h1 h2 => treeBlockF_at nb_34_31 h1 h2)
theorem nj_34_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_31 (fun _ h1 h2 => treeBlockF_at nb_34_32 h1 h2)
theorem nj_34_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_32 (fun _ h1 h2 => treeBlockF_at nb_34_33 h1 h2)
theorem nj_34_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_33 (fun _ h1 h2 => treeBlockF_at nb_34_34 h1 h2)
theorem nj_34_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_34 (fun _ h1 h2 => treeBlockF_at nb_34_35 h1 h2)
theorem nj_34_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_35 (fun _ h1 h2 => treeBlockF_at nb_34_36 h1 h2)
theorem nj_34_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_36 (fun _ h1 h2 => treeBlockF_at nb_34_37 h1 h2)
theorem nj_34_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_37 (fun _ h1 h2 => treeBlockF_at nb_34_38 h1 h2)
theorem nj_34_39 : ∀ i, 0 ≤ i → i < 1273 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := block_join nj_34_38 (fun _ h1 h2 => treeBlockF_at nb_34_39 h1 h2)
theorem nc_34 : ∀ i, 0 ≤ i → i < 1273 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 1273 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := nj_34_39
theorem lb_34 : LowerBin m_34 s_34 g_34 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def g_35 : Nat := 0x11171557151755ff
def ep_35 : Nat := 0x40040a800000440000040e800060042000200aa000604020406000011121002101200001114155415145500
theorem epk_35 : ep_35 = edgePack fullMask g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_23, s_23, 9, g_23), (m_31, s_31, 8, g_31), (m_28, s_28, 8, g_28), (m_24, s_24, 8, g_24), (m_33, s_33, 8, g_33), (m_26, s_26, 7, g_26), (m_25, s_25, 7, g_25), (m_30, s_30, 7, g_30), (m_22, s_22, 6, g_22), (m_29, s_29, 7, g_29), (m_19, s_19, 5, g_19), (m_27, s_27, 6, g_27), (m_9, s_9, 5, g_9), (m_34, s_34, 8, g_34), (m_14, s_14, 5, g_14), (m_4, s_4, 4, g_4), (m_20, s_20, 6, g_20), (m_16, s_16, 5, g_16), (m_32, s_32, 8, g_32), (m_18, s_18, 5, g_18), (m_6, s_6, 5, g_6), (m_13, s_13, 5, g_13)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_23
  · exact lb_31
  · exact lb_28
  · exact lb_24
  · exact lb_33
  · exact lb_26
  · exact lb_25
  · exact lb_30
  · exact lb_22
  · exact lb_29
  · exact lb_19
  · exact lb_27
  · exact lb_9
  · exact lb_34
  · exact lb_14
  · exact lb_4
  · exact lb_20
  · exact lb_16
  · exact lb_32
  · exact lb_18
  · exact lb_6
  · exact lb_13
theorem sub_35 : ∀ b ∈ bds_35, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_35_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xeada7864ad4f9721e4ba7c2aff49e9ae6824919123a188bc5a0652743adca8c72015c78171611be8e609e553dd479ad1b063d928f18932740a34d1fd207c06155381eed002f00001 0x35bc06b580d6701ac60f1bc1e3583c67078c60317c062d80c57018a61adbd21b706b6b0d6d41ad9d19b306b630d6c402d7c05af00b5b016b402d5c05ab00b53016a406d3c0da701b4d1f4de889ac7d33a0263014be0296c052b80a530749e0e92c1d2383a430d47e168f4351d9f2390d46e168d4351986a31052de2a5ac14b38a963012be0256c04ab809530529e0a5341ca5829470528a0e50c149f8293d0d276264e4149b829350d2661a4c414978a92b0524e2a48c0c378186b030ce0618c042f8085b010ae0214c0c258184a030920611c1c230184303082060dc1c1b018350305e060ac0c13818230303e1e0780c0d8181703026060481ebe86d7a07aec0f5d406b700d62078fc0f1f4063700c6a018cc031881e2f06c5d196f432dd81dac86b510b69a1ad285da48bb480d68c16d142da204b41194fc1e9e8453b04a72014dc029a8053300a62074bc0e9681d2b03a520d49c1a934352606a4a0f4921e920352307a452748812908252084a400347c068f414a6899490528a1a5041496899290524a1e4843c3f01872010d4021980c26818490308a061040c1d018390b06c060c42c130182501ade035ac06b380d63078de231ac1e338cc63018be0316c062b80c530f6de12db83db681b6b0f6ce1ed9425b184b62016be02d6c05ad00b57016ac02d4c3da783b4b0768e1ed0c253384a66094ca0297c052d80a57014a62e93c1d2583a4711486128fc251e81a3b03474068dc0d1b01a3503468068cc14b78896b052ce2a58c04af8095b012ae0254c14a78394b0528e2a50c149f8793b0526e1e4cc14978a92b0524e2248c0c378786e030d60619c0c3181862010be0216c042d00857010ac0214c0c278184b0308e0610c0c1b858360306a060bc0c158182a030520609c3c1301823030420607c0c0d8181703026135bc26b70bd6d018de131b8063580c67018c603188062f80c5b018ae0314c1db784b6e096d60ed9c25b184b62076be22d6c1dab8cb530169e02d2c05a380b43094de129b83d3684a5f094bc1296c0d2b84a53094a40293c052580a4a0148e02918052187a3f074760e8dc3d198296f092dc125ac14b384963092c40a57c44ad82957152a60253c04a580947012860a4fc1c9d82937152660a4bc3c95829270f246061bc24370186b030d20619c0c3181862030c2061800c2f8785e030b60615c0c29818520109e0212c0425008470108c0210c0c1f8183b0306e060cc0c13858260304a0607c0c0d8181703026135bc26b704d6d018de031ac063380c63018be03174062d80c59018ae03154062980c51076de32dac1db38cb63076be0ed7465ad86b59076ae0ed5465a986b510169e02d2c05a380b43034de129ac253504a69094ce12998253184a61034be069740d2d81a5a034b206960252b84a56094aa0694c0d2880a4f014960291c052185a3f074760e8dc5d198296f152d60a59c54b18295f052ba2a56c4cac82957052aa2a54c4ca88094f012960251c04a18293f072760a4dc54998292f0b2560a49c54918186f030da061ac0c3381865030c60617c0c2e8185b030b20615c0c2a81853030a20213c04258084701086060fc0c1d8183703066020bc0c1581827030460607c0c0d81817030261f5bc3eb707d6d018de031b4063580c69018ce03194063180c61018be0316c062b80c53076de0edb445b586b69076ce0ed9445b186b61076be22d6c1dab88b530169e02d2c05a380b430b4de129b40d3581a69034ce069940d3181a610b4be2296c452c81a57114a62e944052780a4b0148e0290c2d1f83a3b0746e2e8cc14b78296d112d6225a414b382965112c62658414af8895b052ae2254c04a78094b0128e0250c149f8393b0526e2a4cc14978592b0524e2a48c0c378786e030da121b00c3581869030ce061940c3181862030c20617c3c2f0185d030b60615c0c2a81853030a40213c04258084a0108e0211804218183f03076060dc0c198082f03056060a80c1385826030460607c0c0d8181703026035bc06b580d6701ac60f1bc663583c673a8c60317c062d80c57018a616dbc5db59c36a0b6ce6cd985db180b5f016b602d5c05a985b4f076960ed1c5da187a6f344dc1e9ac3d3507a67324cc1e98c253100a5f014bc0296c052d00a57014ac0294c052907a4f0d49c0e92c1d2503a470748c1e90c352101a3f0347c068f414b78a96b052ce2a58c04af8095b012ae0254c14a78394b0528e2a50c149f8593b0526e2a4cc14978292d0f256264a41493829250f2461e4840c378786e030d60619c0c3181862010be0216c042d00857010ac0214c0c278184b0308e0610c0c1d8183a03072060dc2c1b01833030620609c2c13018250303e0606c0c0b81813078dc1b188062d00c56116d416d982d3703a6a074cc0e988052f00a5a014ac029481d2703a4a0748c0e9082d1f01a3a0346c068c81496899290524a264840c35078660b07c060c80c16818290304a060843c0f0181207afc0f5f41eba86d7201ad4035981e3b03c75018dc031a8063300c62078bc1b1742dbf08b7a096ec32dc805b700b6a016cc02d881daf03b5a076ac0ed4825a704b4d096981ad282da4973480b68c16d142da206b420b6821ad00453d05a760949a169242d2285a410347c068f414a6899490528a1a504149e859390526a264c40c3d078760309a061240c22818410b07c060f42c170182903044060843c0f01812074dc0e9a8253303a62014bc02968052b00a520749c0e9281d2303a420947c068e80d1b01a320525a264a41492899210305a060a40c1281821096dc32d8805ad00b560769c0ed081d3504a660b47c2e8f4149e82935030d41e1982c1f0183d0f05c060a40c11018210f03c060481ebe86d7a07aec0f5d406b700d62078fc0f1f4063700c6a018cc031881e2f06c5d0b6fc22de825bb11372016dc02da805b300b62076bc0ed681dac83b58076ac0ed482da886b500b69c16d342da606b4a0b69254d202da305b450b6881ad082da086b401d4f4169d81d2c85a510b49a1a9282d24942480b48c169142d2204a410347c068f414a6899490528a1a504149e859390526a264c40c3d078760309a061280c24818480d08c061143c22018410b07c060f42c170182903044060843c0f0181201ade035ac06b380d63078de231ac1e3388c63018be0316c062b80c53096de12db40db584b67096ca12d8c05af80b5b016ae02d4c2da783b4b0768e16d0c253384a66094ca0297c052f00a5b014b40295c052b00a53014a42293c352703a4b074940e91c1d2308a430d484128fc251f01a3b03474068dc0d1b01a33034640a5bc44b582967112c60257c04ad80957012a60a53c1ca582947152860a4fc2c9d829370b2660a4bc14968892b132520a49c14928892311242061bc0c368186b030ce061940c318085f010b60215c04298184f030960611c0c218183f03076020dc0c198182f0305a060ac0c14818270304a0608c0c108181f030360605c0c098cb480b6881a9701d2a05a4c074900e9101d2001a34030901e110241203a580d4a00e9100d1a07824014c81a9301d2201a340f0481ad701daa01b441e4f8029b071320ca4c034880e8f05494029240f068060a03c1200d6f01ad60359c06b183c6f198d60f19c8a3180c5f018b60315c062985b6f0b6da16dac75b505b670b6cc16d940db180b5f016b602d5c05a985b4f076960ed1c2da185a6f0b4dc169b4052f80a5e014b602968052b80a56014a602948812786a4e074960e9281d2383a461a4861a9082d1f84a3e1d47a068ec0d1d01a370346c068d40d1a01a33034640a5bc54b582967152c60257c04ad80957012a60a53c1ca582947152860a4fc2c9d829370b2660a4bc14968a92b132520a49c14928a92313242061bc0c368186b030d40619c3c3301865030c60217c042d80857010a60613c0c258184703086060fc2c1f0183b0106e060cc0c190182f0305a060ac0c15018290304e1e0980c128482403046060840c0f8781e030360605c0c098181201ade035ac06b380d63078de231ac1e338ec63018be0316c062b80c530b6de16db80db584b670b6c63ad8805af80b5b016b402d5c05ab00b530b69e0ed2c1da385b43094ce12998253280a5f014b60295c05298ea4f074960e91c452185a3f0b47c3a8f414b78896b052ce2a58c04af8095b012ae0254c14a78394b0528e2a50c149f8593b0526e164cc14978a92b0524e2248c0c378186b030d40619c3c3301863010be0216c042b808530309e0612c0c23818430307e160f80c1e8182f0f05c060ac0c148182703046060880c108181f0f03c0606c0c0b8181303024035bc06b580d6701ac60f1bcb23583c67268c60317c062d80c57018a616dbc2db705b6b246d416d9c25b305b63186c402d7c05af00b5b016b402d5c05ab00b53016a416d3c2da703b4b076940ed1c1da305b430d684169bc2d358b26a0b4ce169982d3180a5f014b60295c052985a4f074960e91c2d2181a3f0347c068f414b78a96b052ce2a58c04af8095b012ae0254c14a78394b0528e2a50c149f8293d0b276164e4149b829350b266264c414978592b0524e1648c0c378186b030d40619c3c3301863010be0216c042b808530309e0612c0c23818430307e160f80c1e8182f0b05c060ac0c148182303044060840c0f8781e030360605c0c0981812172781e4e0849a07930030701e0d01ebf03d7d07aea1b5c806b500d66078ec0f1d4063700c6a018cc031881e2f06c5d0969a24d242da286b410549a0a924152282a411d2fc1e5e844bb07972012dc025a804b300962072bc0e5681cab039520d29c1a53434a60694a0f2921e52034a307945212881a50834a0869401927c164e82c9b079320325c064b43c3f01872010d4021981c2f018520309a061280c24818480d08c061143c2201841030741e0d80c15018290504c06084140b0181517298165105c9e07938212681e4c03c22018380f0680f5f436bd03d7607aea035b806b103c7e078fa031b8063500c66018c40f178362e83b590d6a216d3439a485b45096820a934352502a49134900a918152282a4405482425f83cbd089760f2e4025b804b500966012c40e5781cad03956072a41a53834a68694c0d2941e5243ca4069460f28a4251034a1069410d280324f82c9d059360f264064b80c968787e030e4021a804330385e030a41a1380c268684c03092061140c210184103080060e83c1b0182a030520a0980c10828160302a3b1f82e3e84c75098e4031a8063304b76096ea02db805b500b66016c41ad781dad03b560d6a412d3825a682a3d054720a8d415188e97e0f2f4225d83cb90096e012d40259804b10695e072b40e55834a90b94e0b294165183ca10893e0f27a224f03c9d079390f2703a4d83c9a909340f2641e4c43c980192e0325a1e1f80c390086a010cc1e1780c290184d03094161180c22878440307a060e80c1c818380f06c060d43c1a0183103054060a41413018210502c06054263e84c7a098ec131d42dbf04b7d016dc02da805b300b620d6bc0ed681dab04b521d69c12d34151e82a390546a0a8c484bf0797a112ec1e5c804b70096a012cc0258834af0395a072ac1a5485ca70594a0b28c1e508249f0493d09278124e83c9c879380926c1e4d4849a0493209262124c00c970192d0f0fc061c80435008660f0bc061480c25058460307a060e80c1c818380906c060d43c1a0183103054060a41413018210502c0605484b607968192c81e5803c360186007afc1b5c806b500d660b8ba0f1681e2b03c55066fc1ade875bb04b72016dc02da805b300b62076bc16d741da703b4d054920a904151e82a390546a0a8c484bf0797a192ec1e5c804b70096a012cc025881caf0395a072ac0e5485ca70594a0b28c1e508349f0693d0d2781a4e83c9c879380d26c1e4d4849a069320d2621a4c00c970192d0f0fc061c8043500866070bc061480c25058460307a060e80c1c818380d06c060d43c1a0183103054060a41413018210502c0605406b780d6b01ace0358c1e378846b078ce1918c062f80c5b018ae0314c7db78536b1f6ce10d8c05af80b5b016ae02d4c7da783b4b0768e08d0c153782a6b054ce0a98c052f80a5b014ae0294c152782a4b0548e0a90c151f82a3b0546e0a8cc3cb79096e0f2d61e5a83cb3909660f2c61e58804af8095e012b60256804ab80956012a6025483ca78694e072960e5281ca3839460f2861a5083c9f9093e0f276164e83c9b859360f2661e4c80c978192e0325a061bc3c370186b030ce0618c0c310085f010b602168042b80856010a60613c3c270184b0308e0610c0c210183f03076060e80c1b8783603066060ac0c15018290304e0a0980c11818210302e0a0580c0a80c5f018b60315c062983b5ff86b60ed5fd1a980b4f0169602d1c05a1f825fe24b79895f092980a4f014960291c0521de23f074760e8ded9198295fae2b60a55e70a98094f012960251c04a18293f072760a4de08998292f6c2560a49d7891aa05f030b69415c0c298084f010960211c04219e03f030760e0dc0c199802f030562809c0c118101f030360a05c0c098003f 18 262143 7 127 11 2047 19 524287
def cc_35_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9813926d2e376cc6a888d2071981a17f6bfa6b78dceec8a5c763b625965dcebe1b55e3c286eb4c1988f32103369e34635dd263cfca9bc14124240843a7b459b687deb0b78815e201ae20006b 0x3b6e12da83b660ed880b5e02d680b5602d483b4e0ed283b460ed083a4e0e9082a3d0a8e42a35128c4293d0a4e429350a4c4292d0a494783d060e47835060c43d7d1b5e83d760f5d40d6e035883c7e0f1f40c6e031a80c66031883c5e1b1743b5e0ed643b5216d446b5016d345b4916d144b410a9346a4a0a9249a480a9182a450a9102a410a8f82a3d0a8d45a32ec5f8497a225d85972025b8096a0259809620e578595d1a570395a0e55839550e55039521a538594d1a530594a1652459481a5185945f851059421650459400a4d829350a4b8592d1a13418491e11418411607418191e0541811035bc0d6b0359c0d630f1bc3c6e0f1ac3c670f18c6c620317c0c5b031680c57031580c531adbc6b6b1ad9c6b6302d7c0b5b02d5c0b530ed3c3b4e16d342a6f0a9ac2a670a98c0a5f0296c0a570294c2a4f0a92c2a470a90c2a3f0a8f42a3b0a8dc2a350a8cc596f165ac59671658c095f0256c09570254c294f0e52c394a0e51c39460e50c59371a4d859350a4bc292e164b4a86f061aca8670618c085f0216c08570214c384f0612c38470610c683f060ec6837060cc282f060ac28270608c581f0606c58170604c6c680f1903b6c16da03b640ed8099380a4d03c6c1b1803b641b1a03c6456df03b6c264e02934175bc5d6e175b40c6f031ac0c670318c0c5f031740c5b031640c57031540c53031443b6f32dac3b67ecd8c3b5f0ed77a35b1ad643b570ed5793531ad440b4f02d2c0b4702d0c5a6f169b45a6b1699c5a650a98c2a5f0a9745a5b129642a570a9542a530a9440a4f0292c0a470290c5a3f0e8ec3a37168cc296f0a5ac29690a59c29630a584295f0a574295b0a56429570a55429530a544094f0252c09470250c293f0a4ec29370a4cc292f0a4b8092b0a49c292316488a86f061aca8670618ca85f1e174185b06164a8571e154185306144084f0212c08470210ca83f060ec3837060cc582f060ac58270608c281f0606c28170604c4d6f135b84d6d031bc0c6d031ac0c690319c0c650318c0c610317c0c5b0315c0c530edbc3b6d22dac6b690ed9c3b6522d8c6b610ed7c8b5b0ed5c8b5302d3c0b4b02d1c0b430a9bc2a6d0a9ac2a690a99c2a651298c4a611297c4a5d0a96c4a57129544a530293c0a4b0291c0a43168fc3a3b0e8dc5a330a5bc296d0a5ac29690a59c29650a58c29610a57c295b0a56429570a54c29510253c094b0251c09430a4fc293b0a4dc29330a4bc092b0a49c2923221bc786d061ac18692219c78650618c18612217c185b2215c18530213c084b0211c08432a0fc183b0e0dc1833160bc182b1609c18230a07c181b0a05c1813035bc0d6b0359c0d630f1bff46b0f19fd4630317c0c5b0315c0c5316dbc5b6b16d9c5b6302d7c0b5b02d5c0b5316d3c5b4e0ed2c3b4716d0fc3420a9bc2a6b0a99c2a630297c0a5b0295c0a530a93c2a4b0a91c2a430a8fc2a3e0a8f42a370a8d42a33168c8596fe05b8596b125a85967dc598596316588095f02578095b02568095702558095302548594f1a538394b0e52839470e51859431650829370a4d829350a4bc292e164b4a86f061aca8670618c085f0216c08570214ca84f0612c38470610c583f060ec5837060cc282f060ac28270608c581f16074181b0606458171e0541813060446c6a0f1980c5e031483b6e22da83b660ed880b5e02d680b5602d483b4e0ed283b460ed083a4e0e9243a421a9046a40168f42a390a8d42a310a5b899620256809560a4f429390a4d429310a4b4592a0a49829251e0f418391e0d418310f5f46d7a0f5d83d75035b80d620f1f83c7d031b80c6a031980c620f1786c5d0ed783b590ed486b511ad405b4d2ed245b4512d042a7e269c80a6a029982a4d0a9242a450a9042a3d168e82a360a8d4c97e225e88976125c8096e025a8096602588395e0e56839560e548694e1a534694c1a528994926520694626517514412508494112500293e0a4f4292e164b4684d06124784506104781d060647815060440d6f035ac0d670358c3c6f0f1ac3c670f18c0c5f0316c0c570314c5b6f16dac5b6716d8c0b5f02d6c0b5702d4c3b4f0ed385b4d0a9bc2a6e0a9ac2a670a98c9a620297c0a5b029680a57029580a530a93c2a4b0a91c2a430a8fc2a3d0a8ec2a370a8d42a33265bc996b2659c99630257c095b0255c09530a53c394b0e52839470e5183943164dc5936264d4292f0a4b8592d2a1bc186b2a19c18630217c085b0215c08530e13c184b0e11c1843160fc183b160dc18330a0bc182b0a09c18232607c181b2605c1813035bc0d6b0359c0d630f1bc3c6e0f1ac3c670f18c6c620317c0c5b031680c57031580c531adbc6b6b1ad9c6b6302d7c0b5b02d5c0b530ed3c3b4e16d342a6f0a9b82a6b0a99c2a63269880a5f0296c0a5a0295c0a560294c2a4f0a92c2a470a90c2a3f0a8f42a3b1a8e82a370a8d82a350a8cc996f265ac99672658c095f0256c09570254c394f1a534394b0e52839470e51839450a50c293f0a4f4393b0e4e829370a4d829350a4d029330a4bc292e164b4a86f061aca8670618c085f0216c08570214c384f0612c38470610c683f060ec6837060cc282f060ac28270608c981f0606c98170604c4d6f135b84d6d031bc0c6b0319c0c630317c0c5d0316c0c590315c0c550314c0c510edbccb6b0ed9ccb630ed7c3b5d32d6c6b590ed5c3b5532d4c6b5102d3c0b4b02d1c0b430a9bc4a6b129a44a671298c4a610a97c2a5d0a96c2a591295c4a550a94c2a510293c0a4b0291c0a43168fc3a3b0e8dcba330a5bc296b0a5a429670a58c29610a57c295d0a56c29590a55c29550a54c29510253c094b0251c09430a4fc293b0a4dc29330a4bc292b0a49c09232a1bca86d061aca8672a19418632a17c785d0616c18592a15c78550614c18510213c084b0211c08432a0fc183b0e0dc18332a0bc182b1609c18230a07c181b0a05c1813235bc8d6e235b40c6f031b40c6b031a40c67031940c63031840c5f0316c0c570314c3b6f0edb48b6b1ada43b670ed948b631ad843b5f22d6c3b5722d4c0b4f02d2c0b4702d0c5a6f129b42a6b0a9a42a670a9942a630a9845a5f2296c8a590a95c8a532e9440a4f0292c0a470290c5a3f0e8ec3a372e8cc296f0a5b8296d0a5ac29690a59c29650a58c89620a58449600a57c295e0a56c29590a55c29532254829510253c094b0252809470251809430a4fc293b0a4dc29330a4bc292b0a49c0923221bc886e1e1b4786c061ac18692219c78650618c88620618418602217ca85d0616c88572215418530213c084b0211c08432a0fc183b0e0dc18332a0bc182b1609c18230a07c181b0a05c1813035bc0d6b0359c0d630f1bccc6b0f19f44630317c0c5b0315c0c5316dbcbb6b16d9cbb6302d7c0b5b02d5c0b5316d3f334e0ed2c3b472ed0f23420a9bc2a6e0a9ac2a670a98c9a620297c0a5b029680a57029580a530a93c2a4b0a91c2a430a8fc2a3d0a8ec5a3a0a8dc2a360a8d4996fc45b8996b265a89967c0598996312588095f02578095b02568095702558095302548994f1a538394b0e52839470e51899431a508293f0a4f8293d0a4bc292e164b4a86f061aca8670618c085f0216c08570214ca84f0612c38470610ca83f060ec5837060cc282f060ac28270608c981f1e074181b0606498171e0541813060441e7e079f40d6d035a40d65035843c7d1b1e83c760f1d43c6d1b1a83c691b1a03c660f1943c64071840c5e031483b7e0edf43b6e0edb43b6c06da81b6906da01b6606d941b6406d881b6106d800b5e02d680b5602d483b4e1ad345a6d329a45a65129843a491a9045a3d328e45a35128c4296d265a429651e584293d264e429351a4c4187a061e47876061c4786606194183d060e81839060e06836060d47834060c4782e06088781e060481e7e079f40d6d035a40d65035843c6d1b1a43c651b1844b7d12de84b7612dd44b6d12da84b6912da07b6616d945b6406d845a7e129f45a6e129b45a6c069a81a69069a01a66069941a64069881a61069800a5e029680a56029486a4e0e9283a46129088a3e128f4296d265a429651e584292d264a4292512484187a061e47876061c4786606194783e060c8182d060a81829060a0482606094782406084781e060480d6f035ac0d670358c3c6f331ac3c673318c0c5f0316c0c570314c4b6f12db81b6b12d9c4b6312d880b5f02d6c0b5a02d5c0b5602d4c5b4f0ed2c3b472ed0c1a6f069b81a6b069a84a67129981a63069880a5f029780a5b029680a57029580a5302948ba4f1a9383a4b0e9283a470e918ba431a9084a3f128f84a3d0a5bca96b0a59ca9630257c095b0255c09530a53c394b0a51ca9430a4fc593b0a4dca9330a4bc292d2a4ac99290a49c29252a48c9921021bc186b0619c18630217c085b0215c08530613c184b0611c1843060fc183d060ec1837060d41833060bc182d060ac18290609c18250608c18210607c181b0605c1813079f81e7d035b40d69035940d610f1f86c720f1b43c690f1943c61031680c5616db4bb6916d944b6116d343b4a0ed183b45329f86a7a229d84a721e9b86a6d1e9b06a6a1a9a46a681e9986a653a9904a62129844a60029780a5a029580a520e9385a4d0e8f83a3d0a5b499690a59479612a4e4a9310a4b499290a4946921061e818791e1d818711e19818651e0f81832060b418290609418211e0781812075bc1d6e075b40c6f031ac0c670318c0c5f031740c5b031640c57031540c53031443b6f3adac3b67b8d8c3b5f0ed747b5b1ad643b570ed547b531ad440b4f02d2c0b4702d0cfa6f3a9acea67b498c7a5f169747a5bb09647a57169547a53129440a4f0292c0a470290cfa3f0e8ec3a37ac8cc296f2a5ac29672a58c295f0a574795b2656429570a55479531e544094f0252c09470250c293f0e4ec29372a4cc292f2a4ac29272a48c186b061a818690619c78660618c18610615c785606154084f0212c08470210c183f060ec1837060cc182f1e0b8182b0609c182306088181f1e078181b0605c1813060481e7e079f40d7d035e40d75035c43c7d0f1e43c75071c43c6d1b1a83c660f1940c5e031487b7e1adf51b7c0edb83b6d02d780b5a02d580b520ed386b4d169f47a79129d4ca710e9246a41168f4ca39168d44a311e5f8297d0a5f079790a5d47972265c671700a4f499390a4d469311e1f8187d1e1b81869061881861021680856060f41839060d41831060a87826035bc0d6b0359c0d630f1bc8c6b0f19ccc630317c0c5b0315c0c5316dbc8b6b22da85b6722d981b6302d7c0b5e02d6c0b5702d4c0b5216d3cfb4e0ed2c3b472ed0cbb42169bc4a6e069ac1a6a0699c1a660698c1a620297c0a5e0296c0a5a0295c0a560294c0a522e93c6a4e0e92c3a4a0e91c3a462e90c6a421e8fc7a3e1e8f4296f225ac29672a58c095f0256c09570254c294f0e52c29472a50c293f164ec29372a4cc292f0a4b4a92b264a429270a494a92326484186f1e1b8186b0219c186306188085f0216c085a0215c08560214c184f0612c18470610c183f060f4183b060e81837160d81835060cc182f060b4182b060a818290609c78260609448240608c18210607c181b0605c18130f1b46c6a0f1983c65031780c520edb83b6d02d780b5a02d580b520ed386b4d0e9246a41168f4ca39168d44a311a53439450a4f49939264d469311e1b81862021680856060f41839060d41831060a878260317c0c5b0315c0c530ed7c8b5b0ed5e735302d3c0b4b02d1c0b433297c8a5b2295cca530293c0a4b0291c0a433e8fc3a3b0e8dcca330a57c195b0655c19530253c094b0251c0943264fc393b0e4dc9933264bc992b2649c99230617c785e0616c08570614c18520213c084b021280847021180843060fc183b060dc1833060bc182b060a818271e09818230607c181b0605c1813075bc1d6e075b40c6f031b40c6b031a40c67031940c63031840c5f0316c0c570314c3b6f0edb47b6b1ada43b670ed947b631ad843b5f22d6c3b57a4d4c0b4f02d2c0b4702d0c7a6f169b47a6b1e9a47a67129947a63a0984ca5f2296c8a573294c0a4f0292c0a470290cfa3f0e8ec3a37328cc296f1e5b8296d0a5b0796b1e5a429670a59479631e588996198580295f2256c29572a54c094f0252c09470250c293f0e4ec29372a4cc292f2a4ac29272a48c186f1e1b8186d0617c785e0616c18590614c185206144084f0212c084a0211c08460210c183f060ec1837060cc182f060ac182a0609c78260608c181f0606c18170604c6d6f1b5b86d6d031bc0c6b0319c0c630317c0c5d0316c0c590315c0c550314c0c5106dbc3b6b0eda43b670ed8c3b6106d7c1b5d06d6c1b590ed5c3b5506d4c1b5102d3c0b4b02d1c0b433e9bcea6b3a99e12633e97c5a5d4696c4a593e95c5a554694c4a510293c0a4b0291c0a430e8fc3a3b0e8dc3a330a5bca96b0a59ca9630a57c295d2a56c99590a55c29552a54c99510253c094b0251c09430a4fc393b0a4dc39330a4bca92b0a49ca923061bc186d061ac18670619418630617c185d0616c18590615c18550614c18510213c084b0211c0843020fc183b060dc1833060bc182b0609c18230607c781e0606c18170604c18121b5bc6d6e1b5b40c6f031b40c6b031a40c67031940c63031840c5f0316c0c570314c3b6f0edb41b6b06da41b6706d941b6306d843b5f0ed6c3b5906d5c3b530ed440b4f02d2c0b4702d0c8a6f129b48a6b229a48a67129948a632e9848a5f2296c8a572294c0a4f0292c0a470290c3a3f0e8ec3a370e8cc296f0a5b4896b225a429670a594896326584295f2256c29572254c094f0252c09470250c293f0e4ec29370e4cc292f2a4ac29272a48c186f061b4186b061a4186706194186306184185f06174185b0615c18550614c084f0212c08470210c083f060ec1837060cc182f060ac18270608c181f0606c18170604cec7e1b1e88c761b1c80c6e031a80c66031881c5e07174eb7e16df44b7512dc80b6a02d985b4d2ed245b451ad044a76129d40a6e029a80a66029883a5e0e9683a560e9486a4e1a9346a4c1a9288a49229206a463a9151a441a9086a411a9004a3e128f4295d0a554294d2652429451a504292d264a4292526484185a06164385606144384606114183d060d4182d060a4182506084781e060484b6816d905a6c129a05a641298018281e092147e1b1e88c761b1c80c6e031a80c66031881c5e071744b7d12de84b7612dd45b4d2ed245b451ad045a7e129f40a6e029a80a66029883a5e0e9683a560e9486a4e129346a4c129284a49129206a46129151a44129084a4112900ea3e128f4295d0a554294d2652429451a504292d264a4292512484185a06164385606144384606114182d060a81829060a0482606094782406084781e060480d6f035ac0d670358c3c6f0f1ac3c670f18c0c5f0316c0c570314c5b6f2edac5b672ed8c0b5f02d6c0b5702d4c3b4f0ed381b4b0ed1c3b430ed08ba6f129b8ba6b229a8ba6722998ba63129880a5f029780a5b029680a57029580a53029481a4f069381a4b069283a470e9181a43069086a3f1a8f86a3d0a5bca96b0a59ca9630257c095b0255c09530a53c394b0a51c39430a4fc593b0a4dca9330a4bc292d2a4ac99290a49c29252a48c9921061bc186b0619c18630217c085b0215c08530213c184b0611c1843060fc183d060ec1837060d41833060bc182d060ac18290609c18250608c18210607c181b0605c1813 19 524287 7 127 11 2047 18 262143
def cc_35_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc19fb9eddf7e3486bcdc8b19bbb81ceace7a6e8a7e3b95d3a37bf84731fd297671da1715b3a56b0357c613d444b8790e404320d088841c0d040633bac996b18bb43065080800040 0x35bc06b580d6701ac60f1bc1e3583c67078c60317c062d80c57018a616dbf01b705b6b096d416d9ef9b305b630b6c402d7c05af00b5b016b402d5c05ab00b53016a40ed3c1da705b4d0b4de169ac2d3385a63014be0296c052b80a53074960e9281d2483a470748c0e90c2d2083a370746c0e8d414b78f96b052ce3e58c04af8095b012ae0254c14a78394b0528e0e50c149f8293d0b276264e4149b829350b266164c414978592b0b2520a49c2c91b31211f0de061ac7c3381863010be0216c042b808530709e0612c1c23818430b07e160f40c1d818390b06e1e0d40c19818310b05e060ac2c13818231f03e0606c140b8181309ade135b826b680c6f018da031ac063380c65018c60317c062e80c5b018b20315c062a80c53018a20edbc1db583b69076ce0ed8c1db083b5f076ba0ed6c1dac83b57076aa0ed4c1da880b4f0169602d1c05a183a6f094d6129a4253384a63094c20e97c1d2e83a5b074b21295c252a83a53074a20293c052580a47014860e8fc1d1d83a37014660a5bc64b582967192c60a57c14ae8c95b132b20a55c14aa8c953132a20253c04a580947012860a4fc1c9d82937072660a4bc2c958292717246321bc0c358c867030c63217c3c2e8185b030b23215c3c2a81853030a20213c042580847010860e0fc0c1d83837030662e0bc0c1585827030460c07c0c0d82817030261b5bc36b706d6d018de231b8063692c6c018d6031a4063380c65018c603188063080c60018be03174062d80c57018aa0314c1db783b6e076da0edac1db483b67076ca0ed8c35b103b61096c00ed7c1daf03b5b076b20ed5c1da986b52076a202d3c05a580b4a0168e02d1805a185a6f094da0e9ac1d3483a67074ca0e98c1d3085a5f114b6229641d2b88a53174a20293c052580a47014860e8fc1d1d83a37014660a5bc14b68896b112d20a59c14b288963132c20a57c44ad82957112a60253c04a580947012860a4fc1c9d82937072660a4bc2c958292717246221bc3c368186b030d22219c3c3281863030c22217c0c2d88857030a60213c042580847010860e0fc0c1d83837030662e0bc0c1585827030463a07c0c0d8281703026035bc06b580d6701ac60f1bc1e3703c6b078ce0f18c363100c5f018b603168062b80c56018a616dbc5db585b67176c602d7c05ad80b57016a60ed3c2da683b4b076940ed1c1da303b450d4df749b8353586a6a0d4cf70998353184a62014be02978052d80a5a014ae02958052980a520749e0e9382d2683a3f0747c0e8f414b78c96b052cf4058c04af8095b012ae0254c14a78394b0528e0e50c149f8593b782720a4dc5c99b21310525e0a4b43495899290524e0a494349186921560de061ac643381863010be0216c042b808530709e0612c1c23818431707e060ec2c1b818330d05e1a0b40c15818290d04e1e0940c11818210403e0606c140b818130d8d40f198062f00c52056dc02da815b300b62016bc02d6805ab00b520569c0ed2815a302b42074921a9042d1e8ba390b46a2e8c414b708962012b402558149e829390526a0a4c43c1e818390f06a060c4073c80e7107afa1b5e81ebb03d7501adc035881e3f03c7d018dc031a8063300c62078bc1b1741dac86b510b69a32d242da284b41054fc0a9f4153a88a72014d402998152682a490548a0a90414bb02975012dc025a804b300962052bc0e5681cab039520d28c22516d0a20c93e09274164d844990292e1125a1a1340c2487845030821e0740c0c8781503022035bc06b580d6701ac60f1bc463583c67198c60317c062d80c57018a616dbc45b588b6a0b6ce22d9815b180b5f016b602d5c05a985b4f076960ed1c5da185a6f094dc0a9ac153502a67054cc0a98c153100a5f014bc0296c052d00a57014ac0294c05290ba4f0d49c0e92c1d2503a470748c2e90c352108a3f1147c228f414b78296e012d60a59c14b189962012be0256c04ad00957012ac0254c14a78294b0528e0a50c149f8293b052720a4dc1499829310525e0a4b41495829290524e0a494149182921150de061ac443381863010be0216c042b808531509e0612c1c23818431507e060ec2c1b818331505e1e0b40c158b82a03052060a054138b8260f04a1e0900c11818210503e0606c140b8181301ade035ac06b380d63078de231ac1e33d9463018be0316c062b80c53196de22dac45b38cb63016be02d6c05ab80b531f69e0ed2c1da38cb43054de0a9b8153682a67054ca0a98c4d3100a5f014b602968052b80a56014a60a93c152582a47054860a8fc151d82a37054660a59c14b302965012be0257804ad8095a012ae0255804a9809521329e1a5381ca58394a0728e0e51844a1869421327f604f8449d8493a1326e164d84499899320525e0a4b84c968a86f030d62219c0c318085f010b60215c04298a84f030960e11c0c218a83f030762a0dc0c198282f030560a09c0c118881f0f03a0606c0c0c898170f02a0604c0c0883c6e0d8c403168062b02b6e016d40ad9805b100b5e016b402d5805a902b4e076940ad1815a105a3d17472168d45d188896a052cc0a4f4149c82935052620a4b84c910783d030721e0d40c188181903022039e4073883d7e07afa0f5d436b900d6a01acc0f1d81e3a80c6e018d403198063103c5e0d8ba12d3465a485b450d6820a9f4453d02a76054ea0a934152482a45054820a8f84d190297e052fa025b804b500966012c40a5781cad03956072a41a5184ca2d61441927c164e82c9b049320525c224b43426818490f08a061040c14818210f03a060643c0a8181101cf2039c41ebe86d7a07aec0f5d406b700d62078fc0f1f4063700c6a018cc031881e2f06c5d076b21ad442da68cb490b68a12d04153e88a7a054ec0a9d4152686a4a0549226920152302a45054880a904151f09a32052fc0a5f404b70096a012cc025881caf0695d0d2b80e5681cab03955072a80a54814a70294d052980e5281ca4839480528c0a51414a202942052820a500649f0593a0b26c124c814970892d0d09a061243c228184103052060843c0e818190f02a06044463f05c7d098ea131c8063500c66096ec12dd405b700b6a016cc02d8835af03b5a076ac1ad4825a704b4d054fa229e8153b02a750549c26908151f02a3d054780a8e4151a88a3205462228c014bf0297d012dc025a804b3009620d2bc0e5681cab069520529c165282ca3049421126c264d46c9a0292e1125a2a13454228783d030721e0d40c1881829030421e0740c0c8781503022131f4263d04c76098ea16df825be80b6e016d402d9805b106b5e076b40ed5825a908b4e0969a0a9f4453d02a76054ea0a9384d2102a3d094740a8e44d1c02a360546a0a8d015188297e052fa025b804b500966012c41a5781cad039560d2a41253824a68494c09294165184ca285944052840a4f8149e8293c09274164e42c9c029360526a0a4d0149902931052600a4b844968483d09074060e40c1c048360f06a2a0d00c1881829030421e0740c0c87815030220f1b8363100c5a018ac16d341da503b460768a0a9b8353502a66054c402978052d00a56014a40e9381d2503a46074840e8f82d1d03a3607464265a814b30293e05272264c81498899300525a0a4a41492829210f05a060a43c128182103032060441ebf06d7201ad4035982e2e83c5a078ac0f15465bf06b7a116ec12dc805b700b6a016cc02d881daf05b5d0769c0ed34153e89a7a054ec0a9d4152702a49134840a9044d2002a3d054720a8d415188297e052fa025b804b500966012c40e5781cad03956072a42e5382ca505946092841a4f8349e8693c0d274264e44c9c069361326b444d0249904931092600a4b84c968683d030721e0d40c1881829030421e0740c0c8781503022035bc06b580d6701ac60f1bc663583c67198c60317c062d80c57018a612dbc25b702b6b096ce12d8c25b100b5f016b602d6805ab80b56016a616d3c1da583b4a0768e0ed185da182a6f054dc0a9ac153504a67094cc0a98c153100a5f014bc0296c052d00a57014ac0294c05290ba4f0d49c0e92c1d2503a470748c2e90c352104a3f0947c128f414b78296b052ce0258c04af8095b012ae0254c14a78294b0528e0a50c149f8293b052720a4dc1499829310525e0a4b41495829290524e0a494149182921150de061ac543381863010be0216c042b808531509e0612c1c23818431507e2a0f40c1d858371506a060cc54178782d03056060a45413878250304606084140f8181b0502e0604c06b780d6b01ace0358c1e37d546b078cf5118c062f80c5b018ae0314c7db7d336b1f6cf48d8c05af80b5b016ae02d4c7da783b4b0768f40d0c153782a6d054d6269a8153382a66054ca0297c052d80a57014a60a93c152582a47054860a8fc151f02a3b0546e0a8cc4d190296f052dc0a5b404af8095e012b60256804ab80956012a6025484ca78694e072960e5281ca383946132861a5084c9fcf13e13276164e84c9b8593613266124c814978292e1325a2a1bc0c358a867030c60217c042d80857010a62a13c0c2583847030862a0fc0c1d8a837030660a0bc0c15818290504e0608c0c108981f0f03a0606c0c0c898170f02a0604c0c0884b4c0b6881a8f0353704a6a094cc1a988052f00a5a014ac02948152703a4a0548c0a908251f05a3a0b46c128c81496829290524a0a4843c16818290f04a060847e3f05c7d098ea131c8063500c66096ec12dd405b700b6a016cc02d881daf03b5a076ac0ed4825a704b4d054ba0e968152b02a550547a0a8e4151a82a31902fc1a5e844bb06972012dc025a804b300962052bc0a5745ca70694d17298165282ca3069450b2881a508449f0693d112781a4e8349c869389a26c1a4d6609a069320d2621a4c014970392d1509a2a1143c1e818390f06a060c4340e818190f02a0604425b504b660b4dc1a9a8353305a62014bc02968052b00a520549c0e928152302a421147c168e82d1b06a320529a0e52814a3029450525a0a4a41492829210f05a060a43c1281821098fa131e8263b04c750b6fc12df405b700b6a016cc02d881daf03b5a076ac0ed487da704b4d054ba0e968152b02a550547a0a8e4151a82a318e2fc1a5e844bb06972012dc025a804b300962052bc0a5745ca70594a0b28c1a508249f0493d09278124e8349c869380926c1a4d6509a0493209262124c014970392d0907a120e80c1c818380906c1e0d4541a018310d03a060643c0a818110b6d812d807d3204b680b6c8169b0253405a64094c0060a054120fb6c096c01699025b40fb641f4f8169b00c140a8240dade1b5b836b680c6f018d60319c063180c5f018ba0316c062c80c57018aa0314c062882b6f076d60eda41db383b63076c20ad7c15ae82b5b056b20ed5c1daa82b53056a202d3c05a580b47016863e9be41358fa678e4c63e97c2d2ec625b094b23e95c2d2ac5253094a20293c052580a47014860e8fc1d1d83a37074660a5bc14b582969052ce0a58c14b08295f052ba0a56c14ac82957052aa0a54c14a88094f012960251c04a18293f052760a4dc04998292f052560a49c14918a86f030d62a19c0c318a85f0f0ba0616c0c2c8a8570f0aa0614c0c288084f010960211c04218383f030760e0dc0c198a82f030562a09c0c118281f030360a05c0c0986d6f0dadc1b5b4063780c6d018d6031a4063380c65018c603184062f80c5b018ae0314c1db783b6d056d60ada415b382b65056c60ad841daf83b5b076b20ad5c1da983b510169e02d2c05a380b43114de129b4453588a69114ce1299445318ba61114be2296c452b88a530149e0292c052380a430747e0e8ec1d1b83a33052de0a5b414b582969052ce0a59414b182961052be0a56c14ac82957052a60a54404a78094b0128e0250c149f8293b0526e024cc14978292b0524e0a48c44378786d030d6061a4443387865030c606184442f8185b110ae0614c04278084b0108e0210c1c1f8183b0706e060cc54178182b1504e0608c140f8181b0502e0604c06b780d6b01ace0358c1e3783c6b078ce0f18c062f80c5b018ae0314c2db78bb6b176d416d9c65b30bb63016be02d6c05ab80b530769e0ed3815a583b47076860ed085d3784a6e174d6229a85d3388a66174c612988052f80a5e014b602968052b80a56014a602948152782a4e054960a9281d2383a46054860a908351f86a3e0d47a0a5bc14b582967052c60257c04ad80957012a60a53c14a582947012860a4fc149d829390526e0a4cc14988292f0525a0a4ac1494829270524a0a48c14908a86f030d62a19c0c318085f010b60215c04298384f030960e11c0c218a83f03076160dc0c198a82f0f05a060ac0c148a8270f04a0608c0c108281f030360a05c0c0980d6f01ad60359c06b183c6f078d60f19c1e3180c5f018b60315c06298fb6f966d63ed9e49b180b5f016b602d5c05a983b4f076960ed1c1da182a6f054d60a99c153180a5f014b60295c052982a4f0549a0a92c1d2502a470548c0a914151f82a3b0546e0a8cc34b7c416e0d2d61a5a834b3c31660d2c61a58804af8095e012b60256804ab80956012a60254814a78294e0529a1a4fe109f0693b0b2741a4dc2c9b069330d2640a4bc14970392d150de061ac543381863010be0216c042b808530709e0612c1c23818431507e060ec541b818330505e060ac1413818230d03e1a0740c0d818190d02e1e0540c0981811078dc1b188062d00c56076dc0eda81db305b62016bc02d6805ab00b520769c0ed281da303b420749c0e908151e82a390546a168c4149e829390526a0a4c41497059220f07a060e43c1a8183107afc0f5f41eba86d7201ad4035981e3b03c75018dc031a8063300c62078bc1b1741daf03b520969a16d242da285b410549a0a924152282a410547c0a8f4151a85a32192fc125e844bb05972012dc025a804b300962072bc0e5681cab039520d29c1653434a60594a0b2921652034a305945802881250824a0849400526c0a4d414970592d0d09a061243c22818410b03a060643c0a81811 18 262143 7 127 11 2047 19 524287
def cc_35_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x1075bdf4f3bb1716f9d2d63219332b12a75e67eb2159549f2a50850c7c947a5214f224bc40d787e270f2939bfcb3633864ef0c2ce167bc256f24153068748bfa21417c1b1a41af68006b 0xd6f01ad60359c06b183c6f078dc031ac1e3383c630d8c40317c062d80c5a018ae03158062985b6f116d622da82db388b66076c602d7c05ad80b57016a60ed3c1da703b4b0768e0ed0c1da105a6f094dc0e9ac1d3503a67074cc0e98c1d3100a5f014bc0296c052d00a57014ac0294c052903a4f0749c0e92c1d2503a470748c0e90c1d2106a3f0d47c1a8f414b78896b052ce3258c04af8095b012ae0254c14a78394b0528e0e50c149f8593b0526e2e4cc14978292d17256264a4149382925172462648464378186b110ce0618c042f8085b010ae0214c1c278184b0708e0610c5c1f8183b0b06e060cc5c178782d03056060a45c13878250304606084480f8181b0502e0604c06b780d6b01ace0358c1e3783c6e078da0f19c1e3283c630d8c40317c062d80c5a018ae03158062983b67076cc0ed9405af80b5e016b602d6805ab80b56016a602d481da783b4e0d69a329bc453588a67194c60297c052d80a57014a60e93c1d2583a47074861a8fc251e86a3bfa4721a8dc2d1a86a330d4620a5bc44b582967aa2c60257c04ad80957012a60a53c1ca582947072860a4fc149e8693b132720a4dc149a869330d2620a4bdf89582927192463a1bc0c3588867030c60217c042d80857010a60e13c0c2583847030861a0fc341e8183b030721a0dc3c1a8183303062320bc0c1596027030462007c0c0d8281703026035bc06b580d6701ac60f1bc1e3583c67018c60317c062d80c57018a612dbc25b703b6b096ce12d8c25b100b5f016b602d6805ab80b56016a60ed3c1da703b4b0768e0ed0c1da103a6f074dc0e9ac1d3504a67094cc0e98c1d3100a5f014bc0296c052d00a57014ac0294c052903a4f0749c0e92c1d2503a470748c0e90c1d2104a3f0947c128f414b78c96b052ce3258c04af8095b012ae0254c14a78394b0528e0e50c149f8293d0b2760a4dc149a8b9330525e0a4b45c95899290524e0a4945c9189921190de061ac643381863010be0216c042b808530709e0612c1c23818431707e2e0f40c1d858372806a060cc5c178782d03056060a45c13878250304606084380f8181b0502e0604c06b780d6b01ace0358c1e3783c6d078d61b1a81e3383c66078ca0317c062f00c5b018ae0314c062903b6f076dc0edb405af80b5e016b602d6805ab80b56016a602d481da783b4e0d69be49bfb135eb267ca4c60297c052d80a57014a60e93c1d2583a490748e0e90c352086a3f0b47a1a8efd91c86a370b46a1a8cc25188296fb22d60a59ea0b18095f012b60255c04a98294f072960a51c1ca18293f0527a1a4ec4c9c829370526a1a4cc34988292f7a2560a49da091ae06f030d6a419c0c318085f010b60215c04298384f030960e11c0c218683f0d07a060ec0c1c868370f06a060cc0c189d02f030564c09c0c118601f030360a05c0c0984e7e09cfa035b406b480d6501ac20f1f4363d03c76078ea0f1b42e3503c690d8d00f1981e3283c64078c203178062903b7e076fa0edb81db683b6c096d412da425b403b66076ca0ed901db103b61076c002d7805ad00b56016a40ed3835a688a7a0b4f2129d8253884a66094ca0e9242d2083a3d0d474128e4251c05a360b46a168d025188296d132d20a5942cb08293d132720a4d434988586d030d21e1940c308683d030721e0d40c1884d6f09adc135b4063780c6b018ce0318c062f80c5d018b603164062b80c55018a6031441db78cb6b076cfe4d8c1daf83b5d0b6b61ad641dab83b550b6a616d4405a780b4b0168e02d0c2d35f526a0b4d21299c253304a63094c21295c252b04a550149e0292c052380a430b47e0e8ec1d1b85a33052de325ac14b38f963052be0a5742cad89959052ae0a5542ca9859510129e0252c04a3809430527e0e4ec149b8f9330525e164ac1493859231f0de061ac6433818630b0be161740c2d818590b0ae1e1540c29818510109e0212c0423808431f07e060ec1c1b818330b05e060ac2c13818231f03e0606c140b818130d8d40f198062f00c52076dc02da81db300b62016bc02d6805ab00b520769c0ed281da483b46076841ad0425a008a6e094c402968052b03a490d482168f41d1c83a35074620a4f44c9c82935132621e0f40c1c8783503062320b4741283d7d0daf40f5d81eba80d6e01ac40f1f81e3e80c6e018d403198063103c5e0d8ba22df82dbe84b75096e402da805b303b590d6a216d341da485b4509682129d8253a80a6e014d402998053103a5e074b40e9641d2c03a56074a41a944352806a461148bdc910251f04a3d0529a2652414a2869410525a264a41492889210d09a061243c22818411907a3a0d43c16818290f04a0608426b784d6e09ada031bc063580c67018c60317c062e80c5b018ae03154062983b6f116d60ed9c45b183b5f0b6b60ed5c2da980b4f0169602d1c05a184a67094cc12994252b84a56094aa12950052780a4b0148e0290c451f83a3b0746e228cc14b78896b052ce2258c14af8595b052ae1654c04a78094b0128e0250c149f8393b0526e3e4cc14978892b0524e2248c44378186b110ce0618c2c2f8585d030b61615c3c2a818530109e0212c0423808431d07e060ec1c1b818331105e060ac4413818231d03e0606c140b818130daf40f5d806b700d62078fc131e81e3b03c72018dc031a8063300c62078bc1b17445bf05b7d096ea12dc805b500b66076b21ad441da683b490768a12d04253b04a75014dc029a8053300a62074b40e9641d2c03a56074a41a944352803a460748a0e910251f04a3d0529a2652414a2869410525bcc4a41492889210d09a061243c22818411707a3a0d44416818291d04a060844d2402a440d2b80e55014a603948052880a500463f05c7d098ea131c8063500c66096ec12dd405b700b6a016cc02d8b99af03b5a076ac22d4825a704b4d114f40a9d8152709a420547c0a8f4151e02a35114640a8c445180297e092f40a5d814b90096e012d40259804b10695e072b40e55834a90294e052940a51824a1029360526a0a4d014970892d1509a2a114441e818391506a060c40c14818210f03a060643c0a8181101ade035ac06b380d63078de231ac1e33f6463018be0316c062b80c530b6dfd4db82db684b67096ca12d8c25b100b5f016b602d6805ab80b56016a616d3c1da583b47176861299c253304a65014be02978052d80a5a014ae02958052980a52e849e1a9381d2583a4a0748e0e918452186a420947e128f8251e8296f112d60a59e98b18095f012b60255c04a98294f072960a51e58a18293f0b2760a4dc5c998292f0525bc84ac4c94829270524a2248c4c908e86f030d62219c0c318085f010b60215c0429a204f030960e11c0c218b83f3807a060ec2c1b8b03503066220bc3c168182b030523a09c3c1281823030421407c0c0d8281703026035b806b106c6a078cc0f174362d03c56078aa52db835b508b660d6c40ed781dae83b4e0d69a0e9242d2085a3d0b472168d42d188293d132720a4d434988683d030721e0d40c1880c5f118b60315c062983b5f116b60ed5f69a983b4f296960ed1f81a184a5f094b60295c252985a4f014960291c052185a3f074760e8dc2d198295f112b60a55c7ca98294f1f2960a51c7ca18293f072760a4dc7c998292f0b2560a49c2c918e85f030b62215c0c298f84f030963e11c0c218f83f030760e0dc0c198582f030561609c0c118f81f030360a05c0c0980c5f018b60315c062983b5f0d6b61ad5c35a980b4f0169602d1c05a184a5f094b60295c252980a4f014960291c052185a3f07476168dc2d198295f112b60a55c7ca98094f012960251c04a18293f0d2760a4dc34998292f0b2560a49c2c918e85f030b62215c0c298084f010960211c04218683f030761a0dc0c198582f030561609c0c118f81f030360a05c0c0983c6d0d8d40f1981e3286c5a078ac0edb81db694b5e016b402d5805a903b4e0d69a0e9242d2084a3d094720e8d425188293d132720a4d434988683d030721e0d40c1880d6e07ad4035981eb100c5d018b203154062886b6a076cc0ed781dae83b5c076b20ed5435a903b510169c02d08253704a62074ba129641d2a83a5101494029181d1c85a31052ba2656414aa899510f0ba061643c2a818511905a16094273f08e7d09afc035f76abe00d7901aea035c806b880d70078fc0f1f41e3e03c79078ea131c81e3886c70078da1b1a81e3303c65018bc0314825bf06b7dd86f80edb81db680b5e016b402d5805a903b4e0d69a129f82d3e84a6e094d212988253080a5a014ac0e9242d2084a3d094720e8d425188497e052fa0a5f024bc82975092e4265c750b80293d132720a4d434988487e0f0fba01f00c3c84875090e4061c40c380683d030721e0d40c188c82d0b04a0f1b4363503c66078ca03178062903b6e076da02d7805ad00b56016a40ed3835a683a490b482128f4251c83a35094620a4f44c9c899350d2621a0f40c1c87835030620317c062d80c57018a60ed7c45ad83b57d46a602d3c05a580b47016861297c252d80a57094a60293c052580a4701486168fc1d1d83a370b4660a57c44ad88957132a60253c04a58094701286264fc1c9d83937132660a4bc2c95859270b2462a17c0c2d88857030a60213c042580847010862a0fc0c1d8383703066160bc0c1585827030462607c0c0d89817030260ed7435ad03b56076aa02d3805a107a6e034d41e998353103a5e074ba02938052500a46014840e8f8351e839390b262124b4249483925092420a0b44c14828250d0421f17c0e2d87c570f8a602d7c05ad80b57016a602d3c05a580b47016860e97c3d2d83a570f4a60e93c452583a47d0486028fc051d80a37014661657c0cad859570b2a61253c24a58094709286024fc049d8093701266164bc1c95839270b2460a17c3c2d828570f0a60a13c44258284715086020fc041d80837010660a0bc1c1582827150460a07c2c0d828170b026135bc26b76456d018de131b80636ef46c018d6031a4063380c65018c603188063080c60018be0316c062b80c53076de12db81db683b6c096d612da41db383b65096c612d8835b0ee360076be22d6c1dabeb3530169e02d2c05a380b43094de129b82d3684a5f094bc1296c252c84a53094a412944052780a4b014940291c052300a430b47e0e8ec1d1b85a33052de125b814b68296c092d6125a414b382965092c6125884cb0e9160052be2256c14ab8f9530129e0252c04a3809430527e0e4ec149b8f9330525e164ac149385923090de121b83c36e706c030d6061a4243384865030c6121880c30818601d0be0616c442b818530109e0212c0423808431f07e060ec1c1b818330b05e6c0b40c15858270b04a0608c7c0f8181b0502e0604c1ebe86d7a07aec0f5d406b700d62078fc0f1f4063700c6a018cc031881e2f06c5d096fa12de825bb04b75076b21ad4425a684b4a0969212d2035a305b450b6880ed042d3f04a7d014dc029a8053300a62074bc12974352e03a5a074ac0e9541d2a03a520b49c129342d2603a4a074920e9201d2303a45074880e9081d2083a401147c128f414a6899490528a1a5041496899290524a124843426818490f08a0610424168482a03052060a0241307825c60480608406b780d6b01ace0358c1e3788c6b078ce2318c062f80c5b018ae0314c25b784b6e096da12d9c25b280b63016c402d7c05ad80b5a016ae02d5805a985b4f076960ed1c2da184a67094cc12994052f80a5e014b602968052b80a56014a602948452786a4e074960e9281d2383a46114861a908051f80a3e0147a0a5bc44b582967112c60257c04ad80957012a60a53c1ca5829471f2860a4fc2c9d829370b2660a4bc14968892b132520a49c14928892311242221bc0c3588867030c60217c042d80857010a63a13c0c258384703086160fc5c1e8183b0b06e160d40c198882f0f05a060ac0c14888270f04a0608c0c108e81f030360a05c0c0983c6d0d8d40f1981e3280c5e018a40edb81db680b5e016b402d5805a903b4e0d69a129a8253303a490d482128f4251d04a39094701a8d82d1a85a3407462164f43c9c879350d2620a0f44c1c828350d0620317c062d80c57018a60ed7c65ad83b57c66a602d3c05a580b47016861297c252d84a5a094ae12958052980a4f014960291c052185a3f074760e8dc5d198595f032b61e55c3ca98094f012960251c04a18793f072760e4dc3c998792f032561649c3c918285f150b60a15c54298084f010960211c04218283f070760a0dc54198282f0b0560a09c54118281f0f0360a05c3c0980d6f01ad60359c06b183c6f198d60f19f2a3180c5f018b60315c062984b6f096da12dac25b504b67096cc12d9405af80b5b016ae02d4c2da783b4b0768e2ed0c253785a6e094da0297c052f00a5b014b40295c052b00a53014a41293c352703a4b074940e91c1d2304a4309484128ff211f04a3d052de325ac14b3d2163012be0256c04ab809530529e0e52c14a3c91430527e164ec149b8b9330525e0a4b42495899290524e0a4942491849215a0de061ac643381863010be0216c042b808534009e0612c1c23818431707e060ec2c1b818330905e120b40c158482a03052060a02413848260f04b880900c11818210803e0606c140b818130bade175b82eb680c6f018d60319c063180c5f018ba0316c062c80c57018aa0314c062883b6f076d60eda41db383b63076c20ed7c1dae83b5b076b20ed5c1daa83b53076a202d3c05a580b4701686169bc2d3685a6b0b4ce169941d3183a5f074ba1696c252c83a57074aa0e94c1d2880a4f014960291c052180a3f074760e8e41d1b83a330b4620a5bc64b5829671f2c60a57c14ae8f95b132b20a55c14aa8f953132a20253c04a580947012860a4fc1c9d82937072660a4bc2c95829270b2463e1bc0c358c867030c63e17c3c2e8185b030b23e15c3c2a81853030a20213c042580847010860e0fc0c1d8383703066160bc0c1585827030463e07c0c0d8281703026135bc26b704d6d018de031b4063580c69018ce03194063180c61018be0316c062b80c53076de0edb41db583b69076ce0ed941db183b61076be0ed6c1dac83b57076a60ed4405a780b4b0168e02d0c1d3783a6d074d60e9a41d3383a65094c612984252f84a5d074b61295c252a84a530149e0292c052380a430147e0e8ec1d1b83a33052de0a5b444b588969052ce0a59444b189961052be2256c14ab889530129e0252c04a3809430527e0e4ec149b839330525e164ac149385923110de1e1b40c3581869110ce1e1940c3181861110be0616c442b818530109e0212c0423808430707e060ec1c1b818330b05e060ac2c13818231d03e0606c140b81813 19 524287 7 127 11 2047 19 524287
def cur_35 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (cc_35_3 (Nat.sub p 96)) (cc_35_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_35_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_35_0 p) (Nat.blt p 32)
def f_35 : Nat → Nat × Nat := unpackForestF 0xfa8e40b5bf68e40b53f2d8c0a5fee9139463e4dbb924fe6d7b912b0296f8343cf1b33b60d95f3637cced4f5353ce5834243ce1b00a57c518f123ec6d4f10240294efb6ebed980a3fb89bae266028ced144b118ec13e0256eb1449f1ae7c639edae7b63a24d27b439e4f80953984da613484dae513484d8e2a6b8a98e2a5b8a94e116e8459a113e024ce01446f1adf1446f18dbb4272d8dcb5b72d4db96e6e598092b6a511846360d398342605b981660248d5b635698d5a59568cc085f4cd4d32614ed4d31600215cfb6e3ed98fa6b431f8fa633e8e4083f3318ccb6a32d98ca6e32998082f2ed205c6b28d20a2481718c5b6a1b18c6a4f1c9f072641a90c5b62169a8082712d24146b0ed24146304dac136306df813430207c003f 7 11
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 fullMask g_35 ep_35 126 bds_35 (dagTraceF fullMask rootStock 10 f_35) (cur_35 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_35 ep_35 bds_35 126 (dagTraceF fullMask rootStock 10 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_35 ep_35 bds_35 126 (dagTraceF fullMask rootStock 10 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_35 ep_35 bds_35 126 (dagTraceF fullMask rootStock 10 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_3 : treeBlockF 96 126 (dagCheckNodeV4 fullMask g_35 ep_35 bds_35 126 (dagTraceF fullMask rootStock 10 f_35) cur_35) = true := by decide +kernel
theorem nj_35_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_35 ep_35 bds_35 126 (dagTraceF fullMask rootStock 10 f_35) cur_35) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_35_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_35_1 h1 h2)
theorem nj_35_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_35 ep_35 bds_35 126 (dagTraceF fullMask rootStock 10 f_35) cur_35) i = true := block_join nj_35_1 (fun _ h1 h2 => treeBlockF_at nb_35_2 h1 h2)
theorem nj_35_3 : ∀ i, 0 ≤ i → i < 126 → (dagCheckNodeV4 fullMask g_35 ep_35 bds_35 126 (dagTraceF fullMask rootStock 10 f_35) cur_35) i = true := block_join nj_35_2 (fun _ h1 h2 => treeBlockF_at nb_35_3 h1 h2)
theorem nc_35 : ∀ i, 0 ≤ i → i < 126 → (dagCheckNodeV4 fullMask g_35 ep_35 bds_35 126 (dagTraceF fullMask rootStock 10 f_35) cur_35) i = true := nj_35_3
theorem lb_35 : LowerBin fullMask rootStock g_35 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def wg : List Gate := [⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [0, 1]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.and, [6, 8]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.and, [3, 2]⟩, ⟨GateOp.or, [9, 5]⟩, ⟨GateOp.and, [12, 1]⟩, ⟨GateOp.or, [11, 4]⟩, ⟨GateOp.and, [14, 13]⟩, ⟨GateOp.or, [15, 0]⟩, ⟨GateOp.and, [16, 10]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4008241832 * 2 ^ 32 + 3941116416) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4008241832 * 2 ^ 32 + 3941116416)) (12 - 1) := by
  rw [show canon fullMask (4008241832 * 2 ^ 32 + 3941116416) = g_35 by decide]
  exact lb_35

end PEqualNP.Outside.L_meta_88269

theorem PEqualNP.Outside.L_meta_88269 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241832 * 2 ^ 32 + 3941116416) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241832 * 2 ^ 32 + 3941116416) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_88269.table2_from_lowerBin (4008241832 * 2 ^ 32 + 3941116416) 12 PEqualNP.Outside.L_meta_88269.root_lb PEqualNP.Outside.L_meta_88269.wg 17 rfl PEqualNP.Outside.L_meta_88269.wfits PEqualNP.Outside.L_meta_88269.weval
