import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88207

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

def m_0 : Nat := 0xaa000000aa
def s_0 : List Nat := [0x2200000022, 0xa0000000a, 0xaa]
def g_0 : Nat := 0x20000002a
def ep_0 : Nat := 0x2800000000000000000000000000000000000000020000000800000002000000200000000000000000
theorem epk_0 : ep_0 = edgePack 0xaa000000aa g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0xaa000000aa &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xa0a0a0a
def s_1 : List Nat := [0x2020202, 0xa000a, 0xa0a]
def g_1 : Nat := 0x2020a
def ep_1 : Nat := 0x2080000000000020008000000000000000000000000000202000000000000000000
theorem epk_1 : ep_1 = edgePack 0xa0a0a0a g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xa0a0a0a &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xf000f0000000000
def s_2 : List Nat := [0x500050000000000, 0x300030000000000, 0xf0000000000]
def g_2 : Nat := 0x100070000000000
def ep_2 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040000000000
theorem epk_2 : ep_2 = edgePack 0xf000f0000000000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xf000f0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_4 : Nat := 0xff00000000
def s_4 : List Nat := [0x5500000000, 0x3300000000, 0xf00000000]
def g_4 : Nat := 0x1700000000
def ep_4 : Nat := 0x60000000000000012000000000000001400000000
theorem epk_4 : ep_4 = edgePack 0xff00000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xff00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xff0000000000
def s_5 : List Nat := [0x550000000000, 0x330000000000, 0xf0000000000]
def g_5 : Nat := 0x170000000000
def ep_5 : Nat := 0x6000000000000001200000000000000140000000000
theorem epk_5 : ep_5 = edgePack 0xff0000000000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xff0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0xff000000000000
def s_6 : List Nat := [0x55000000000000, 0x33000000000000, 0xf000000000000]
def g_6 : Nat := 0x17000000000000
def ep_6 : Nat := 0x600000000000000120000000000000014000000000000
theorem epk_6 : ep_6 = edgePack 0xff000000000000 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0xa0a0a0a0a0a0a0a
def s_7 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_7 : Nat := 0x202020002020a
def ep_7 : Nat := 0x800000200000002080002000000020008000000000000000000020202000202000000000000000000
theorem epk_7 : ep_7 = edgePack 0xa0a0a0a0a0a0a0a g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_7 : ∀ b ∈ bds_7, 0xa0a0a0a0a0a0a0a &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_7 : Nat → List (Nat × Nat) := fun _ => []
def f_7 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 0 bds_7 (dagTraceF m_7 s_7 4 f_7) (cur_7 0) s_7 4 = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_7 g_7 ep_7 bds_7 0 (dagTraceF m_7 s_7 4 f_7) cur_7 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_7 : LowerBin m_7 s_7 g_7 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xc0c0c0c0c0c0c0c
def s_8 : List Nat := [0x404040404040404, 0xc000c000c000c, 0xc0c00000c0c, 0xc0c0c0c]
def g_8 : Nat := 0x404040404040c
def ep_8 : Nat := 0x400000800000400000000080004000000000008000000000000000000000000000000000004040404040400
theorem epk_8 : ep_8 = edgePack 0xc0c0c0c0c0c0c0c g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xc0c0c0c0c0c0c0c &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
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

def m_9 : Nat := 0xaa00aa00aa00aa
def s_9 : List Nat := [0x22002200220022, 0xa000a000a000a, 0xaa000000aa, 0xaa00aa]
def g_9 : Nat := 0x200020022002a
def ep_9 : Nat := 0x20002800000000000000080000000000000000000200020000000800020002002200200000000000000000
theorem epk_9 : ep_9 = edgePack 0xaa00aa00aa00aa g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_9 : ∀ b ∈ bds_9, 0xaa00aa00aa00aa &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := fun _ => []
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xf000f000f000f00
def s_10 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_10 : Nat := 0x100070005000700
def ep_10 : Nat := 0x400000000000600000002000000000000000000000000000000000001000200000002000100040005000400
theorem epk_10 : ep_10 = edgePack 0xf000f000f000f00 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_10 : ∀ b ∈ bds_10, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_11 : Nat := 0x2020000222a
def ep_11 : Nat := 0x202800000000000000000000000000000008000002020000000800000202000022200000000000000000
theorem epk_11 : ep_11 = edgePack 0xaaaa0000aaaa g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_11 : ∀ b ∈ bds_11, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := fun _ => []
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xf0f00000f0f0000
def s_12 : List Nat := [0x505000005050000, 0x303000003030000, 0xf0000000f0000, 0xf0f0000]
def g_12 : Nat := 0x107000005070000
def ep_12 : Nat := 0x400000000000000000000000006000000020000000000000000000001020000000200000104000005040000
theorem epk_12 : ep_12 = edgePack 0xf0f00000f0f0000 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_12 : ∀ b ∈ bds_12, 0xf0f00000f0f0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xff000000ff
def s_13 : List Nat := [0x5500000055, 0x3300000033, 0xf0000000f, 0xff]
def g_13 : Nat := 0x170000003f
def ep_13 : Nat := 0x2800000000000000000000000000000000000000060000000c00000012000000300000001400000000
theorem epk_13 : ep_13 = edgePack 0xff000000ff g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_4, s_4, 4, g_4)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_4
theorem sub_13 : ∀ b ∈ bds_13, 0xff000000ff &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xff000000ff00
def s_14 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_14 : Nat := 0x170000003700
def ep_14 : Nat := 0x200000000000000000000000000000000000000006000000040000001200000032000000140000000400
theorem epk_14 : ep_14 = edgePack 0xff000000ff00 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_14 : ∀ b ∈ bds_14, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xff000000ff0000
def s_15 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_15 : Nat := 0x17000000370000
def ep_15 : Nat := 0x20000000000000000000000000000000000000000600000004000000120000003200000014000000040000
theorem epk_15 : ep_15 = edgePack 0xff000000ff0000 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_15 : ∀ b ∈ bds_15, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xaaaaaaaa
def s_16 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_16 : Nat := 0x22222a
def ep_16 : Nat := 0x22080000000000220008000000000000000800000000002222200000000000000000
theorem epk_16 : ep_16 = edgePack 0xaaaaaaaa g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_16 : ∀ b ∈ bds_16, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xf0f0f0f
def s_17 : List Nat := [0x5050505, 0x3030303, 0xf000f, 0xf0f]
def g_17 : Nat := 0x507070f
def ep_17 : Nat := 0x2080000000000020008000000000000000000000000000202000000000005040400
theorem epk_17 : ep_17 = edgePack 0xf0f0f0f g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_17 : ∀ b ∈ bds_17, 0xf0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xf0f0f0f00000000
def s_18 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_18 : Nat := 0x107070700000000
def ep_18 : Nat := 0x600000000000006000000000000000000000000000001020202000000000104040400000000
theorem epk_18 : ep_18 = edgePack 0xf0f0f0f00000000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
  · exact lb_3
theorem sub_18 : ∀ b ∈ bds_18, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xff00ff0000000000
def s_19 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_19 : Nat := 0x1100170000000000
def ep_19 : Nat := 0x600000000000000000000000000000006000000000011001200000000001100140000000000
theorem epk_19 : ep_19 = edgePack 0xff00ff0000000000 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_5, s_5, 4, g_5)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
  · exact lb_5
theorem sub_19 : ∀ b ∈ bds_19, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := fun _ => []
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xffff000000000000
def s_20 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_20 : Nat := 0x1117000000000000
def ep_20 : Nat := 0x6000000000000000600000000000011120000000000001114000000000000
theorem epk_20 : ep_20 = edgePack 0xffff000000000000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_6, s_6, 4, g_6)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
  · exact lb_6
theorem sub_20 : ∀ b ∈ bds_20, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xaaaaaaaaaaaaaaaa
def s_21 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_21 : Nat := 0x202020022222a
def ep_21 : Nat := 0x20202800000200000022080002000000220008000202020000000800020202002222200000000000000000
theorem epk_21 : ep_21 = edgePack 0xaaaaaaaaaaaaaaaa g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 5, g_7), (m_9, s_9, 5, g_9), (m_11, s_11, 5, g_11), (m_16, s_16, 5, g_16), (m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_7
  · exact lb_9
  · exact lb_11
  · exact lb_16
  · exact lb_0
  · exact lb_1
theorem sub_21 : ∀ b ∈ bds_21, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_21_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xd41b50b40b40b40b40b218197e17e07e07e07e07e07837807807425505215205205205205204c34c04c0482290033001 0x7c4f02e2c85c51072bc0e5741caa98152070ac0e1542c27058424007c4c0c8f017080220703c600742c2205c590b8a20e574c0ad03956072aa0e5382ca10393e2a2640e4b850910385e070ba16138e0269b04c0b08a16108d01f0d0323205c080881c0f1801d0706848d401d28111501e098380b0b1a905b42072bc545481c9e8392e0924450178982d100561a0a4161382c210383d0905c120881c12073500c4a00e54020260303c164a4169081caf0a1520727c124c81c968905e100b41415810290584e0b084120f824190382da869738d0e4925c324370466cc52d68a1a2133092460e13ce825838472e0860e0fc2c198382f180460e07c08098001f 12 4095 5 31 11 2047 19 524287
def cc_21_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c09c096396096090372f7206e26e06c154c5405405405215202f22c12c02c02c02c02c026326026020302f020001000 0x1f0a80385c7a0a0ec4a1d01403824848a504d4a012f3f25a784ace494824a084929092420e1342c188382d0b0520e0942c10b703807068d413025ac84b515e4a4d853948a10493e09264bc4b41c0eb40190702a20044249a04b59096a2bc969592104a326429c8c508249f3113d60278124d424992f12d160420e075700c83815040220e11141280385c4e0a0944f1200c03814588a412d0559292a15e522b49855918a90493e092640e1342c108381d0b0320e0542c08a1128 12 4095 5 31 11 2047 19 524287
def cc_21_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e08c18c08a170d6e16e06e06c16c047346042242040128c280261260260260032001000000000 0x1604a2b09e53452a669b5c8e5f918d513952262161642c288384d0707a160e41c1a858310b0680e0d29a2d5334d84483488e5c918ac141a22728c4c42c2c858510b0820e0f6801d058399e070160d81c1a838340b063340e01c1a4b04c8e6a530939f9214723d092b2125442494849210705b280a41c1293021092491cd6a09a14824e724851c8f424ac8495109263184a82494c51280924c12484b0188382d880520e094681083844 12 4095 5 31 11 2047 19 524287
def cur_21 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_21_2 (Nat.sub p 64)) (cc_21_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_21_0 p) (Nat.blt p 32)
def f_21 : Nat → Nat × Nat := unpackForestF 0x2c128aa8e6b13caa4e40b4b9ed367a399e4e6783a9e0e00b439a0e2524e9613250290292e224e888f6212a884a220290290dcc5272d49ca5e72969e9507a141ca56744a1d028729480a336e0e1a14e6a131a0190252d714e5c4f5713c5c4b570190250d1c5246949195e465693a504e1411956484f12018465480933424a0f03e3e4f0f02e0212cc04d30130c03e300b8c01d0210c6b521a548685e1a1688b502254068561c130702c1a148082304948115204178105a0cd40325004158184c060f010520204c001f 7 11
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 89 bds_21 (dagTraceF m_21 s_21 7 f_21) (cur_21 0) s_21 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_0 : treeBlockF 0 32 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 89 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_1 : treeBlockF 32 64 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 89 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_2 : treeBlockF 64 89 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 89 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
theorem nj_21_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 89 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_21_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_21_1 h1 h2)
theorem nj_21_2 : ∀ i, 0 ≤ i → i < 89 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 89 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_1 (fun _ h1 h2 => treeBlockF_at nb_21_2 h1 h2)
theorem nc_21 : ∀ i, 0 ≤ i → i < 89 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 89 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := nj_21_2
theorem lb_21 : LowerBin m_21 s_21 g_21 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xcccccccccccccccc
def s_22 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_22 : Nat := 0x404040404040c
def ep_22 : Nat := 0x400000800000400000000080004000000000008000404040404040c00000000000000000004040404040400
theorem epk_22 : ep_22 = edgePack 0xcccccccccccccccc g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 6, g_8)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_22 : ∀ b ∈ bds_22, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 6 f_22) (cur_22 0) s_22 6 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 6 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xf0f0f0f0f0f0f0f
def s_23 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_23 : Nat := 0x10707070507070f
def ep_23 : Nat := 0x400000800000600000002080006000000020008000000000000000001020202000202000104040405040400
theorem epk_23 : ep_23 = edgePack 0xf0f0f0f0f0f0f0f g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 6, g_8), (m_7, s_7, 5, g_7), (m_10, s_10, 5, g_10), (m_18, s_18, 5, g_18), (m_12, s_12, 5, g_12), (m_17, s_17, 5, g_17), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_8
  · exact lb_7
  · exact lb_10
  · exact lb_18
  · exact lb_12
  · exact lb_17
  · exact lb_1
  · exact lb_2
  · exact lb_3
theorem sub_23 : ∀ b ∈ bds_23, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x80064e6404504404403e33a23811ce02d001 0xa15d4959415549513125685e585d585c3859585578523851385058254c5e825d42554949492a2126685e585d585c38595855885238513850481d5815535c585c3850495038503850635a435632564a3e495a21564929583d3839583538313829381938119247494b7147492b1127384b5847382b5827481f381b58173813001f 12 4095 5 31 11 2047 16 65535
def f_23 : Nat → Nat × Nat := unpackForestF 0x295d191e25d151cb5a5d70b562958956149c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 11 bds_23 (dagTraceF m_23 s_23 7 f_23) (cur_23 0) s_23 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23 : treeBlockF 0 11 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 11 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 11 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := fun _ h1 h2 => treeBlockF_at nb_23 h1 h2
theorem lb_23 : LowerBin m_23 s_23 g_23 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xff00ff00ff00ff
def s_24 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_24 : Nat := 0x1700170037003f
def ep_24 : Nat := 0x20002800000000000000080000000000000000000600060004000c00120012003200300014001400040000
theorem epk_24 : ep_24 = edgePack 0xff00ff00ff00ff g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_13, s_13, 5, g_13), (m_4, s_4, 4, g_4), (m_15, s_15, 5, g_15)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_9
  · exact lb_13
  · exact lb_4
  · exact lb_15
theorem sub_24 : ∀ b ∈ bds_24, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x38e9d1a29d0a0ec701 0x3938392064583940504c325439282024823f723b42371233393a3922001f 7 127 3 7 11 2047 16 65535
def f_24 : Nat → Nat × Nat := unpackForestF 0xa3f28eec58a130a37495102428cc01f 3 11
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 9 bds_24 (dagTraceF m_24 s_24 6 f_24) (cur_24 0) s_24 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24 : treeBlockF 0 9 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 9 (dagTraceF m_24 s_24 6 f_24) cur_24) = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 9 (dagTraceF m_24 s_24 6 f_24) cur_24) i = true := fun _ h1 h2 => treeBlockF_at nb_24 h1 h2
theorem lb_24 : LowerBin m_24 s_24 g_24 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xff00ff00ff00ff00
def s_25 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_25 : Nat := 0x1100170015003700
def ep_25 : Nat := 0x400200000000600000022000000000000000000000006000400040011001200100032001100140015000400
theorem epk_25 : ep_25 = edgePack 0xff00ff00ff00ff00 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_14, s_14, 5, g_14), (m_19, s_19, 5, g_19), (m_5, s_5, 4, g_5), (m_2, s_2, 4, g_2)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_10
  · exact lb_14
  · exact lb_19
  · exact lb_5
  · exact lb_2
theorem sub_25 : ∀ b ∈ bds_25, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_25_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa80a80a428cc8c08c088288070c7007007006c26c06c06636414cc4c04c04c04c04c046346042242040140028c033001 0x1d1500805c0c34d1e3491c3450f34104a4904a41039490394117056170460e03e0381e19238040341a35d14359073551835104a5904a5103959039511705e1704e030360482e132500805c112381013804034082441535e1435a123560f35204a3904a3103939039310e05e02046020360482e0a250091500805c0613804034043500c45e0b45a074560545204a4904a410394903941030560204e0203e0381edf34fd634bbb3479a3439224b882437c23b6b2336514b5d1434e13b3c1331f1231b04f160470d03f010370482f0381f0001f 12 4095 5 31 11 2047 20 1048575
def cc_25_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd41a0657c62883085f13e07c0f05e03a1740e81d0343680d0190b20602c0180300546a81502a0540a8112011 0x3e0249a8bd3114a51293d24a704652457a40ad44156802a4fc4f930993d12d0705a0e0741c0ab4154480288c051100a2b14442028d8051a1203214c62288c0051680a2b130522b8a0551380a24242464748852908993b35274694e4969c1213715e6a2b4cc55978a92e14e58294a851930a10381d07034940581c0aa0014 11 2047 5 31 11 2047 19 524287
def cc_25_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0513a20440804f85f03e0706e01c03616c0d05a030222040080100184300600c0180300318600c018001800 0x2f8a54b132c24b52890b20a75314ac628d0050b109f2f132c225a0e0741c0d600160702b7805210925002484291604f2309657014a8028f80b280a53e132b88bd6d14ad12d3d242b22bd5856aa8ab53152a427cb04c9e8968381d07035440581c0acf0148c2492c0923928461508a0b90c4f2109641014 11 2047 5 31 11 2047 19 524287
def cc_25_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4390b36a2a82a0a4690a0680a028094e41902318c2308493e4c13040d004003d0c0210801100400 0x4335a716850697a012d3fa567e4a4e28f4e898be9292c242090f412168242577468dc091e4123ba5075478e84a1cc12368246d278dc909b51d3db5271694f4979e12d3b256724a4e28f5c094931210485a090a9bc13024256c048d48e1089c34834614a4b4928e5193414e56294ce51920a13313e35264c24b40e1681c1d0382a8c5017c0a2f82c 10 1023 4 15 10 1023 19 524287
def cc_25_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c09449409405fb5e05e05c15c05c05a15623703603603603603603033002e12e010f1000c20c00c0063060060003000 0xa1128a01249f0289e024b345db145ab8456b5455b435eb335db234eb134d9825990251b023aaf239ae238ad236722315b1494c141aa13aa9139a8138a5136401310f03da203a9d0369c0359b034752388b13c8b2428723a99459984518a3528634a9724e8024a96246782428a23d95129351210482d0482a940260482593024772408e1408d04c8b03491459904518a35a7b3428f24e7e24a8c246722428a23d3b131891292f1210483d0482d0482575234870247524885148840447723c8212881024 12 4095 5 31 11 2047 20 1048575
def cc_25_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1b8322b776c0d8191320640b89702e05c0b81322604c0714e01c0288500a0140280294500a000a00000000 0x4a5cbe2500395cbd1500805cd445eb245dd535eb435dd534ed4349b8342b5341d325e80259d2252d1251cf250cc15e56159c9152c8151c6150c105ec005dbf05c07055bc052ba35cb9150b735cb6250ac138a7134a4038a10347523cab128a612404828a0024ac238ab234a30389f0344223ca7128a6124038289e024a423804a34a31380393404034 11 2047 5 31 11 2047 20 1048575
def cc_25_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xd83a8721de3bc1782e0dc07a0e85c0ae548a90120202400800b29602c0314600c01042004008010001000000 0xba344b735477250461500805c752384213804034d9014de45edd45dd4455b1452dc356d4355db34eb134d9925991251da23978231d8139481311403dd7035c7150d02507745cce15ccb150c505c04850d045ccd15cca150c405cbe050d0349b63414645cce15ccd150c305c03850c735ccb25cca250c205cbd050c734eb9342c515cc4150c305cc2050 11 2047 5 31 11 2047 20 1048575
def cc_25_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x2208060080010 0xe3024db45eb345dde35add359d5356b3351d5346dc345e22497e241e1149531415c1394d1310c04de0045 10 1023 5 31 11 2047 20 1048575
def cur_25 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_25_7 (Nat.sub p 224)) (cc_25_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_25_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_25_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_25_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_25_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_25_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_25_0 p) (Nat.blt p 32)
def f_25 : Nat → Nat × Nat := unpackForestF 0xe3049c092780a4f00450169faf17b5e2eebb56d769dae8e7640a6b939d706a02d2ef1a75e349bc4bd7894af128e8349bc4a19a57334a85e15eca4b994942f0a95e151c769d7854308ae61150c20b984142f02f5e05dbc0b97a942f4a85e0520168f72d72e4a84dc56b66b96c9426e2acdb5e9b6bb36d3a6da6cda3a9b473368e26d1b55a38ab469364ea6c9ccd938a62514c4926c9b51a38a3271360ea78944f1249e0513c0926c1b4d8359b06802d0e4e2cc9c519349d2691a4c94c9826930480292e262cc4c518949d1a502342644a468b069128f6249480a4387048fad6a10a4420447d4bd024a204123ea5a7d4acfa949f49480a3b6c6a4d8979e4123625a774a0d8959cd1e3992873048d8949b11eb61296c04cda909b51d3602401466d28e1a41a3314e6628ccc4f804a5af14e5e28cbc4f97896af0165f294bc05004a1a7c5e4f8a49e9693caf2b93c570289e5693cab2a0144f2a49e4f93c0b2814a4f028024ecf62f1ec524b0487a948f4af1e95a454a08a541142e1e95641278824b1040a1e9523d27c7c090f49680933206a440d28812d10242202bc6c05080ad1a240202ac60530c0a218014202a440538b40a1014a2b260405189cae139542702840508800b10a4221474425288499100140124638d2474a80e3450109e2ed74651c0bb511709c0211c39af0735a134a01cd58411c081380e6a41c178041f8145e028b41094020a80405c028ac0c4e00a2902350020ac040f8041b8001f 8 11
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 228 bds_25 (dagTraceF m_25 s_25 7 f_25) (cur_25 0) s_25 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_0 : treeBlockF 0 32 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_1 : treeBlockF 32 64 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_2 : treeBlockF 64 96 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_3 : treeBlockF 96 128 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_4 : treeBlockF 128 160 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_5 : treeBlockF 160 192 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_6 : treeBlockF 192 224 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25_7 : treeBlockF 224 228 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) = true := by decide +kernel
theorem nj_25_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_25_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_25_1 h1 h2)
theorem nj_25_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_1 (fun _ h1 h2 => treeBlockF_at nb_25_2 h1 h2)
theorem nj_25_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_2 (fun _ h1 h2 => treeBlockF_at nb_25_3 h1 h2)
theorem nj_25_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_3 (fun _ h1 h2 => treeBlockF_at nb_25_4 h1 h2)
theorem nj_25_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_4 (fun _ h1 h2 => treeBlockF_at nb_25_5 h1 h2)
theorem nj_25_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_5 (fun _ h1 h2 => treeBlockF_at nb_25_6 h1 h2)
theorem nj_25_7 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := block_join nj_25_6 (fun _ h1 h2 => treeBlockF_at nb_25_7 h1 h2)
theorem nc_25 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 228 (dagTraceF m_25 s_25 7 f_25) cur_25) i = true := nj_25_7
theorem lb_25 : LowerBin m_25 s_25 g_25 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xffff0000ffff
def s_26 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_26 : Nat := 0x17170000373f
def ep_26 : Nat := 0x202800000000000000000000000000000008000006060000040c00001212000032300000141400000400
theorem epk_26 : ep_26 = edgePack 0xffff0000ffff g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 5, g_11), (m_13, s_13, 5, g_13), (m_4, s_4, 4, g_4), (m_14, s_14, 5, g_14)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_11
  · exact lb_13
  · exact lb_4
  · exact lb_14
theorem sub_26 : ∀ b ∈ bds_26, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x38e9d1a29d0a0ec701 0x3938392064583940504c325439282024823f723b42371233393a3922001f 7 127 3 7 11 2047 16 65535
def f_26 : Nat → Nat × Nat := unpackForestF 0xa3f28eec58a130a37495102428cc01f 3 11
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 9 bds_26 (dagTraceF m_26 s_26 6 f_26) (cur_26 0) s_26 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26 : treeBlockF 0 9 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 9 (dagTraceF m_26 s_26 6 f_26) cur_26) = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 9 (dagTraceF m_26 s_26 6 f_26) cur_26) i = true := fun _ h1 h2 => treeBlockF_at nb_26 h1 h2
theorem lb_26 : LowerBin m_26 s_26 g_26 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xffff0000ffff0000
def s_27 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_27 : Nat := 0x1117000015370000
def ep_27 : Nat := 0x420000000000000000000000006000000220000000600000404000011120000103200001114000015040000
theorem epk_27 : ep_27 = edgePack 0xffff0000ffff0000 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_15, s_15, 5, g_15), (m_20, s_20, 5, g_20), (m_6, s_6, 4, g_6), (m_3, s_3, 4, g_3)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_12
  · exact lb_15
  · exact lb_20
  · exact lb_6
  · exact lb_3
theorem sub_27 : ∀ b ∈ bds_27, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_27_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa80a80a428cc8c08c088288070c7007007006c26c06c06636414cc4c04c04c04c04c046346042242040140028c033001 0x1d1500805c0c34d1e3491c3450f34104a4904a41039490394117056170460e03e0381e19238040341a35d14359073551835104a5904a5103959039511705e1704e030360482e132500805c112381013804034082441535e1435a123560f35204a3904a3103939039310e05e02046020360482e0a250091500805c0613804034043500c45e0b45a074560545204a4904a410394903941030560204e0203e0381edf34fd634bbb3479a3439224b882437c23b6b2336514b5d1434e13b3c1331f1231b04f160470d03f010370482f0381f0001f 12 4095 5 31 11 2047 20 1048575
def cc_27_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd41a0657c62883085f13e07c0f05e03a1740e81d0343680d0190b20602c0180300546a81502a0540a8112011 0x3e0249a8bd3114a51293d24a704652457a40ad44156802a4fc4f930993d12d0705a0e0741c0ab4154480288c051100a2b14442028d8051a1203214c62288c0051680a2b130522b8a0551380a24242464748852908993b35274694e4969c1213715e6a2b4cc55978a92e14e58294a851930a10381d07034940581c0aa0014 11 2047 5 31 11 2047 19 524287
def cc_27_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0513a20440804f85f03e0706e01c03616c0d05a030222040080100184300600c0180300318600c018001800 0x2f8a54b132c24b52890b20a75314ac628d0050b109f2f132c225a0e0741c0d600160702b7805210925002484291604f2309657014a8028f80b280a53e132b88bd6d14ad12d3d242b22bd5856aa8ab53152a427cb04c9e8968381d07035440581c0acf0148c2492c0923928461508a0b90c4f2109641014 11 2047 5 31 11 2047 19 524287
def cc_27_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4390b36a2a82a0a4690a0680a028094e41902318c2308493e4c13040d004003d0c0210801100400 0x4335a716850697a012d3fa567e4a4e28f4e898be9292c242090f412168242577468dc091e4123ba5075478e84a1cc12368246d278dc909b51d3db5271694f4979e12d3b256724a4e28f5c094931210485a090a9bc13024256c048d48e1089c34834614a4b4928e5193414e56294ce51920a13313e35264c24b40e1681c1d0382a8c5017c0a2f82c 10 1023 4 15 10 1023 19 524287
def cc_27_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c09449409405fb5e05e05c15c05c05a15623703603603603603603033002e12e010f1000c20c00c0063060060003000 0xa1128a01249f0289e024b345db145ab8456b5455b435eb335db234eb134d9825990251b023aaf239ae238ad236722315b1494c141aa13aa9139a8138a5136401310f03da203a9d0369c0359b034752388b13c8b2428723a99459984518a3528634a9724e8024a96246782428a23d95129351210482d0482a940260482593024772408e1408d04c8b03491459904518a35a7b3428f24e7e24a8c246722428a23d3b131891292f1210483d0482d0482575234870247524885148840447723c8212881024 12 4095 5 31 11 2047 20 1048575
def cc_27_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1b8322b776c0d8191320640b89702e05c0b81322604c0714e01c0288500a0140280294500a000a00000000 0x4a5cbe2500395cbd1500805cd445eb245dd535eb435dd534ed4349b8342b5341d325e80259d2252d1251cf250cc15e56159c9152c8151c6150c105ec005dbf05c07055bc052ba35cb9150b735cb6250ac138a7134a4038a10347523cab128a612404828a0024ac238ab234a30389f0344223ca7128a6124038289e024a423804a34a31380393404034 11 2047 5 31 11 2047 20 1048575
def cc_27_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xd83a8721de3bc1782e0dc07a0e85c0ae548a90120202400800b29602c0314600c01042004008010001000000 0xba344b735477250461500805c752384213804034d9014de45edd45dd4455b1452dc356d4355db34eb134d9925991251da23978231d8139481311403dd7035c7150d02507745cce15ccb150c505c04850d045ccd15cca150c405cbe050d0349b63414645cce15ccd150c305c03850c735ccb25cca250c205cbd050c734eb9342c515cc4150c305cc2050 11 2047 5 31 11 2047 20 1048575
def cc_27_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x2208060080010 0xe3024db45eb345dde35add359d5356b3351d5346dc345e22497e241e1149531415c1394d1310c04de0045 10 1023 5 31 11 2047 20 1048575
def cur_27 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_27_7 (Nat.sub p 224)) (cc_27_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_27_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_27_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_27_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_27_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_27_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_27_0 p) (Nat.blt p 32)
def f_27 : Nat → Nat × Nat := unpackForestF 0xe3049c092780a4f00450169faf17b5e2eebb56d769dae8e7640a6b939d706a02d2ef1a75e349bc4bd7894af128e8349bc4a19a57334a85e15eca4b994942f0a95e151c769d7854308ae61150c20b984142f02f5e05dbc0b97a942f4a85e0520168f72d72e4a84dc56b66b96c9426e2acdb5e9b6bb36d3a6da6cda3a9b473368e26d1b55a38ab469364ea6c9ccd938a62514c4926c9b51a38a3271360ea78944f1249e0513c0926c1b4d8359b06802d0e4e2cc9c519349d2691a4c94c9826930480292e262cc4c518949d1a502342644a468b069128f6249480a4387048fad6a10a4420447d4bd024a204123ea5a7d4acfa949f49480a3b6c6a4d8979e4123625a774a0d8959cd1e3992873048d8949b11eb61296c04cda909b51d3602401466d28e1a41a3314e6628ccc4f804a5af14e5e28cbc4f97896af0165f294bc05004a1a7c5e4f8a49e9693caf2b93c570289e5693cab2a0144f2a49e4f93c0b2814a4f028024ecf62f1ec524b0487a948f4af1e95a454a08a541142e1e95641278824b1040a1e9523d27c7c090f49680933206a440d28812d10242202bc6c05080ad1a240202ac60530c0a218014202a440538b40a1014a2b260405189cae139542702840508800b10a4221474425288499100140124638d2474a80e3450109e2ed74651c0bb511709c0211c39af0735a134a01cd58411c081380e6a41c178041f8145e028b41094020a80405c028ac0c4e00a2902350020ac040f8041b8001f 8 11
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 228 bds_27 (dagTraceF m_27 s_27 7 f_27) (cur_27 0) s_27 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_0 : treeBlockF 0 32 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_1 : treeBlockF 32 64 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_2 : treeBlockF 64 96 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_3 : treeBlockF 96 128 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_4 : treeBlockF 128 160 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_5 : treeBlockF 160 192 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_6 : treeBlockF 192 224 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_7 : treeBlockF 224 228 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
theorem nj_27_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_27_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_27_1 h1 h2)
theorem nj_27_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_1 (fun _ h1 h2 => treeBlockF_at nb_27_2 h1 h2)
theorem nj_27_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_2 (fun _ h1 h2 => treeBlockF_at nb_27_3 h1 h2)
theorem nj_27_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_3 (fun _ h1 h2 => treeBlockF_at nb_27_4 h1 h2)
theorem nj_27_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_4 (fun _ h1 h2 => treeBlockF_at nb_27_5 h1 h2)
theorem nj_27_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_5 (fun _ h1 h2 => treeBlockF_at nb_27_6 h1 h2)
theorem nj_27_7 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := block_join nj_27_6 (fun _ h1 h2 => treeBlockF_at nb_27_7 h1 h2)
theorem nc_27 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 228 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := nj_27_7
theorem lb_27 : LowerBin m_27 s_27 g_27 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xffffffff
def s_28 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_28 : Nat := 0x1537373f
def ep_28 : Nat := 0x22080000000000220008000000000404040c00000000103232300000000015040400
theorem epk_28 : ep_28 = edgePack 0xffffffff g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 5, g_16), (m_17, s_17, 5, g_17), (m_1, s_1, 4, g_1)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_16
  · exact lb_17
  · exact lb_1
theorem sub_28 : ∀ b ∈ bds_28, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_28_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8862088220845f27c1f07c1f06d1b0685a0681a0645725c1705c1704d1304c12144510404e207401 0x3e8e1b088e04c6820305517278b018540a268e0f288814c38a018150b078502c241208040308818141092041520474f13f749db24dd4266903f441d9a0dc8066381f180d8a05c1026001f 10 1023 4 15 10 1023 17 131071
def cc_28_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_28 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_28_1 (Nat.sub p 32)) (cc_28_0 p) (Nat.blt p 32)
def f_28 : Nat → Nat × Nat := unpackForestF 0x63afc7014fc29de84cd889a10029bd554aa795062a0a05339c7010fc21db94c7a88e50021ba454487890b12120433083e106c20b892418282150209801f 5 10
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 33 bds_28 (dagTraceF m_28 s_28 6 f_28) (cur_28 0) s_28 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_0 : treeBlockF 0 32 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 33 (dagTraceF m_28 s_28 6 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_1 : treeBlockF 32 33 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 33 (dagTraceF m_28 s_28 6 f_28) cur_28) = true := by decide +kernel
theorem nj_28_1 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 33 (dagTraceF m_28 s_28 6 f_28) cur_28) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_28_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_28_1 h1 h2)
theorem nc_28 : ∀ i, 0 ≤ i → i < 33 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 33 (dagTraceF m_28 s_28 6 f_28) cur_28) i = true := nj_28_1
theorem lb_28 : LowerBin m_28 s_28 g_28 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xffffffff00000000
def s_29 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_29 : Nat := 0x1117171700000000
def ep_29 : Nat := 0x600000000000006000000000000000606060000000011121212000000001114141400000000
theorem epk_29 : ep_29 = edgePack 0xffffffff00000000 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 5, g_18), (m_19, s_19, 5, g_19), (m_20, s_20, 5, g_20)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_18
  · exact lb_19
  · exact lb_20
theorem sub_29 : ∀ b ∈ bds_29, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := fun _ => []
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 5 f_29) (cur_29 0) s_29 5 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 5 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def g_30 : Nat := 0x111717171537373f
def ep_30 : Nat := 0x420202800000600000022080006000000220008000606060404040c11121212103232301114141415040400
theorem epk_30 : ep_30 = edgePack fullMask g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_21, s_21, 8, g_21), (m_23, s_23, 8, g_23), (m_25, s_25, 8, g_25), (m_27, s_27, 8, g_27), (m_22, s_22, 7, g_22), (m_28, s_28, 7, g_28), (m_26, s_26, 7, g_26), (m_24, s_24, 7, g_24), (m_29, s_29, 6, g_29), (m_8, s_8, 6, g_8), (m_18, s_18, 5, g_18), (m_13, s_13, 5, g_13), (m_4, s_4, 4, g_4), (m_1, s_1, 4, g_1), (m_19, s_19, 5, g_19), (m_20, s_20, 5, g_20), (m_7, s_7, 5, g_7), (m_17, s_17, 5, g_17), (m_9, s_9, 5, g_9), (m_2, s_2, 4, g_2), (m_11, s_11, 5, g_11), (m_3, s_3, 4, g_3), (m_16, s_16, 5, g_16), (m_10, s_10, 5, g_10), (m_12, s_12, 5, g_12)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_21
  · exact lb_23
  · exact lb_25
  · exact lb_27
  · exact lb_22
  · exact lb_28
  · exact lb_26
  · exact lb_24
  · exact lb_29
  · exact lb_8
  · exact lb_18
  · exact lb_13
  · exact lb_4
  · exact lb_1
  · exact lb_19
  · exact lb_20
  · exact lb_7
  · exact lb_17
  · exact lb_9
  · exact lb_2
  · exact lb_11
  · exact lb_3
  · exact lb_16
  · exact lb_10
  · exact lb_12
theorem sub_30 : ∀ b ∈ bds_30, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_30_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb580daa06ce0f5d93ae80d7402a7275301a98054c0293274980a4c050c365269074478d5bc00ddf02daaa61582a6c9245e9102488022440ca904ab519188450801420001 0x6b4400e0e01e47002adf01737802add01d37001a5f0039700691a80ac6601317809c5d02b15404c52012d3406b4a01ad1804b45012d100393d00e4d40392a01a4980a86a04c198088390220c404b440691680ab65012d781735a064d5804b52052d3407a3d01e8d40393d00e4e40393500e4c40392a01a4980383d00e0e40583500e0c40593405cda816366026d580ab55054d3407a3d01e8d40393d00e4e40393500e4c40392a01a4980a86a0481980383d00e0e40583500e0c405d6e016d881334a0169881224a02a91806a3d01e4b40792500e0f40382d00e068068160275ac1c56706d1680ab6b060da80ab6702ad9809b5f012d780ab5b050d680ab5702ad5809b53012d4806b4d02e99c09a5f02e95c0aa3f01e8f40aa3701e8d40396b00e59c0395f00e56c0395700e54c0394d00e4fc0393d00e4ac0392a00e49c069260221ac0a86a01619c1106601617c0885b01615c088530221040383300e0c40882b01609c0381f00e05c0381313d5ac4856711d1ac4345b0f914c0bb6702ed7c0bb5702ed3c03a6b00e99c03a5f00e96c03a5700e94c03a4f01a93803a4300e90803a3b00e8e803a3701a8d80896b0f45a8059670e05980595f02256c0595702254c0594f02250c0893b0164dc0392f00e4b80392d00e49c0592500e48c0392201a1ac0686a01a19c3406601a17c0485e01a16c0685a01a15c1f05601a14c0485201a13c1004e01a10c0684201a0ec0683a01a0dc0783600e09c038260160940381f00e0780381d0139d404d750271e409c5901314404b5d01ed5404a6e0129a804a6601298804a5e01297404a5c01296805a5903e96004a5601695405a5401294804a5101294005a4e02690807a3a0168d80395d00e5640395500e5440592e00e4b40485d016164058550121440382e00e0b40381e0160640381200e044059740185900d9540165f004e7e0135a40dc790371c407b7d01edd405a7e0169f405a7c0349e805a7903e9e005a760169d405a740309c805a7103e9c004a5e01c96805a5601294805a4e03690807a3a0168d80397d00e5e40397500e5c40592e00e4b40587d0161e4058750161c40382e00e0b40381e0160640381200e0440dd7a0135880dc7a0271d804c5d01ed3407b450369e805a760129b809a6a01699804a6201693805a4d01693009a4a01692409a4801691805a4501691009a420169040fa4001e8e805a3600e5e80697600e5340394900e514039410164b80392d0361e8058760161740584d016124058450161040382e00e0b40381e0160640381200e04404d6a0131e80dc7601317404b4d01ed140da7a0169d804a6e0129a804a6601298804a4e01293404a4c01292805a4903e92004a4601691405a4401290804a4101290007a3a0168d80397a01a5d80394d00e5240394500e5040592e00e4b40d87a0161d80484d0121280584903212004846016114058440121040382e00e0b40381e0160640381200e0440dc5b03714c0bb5f02ed5c0bb4f00e99403a5f00e96c03a5700e94c03a4f00e90c03a3b00e8dc0596503657c0495e03656c0f95a03655c0d95603654c0495203653c0d94e03650c0d94202e4ec0793a02e4dc0793600e4ac0392a0161940585f01616c0585701614c0584f01610c0583b0160dc0382f00e0ac0382300e07c0381d0165d00616403f5b805c650191540db69036d840db5901e9b407a6500e5b40396900e594039610161b404869016194048610135ac075670371ac09c5b01314c0bb67012d7c0bb5702ed3c03a6b00e9a803a6701a99803a5f00e97403a5b00e95c03a5500e94c03a4f00e90c03a3b00e8dc0f96b03e5a80f967014598059570165580595503e53c1594e03e50c0f94202e4ec0793a02e4dc0793600e4bc0392e00e4ac0392a00e49c0392600e48c039220161ac0f86a01619c0586601217c0585d00e16c058570161540485301613c058430160ec0583700e0bc0382b00e09c0382300e07c0381d01206c0481900e05c0381500e04c038110275ac0dd6702ed9c09b5f02ed5c03a6b00e9a803a6701a99803a5f00e96c03a5700e94c03a4d00e8ec03a370365ac0d96a03659c0d96602657c0495e03656c0f95a03655c0d95602654c049520165340b93b01e4e80b93701e4d80392b00e4a80586b0361a8058670161980585f01616c0585701614c0584d0160ec0583700e0bc0382b0160a40382300e0840381f00e0740dc5b03714c0bb5f02ed5c0bb4f01697c05a5b03e96805a5701695805a5301693c05a4e01690c0da420168ec07a3a0168dc05a3600e57c0395b00e55c0395300e53c0394300e4ec0393700e4bc0592e00e4b40586503217c0885b03215c0885302a13c088430220ec0b8370160bc0582e0320b40381f00e0780381b01a0640381300e048038110395ac0b5670371ac0a45b02514c0bb6702ed7c0bb5702ed3c05a6b0209a805a6701699805a5f01297805a5b01096805a5701695805a5301294805a4f01693805a4300c90805a3b01e8e805a370168d80396b00e5a80396701a5980395f00e56c0395700e54c0394f00e50c0393b00e4dc0392f0164b80392d0161ac0206a01619c0586601617c0585b01615c0585301613c058430160ec0583700e0bc0382e00e0b40381f00e0780381b0160640381300e04803811cf916ebf457aa8d6e8b34b9e4d0e5325793c93e3a2478a48fc0395b80c55dff14f00e52dea14700e50dd913f00e4cc0392b5ec49d7505b4cc15d2504f43412cdb04735810cb503f2840cc5f02b14409c0381f03c06c0101700e04c0003f 17 131071 7 127 11 2047 22 4194303
def cc_30_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb5329ab599039900990097047db37b057a8177865d355c815c80539251845180518047944780458445804305420240833f823f8034962d0f2d002c8124110048 0x9ad4131ea0a3b04c5d0969a1ed141d2683a490748a0e9041d1d06a36152f4e45d824a68494a112922252024a3059450b288125041c970392d0b24a0e488343d35076090dc121a82433048620909c1213424260484a0d0921a1202423068457e088121082420848400d0741e0d81c13058250703c0e074562d8ac53176be2ed5c55a783a5f074b60e95c1d2983a4f0d49c0e90c1d2103a3b074740e8dc351b069650d2be1a56c34ad06957462ac1a54c34a78a94e0d2861a508349d8693a0d26e1e4d81c93839260b24a16194442f8885b110ae2214c44278884311076220dc1c178382e0705a0e09c341283823070440e06c1c0d1304c240781a0c1d9be05b740d070e80d02eb705c6f0b8d61719c2e3185b6b0b6c6f0d2dc9a185a6f0b4ce2e93c5d238ba3f072d60e5a41cb383963072c20e53c1ca583947072860e4fc349f03933072640e4ac1c95039270d24c161bc2c370686d0d09e1a12c3425068474008c1a10c341f9103e0d0661a0c834158682a0d04e1e0981c0b838160b02a691e04dbe17378136e852dc02cb614b7c096f0d8dd025b8088380b0681b5b8a63794c6d298d6131a4a633ad465298c613184a5b598369296c652d85b9a5b5343174de1e9b45d3387a651749e2e91c5d1f83967072ca0e5541ca78394b0728e0e50c1c9f8693e072660e4c81c958392a0724e1a4981c3583869110b21613c44258584711086160fc44198882b0b04e0e07c1c0e838170b02a0e04d7b3a2c5655e8ca1b16951b4b23494c6821e9343d228394d072920e5141ca08392a0d24c1213444248484511082bd5a0a63e0597c072e0bd5b8a63714c6d2e6d2b8d843d3687a650d2dc0e5b42cb603969072ca0e5881cb08392a0d24c161b41c3483865070c21b5e162b40697c072e0a99e06db6173681b6c898d80aa300ab542a8d0220e0241a08838090682716931b5253660d6b454d343d1e87a350727a0e4e41c9a83931072541a4985435210660907a2a0e8441c898360906a120d0441886c5e0d8ba2ad6455a887a5d0f4aa0e5741caa8394d0728a0e4a8349305865110ba0e155113605d6e0b8dc171882db705b620d69c1ad349124a12410f29a1e5141c26838450707a0e0d41c0d0681666ad6c55a982b3ad566098d6ad19c362f86c5e0d8baa4dad41ad943594e6a690d444da584b43174ce2e97c3d2e8ba570f4aa1293c5d238ba3f072d60e59c1caf8395d072b60e5641cab83955072a60e5441ca78394d072960e51c1ca2839430727e0e4cc1c958392a0724e1a4984435a306a0b0ce80198242f8485d070b60e1641c2b83855070a60e14424278884b110920e11c2421888410b07e220cc4415858270703e0e06c1c0b83813 16 65535 7 127 11 2047 19 524287
def cc_30_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa2e5a203a1c198e48ea983eb79e87942794075ce69725e2d542846b642cf372f36c1344a340134002fd12e4621f216ec1642164014c608720801060805c10017 0x9cea135d44e3c89c59098a212db825b504b66096c412d7825ae84b5c096b416d6475ac04b560b6aa16d5025a904b51096a016d384da105a3e092ba0e56434aa839510d27a0e4e42c9a83931090ba161642c2a848510b052169d2b1320da540b4f8139f826b48dc791b8e216df82dbe85b7cba6f416de475bc05b760b6ea16dd2e1b905b711d6e012d7ab9ad05b56096a416d386da105a3e0d2fa0e5e434ba839710d27a0e4e42c9a839310b0fa161e42c3a858710b052375e826b10dc7a138ec131746dbd05b76096dc26da82db304b620b69c16d342da609b4a0b69226d202da305b450b68826d082da08eb400f4ec168f834a6839490d28a0e504349e839390b26a0e4c46c3d058760b0ba161342c24858450b082160a426b504c7a1b8ec131746dbd05b76096dc12da825b304b620969c12d3425a604b4a0b6923ad2025a305b450b68812d0825a084b400f4ec168f824a6839490d28a0e504349e839390b26a0e4c46c3d058760909a121282c248c8480908c161142c22048410b0523716c6e2985a651b4be129786d2d8ea5a1b4ae369586d2984a521b49e369386d218da42172be0e56c5cab839531729e0e50c5c978692d072560e4a45c9386925072460e4842c328585f0b0b61615c2c298584f0b0860e07c2c0d8581707026169d2b1320ed6e0b8cb591546db48db611b6b21a5b41cb486965072c2161b4243485865090c2135aebab38dc6b138b61314c3db30ea6b1d4d43a99ea93305a570b4ac16954752793a4e1d4863a9081cb58b967092be0e56c5cab839531729e0e50c5c978692d072560e4a45c9386925072460e4842c358e86a0b0ce16198242f8585d0b0ae1615424298584f0b086120ac24148381f0b0361605c1c0989d6b1bace1ed986d358da6a1b4ce369984d2f84a5e1b4b63a9686d2b8da56134a6129482d268396b172ce2657c1cad8b957072a60e5045c978692d072560e4a45c9386925072460e4842c358d86a0b0ce161982c2f8585b0b0ae1614c2c26858390703e1606c2c0b838131b8b63714c2daf85b5b1d6b416d5c2dab05b530b69e16d382da18db420b47c2e57c1cad8b957072a62e53c1ca18593f0d27a0e4ec2c9b859350726616194642f8885b190ae2214c5427888430b07e160f8641e878290703e2206c5c0b83813bcad76d59c6e35da45bb28a616daec1b505b670b6cc16d7c25af05b5ba86b416d5c2dab05b53096a416d3c2da705b43a66841e9982d1f0396b172ce2e57c1cad8b957072a62e53c1ca18593f0d27a0e4ec1c9c859370b26a0e4cc1c988586ba40d41619c2c330585f0b0b61615c2c298584f0b086160a41c0f8581b0b02e0e04c262d09b49136821e9343d228394d072920e5141ca08392a0d24c121341c248384507082139d426ba89c79138b21314425ae87b55074ba0e9641d2a83a510d49c0e9081d1d06a36092ba225642caa849510725c0e4b42c9283922090dc121a8243304862090bc12174242e0485a0d0b21a160242b06855a00a8121482428848501309c1a108341d078360704c160941c0f0381d0b2780e940352603a401129016510f02e1d04c0d09138110342006e7c098d32cda4e9b087a6d0f4ca0e5b41cb483965072c21a4f81c990386d070d2161941c308381e070241b9f162be14c7c0b2f81a5b01cb004e7e09ad3111e66a3887b7d0f6ea1a9f81d3e86a7c074f20e9d41d3903a71074e01a9381d2103a3a0d46c165f444bc85975112e20e4b81c968592507245301f8343eca07c0d0f41a1e4343c490760d0eab41d03439068710d0e012178342d2b056090a47013834210683a0f06c0e0982c128381e0703a279e632b504c6e888d437198263107b4d0f68a0e9341d2483a45074820e8e8351b0594d112921651444a08392e0725a164941c910486e0d0d4a419824310d84e0d09a601303425068490d0903611834228d8440d0841a10434200683a0f06c0e0982c128381e0703a681306c2203a480d4885c1303424450440d081195e826b14447a138ec131743da687b450749a0e9241d2283a41074741a8d854bd3c1760b2ba1653444a485945112820e4b81c9685925072441a1e9b83b0486e0d0d42619824310685d360b82613834269404c0d0941a1243424098460d08a261103421068410d0801a0e83c1b038260b04a0e0781c0e838680d4f80e9c044bc05974840f81a1e1b03a06870090681316a01b536366096b41e8f43d1a8393d072720e4d41c988392a0d24c2a1a9d0330483d070740e0e41c1b03835070680e0c41c0f03812 16 65535 6 63 11 2047 19 524287
def cc_30_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b810a3614041c3838102160013f437d84fb01d09b7c96f80de05a4628324f829f01323225044028800f669e813d007a00da69b40368063286f60037 0x7f56e12c6e12c6d673697e36107a6e05a6c0696d039690696503961079250586d07d787c56807a7c7a6780db6c673680db6476360654600ab54654680883804834088380483409c5a7636a7536607b5a6534d0693d039390693503931079250a86a710660483d0a83a088390983604835048340883107c5e07c5d0ab590ab510695d0695507925058650885d7226c05d6e05c6e05c6205b6e05b6207b4e07b4d62249712410684d06845078158356b8156a805677d56604c6b7b46707c5f07c5e07c5d7936b7835b64359773537435109b4b04b430396b0b9670b95f0695d0395b039590b9570695503953039510494f0394b0b947039430b93f03933079250886b7306a05867700660485f0485d0484f0884b0884904843088410583f088330381f0881b058170381307b446e4700ab7c673780ab746d37007a7c6a46a0ac6604c5e09c5d0ac5504c5204b4d07b4a07b4604b4504b44079250a86a63066088390883104b446a45a0ab6504b5e6735a6935604b5212b4d0693d039390693503931079250583505a346736a6636609b560ab556534d0693d039390693503931079250a86a620660583505d6e05b626334a05a626224a0aa4607a3d0682d068250781509d6b6c5676b45a0ab6b6836a0ab670ab6609b5f04b5e0ab5b6435a0ab570ab5609b5304b5207b4d0396b0b9670995f0395b0b957039530a93f0693d0393b039390a937069350393303931079250886b0a86a05867610660585f0885b0585708853088410381f0881b05817038139f56b985679746b9345b8e45307b4e03a6b0ba670ba5f03a5b0ba5703a530ba4f03a4307a350896b8d16a05967881660595f0895b05957089530594f08943059350392f0892b05927039230786b0786a07867840660785f0485e0785b0785a078576f05607853048520784f6004e0784307842058350382f0382e0782b0682a07827068260382303822 15 32767 6 63 11 2047 20 1048575
def cc_30_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xbb836f22dc0db80b293601671444e588851102182b86b7080da1db20b34c51567aa0ee19dc03b807310954914522023e1827584810900033c0018000 0x5a3c07b4c08948059446e05c6d04c078489e0440784007e7c04c699b3696d36107a3e0696d0396906965039610586507e7c7c57c12c7c05a7c07a6c04e7e04d69944799d47107b7e07b7c07b4e06a7d03a7906a7503a7107a350597d089790597508971059359c07e0787d9a07c0787a078790787899076078757d0740787207871078700485e0785a7b056048526c04e07842058350382e0682a068260382209e799656a04c6e9446a0dc6604c6206a4d03a4906a4503a4107a350594d089490594508941059350486e0786a79066048620d84e0784d6804c0784a07849078480d846078450d844078420784107840058350382e0682a06826038226a04c0d84407b446704c0784895044078409657a04d629447a09c7604c5d06a4d03a4906a4503a4107a350a97a8c1760595d0594d089490594508941059350787a870760486e0786a09866048620785d6b05c0984e0784d6404c0784a0784907848098460784509844078420784107840058350382e0682a068260382207b7c08978059749207c0787886074078700483404c5a9036a8636604b5a0693d039390693503931079250a86a8a0660483d04d6a04c7a9147604c5d04a4d03a4906a4503a4107a350a97a891760494d0494a089490894804946059450594404941059350787a850760486e0486a04866048620484e0484d0484c0484a078490784804846078458f044048420484104840058350382e0682a06826038220ac5b0ac5307b4e0ba5f03a5b0ba5703a530aa4f03a4307a35079650795f0795b0795a0795773156079530794f0a94e0794307942059350392f0792b0692a079270692603923058650885f0885b08857088530884f08843078350382f0882b08827038236304c6203c078308b37c05b74078388a03405d6e05c6f05c6b05c6705c6305b6b05b638c34b8934307a3e0596f0396b05967039630b94f0394b0b947039430b93f03933079250586f0586e0786d0784f0784b0784a0784770046078430783f6103e0783307832058250381f0781b0681a0781706816038136a47809b7c6737809b7412b7005a6c12b7c04b788637404b70088380583407d6e12c6f12c6d12c6b04c6912c677d46512c6304c6112b6b6836912b6312b618734b8534307a3e0b96f0696d0396b039690b9670696503963039610b94f0394b0b947039430b93f0393307925088590584f0884b05847088430583f08833058250381f0881b05817038137f6747c5657f46507c5a7a36982349763410694d039490694503941079250484d0884904845088417f56812c7c05a7c 15 32767 6 63 11 2047 20 1048575
def cc_30_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xb973b7c6aa37a8c5a746a5c696fc940b89aa7bb879c779c07552750173c5738173807206718265b05ba8516946ab44493a68374c348b27b419f70c3709c90027 0x3e7ec357d04d7906d7504d7106c72c1470bf45a06b7e05b7d0ab7c05b7a05b7905b7806b7605b7506b7405b7205b7105b7004b5e05b5a15b5604b5205b4d07a7d06a7505a3d07a35039690395a069560593e0393d0593c03939039350393203931039300392a069260587d0587905875058710585e09852058410381d058150ab5c05b580ab5405b500585c08850bd67a06e7603d6e03d6d09c5a05b7a15b7606b6e05b6d0ab6c05b6a05b6905b6806b6605b6506b6405b6205b6105b6004b5e05b5a09b5604b5205b4d07a6d06a6505a3d07a350397a069760496e0396d0495e0395903952039510393d0393903935039310392a069260c87a058760586e0586d0586c058690586506862058610a8600485e048520584104c540ab5805b500583c0a83005a4c0aa480aa4405a400582c0882005a4c0aa480aa4405a400882805824bb56a05c7a13c7604c6e05c6a13c6604c6205c5dba37a06b7604b6eb936a06b6604b6205b4e05b4d05b4c05b4a06b490ab4805b4606b4506b4405b4205b4105b4007a7607a6605a4607a4403a3e0397a069760396a069660394d0394a039490394805946039450694403941039290c87a058760586e09862058510583e0583d0583c058390583506832058310a83005829058190381105c5d05c5505b4a05b46058650485e04852058460a8450983a09836b745a05b5f05b5b05b5a05b570ab5605b5305b4d09a5f0ca5705a3f05a3d05a3707a350995f0395b0c957039530593f0593d0393b0593706935039330392b0c927058650985f0485e0885b0a857088530485205837058360a8350882b0a8270381f0881b0a8170381309d6bd1567d045a05b6b05b6a05b67ce36605b5f04b5e05b5b05b5a05b57cc35605b5304b5205b4dc626709a5fc425705a3f05a3d05a3707a350396bbe1670995f0395bbc157039530593f0593d0393b03939059370693503933039310392bb81270586bb606a05867058660585f0585e0585b058570585309852058410582b058270381f0581b058170381304e7c0d97cb1170af0780d8740d8540584404d690495e049520594db314a0d946059450985d0985a098560d8550584daf04a0d84605845058440382e0382205844b14700597c088780d8740d85405844af4700d97c089700d874ae0640d8540d87c0485c04e7e04d69b4472b247007b7d07b7506a7d03a7906a7503a710d97e0597d0597c0897905975b017208971089700495e049520594d0d87e0d87d0d87cad07a08879088780d8760d8750d874ac07208871088700485e0985d0485c0985a098560d8550d854048520584d0783a078360382e0682a068260382209b5f0cb5709a5f03a5b0ca5703a5303a3b0ca37059650895f0495e0895b0895708953049520894d0893b089370392f0892b0892703923088650885f0885b0885a088570d856088530584d0883b0783a08837078360382f0882b0682a08827068260382305d6e05c6f05c6b04c6905c6705c6304c6105a6f05a6709a4f0ca470596f0396b05967039630994f0394b0c947039430392b0c9270586f0586e0d86d0984f0884ba504a0d8470d846088430583d0882b0782a0c827078260381f0881b0681a0c817068160381309b5f0cb5709a5f03a5b0ca5703a5303a3b0ca370595f0895b05957089530893b059370392f0892b0592703923088650885f0485e0885b0885a088570d85608853048520884d0883b0783a08837078360382f0382e0882b0682a088270682603823038220881f0881e0881d0dc5609c5507a5d07a550695d0395906955039510885908d6e0dc6fa746d09c6b04c690dc670dc6509c6304c610ca6f07a6d0ca6707a6509a4f0ca470c96f0696d0396b039690c9670696503963039610994f0394b0c947039430392b0c927088590584f0884b05847088430882b058270381f0881b058170381305d6e04c6904c610586e0886d09846088450883d0782a078260681a0681608d6e09c6509c5507a6d07a650696d039690696503961088690885904d6b09d670cb6704b5f09b5703a6b0ca6704a5f03a5b09a5703a5303a3b0ca370896b0896a05967a51660495f0495e0595704953049520594d0893b059370392f0892b05927039230886b0886a08867a40660885709856088550884d0883b0783a08837078360382f0382e0882b0682a088270682603823038220881f0881e0881d0dd6b0dd6a0dd670dd6604c6b09c6a09c670dc6608c5f08c5e08c5d0ca670ca5f07a5d0ca5707a5504a4f09a470396b0c9670c95f0695d0395b039590c9570695503953039510494f0394b09947039430392b0c9270886b0d86a058670d8660485f0485e0485d0484f0484e0884b088490484304842088410583d0882b058270381f0881b058170381309d6bab5670cb6709b5f0cb5703a6b0ca6709a5f03a5b0ca5703a5303a3b0ca370896baa16a05967a91660595f0995e0895b0595708953099520594d0893b059370392f0892b05927039230886ba806a0d867a60660985f0485e0885ba305a0d857a205608853048520584d0883b0783a0c837078360382f0382e0882b0682a0c82706826038230382204c5a09b4909b410694d039490694503941079250484d04e7504d7509c7909c5904c5107b4e04a5d03a5906a5503a5107a350495d089590595504951059350486e0486a04866048620485e0485d0485c0485a07859078580485607855a00540485204851048500984e07842058350382e0682a0682603822 16 65535 6 63 11 2047 20 1048575
def cc_30_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xca07dcd0ab75f3bc0909ac369e0e1ae74062e1b14058a00c2856081aaead0f90848638149a4389e684b8725809084883024003151609c181f5e0c0705c08084c03020003 0x17178118ba05b59055a881e8f8072ba039550349f00e4c8110d4df06602c2f0221740909c0484276b3d0179d80badc0cd6d02e34bb1185d46f406b7602db701adb40d6d805b6a02db4816da00b6cc05b6502db2016d880d6c2e5360025af390d680d6ac04b52035a7380d080f4ec05a6e03d3601e9580f49c03a3e01cbd01a5d80b2dc0396d034b600e5a4072ca0396201cb080e580072b406956034a700e508072520c87a02c3b0121b8090da0485e02c2c8121480b0a20583e02c1e8160f00b07205835034190160c5bc0600582902c0c80e0440b8be05c5e0462e816d6c0b6b205b5306da8826d2c0968605a5f03d2e81695c0b4aa04a4f065238328fc0b2be0695d01cad81655c0b2aa03953024a780e52c1928e039430649f80e4cc072560c92702c3281617c0b0bc0d85d0242781213811096048430242102a0fc110660882b0641380e07c110360c81701c098175ae18ad405d6702eb30131ae0a8ce05c5f02e2f35d1741b6d605b5b02dac816d4e086a209b4b025a1c0499c0b4be07a5d02d2b8169540949efb2477c91f80e5adec2ce0595f034ae80e56c072b20595702caa80e54c072a20494f01ca5bc051c07286ee13f01c9980e4adba24e0586b6e03501619c0b0cc0485f0242f0121740909e0484e02c25816124090860484202c208160fc0b0660582b02c1380e07c0b0360581701c098135b8098d604c690262c826dac136d209b6304db0812d2c096860ca6f03d3683299c0f4ca0ca550252781291c1347e0c96f034b680e5ac072d20c967034b280e58c072c20c955024a780e52c0928e0394304c9f80e4cc072560c927044358221a4110b20484f024258121280908e0484602c1f8260f811066098320441581609c0703e0881b02c0b80e04c098b604c5704dad826d5c0969e04b4b025a183295c0949e04a4704d1f8268dc072b60c957024a780e52c0928e0394304c9f80e4ec1326e0393301c9583249c110b6058570242781212c0908e0484302c1f8220ec110660882b02c1380e07c110360581701c098235b8098ca04c5504db4826d84136b207a6d03d3281a5b4072d20696501cb081616409ad604d6704e3581316c098a60cb67025af812d5c1369e03a6b0653381297c074b604a5701d2982693c0748603a3b0651b8165ac112d40596702cb301257c092bc0495d024ab816554092a60495202ca781650c0b2760593701c978164ac0b24e03923044358221a8110ced80660242b8121580b0aa0884f04c2702210c110840883b03c1d0220dc0f06c0382f01c170220ac0d054088270341300e08c070440481f0240f01207409ad604d6704e3581316c098a60cb67025af812d5c1369e03a6b0653381297c074b604a5701d2982693c0748603a3b0651b8225ac0b2ce0495f024ae81256c092b404957024ab0165540b29e0994e044a1826508112760593701c978224ac0b24e03923024358121a8090ceda0660242f812178090ba0484f04c27012135b20980484502421812108090760483a0241b81e0d80705e0382e024158120a80904e0682601c1180e0880903ed701e0240e8179f00bcf8d457c06e3e0161b0150c005b78055ba0161f009cfc04d6904e2d354df80b6fa0ab7c02dbd016de40b6f0d337602dba82add00b6e405b7102db8012d780b6b409b56025a9016d340f4fa07a7502d1e81e8d40d2fa03979034ba80e5c40b27a039390349a80e4c40b0fc0587d02c3e0161e40b0ead207202c3882a1c0090bc0485202c208135ac13ace05c6b02e3501719d9e8cc04c5f0262f0171740b8b605c5702e2a81314c098a409b6b04db3812d3c0969a05b4b02da5016d1c0b68c04b45025a2016d0d8e4ce04a5f04d2b81693c0b48e09a3f04d1b80e5ad7e2ce0495f01cad82655c072a60594f01ca581651c072860993f01c9d8264dc072660392b5d8938161ad6e0d40586702c3301217c090bc0585b02c2b81214c090a40583f02c1d8260e80b0720583702c1b0160cc0b0620582b02c1380e07c0b0360581701c098175b8098d204c6104db6826d940b0aa05d6e056378371b4138d604c690563382b194138c604c61679a502a9bc0f4da0aa6703d3282693c2748e0a96f034b680e5ac072d20a967034b280e58c072c20994f01ca585651c072860392b09c938161540b09e0584b02c2381610c0b0560582701c0f81606c0b02e0381304eb282b1940b8b407a4d03d2281a534072920694501ca08161a40b09a0484902c2281210415ad6cd56a056b382b598098d609c6702e2f8171780b8ba13a670552f81e974154ae07a550252782691c072d615967054af81a574072b603959054ab81a554072a603951024a780e52c1328e0394301c9584e49c0b0d60a86a02c33816198090a6048520242881213c0909c0584d02c23816114090860484202c1581609c0703e0581b02c0b80e04d908c00ab6c02db402ad900b6c00886802c32022140098bc04c52641ad328d580b69a05b4a02da301ed140f6880394901ca081e4940b0bc098520641d0160e40b06c05831045a2026df1906e004b4465abe8135e40faea04d7103e393251c18e8b407b7e02dbe82adf00b6f405b7902dbc01edd80b6ea07b7402db9016dc40b6e004b5e02dad04ed58096a405b4d03d2b0168f80b4780697d01cbc81a5d4072e20593d01c9c81a4d4072620792502c3e8161e40b0ea0587102c2f0261480b08205825055ae016d60156a805b5002c2e0221418acf407e7604e2d016de8276ec07b6e02db682adb00b6d405b6902db401ed980b6ca07b6402db1016d840b6c004b5e02dad026d58096a405b4d03d3b0129b8094bc0696d01cb481a594072c20593d01c9c81a4d407262079250643d0161d80b0dc0586d02c360161a40b0ca0786202c3082a180090bc0485202c20b01180156d805b68055b2016d80110d00586404428013178098a4c035a611ab016d340b69405b46035a281ad100729a0394501c9501a4980b0bc098520641d0160e40b06c05831045a2026df1806e004b44 17 131071 7 127 11 2047 21 2097151
def cc_30_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xd98bb3034e65f6ab9173ed24cc4806756ce419c8037866f00ce4121f208e23783e206850cc1160e2c005800a041400154c18482c105800a040050000 0x6e3601f1a00f8c8ff46003d26017178098ba05b5904da881a5740b2aa07925044353f41980b0bc0885d024274019e80fcecfe57a02ebb01f5a80bad207d6802e2f0131740f6d209b6102dac826d440f4ec04a6e02d2f01e9700949c0696d01cb481a594072c20695d01cac816554072a2079250643d0161d80b0dc0586d02c360161a40f0c4058617e030012178090ba0484e02c248121080908205c5e0462e81a5740b2aa07925044350361980b0bc0885d024270121081bcf405e7602eb70275b40f6f40db7602db701edb4276d805b6a02db4816da00b6cc05b6502db2016d880f6c207b60025af01ed68136ac04b5203d3b0169b80f4d804a5e034b680e5a40b2ca039610349e80e4e40d26a0393103c928321e80b0ec0486e024368121780b0b20485202c288160f40f074058397d01c0160d80b06a0583402c188160a4098bc08c5a0362b0131481b6920db4103d2681e914072b40695601ca500e5240d27c0393201c9501a498090bc04852024268161240908a0584101c0e8160540bad806d6802eb2023580110d00586401f3f0175f80bafa05d7c036bd0175e40daf005d7602eba8175d00dae405d717c2b83dd1f4098f206c7502638817178198ba06b7906db8816d641b6a207a7d0353a81e9740b4aa0396901cae80e568072b20395802cab00e5540b2a80395101ca501a5180d27c0393201c9501a4980b0fa0587902c3a8161c4090bc0485d02427016124090840584101c0e816054298d803c6801e3200f1800b0980884006e3601b1a00d8c8f4460034a600e5000b8bc04c5d02dac826d440f4ba05a5501cae80e5540725406926044353c81980b0bc0885d0242700e109eacf406e7679abd0175d807adc03d6d01eb601b5a80bad206d6801eb300f59407ac803d6201eb080f580078dc03c6d02e2f0131740d6d209b6102dac826d440f4da06a6503d2e816954072f406976024b700e5b40b2bc0395d034ae00e564072aa0395201ca880e5400929c0394901ca100e50407254069260643d0161d80b0dc0586d02c360161a4070ca0686202c30bc4180090bc0485d02427016124090840484102e2f0231740f4ba05a5501cae80e5540725406926044350361980b0bc0885d024270121081bcf405e7602eb70275b40d6f40db7602db701adb42b6d805b6a02db4816da00b6cc05b6502db2016d880d6c206b60025af01ad68136ac04b5201da681e9b40b4ca06a3d03d1a80e5e80d2ec0596e01cb681a5b0072d20396501cb100e584072c00495e01ca900e50407254069260643d0161d8090dc0486d0242f016164090a40585102c1e81a0e80b072ef03802c1b0160d40b0680583102c0c80e045d66f006b5c06dac01ad51d26a007a5c034ae00e541c66a006b4c06da401ad11c268007a4c034a600e5000b0780a83002d2a3ad9e0254d805a6802d323a49800b05808820026303a0d80072c00686003dab01ed39d24d4e72660252f0229680d4ac04a5273127384908072b406956034a700e508072520482d02c148120940b04207b6c035360169a00b4c808a60034b600e580110500582402d22012091c68c007b6c711360169a00b4c8e1260034b600e5801105005824 15 32767 6 63 11 2047 21 2097151
def cc_30_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x87d7be0bdef02e623730039801c70ae1847001b6a2db500d6095f182f6056728ad8c4a199d100b8605c002d4196014b000568329048fc984b661b940c43006b800060000 0xbadc04c6b0263481719c098c604c6102db5816d8c1369604b4302d3781699c0949e0ca470651f8165bc072d60596701cb181253c072960c94701ca18324fc072660392b064938161bc0b0dd1f06d02c238161180b08a0a83f8781f0220cd4a0640882b03c1503209c0f04c0381f0440d81a0681902e0681601c0982716c098a604b5f065ab82ad3c094be03a5b0652b80e94c1549e03a4301d1d8328dc092be05957024a981653c112860893b02c9b80e4bc112560592701c91822194110ae0d8560442a82213c1509c08843044210220ec0f0740883703c1b00e0bc0705c0882b0341502209c0d04c0382301c1102207c1103c0881d044b80239f80baeb1c5650563c82b1c4158d207b7d03dba81a9f4074f206a7501d388125e8092f204978044b48225a0092bc0595d02caa812548110d20886802c2b0161541509c088420441d0320d80705c0882a0641300e0880903c0481d04db4826d86340dd1906204430c451c0156c80483802c1a4451e2288d008b6802629026d5a2269a07a3d03d1a81a4f4072720693501c98816134110731446204e2d022d88136b409b560541d0220e41b06c08831046b701719c0b8cb184558b9b5c40da62c6c715361899ac826d2c096860ca6f03d3683299c0f4ca04a4f065238328fc192de0696d01cb580e5a4192ce0696501cb180e5840929e0394b064a380e50c1927e0393301c9583249c090d6048690442c81213c0b08e0484302c1f8220cc110560582701c0f82206c0b02e0381306c22027168156ca04b5e02dad016d58096a51134d03d1e81e8d40d27a039390349a80e4c40b07a0983a0241c8120e01b06c05835024188175b8098d204c6102db1026d280b4c405a4a0451e81e4b40f24a0682d034128135ac13ace09c5a055b5c40da8156ce0ab6602dad816d681169a0ca670252f82695c1547e07a3d0551b81e8d4072d60c967024af80e56c132ae039530549f81a4f407276039390549b81a4d4072660393101c9583249c110d60a86a02c33c3c198090be0485e02c2b81214c090a408841024198120c4110560582701c0f82206c0b02e03813026b5c8959e428d609c5b02629832d9c096be0cb57065a780e9ac194ce04a5f01d2d83295c074a60ca4f01d2180e8ec1946e0896b900b501659e3c2cc0495f024af0165740b2ae05955024a98125480b29e089430449d8164dc0725e0892b02c9380e48c110d71d06a8d833c481980b0ae0585602c2a82a13e1c09c08843518210220ec0f0740c83703c1b00e0bc0705c0882b0341503209c0d04c0382301c1101207c0903c0481d84ab28171941b8b608c5a06db4826d6c096a60db4b06da4836d0c1b68204a5f7f12b83693c0f49a0da4703d228368fc092be0395b798ab80e54c1b29e0694d01ca580e5241b28e0694501ca180e5041b27e0393301c95bb449c0b0ca0485f02c2d81214c0909e0484d02c1f8160cc0b0560582701c0f81606c0b02e0381302cbe0225c2160c809b6904db08161b80b0db08062046bc4215a00b0f805c5e0262e816d64136a20395901ca8816178110ba0484e0273f4295e80baf208d7802eb4c255a0098d205c5e0262e826de4136e205b5904da881e9f40f4ea07a5d02d2a81a5f4072f20697501cb881a574072b20595501ca88161f80b0fa0587c02c3cc1c1c80b0e3060700242f0121740909c058490242101210409ad609d6704e2d036dac1b6d40db6706db3026d6c116b405b4d06d3381297c134ae0da3f03d1e8368dc0f46a0396b06cb381257c072b60995701ca98364fc0d27a0393b01c9c8364dc0d26a0393301c9880e4add824e0586b06c3501619c0b0cc0485f0242f01616c090a60485202c268120fc0907a0582b02c1380e07c0b0360581701c09813178118b407c5602629036d241b68207a5603d1f01a534072920694501ca081e494090bc04852024268161240908a0584102c128175b00fad005d64046b00221a00b0c805d7e02ebe8175f00faf405d7903ebc0175d80baea05d7403eb90175c606ae10247d0263c81f1d4098e205c5e0662e81ede41b6e205b5906da88169580b4a807a4603d1f01a5f4072f20697501cb881a574072b20595501ca881e4940b0fa0587902c3a8161c4090bc0485d02427016124090840584102c1284b1b00b09808840 17 131071 7 127 11 2047 21 2097151
def cc_30_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xafc055a4aac035600ab0054822a2055100a88052a36567f0dbb7a19bae45cb18cbb46109aea3d397899074ac3a560129048917351f12900910647031a13070c007620007 0x1ed38094bd3a25a9f92b01294a7c49d36242034a700e508072520c85a02c2b016138190840682a02c1480e0680702c05a549e2be0135c2764f805a7802d3a4e89c0110500582402d22016092708e007b7c9b93e0169e00b4e936270034be00e5c01908007838044140160900d03005e7ea0abe8135e40baea04d7102e3cd011c40b6fc06b7d035be016de80b6f205b7802dbb016dd40b6e805b72035b8cf4dc0096bd3935a035ab012d480d69d3534202d3f01e9f00f4ac07a4e01d1f0165f8072fa0697c01cbc80e5d4072e40397101cb800e5680d2ac0694e01ca100e4a40b0d20c85a02c2b016138190840583d0341d0160e40d0700583602c1a8160d00b0620582903c1400e0680b0320681801c0b00e0440badc05c6fb5a368171ac098d205c6702e3281718c098c205b6b02db4816d8ed46c36534baf9a18169bc0f4da05a6702d32d7093ea648f5123f02cb781a5b4072d60396902cb3816594072c603961a70a780e52e8a28e03943a189f80e4cc072573412702c2c81613c0b0971e04a02c238161180b0860583f02c1f0160cd520640582b4401501609c0b04c0381f02c0d8e00680b02e0581601c098135b8098d604c690262c826dac136d209b6304db0812d2c096860da6f03d3683699c0f4ca04a4f025238268fc1b2de0696d01cb580e5a41b2ce0696501cb180e5840929e0394b024a380e50c1327e0393301c95cac49c0b0ce0586502c2a81212c09094048470242301210c0b07e0583e02c198260c80b0560582701c0f81606c0b02e038130262e813164098aa04c5104dac826d440f47c0695d01cac81a554072a20792502c2e8161640b0aa0585102c12813178098ba07a3e01ca480e5040f24a0485a0242b0121181108a0983e044190135f409af204d75026b881f1f8098fb3147c0263d0131e4098f007c760263a81f1d0098e404c7102638013178098ba07b7904db8826d240968204a560252301e9100f47c0697d01cbc81a5d4072e20494d01ca481a514072820792502c3f0161f40b0f80587902c3a81e1c80b0e3300700242d016164090ac04851024230161140b07c0983202c12813174098b204c5502628826d64136a207a5d03d2a80e5640d27c0393201c9501a4980b0ba0585902c2a8161440703a058150262f0131740729a039450349f00e4c807254069260242d0121580908c0884504c1f0220c80703a03e7e026be8135e409aea04d710363f0131f65c8f804c7a0263c8131e00d8ec04c750363a0131c8098e204c700262f0131740d6f209b7104da4812d040f4fa06a750252681e914072d20395a024ab00e534072940394901ca40125180728a0694401ca081a4f8072640392a034930161f80b0fa0587c02c3c8161d40d0e405871968380121680b0b204856024288121180b08a0583e04c1900e0740b02a06b7c949bc01add01b6e007a7401cbc01a5d00f6a804a5c9492c04a950094a003958034aa01b1b00d0c007b6603da74a49aa504cc04a5e0252d012958094a409a4e04d2100e5a80d2cc0694e01ca100e4a4090b40485602c270261080b05a0582902c1281608409af52b576026b70135b4138b204c51951bd01add8096dc04b6a025b3012d88096bc04b5d025ae012d680d6b327358025ab01ad540d6a804b52025a8812d400d69c09b4203d3b012998094ac07a5403d2700e8f8072f40697601cb5012598072ba0395a01cac80e560092ac03955034aa00e5440d29c0394201c948121a80b0d204866024308121580b0aa0584e04c210160f40b0720583502c188160a40b03203811026b581359c098d604c6a02633cc9198098be04c5e0262e826dac096b604b53025a5826d240968604b419793381297c094ae04a4f0252681291c0f48a09a3f01cb5cb059c092be0395b024ab80e54c0929e0494d01ca580e5240928e0694501ca180e5041327e0393301c95c9849c0b0d6058670242d8121680b0b2048570242b01214c090a204847024230161140b07e0583e02c198260c80b0560582701c0f81606c0b02e038130473e0161d2340a8059748c8b20161f009cfc04d6904e3c8271c40f6fa07b750353e80e9e40d4ea03a71920bf0165f40b2f805975918b90225c4112e00495e024ae816554092a40587602c3a8161d2380cb180640242b0161541309c0984203c1d01e0d80705c0682a0341300e0880903c0481d0273c8275a8098dc09c6a04e330131880f69a07b450352680e9240d48a03a41024b70165b40b2ca0496202ca682a528112920894806ca30165140b288089410543ac4c1d00b0cc0586506c2702a136200980a84a044248221201b08c0a84506c2202a108110820884003c1d01e0d80705c0682a0341300e0880903c0481d04e2d81314c096be0cb57055a781297c074b60ca5701d2982a93c0748603a3b0651b8225940b2ae0595602caa82253c1529c08943044a10224ec0f2740893703c9b00e4bc112560692a0449381a49807246058650242f812178110ba088570442a81214c090a40884f044218220ec1106e0382f0441582209c070460481b0240d0131640b08c058450541f0220c80703c03812 17 131071 7 127 11 2047 21 2097151
def cc_30_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xec93cc37378e6c0c523880b062e042c0818102f43d2efa30b16c20a8bd115c78b8013cd2606498a91092202440450e52e098304f9090209240240001 0x98aa09b5904da881e8f80d2ba03959034aa80e544090b205d6e026348131840f47c0396901cb08161b8110da0484604c1f0220c80d0340681602f3f0135f409af204d75026b88171f8098fb5e47c0263d0131e4098f005c760263a8171d0098e404c7102638016de4136e209b49025a08169f80f4f804a560252301e8f80d2fa0397902cba80e5c40929a03949034a280e5040b0d20485a0242b0121340909405849ae8240121180b08a05844024208160f8130640b81a02c0b01317ab6693553410252f01a534072920694501ca081e494190b40585603c250161240b07c0c83205c0d0160580bac807a64aba30036db00f6d007b64aa9b0016d100b06957470ab1be016de00b6e9553700441c0160d00bcfc05d7e03ebe81f5f00baf405d7902ebc0175d80baea05d7402eb901f5c6b4ae15947d0263c8171d4098e205b79ac1b881ed66a86a204a5e0252701a5f4072f20597501cb881a574072b20695501ca881e4940b0d20585d03c2d0161640f0b00585602c2a8161500b0a20c84a02c230160f8190640b81a02c0b04edb00f6d013b6403db001e9900bcfd5257d026bc8175d409ae205b7e03dbe84edf00b6f405b7902dbc016dd80b6ea05b7402db901edc40f6e004b5e03dad04ed58096a405a7e03d3e01e9780d2fa0397902cba80e5c40d27a039390349a80e4c40f24a058690642d0161580b07c0583d02c1e0160e40b06a0783202c1881e0c00b0520782805c0d016058078ba03c590262a80f144136b209b5103d2e81e954072ba0395901caa80e5440d27c039320242c80e0680702c05d6e02634813184072da039650349f00e4c80b0dc0886d01c250121181307c0883203c1501e098070340381602f3f0135f409af204d75026b88171f8098fb5047c0263d0131e4098f005c760263a8171d0098e404c710263800f178078ba05b7904db8826d240968207a7d02d3a8129340f48a0597e01cbe81a5f0072f20397501cb900e5c4072e00395a01cac812558072a20494601ca281a4f807264058690242d0121580909a0484a02c24d3c1200908c0584502c220121040b07c0983205c1501609807034038160262f00f168078ac03c52a69a4d1cd040f49a07a45024af00e5480729a0394901ca280e50407254069260642d0161580d0940584902c1f0320c8170540582601c0d00e05807ad803d6802eb200f580072d006964a4a30036db00d6d006b64a39b0016d100b06949470a41be016de00b6e9473700441c0160d00bcfc05d7e036be81b5f00baf405d7902ebc0175d80baea05d7402eb901b5c698ae14b47d0263c8171d4098e203c5e01e2e816de6946e206b59a31a881e9f40b4ea07a5d0352a80e5f4072f20397501cb8812578072ba0494e01ca480e508072820392a034930161a40b0ba0685a02c2c81a1600b0ac0585502c2a016144190940584602c1f0320c8170540582601c0d00e0582b6d806b680adb201ad80072d00696402f3f5115f409af205d75026b8816df80d6fa15b7c02dbd016de40b6f005b7602dba816dd00b6e406b71035b8012d780d6b415b56025a900ed340f4fa05a750351e81e8d40b2fc0397d034be00e5e4072ea0397201cb880e5c00d2bc0395201ca080e4a80d24c058690642d0161580b07c0583d02c1e0160e40b06a0683202c1881a0c0170540582601c0d0160640d0300381601c0880e8d00d6d942368035b24e8d82786b004b5003d3601a5b0072c138350035a6036d200d6893634003d2601a5300728003950 15 32767 6 63 11 2047 21 2097151
def cc_30_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xae45aa509cf68d3f80b2752e696f660d5baa4cfb4b85479046c346c04642460146004504444338312de92d812c062bc128cc1b761ac21889150e118e0d120034 0x2fe6c007a6c034b600e5800d0c18056abf2b3023178118ba0ab59055a880e574072b20395501ca88121740d0b20485503428822124110838656bc22b382b1ac158b60ac5303da700e9ac074ce03a5f01d2d80e95c074a603a4f0352700e90c074840896b02cb381657c112b60895a02cabb78558112a60594f054a702250c112840392f01c9580e4a80724e03926044358221a8110cf810660442f812178110b60885a0442bdf4158110a6048520442782a138110860884201c1780e0b80d03e0681e0340ef5d5afa0acfcb46be3a2df0514c0d6d7bc36a035b381ad980d6be04b5e035ade9cd680d6ae06b56035a9812d480d69e06b4e035a1e20d080f4cc07a5603d2700e8f8072d60396a01cb381a598072be0395b01cad00e55c0d2ac0395301ca781a538072860394201c948321ae680cf2605f0642db7415c190a6b804f0642181a0fc0b07a0683b0341c81a0dc0b06a06833be01881e0a40703e0381b0340c80e05c0702603811026b10131740f69a07b450352680e9240d48a03a4102cba8265a8132cc0595d5b8ae0265380b29a0594c044a48165141328408941044a002a4e81b26c0a92a06c930161d4090dc0986a04c33012188150bb7705c04c2702a1341b0980984a044248221201308c0984504c22026108110820884003c1d01e0d80705c0682a0341300e08809ad404c5d025a681ed140949a03a490352280e9040b2ea0496a024b30125340929408949044a40125180b28a05944024a082a4e81b26c0a92a06c930161d4090dc0486a024330121880909c0484d0242601212811092088480242302a1141b08804842024208121000f0740783601c1701a0a80d04c038220462f823178118ba0db5b06dac836d4c1b6a209b4b025a183297c0f4ba0ca5703d2a81293c1948e0ca3f064af81a574072b603959064ab81a554072a603951024a780e52c1928e039430649f80e4cc072560c9270242f8121740909e0884b0442481210c110820583f044198220ac0b04e0381f0440d81605c0702604c5e04e2e82b154098a404b4d045a5022d180968a04b4401c9c80e4c41107208831bba2d026d7c096bc0ab5b06dad02ad5c156ac09b53025a9022d34134be0ca570551f81e8f41546e07a3504caf80e56c192ae0395301ca082a4fc0d27a0393b01c9c82a4dc0d26a0393301c9880e4ac1924e0585f0442d81615c110a6088410441581609c0703e0881b02c0b80e04ef48b779453065af832d5c1969e0ca5f01d2d83295c074a60ca4f01d2180e8ec1946e0596502caf82256e402b4059576e0ab02254c0b29eb614e044a1aa8508112768d13a02c9b9484d80725e0892b1e89501649c0424c0392302c3283617c090bc0885b8e82d03615ef00ac088530242902a13eec09c08843540210220ec0f0740c83703c1b00e0bc0705c0882b0341503209c0d04c0382301c1159d182d28b005b580241c0160d0138b405b5ab39a681e8f40f46a0693d01c9c81a4d4072620583d04c1d0120e4090700583602c1a8120c6ce8d16445006daa5c51500f4c807a5c01eb65b9150072d00696401eb601a570072a005c5702e2b017156e86b773359b91a9d98d441369768349025a1d8cd06e04be07a5db792b81e9540949f59247a911fdb457c0d2ba0395b01cacdb055c0d2aa0395301ca881253c072974b14701ca1d104fc072660392ba089381216c090b20484f02c2681611c0b08a0484302c1f8160cc0b0560582701c0f81606c0b02e03813b1229026d7c096bc0db5bb31ad036d5c1b6ac09b53025a9016d34134bf5825706d1f81e8f41b46e07a3504caf80e56e942ae0395306c9f81a4f4072760393906c9b81a4d4072660393101c95d0049c0b0be0585b02c2b81614c0b09a0582b02c1380e07c0b0360581701c098160d2d28b405b5a025a68161340b07a0583502c22013148136ac0db55b39a681e8f40f46a0693d01c9c81a4d4072620584d02c1c8179f80bafc09d7db42be0135e40baea05d72026b88135c00b8f405c7802629016df8136fa09b7c02dbd016de40b6f005b7602dba816dd00b6e409b71b31b8012d340f4fa05a7503d1e81e8d40d2fa0397902cba80e5c40d27a039390349a80e4c40b0d20985a02c2b0161340b0980583e02c1e8160f00b0720583504c190160c54a0608c02a02c130f00680b02c05b4402c1a5911481b6ac04b55025a68120f4090740483602c1a8160d0098ba04c5a0262b0371540969a04b4a02da3012d140b6880483d0241d0120d80b06a058340262a81e9740f4aa0695d01cac81a554072a2048590242501211916054058261d80d0160580badc04c6d02634813194098c207a6d02d3281a5b4072d20596501cb08161b8110da0484603c1501e0980d0340681602f3f0175f809afb6357c026bc8135d409ae404d71026b80171cac48e004c5a02dbf012df6c26f804b7a025bc812de00b6ec04b7502dba012dc8096e204b70025a681e9f40b4ea04a3d03d1a81a5f4072f20597501cb88124f4072720693501c988161a4090b4048560241e8120e80b073600380241b0160d40b06804831448150160987203405816 16 65535 6 63 11 2047 21 2097151
def cc_30_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f327819e027809d0674091324408d123408d023408036000791de407415d0074019105e1958826c09802018800191c64018040180000000 0x68116b384ca04a5eca92d67c958094a412a4d01c948160b4110520582504410e709a009ac19c56ecda368131a71c8ca04c61cd22ae64d28072da0586d04434816194110c209b6cc61b265c9700947807b66ca935650998134ad8c255c992680e5a80d2cc0392902c168220a40b04a08821036346451600f6d804a6cc612c0269400d2d806b6003d3601a5b00b0d808860c7ab5639598138d58d466c622f0271740f4cc07a5e01cb501a5980d2bc0395d02c2e8221640b0aa088510652e00e91011478039280641c0160d00d6a007b480451e01a4f0190a00582c0641000e04013ad7a3567d122d01ed9b424d79e26ace933e60998134be04a5ecb12de4896b204af8b25604d298129480d49a0396b01cb500e59c0d2cc0395f01cad80e55c072a60394d06435cd419c130be0c85b7002b82614c1908207839c50178160b41905608829c4813816094190460882101c0f80e06c0d0320381701c0980e044112b0059540242e0221630e0a80485002cbe0225c30a0f808878bf03a0221c3040c804d60046b760d1b4098d37e46502630e09154156d20ab61055ac81e8f8072da0396901cb280e5840d27c039320343482216411094df0460541f0220c80703403816 14 16383 6 63 11 2047 21 2097151
def cc_30_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xd4032c99dba6c29a064c7910a440872a181860218086021807839dc1740dd0064419006209706590c9f226049802210688035c0420004000 0x3da20129337e49012a440252000e5200d2880c848df02270116f7a8a607b5603da701a994254be04a5e0952ded8968254ae12a56095298129482549e12a4e09521e78908072ca0395f01cad80e568072ae0695601ca980e53c0d29c0394301ca14a817c190b6ea05706429ae813c190861282f02c168320ac110521282702c1283208c110420381f01c0d80e05c0702606a74d993201a970098d9ba464d893a6b89301b4900da44ca9206d0dd0254c9b42650952b04a9576e49d9524201c948160b4110520582504410ed09a368adc06c65d9a2aeb8da7646c3b135901cb680e5a4072ca0396102c368221a40b0ca08861c992801ad50110700583404e2d6b8dab5a6cc06b5ac99a681e998072d40696601c9e80e4e40726a0393102c1e8220e40b06a08831c99ae6ac990194c803a440451e00e4a019070058340451e0160b01904004d6bddab3ee51ac138b604c5303db36e09af6c4d5b5267d813301a95c0d4ac06a55d7927eb093b544879224201cb580e5a8072ce0696601caf80e574072ae0395501ca980e53c072860392b01c948321ae720ce0485f0642db9015c090a6b904f06421ea40bc0b05a0c82b04414ea009c0b04a0c8230441080e07c070360381701c0981a910094c803a34044140160934c8e1a527cca93c6389d3484e19a2640252e6349500f6cda026acc933012978134bb912550252901a9340949404a4603522812910072d40696601ca680e514130920c84103c1c8160b40b04a0681901c08e70dd0254b804a44 14 16383 6 63 11 2047 21 2097151
def cc_30_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x8280828081847d126ff5613b5f08523452004fc94f034dc54dc048953bf33bc03989398038c32cf02c422c012a471cb71b84190a1843154c0fd6023700080000 0x3ba6c007a6c01cb001a183bcad5dc5660462f0231740f4ba07a5501cae80e564072aa0395101c9501a498090ba068590242a81a144110920884104eb5f8559c176ce09b5f05dab80e9ac074ce03a5f01d2d80e95c074a603a3b01d1d00e8dc0d46c0896b02cb381657c112b60895a02cabbbc558112a60893b0449d0164dc1726c0392f01c9580e4a80724e03926044358221a8110cfdf0660442f812178110b60885a0442bf6c158110a6048520441d81e0e81106e0783601c1780e0b80d03e0681e0340e8275afccace06b6b035b501ad9fca6cc06b5f025af01ad6c0d6b406b57f19ab01ad4c096a403b4d05d3382697c174ae06a3f0351e81a8dc0f46a0396b01cb500e59c0d2cc0395f034af00e56c072ae0395301ca900e504072560392a01c9381a498190d74306704c2f83216ddc0ae098530341f8160f40d077da0390341b8160d40d0660683105c1582e09c0703e0381b0340c80e05c07026038110252b026938134840392902c168220a40b04a088210273a8135d4138f209c5902628812db8096d404b66025b1012d78096ba04b5c025ad01ad67b06b004b56035aa81ad50096a404b51025a801ad381368404a660252b01e9500f49c03a3e01cb5012598072ba0395a01cac80e560092ac03955034aa00e5440d29c0394201c94812174190b205855024288160f40d07205835c301881e0a40d03203811d31a801ad33ac69006b44d21a001e910072a003948034a201a9d3664c812a5403dba01a9f00746803978034ba01ed580f69c04a5ee91276909080746a03a3401cad01a5580d29c0394201c9c80e4a8072520783902c168220a40b04a088210340c80e04409cfc04d69e423cf551c40d6fc06b7d035be750de80d6f3b6378035bb01add40d6e9d3372035b8f44dc0096bdbb35a035ab012d480d69da334203d3b01e9d00f4ac07a4e01d1f00e5f4072f40397901cbc01a5d8072ea0697401cb880e5680d2ac0694e01ca100e4a40b0fa0c87902c3a8321c40b07a0683902c1ae100c40f0520681901c0881adb01b6d006b64e79b06e8d60096a007a6c034b600e5839a4e812a5c035260279e794ad404c6ee4235739198098c404b6edc9b501ad98096c406b4e035a681ad301b69406b4906da401ad180d68a06b44e61a101ad073c68007a6603d2701e9300747c0396a034b301a5380729a0694c01ca480e514072840394101ca000e4a40b09a0c84902c228321040b07a0683902c1a82a0c40f0520681901c08836d234068003a34035a6724d200d6899534003d2601a53007281ca57a026b17211e8138ec04c5de01bd01add8096dc09b6a035b3012d880d6a3a2350035a701ad340d69809b4a035a4826d200d68c06b45035a2026d080d6839234003d3b01e9980f49c07a4c01d1f00e5e80d2ec0396a034b301a5380729a0694c01ca480e514072840394101ca000e4a5760ba0584d04c24816114190820583d0341c8160d415062078290340c80e044094c803a34044140160900d6f9bf378035ba718dc00d6c807a7403d3200e5e00d2e806964036360161b0110c004c5a03db36fc9ab884cc04a5601cb501a598072520582d044148160941104204c5adf13501a998094bc04a5a0252b0129480b47c05a3a02d1b0168c80f2cc0495602c9f00e4b8070d40686601c2d0121580b07c0383201c0c8135a8098f5c54760262eef4de80d6ec04b6e025b5012d98096c404b4e025a6812d300969406b49e19a4012d180d68a06b44025a1012d040968007a76025330129180f48803a3e01cbd01a5d8072d40496601ca680e5280729203948024a300e5140d2880394101c94812134090940c849064240121180b08bc2044024208160f40d072058350541881e0a40d0320381103da66809402549809a4804d226549000d29803940 16 65535 6 63 11 2047 21 2097151
def cc_30_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x8ed94681e0c51018980c04000dd25ce8026f49b7805bc00d80c6b0235011736ab5885ac02d00d4e34824a30a118204c1005e0523970c8a854200f36078002c2016000016 0x1fd5650363280f16c078b5fb36904dad812d4c2969614b490a5a1fd8d04094be0ba5705d2781e9341748e07a4505d1f80e594072be0395b01ca980e53c0729a0393f01c9980e4ac07254039270349301217c190b6f50570242985213c0b09a0c84b0442485211c0b08a0c84304420af40fc190660b82b05c1380e07c070360381701c09826da4136c20696e01cb680e58807254069260273f00f5e807af203d78036b4ff55a0098d203c5e01e2e826de4136e206b5904da881e9f40f4ea07a5d0352a81a5f8072fa0697c01cbc80e5c8072e203970024af00e5740929c0394901ca100e504072540692602c3e8321e40b0ea0c87102c2e81a1640b0abef05104e35053168136d409b66035ad00e4f40726a0392a034937e8dd0296b806b4c0373cfed9e009af203d6e01eb68271680d6dc0db6d06db601ada80d6d206b68035b301ad940d6c806b62fc9b0fd8d80096bc09b5a04dab012d480f4da06a6503d1e81e8d4092dc0396d024af00e564072a40395101c9e80e4e40726a0393101c9501a4980b0da0686902c3282a1840b07a0c83902c1a8320c7e88e814b5c04e2d7d0d94096bc03b5a01dab00ed482969a07a3d03d1a80e4f4072720393501c9880e4a80d24c0583d0441c8160d411063f4368fa2b70271b41369407a6d03d3280e5b4072540692602c368221a40b0ca08861065ae022d301909005844045a601a5300b0780c830026b582759c138b5f736bfb1b57d4d9fe66cc03b5b01dad01ad34174ce04a5f04d2b82e8fc0f47a0ba3703d1a80e5ac072d403967034b300e57c092bc0395b01ca980e5480729a0393f01c9e80e4ac0725403927034930321ae8c0ce0485f04c2d82615c090a7f203f02c1e8320ec11073f103702c1a8320cc110620b82b05c1380e07c070360381701c0981a9f0074e00597c044b80361f0070f00387401c38774d800f4d803960046b77b91b4098d3ed4650263082ada4156c207a6d03d3282e954072da0396901cb280e58407254069260343482216411094f20460541f0220c8110540b82601c0d00e05809ad7ef5670563582716c098a60bb67025af82ed5c1569e03a6b01d3380e97c074b603a5701d2980e93c0748603a3b01d1d00e8dc0d46c0896b02cb381257c112b60895a02cabbc4558072a60594f054a702250c112840893b0449d0164dc1726c0392f01c9580e4a80724e0392601c918221ac110d408867f603301217c090bc0385b01c2d00e15c070ac0385301c2902213c1509c08843044210220ec0f0740883703c1b00e0bc0705c0382b01c1500e09c0704c0382301c1101a07c0d03c0681d036b5ff95a80dace06d6602635ff119c078be03c5e01e2efe0dac0d6b606b59035a9fc0d441369604b4305d3381a97c0f4ba06a570352a81293c1748e0ba3f01cb580e5a8072ce0696601caf812578072ba0394f024a700e52c072920394301ca100e5040727e0393301c9580e4a80724e0692606435d1419c0d0be0585d0342d81a1640d0ae0585503429fac1440909e0c84b7802381210d7807e0c83305c1582e09c0703e0381b01c0b80e04c0dcf806e7cf42be0531f00d2d8039600273f0135a7d26fc06b7d0adbe01ade80d6f206b78f39bb01add42b6e806b72035b881adc0096bc06b5a04dab012d480769a07a7d03d3a81a8f40f46a0697e01cbe81a5f0072f20397501cb900e5c4072e00495e01ca900e504072540692602c3e82a1e40b0ea0a87102c1ef840e40b06a068310340c80e0440dadc14c6f0a6368271ac098d214c670ae3282718c098c20ba6f03d3682e99c0f4ca09a4f05d2380e5540729e0394b01ca380e50c072560392a01c9381a4981b0de0586d064358221a41b0ce05865064318221841309e0c84b06c2382610c170560b82701c0f80e06c0702e0381304eb28571940d8b407a4d03d2280e5a40729a0394901ca280e504072540692602c268221240b08a088410aeb5f915a82bace15d660263582719c0d8be06c5e0362e82e99c174be07a5d05d2b81e9540949e09a4701cb580e5a8072ce0696601ca980e548072a20394f024a700e5340728e0394501ca180e508072560392a01c9381a498190d6158670ac2f816174190b6088590ac2b816154190a6088510242782612c1308e0484305c1582e09c0703e0381b01c0b80e04c0d4f803a7002cbe0225c3c40f808878ee03a0221c011adde046d02634f71194098c207a6d03d3282e954072da0396901cb280e584072540692603434822164110940d8460441502e0980703403816 17 131071 7 127 11 2047 21 2097151
def cc_30_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x9fc0cf6127b01388a9c00cda0e680b34009a004c8125f0b239886d6436021b010d0183073babddd00e4156f8535255a508c815569b2865d0b70683b27599105440900040 0x1611009c6c8451921e35c012d321c67801b1820c450012db211358026d400ba6c01a5b00d86c03218006b6001a9421705c03214006b5001e9700695c8581700e85002317006a5085c5721615001ad400ca5c03a9400695c0161721a56984517809c5d01ad4806b50012d0a1925e01e97407a5c01e9561825201a5780395d00e4a8069268541780585d0161700885901615614052022144088503080f60b452026d7c04b5e874d6e0e35a86cd5e13356026d4c04b5201ad3409a5f02e95c0ba3f01e8f40ba3701e8d40395f00e56c0395700e54c0394d00e4ac0392a00e49c0692602617c0c85b03615c098533041340d83f0160f40c83b0220e40d8370160d40c8330220c40b82b02e09c0381f00e06c0381700e04e1004401314809b56844d560f34d01e8f407a3500e4e40392a01a498c004d0160f4088390160d40883100f9f809d7d0135e406d750135c404c5201adf809b7d026df006b7a01ade406b7801add806b7501add006b72026dc60e370012d3407a7d01a9d407a3d01e8d40396900e5680695601a4f80393d01a4f00393900e4d40393200e4c40393000e4a8069260161f4068790161d40a8712fc1340583d0260e4058350320c40381d01a05404c5d01316804c5683115404b65012d3404b4a01ad1804b4501ad100393d00e4e80493600e4d40392a01a4980483d0120e8048360160d60803401315407a5d01e9540395900e4a80692601617408859016154088510135b803d6900f58803d6100f58004c5901314406b52012d2807a5d01a9540696e00e5a40396200e5840394a0125180392a01a4980381d01a05404b4a012d180381a01a05803d6e0131b404c6901319404c6101ad8a08360012d2805a6d0169a405a650169840796d01a5940385900e1280484600e0a80582600e0680681600f9f804d7d0135e404d750135c406c7282d1c004c5a01adf804b7d828df004b7a012de404b7801add804b7501add004b72012dc404b70012d9609364012d3407a7d01a9d404a3d01e8d40396900e5680495600e4f40393a00e4e4039380124d80393501a4d00393100e4a8069260161f4068790161d40a8710120f40483a0320e40c8380120d80583581c0d00483100e0740681502317808c5d02ad640ab5101e97407a5500e5740395900e5540395100e4a8069260121780485d01a1640485501a1480685101a1400484e022124048420221040ac5b02b14c0bb5f02ed5c0ab4f00e97c03a5b00e95c03a5300e93c06a4e00e90c03a4200e8ec03a3a00e8dc06a3601657d2d15e02256c0595702254c0895201653c089430224ec0593700e4bc0392d00e4ac0392a00e49c039260164940885f0121780885b02216808857814158088530121480884f02a138088430221080883b01e0e80883701e0d80382f00e0b80382d01a07c0681e01a07403d6e01b1be1f46d01b1ac04c6901b19c06c6501b18c04c6101adac06b6901ad8e12361834d2e0634301a9bc07a6d01a99c06a6502e93c0ba4702e8fc0395900e53c0394b00e5280394701a5180394300e4fc0693e00e4cc0393200e4ac0392a00e49c0692601a1bc0586d01a1ac0686901a19c0586501a18e040614b013c0c84b3d811c0c8432f80fc0c83302e0ac0b82700e07c0381d00e06c0381701a054038130135b803c6b00f1a404c59026dac09b69026d8c09b61012d2c04b4302e9bc07a6d02e99c07a6501293c04a470268fc0396700e5940395500e52c0394a00e51c0494600e50c0393f01a4f80393300e4c80392b00e49c1486f0161b40c86b0221a4148670161940c8630221840484f01212c0484701210c0983f0260cc0b82b02e09c0381f00e06c0381700e04c08d6e0131b404c6901319404c6101315409b69026d8409b5901e9b407a6500e5b40396900e5940396101a4f8039320121a40885900e068038160135ac04d670271ac04c5b01314c0bb67012d7c04b57026d3c03a6b00e99c03a5f00e96c03a5700e94c03a4f01a93803a4300e90803a3b00e8dc0896b0225a80596753c5980495f0125780395b01255c049530125480594f02250c0893b0164dc0392f00e4ac0392a00e49c0392600e48c0886b0221a8088678041980385f00e1780385b00e168048570121580385300e1480884f026138088430221080883b01e0e80883701e0d80382f00e0b80382b00e0a80382700e0980382300e0880481f0120780481d0135ac04d670131ac04c6a01319e0246600f17c03c5e00f17409b6b012d6c04b53012d2c09b49012d0c04b4102e99c04a5f01295c04a4f01293404a4701e91409a3f00e5ac0396700e56c0395a00e564039570125580395300e544039470125180394500e4fc0693e00e4cc0393200e4ac039270321ad4e06701217c0485b01215c0485301213c0484d01212e0004901211c0584501210c048410260fc0983302e0ac0b82700e07c0381b00e05c03813 17 131071 7 127 11 2047 22 4194303
def cc_30_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xf501e70fa4ae7b4b4eb6806d0059049ecf179a16637ec6f80d81db0031d16380c7018622d0f435c54c8a60940327824d087498e801c0434106218031 0x8b4d800696c00e58008d6e8f91b404c698f519404c6102ada40ab6101a5b40396901a5940396102e5540792501e1a408859022128fd04602a0f8088320220680b8160135ae3f56702b1ac09c5b01314c03a6b02e99c04a5f00e96c0ba5700e94c0aa4f00e90c07a350225ac0596701257c0895b022568059573f05580594f02a538089430225080392f0224ac0892a01649c0b92600e48c0886b0221a8088678f01980485f0121780884f02a138088430221080382f00e0b80882b01a0a80882701a0980382300e0880781f01e0780781d01f5ae4e56a01f59c07d660131ae4c467920dac07b5b01ed6407b53900d4409b4b012d0c07a6601297804a4e00e5ac0b96701e57c0695d00e56c0395901e55c0695500e54c0395101253c0394b02e51c0394302e4fc0393301e4940c86b54c19c0785f0161740785b01e16407857016154078538ec1440484f03212cfb04701210cc403f0320cc0381f02e06c0b81700e04c07e7c01f9f23857c04b1f007a6c0139f804d698e4df807b7d04edf007b7a01ede407b788dcdd807b7504edd007b7201edc407b70012d7807b5a026d5804b5201e9f807a7c0129780697d00e5e40697500e5c40693d00e4e40693500e4c4079250161f40a8790161d40a8710160f6310390160d40783101e0a407d6e04b1bc12c6d0271ac04c6904b19c13c6502718c04c6102e5bc0696d00e5ac0396902e59c0696500e58c0396102653c0394b02e51c0394301e4940d86f0161b40c86b0221a40d8670161940c8630221840984f03212c0d84702610c0381f02e06c0b81700e04c09d6504f19407c5a01a5340394901a5140394101e4940584d0221240584502210413d6b8d15a813d6704f59804c6b02719c07c5f01f17807c5d01e99804a4e00e5ac0b96702e57c0695d00e56c0395902e55c0695500e54c0395101253c0394b02651c0394301e4940c86b04e19c1385f0161740c85b022164138570161540c8530221440484f02612c0984701210c0381f02e06c0b81700e04c07b7c0165f0089708c81f0088788b01d0088700235ba3046d0131a62c4650131840696d00e5a40696500e5840b95501e494078690221640884a0361180881a02e05a2d36001a5b00396001e1822e56a8b159808c5e0231740695d00e5640695500e544079250121740785901215407851022124088410275ae3156700e9ac0ba6702697c03a5b02e95c03a5301e8d40896b01659c0595f02256c0895a01655cfa15602254c0392f0224ac0892a01649c0b92600e48c0886b0221a8088678bc1980885f0121780885b022168088578ac158088530121480382f00e0b80882b01a0a80882701a0980382300e0880781f01e0780781d0275ae3656701edac07b6a01ed9e3536601ed7c04b5e01ed6c07b5a01ed5e3335601ed4c04b5201e99807a5e00e5ac0b96702657c0395b02e55c0395301e4fc0693d00e4ec0393901e4dc0693500e4cc0393101e4940c86b54419c0985f03216cf905702614c0783f0160f40783b8a80e4078370160d40783301e0c40782900e07c0b81b02e05c03813840d420f4600320e2280340160d21024c0228f009c5a01ad6a0f34d01e8f407a3500e4f40393900e4d40393100e4a8069260160f62603a0220e4088388940d8058350160d00883183d1a2233540235b00cc540321a0058640235b00585c03214006c5701b15806c5589cd6e24359888d4e0e351026d2c04b4302e97c07a5d02e95c07a5501293c0ba4702e8fc0395b00e5640394f00e5340394700e5140394300e4fc0393300e4ac0392a00e49c0692688417c0585d03216c0885988015c0585503214c0885101213c0c84b3dc11c0484330c0fc0c83302e0ac0b82700e07c0381b00e05c03813 15 32767 6 63 11 2047 22 4194303
def cc_30_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e8e94a894808fd38d4a8a8b89c3855279af749468b05c3251aa4d9040b433b4292a280420dd1f461f401e8314e71442110d10c110c00dcc0cc40bc4012b0004 0x1314809b56984d565f34d01a4f40393901a4d40393101e494c804d0160f4088390160d4088310275f404d7901f5d404d7101314807b7e026df409b7c01ede807b7901ede007b7601edd407b7401edc809b71978dc004b4d01e95807a3e01e8f00697d00e5e40697500e5c40693d00e4e40693500e4c4079250161f4078790161d40a87131c1340583d0260e4058350320c40782501317404c5a01315a5c455012d9404b4d012d2807b46012d1407b440128d80393900e4c4079250120f40483a0120d8058359600d004c5501a5740395901a5540395101e4940585d0221640585502214404d6e01316404c5101ed4804b4a01e9b804a4601a5740695501e49407825012d2804b4601e05404c6d0131a404c6501318407b62960d8004b4a0169b405a6901699405a610125180592601a1b40386901a1940386101e05404d7d0135e404d750135c407c7296d1c004c5a01edf804b7d968df004b7a012de404b7801edd804b7501edd004b72012dc404b70012d9659364012d3404a560128d807a3401a5f40397901a5d4039710124f40393901a4d40393101e4940587d01e1e40587502a1c40483d0120e80c8390320e0048360160d6570340120c40782502317808c5d02ad640ab5101a5740395901a5540395101e4940485e012174078590121540785201e14407850012138088490121080884102b16c0ac5301ed380ba5f00e96c0ba5700e94c0aa4f00e90c07a3501657d3015e02256c0595702254c0895201653c089430164d40392f00e4b80892b01649c0392300e4880885f0121780885b02216808857954158088530121480884f02a138088430221080382f00e0b80882b01a0a80882701a0980382300e0880781f01e0780781d01f1be6f46d01f1ac04c6901f19c07c6501f18c04c6101edac07b6901ed8e62361974d2e5634301e91807a3e01e5bc0696d00e5ac0396901e59c0696500e58c0396102e53c0394b02e51c0394302e4fc0393301e4940786f0161b40786b01e1a407867016194078639501852f04f03212d0104703210cc603f0320cc0782500e07c0b81b02e05c038130135b804c59026dac09b69026d8c09b61012d2c04b4301291807a3e02e5bc0696d00e5ac0396902e59c0696500e58c0396101253c0394b01251c039430264fc0393304a1bc0586d0321ac0886904a19c0586503218c0886101213c0484b01211c048430260fc0983300e07c0b81b02e05c038130235b804c6d0131a404c6501318404c55026da409b61026d6407a3e01a5b40396901a594039610121a4088590135ac04d670271ac04c5b01314c07b4e00e9ac0ba6701297c03a5b01295c03a5302693c03a430225ac0896a01659d5d16601257c0495e01255c049530125480594f02250c0392f00e4b80892b01649c0392300e4880886b0221a808867944198048570121580884f026138088430221080382f00e0b80882b01a0a80882701a0980382300e0880481f0120780481d0135ac04d670131ac04c6a01319e52466026dac04b5b012d4c04b4b026d2404b43012d0404a5601291807a3e00e5ac0b96701257c0395b01255c0395301253c0494d00e52c0394901251c0694500e50c039410264fc039330321ad5c06701217c0485b01215c0485301213c0484d01212e5004901211c0584501210c048410260fc0983300e07c0b81b02e05c0381393559407c6592cda409b5b012d4c12b4b04ad2412b43918d040495f00e56c0b95700e54c0b94f01a5340394b00e5240b94701a5140394300e5040b93f00e4cc0792501217c0c85b40015c0485304a13c0584d03212c0884904a11c0584503210c088413140fc0c83300e07c0b81b02e05c03813026da409b6101e9b8079250139f807d699355a004c69026de409b7101ed6409b5101e9f807a7c01297804a4e01a5f40397901a5d40397101a5740395901a5540395101e4940587d0321e4058750321c40585d01e164058558fc14409c6a04b16809b6a026d9807b5a01e4964a37404ad7007b4c01f9e64b6780135e409c5a01edb80db6d036db007b6a01eda407b6801ed9807b6501ed9007b62924d8646360012d7809b5a026d5804b520129b804a5e01a5b40396901a5940396101a4f40393901a4d40393101e4940586d01e1a40586502a1840583d0320e4058350320c64447404ad7009c5a910d9404b5e04ad340693d00e4e40693500e4c4079250160f4088390160d408831910da24456e0271b409b4a01a5b40396901a5940396101e4940586d0221a4058650221840cb5c022d300c84801611008b4c01e9300583c0320c004d6b02759c09c5a91cdae4636a914d9e4336601ed3407a660129780396b02e59c0495f00e56c0995700e54c0b93f01a4f40393b00e4e40b93701a4d40393300e4c4079250321ad5406701217c0985b02615c048539080fc0583d0320ec088399040dc058350320cc0883100e07c0b81b02e05c0381301edf00597c0225c00d87c 16 65535 6 63 11 2047 22 4194303
def cc_30_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xb02528e22e8c056752eb3dd640abc35702ac0938826c14c84951124199ac32826110c20158b2a8251109829300260048108628a9900d201000200001 0x235b804c6d0131a404c6501318407a6d01e9940696d00e5a40696500e58404869022164048460220a80c8260220680c8160135ac04d67032d9c04b5f012d5c03a6b03299c04a5f00e96c04a5700e94c03a3b0328dc0896b0225a8059675805980495f01257804957012558049530125480893b0224e8059370324d80392f00e4b80892b0224a8059270324980392300e4880886b0221a8088679f8198048570121580883b01e0e80883701e0d80382f00e0b80882b01a0a80882701a0980382300e0880481f0120780481d0235b804c6d0131a404c6501318407a6d01e9940696d00e5a40696500e584088590121180882a0320980881a03205804c5b01315c0ca5701293c04a4700e56c0c95701253c0394b01251c0394300e4ac0c92702216e7c05701211c0882b03209c0381f02206c0c81700e04c04c5b01315c04b4a01696c05a5701292e5715701253c049470164bc0592700e16e0705701213c0384b01211c038430160bc0382b01609c0382300e06dc20170135ac04d6701316804b6b012da804b679fcd9804b4d95899c04a5f01295c04a3f0128f404a3701e8d40396b81859c0495f00e56c0495700e54c0493f0124f40393b00e4e40493701a4d40393300e4c40392b70449d7906b57c19c0485f01216c0485701214c0483f0120f40483b0120ea7d0399ec0e0048370120d8058359e80d0048330120c48e02b16409c0381f0f806c0901700e04e6035097d1800c8389e00d00583498093008a3c02716807b5a97cd340693d00e4e40693500e4c4079250160f67603a0220e4088389d40d8058350160d00883100e5025f4689ccd5008d6c0331500c86801619008d6c0161700c85001f15c07c5601f1567735b9d0d6672353978d4409b4b012d0c0b95f01a5740395b00e5640b95701a5540395300e5440494f00e52c0394902e51c0394300e5040b93f00e4cc079259c417c0585d03216c088599c015c0585503214c0885101213c0c84b40811c0484332c0fc0c83300e07c0b81b02e05c0381301611009c6c9851926e35c012d326c67801f1825c450012db261358026d4007a6c02e5b0039600361b00c86001ed8003c5c01e9426705c03214007b5001e9700695c9981700f85002317007a5099c1726605001ed4007a5c0325700f9500161726a56998517809c5d01ed4807b50012d0807a5e9a45780695d01a5700395901a5566815200e5440395001e4966505e0161740585c0221640585599014808851022140ca03d96d14809b5f012d7a6d35b978d6a6b35798cd5809b53012d4807b4d02657c0395b02e55c0395300e5040b93f01a4f40393b00e4e40b93701a4d40393300e4c40792502617c0c85b03615c098533241340d83f0160f40c83b0220e40d8370160d40c8330220c40381f02e06c0b81700e04e60044 15 32767 6 63 11 2047 22 4194303
def cc_30_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xc903201c8031c1bf22f81be02f80bc0af00ba0ac49ae0eb80aa12a80aa028c777b10b53f0cfc03f00f033714dc03700c853200b842b0c02b 0x7a4401e8d29f374a78d929d35c01e91003938a704d29b0380360d007a3c00e5200694400e4e006934a60dd297364a58d7003b4ca548d00394801a512940380360d003b4c01a4f003930a451700d94c022500058442bd170089480365128f0740361928e05c01613004d69026d9409b57026d580db55a80d3404a5f02695e9a23f01e8f69923701e8d40495f00e56c0995700e54e9313f01a4f40393b00e4e69213701a4d40393300e4c40392b72049c0485f02616c0985701214c0d83f0160f69003b0220e40d8370160d68d0330220c49402b03609c0381f11006c0d81700e04c04d6b02759ea146a01314809b6ba30da809b67026d9804b4d97499c04a5f02695c09a3f01e8f409a3701e8d40396b83459c0495f00e56c0995700e54c0993f01a4f40393b00e4e40993701a4d40393300e4c40392b71c49d7a06b59419c0485f02616c0985701214cd004d0260fc0583d0260ec098390260dc058350260cca303124c0ac5a02700e07c4301b02805c038130135b007a7401e9528957ca20dc007a6c00f9f004d6c00e5e00697401a55003e7ca155f28437001a5b0039600365f0089700161d2820640225e00d9740161f004d6e01316404b4aa289bc07a6da1c99c07a6596495404a4f01291e8616f01a5b40396b00e5a68316701a5940396300e5860915501253c0394b01251c0394300e4adc51270361bc0586da041ac0886903619c05865a0018c0886101213c0484b01211c048432440ac0d82700e07c4101b03605c03813 14 16383 6 63 11 2047 22 4194303
def cc_30_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xda89ad23112d7aaac0d511ea20518ba2833932273424a7f94ff01e663c427022b4b14c71e6d24e049009201240210e420084010801d8e08cc0040000 0x9d6c03759009c7403719004d6902717409c560371540394900e5040d84903610404e790131b809c6d0271b009c660371940dc6401318809b75026dd009b66036d96be35daf4d7004b4e012d3404b4cae89340da4501e8f407a35acc534039490365140394101a4f40393901a4d4039310361340d8490361140d8410160f40a8390160d40a8310131a409c5f03717809c5d03697c07a5d03695c07a5501293c09a4703657c0695d00e56c0395903655c0695500e54c0395101253c0394b02651c0394300e4adce12703617c0585d03616c0885903615c0585503614c0885101213c0984b02611c048430360ac0d82700e07c0d81b03605c038130131b29e464012d3007a34ad81200d8440279e009d78aa11a2a9458012db29e358026d4009d6902717809c52aa0d6ab835601e9180394900e504079250361340d84501e8d009d69a9d16809b5ead8d680db56026d480b93d00e4e40b93500e4c40792502a0d409e79a995a809c6eae91a80dc6602718807b7504edd004b6e01edaab9366012d8807b5dadcd7007a4601e91007a3602e5340394902e5140394101a4f40393901a4d40393101e4940d84d0321240d8450321040583d01e0e80a839ad40e0078360160d40d83401e0c404c6ca5d19004b4c00ed2003b4400ed000393801a4d2af04803611009e780275e2a4468a9516004b6c00eda003b6400ed8297358026d4009d6902717809c52a90d6ab135600e5280694600e5140392a01a4980d84d0361140393801a4d009d69a8d16809b5eabcd680db56026d480ba3d02e8d40393900e4d40393100e4a80692600e0f40383902a0d4038310279e6a256a0271bab346a03719809c6201add415b74012db806b6aac8d9804b6201ad76b035c00ed3803b4d00ed300ba4d02e91406a3d01e8d40394a00e5240394801a5180394501a5100394101a4d80393500e4a8069260361340c8490361140c8410160f40683a02a0e6ae03801a0d8058350360d00683102317808c5d01e97407a5501a5740395901a55403951012174088590121540885102212408841026d7c0cb5702697c03a5b03295c03a5300e8ec0ca3701657c0895b02256805957036558089530224ec0593700e4bc0392e0224ac0592700e48c0392202217c0485e02216c0885a02215eac05602214c048520220ec0783a0220dc0783600e0bc0382e0220ac0682a02209c0682600e08c0382202207c0881e02207409d69a8516809b5f012d7abc35ba30d680db57aecd5809b53012d4809a5f92095eb423f01e8f40da3701e8d40995f00e56df815700e54ead13f01a4f40393b00e4e40d93701a4d40393300e4c40392b72c49c0985f48416c0d85702614c0d83f0160f40d83baac0e40d8370160d40d8332a00c49702b03609c0381f11c06c0d81700e04c13b74012db2a9364aa0d7004b54a9c0e00d834056dd004b6ca94d92a435c012d52a30380360d004d6902719404b5f012d7809b5d026d5c0db55012d4c04b52012d2c04b4a01297c09a5702693c09a47a988fc0da3701257c0395b02655c0395302653c0394b02651c03943a884fc0393b0364dc0393300e4adca12701217c0985b02615c0485302613c0984b02611c098430360fc0583d0360ec0d8370160d40d8332580ac0d82700e07c4601b03605c038130135a409c650271580dc5500e52403941a44124af041 15 32767 6 63 11 2047 22 4194303
def cc_30_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f871f02362444a821b0401fe2be857a8af501e02bc007608e031676ac03558aab01540aa80518ea30146028c05180914922023c2458866946798033 0x3f5a2df25001e572dd36001e9b00b96c00e58007e78b84dc2e036001e9b2de17c00e5c00b96c00e5800587cb701c003d6d01b5a406d6501b58404c6e012d240da690369840b96d02e5940586d0161a40586103f9f2d937002e9f00697c00e5c00ab6c00ed800ba6c01a5b003960036db1dd360b549b00586cb4c1800ed6c00f582d526001a5b003960b4cd800ba6c01a5b00396000f9f006e7800f9d003e70b5cdc2d6360b509f00ba6c01a5b0039600161f2d20700179f90a67d0239f005d7e4255f004d6e0171fae847db991f004c59016df805b79016dc80db71b94dc00db69036d8405a7e01e9f6e427c0169d405a72b889b6db2650165f80697db685f0039790165d40597200e5c403970b605b403969b44594039610161f80587d0161b80586d0161b005869b2818805861b141800594c0225000d8442c454008948016512c405c0161300586c0239f10857cb351f2cc37000e5c2cb07c0161b005d6e0171bac946d016db805b69016d880db61b20d8005a6e0169880596e00e5a40596200e584039600161bac706db181b2c4470016dc0059744645900d9540161f004e7e0135a6cf479b391c40cb7d032dd40ca7d00e9e40ca7500e9c40597db085e8089790225e2ca1760165d6c517448c56907156348538b014200e4b8039220161f80587d0161f00485eb0c138ac04201e0e80783600e0b80682a01a0980382242807ac201d02716c04c53012d7c0cb5702ad3c04a5f00e96c0ca5700e94c0aa4f00e90c03a3b0328dc0495f02256c0895a01655d0615601653c0a94e02250c089420224ec0593700e4bc0392e0224ac0592700e48c0392201217c0485e02213c0a84e02210c088420220ec0783a0220dc0783600e0bc0382e0220ac0682a02209c0682600e08c0382202207c0881e02207404d6e0131673c36ba30da739363cc8d8409b4b012d0f2b26f01e9b71a26701e99404a4f93091e3623fc4c5bc0696d00e5ac03969c0859c0696500e58c0396101253c0394b7f051c039437984fc0393300e4add0127bd41bc0586dba41ad1d069b4019c05865b0418ec006101213d2204b41411c048433440fcab0332600ac5b02700e07c4801b02c05c03813 15 32767 6 63 11 2047 22 4194303
def cc_30_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xb602d80b116c40a826a00a802a00a315fa57e01e457901d837115c4067299c063117c45d08ea33610d802f1c7520f383c00a141840018000 0x3b9f2ff370bf85f003970bf41c003e7c01b9e003e7400f9c00397801a5d2fb0680161900381003f9f2f9370be09f00387cbdc1c2ea67e0179f408e7c0135f804c690131640db79036dc40db69016d870027dbf09d405a6d01e996fa17d00e5e6f617500e5c40596d00e5a40696500e586f007a0161e6ee0780161d8058750161d00587101619805865490128058460160f80d83200e0780381202252005944bd01d28e05c016132f20742bc1400d8440239f005874b2c1911a05403611005866bbc196c6064bb41540d8460361140d83e0360c80381e00e04aed17c0225c00d8544640728e478016de00d87c0221c0059740161f004e7e0135a6f3479bc51c40cb7d032dd40ca7d00e9e40ca7500e9c6f017e0165f6ee17c0165d6c21720225c4089700161d8058750161d2ec0654601900d8560361540d854bac138ad04201e0e80783600e0b80682a01a09803822ba807ac201d01359004c680161f2c90700135bae7455036da40db610161b80586db3418804d6e0131640db69036d940db61b8c9b6e0265b645b403969b58594039610161b80586d0161b005869b3018805861b2018007d6901f59407d610131b804b490369a40da6102e5b40396902e594039610161b4058690161840ee7cb8cdc007a7c02e5f00397002adb007a6c02e5b003960036db22d360b7c5b0039600161b2dd060 14 16383 6 63 11 2047 22 4194303
def cc_30_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x880b0f061e040cc6cd4d60da22b440660acb05883a7e54d88941d1e29ed43d807320e601b4636806d00be7148d241446088c00cd3025e04000020000 0x7b7cbf45f008978b705d00587c01e8d004d6e0131671d369c70d8407a6e01e9b00b96d00e5a40b96500e58407925bf41b407d7e9355f004d6e01f1fb2a47dca51f004c5901edf807b7901edcb28371c9cdc325369c8cd8407a7e01e9b807a6c01e5f80697dc805f00397901a5d40797200e5c40397002e5b40396902e5940396101e4940787e0161f71f07c01e1e40587501e1cb1e071c6c1c2fc06d0321a6db06503218415b7401a4f003930c5d1e003b7800e5000393801a4d31747000edc009b6400ed700db5400f582fb17c0225c00387c00e1e00587400e1c31506400f9f803e7d00f9f004d7e00f1a404c59c64de718371c58da406b6102e9f40ba7501a9b407a6500e5e80397900e5e00697600e5d40697400e5c40696600e5940394a01a5180693e00e4cafa07d0321e6d80750321c40586dc501a40586501a1840681900e04403d640131a00697c00e5c004d6e00f1540696e00e5b40396200e4a806926a591e003c7000ede00697c00e5c004d6e01316403b6900ed9403b6102e9b40ba6501a5b80396d01a5b00396900e5880396100e5800392a01a49af906d0321a6d70650321870e67ca591c003b70c289f00393801a4d00d87cc141c30c67c00f1c015b7cc249f00d87cc101c003d6900f59403d610131b804b49c289a70926100e5b40396900e586f806d0321a6d406503218403d6e0175a803d6600f58804c5e012d240da590369440b95d02e5540385d00e1640385101a9f003a70bdc5f008978b485d0039700161f00387800e1d00387000e4e0069340135b804c59c14da70436102e9b40ba6501a5b80396d01a5b00396900e5880396100e5800392a01a49af706d00e1a40386500e18403e7e00f9f403e7c01b5f9fd57c0135b806c7ec491f71147c01316406b7e01ade406b72c40dc70f370c34da70b36101a9f807a7dc209f006a7501a9c80ba6d02e9940697e00e5f40696e00e5b40696c00e5a40396200e5840396000e4a80692601a1f80587dc1c1f0068790161d406872c181c703070bd81b40c869b441940c86101f9e007a74c041a005864 15 32767 6 63 11 2047 22 4194303
def cc_30_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4d3804c17ef83bb0e79d9c0a6c197124858d162055dad6c25909640560d5805210d5d3308b852c087cd1f00607180048612004800924009 0x1359404c65026da404b5b012d4c04b4b026d2404b43012d0404a5f01295c04a4f01293404a4701e91409a3f01257c0395b01255c0395301253c0494d00e52c0394901251c0694500e50c039410264fc0393300e4add712701217c0485b01215c0485301213c0484d01212f3f04901211c0584501210c048410260fc0983327c0ac5e02700e07c4f01b03805c03813a451c0089780365d00587c0139f804e7c0135a73b472a811c009b65026d9009b56036d540db54cecd373127dc949d407a3d01e8d71917d00e5e70d17500e5c40693d00e4e40693500e4c40d87dbcc1e40d875b3c1c40583dcf40e4058352b40c404e7c0271900dc540365f0089700161d004e7e0139f004d69ced1eaa047802716b3b34dcc09f72327501e8f407a35c605f403979c2c5d40397100e5040693d00e4e40693500e4c40d87dbc41e40d875b381c4b40410160f73a0390160d4ac031cbcd7007a4401e8f31735c00ed300394801a51003c5000ed300395001a4f0039302cc5400d94c022500af050016110089480365100486cb101700584c0135a409c5aa80d3404a5f02695f3823f01e8f73723701e8d40495f00e56c0995700e54c03941cd84fc0693d00e4ec03939cd44dc0693500e4cc0393100e4add512701217c0985b02615c048532c81040d83f0160f73403b0220e40d8370160d7330330220c49d02b03609c0381f13406c0d81700e04c13b7401e8f32f47801e8d32f470026d900db54c045f0089700161d32d0640135f804c59cc4de730371cb8da407b6101e9d807a7401e99807a4601e8f80b97d00e5e40b97500e5c40696d00e5a40696500e58403929c001f40c879b881d40c8710161b72c0690161940786101e0a404c6801e9f004d6e01e9b80396900e58407925a751e007a7c0135b804c5901e9b807a6c02e5b40396902e5940396101e496ff06d0321a6e10650321872667ca751c007a34c885f0039700361f31d070c919f013b7cc845f0039700361f31c07000f5a804c5e012d2722259c84946fe05d032166de05503214405d6a01317804b490369640da5102e1740385902e15403851 14 16383 6 63 11 2047 22 4194303
def cc_30_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x2f 0x4c5b4c534b5f4b579b4f4a5f3a5b4a573a539a4f3a433a3bca37495f495e495749534952594f8943893b5937392f892b5927392348574856884f984e88438842883b783a88377836382f382e882b682a8827682638233822481f481e481d 6 63 6 63 11 2047 16 65535
def cur_30 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_30_26 (Nat.sub p 832)) (cc_30_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_30_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_30_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_30_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_30_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_30_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_30_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_30_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_30_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_30_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_30_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_30_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_30_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_30_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_30_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_30_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_30_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_30_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_30_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_30_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_30_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_30_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_30_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_30_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_30_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_30_0 p) (Nat.blt p 32)
def f_30 : Nat → Nat × Nat := unpackForestF 0xcfc2480316f3d0736036bce9a6e740e6c06c799a3fccd1be664ff3326f9983bccc19d80d872c6f396371cbe38658da72d0c996069b0137e371f71b8f98db71c6db864d9f31b6d39267cc6db0e42967214a38d97cc6c3e6361c71c6d38e361c6c3858099f146f38a371c5e38628da7150c98a069b00b7e071f7038f981b71c0db861d9f3036d38667cc0db0e129a7094c381a7cc0c3e6061c7046d382361c0c3858059f010d17b27dbf5b85fa5f2fd0e17b275bec345ec5f6f76e17ba7cbdc385ec5d6c00df7a074baa3cde41d2ea8e37517ebbc32dd45f2ed2f975065ba8275d407ac00d768c7db9e2ada31f2d16e168a7cb8db85a29b6dc6e16e360b7d285b85f2dd6c16e070b4532da25f2d96e16896db49b85a4d82d54c16927cb4db05a41c2d12cb60067b0a3cd851c6cb8f965b70b2c3e5845dac68db63360b1836d8c1b2c22e962470b0827584076c00c7600610062bd7ad76bd6b955b5baadab56b1aab56cd5c356ad5ae56cd6ab507155a3faba3555cd9ab16ad5735cabdad55c0e2ab27f56056aac1c802d6ea76c953b5ca9c1c5448fea36c951b5ca8c1c5444fe8c8d546b4da6dba536d929b6b94d934a6c1c51a8fe8d46f4a374a51b2528d72944694a038a349fd1a4de918b94683ba383a51c1728d0674636a005a5d009be88af944370a0133d005be84af942370a00b3d04192800d7400639e9b34fc19a7a0733e0579e81c4f40d0016873c0349c1adcea0ea7506d383599cdaa4e0d4e700bf3805795236cdcd72636b73667898dabcc95a6642bd321529982e4cc142640bd3205298dab4a8d865f6ab3004497da6cbcdc2546972e45595e384aedf2576c92c36095c1a4a8d0e550ad2a0610052bca119a510cd2804900527c775aa4dad11dc679273c494dd2496c31db6b905b5c82daa416cf2256e905b34820fe4106f1db518f2b3c7b1b63d8cb1e0668ec2880291e376fd1c57c8ddbb45559e2a6cd1a56a8a9ab4641f22bacf1846d8ac334595aa2d6c1165668ac2b4540e40147f14034881adc4a0ea2506d1035988daa440d4e200bf1005781236c3cd72136b70e67884dabc295a6144bd0a252858ae42c542140bd0a05284dab408d860f6ab0804483da6c1cdc2046970645581e3840edf2076c90436081c1a408d0e050ad02061004abc0119a010cd00049004a7bd75a9fdad0f5c677e73c3f4dd1f96c2f5b6b7c5b5be2da9f16cefa56e7c5b33e20fdf106ef5b517b2b3bdb1b5ed8caf60667ac2880251de76fcf457c79dbb3b559dda6ccf256a769ab3c41f1dbacef046d76c333b95a9dd6c0ee56676c2b3b40e40127eec3585f2b5bacd21d18e2e8b7a745b93a4939d16e0be56773db0399199cd4e8e63425f235b915e9c9690e447a5f22db8cdc1c28ece2266709a43841117c8a6dec5b6f92437c111bd8a6be36a6a2b3b75191a88d6d426b6dd273509a9a84ced8d6e6c62ab62d85b16b2d42666a127b5ada9ad6ccd424e6ad3235090da805ed40275f1ad3491c1a44f8d2270626b3b13169894d6cfc5a67d2b3129a9894ceccd6e66636b3315599694c4a6665d2e31296d934d4c9a6664d26b12969918b0c4a57632b53195998c8ccc645e6252b3120bd8904ebe34261c2a2fb5ad850f8bed6760a36b051557d0ccbf56a5fdb02fd5997d0acbe03100493aed16d768a6bb0565de2d2ec138010b6b635b5b1acad8d4d718a8b625f5b12badd1516c2beb61574d236a68d85698b4b357c59da6accdc134696b2452582be2c11c1606f8b00384d1a1abb1f15d0909a24f56da4aa95c1548faaa371556382aadf1556e0aa3514d123aa55f53447ea7c7c53c2426853d4d692a357051a3ea8cdc5478e0a3b7c51db828cd453428ea257d4d09fa84da135afa9ac714f92b27c939356e09d57c4e93e2749c1356b49b4704d93e26c9c1356849a1270042ba4d199308f89807049933a5b1f12d0e09316749ebb24ede9284d49426649dac24c49c0109e9197e48cb921d59d0e8d68716a47c36a1c5990e0d48e56543833a321b9190c489c5544db5a26d8d136c28a46244daca1c1991169a87b6a43c3321c138010966e56a42c3220d5e906ad0845684183920c1c0dc8ce6e35140ab82051f4dc4ce7e67a3fe301f95e8fd0cc7e060371239f40e0dc47e7bd703de3e9b859cf1cf47a4603c6bd1e4198f10c06e1473bc1c1b84fcdecf46f4613af3c1bcde8e64d474360399331cc938de6c06f35a386301c29b0e14c06f34237c331bc0c0dc24e6e06a004239ae198d70986c06635c0f00210cd26fc6a57c349bb1a41c8b6ace5b45a33da516cd98cdad45b35631ebe994d58c78e06437031e2d16c99cc5cf45b2572febe984d58bf8e0603702fe2d16c59cbdcf45b1572e6b5172de8b96d45b1272de2d16c1a80107e564722cca51591c0b18e0561722ba3815c190ac0f45607228ab39445a8a22cc5106a29e36944198a42cc520662882d1441580106650054182b593c110998e24c87e26db49321f0990ec30567182359295e8950884a47a1822d9241f08f8ec4836a23c220c114c602d444b4b229be1140d08968630166215a590cdd085686300661c2b5904d2470ad4385671fab70fcd8470acc3e5681c2338f59e0706d63835b1c1a98eada8756cc383511c0350e49b071482380661802b0db1c06d6e030d671862d0d3168696ac30b6a195b50cad986569a30b5a189a50c4928610cc3004e004158a55ac5c6f42e37214ab38a516c528a62936a156b38ad154554cc2935a149a10a41a80104e28054042b589c110498e22487e12db48921f0490ec08567042358895e8450882247a0422d8841f03f8ec2036a0fc2202114c102d41cb4b0e9be0740d039686081660d5a586cdd03568608066082b5864d2420ad4105670bab705cd8420acc16568082338559e0206d61035b081a984ada8256cc10351080350449b021482100660402b03b1c01d6e008d670462d033168196ac08b6a055b502ad981569a08b5a049a5024928110cc0804e0040d8055ac0c4f40627200ab380516c028a60126a016b380d154052cc0125a009210041a80102e0003f 10 11
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 fullMask g_30 ep_30 832 bds_30 (dagTraceF fullMask rootStock 10 f_30) (cur_30 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_22 : treeBlockF 704 736 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_23 : treeBlockF 736 768 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_24 : treeBlockF 768 800 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30_25 : treeBlockF 800 832 (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) = true := by decide +kernel
theorem nj_30_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_30_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_30_1 h1 h2)
theorem nj_30_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_1 (fun _ h1 h2 => treeBlockF_at nb_30_2 h1 h2)
theorem nj_30_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_2 (fun _ h1 h2 => treeBlockF_at nb_30_3 h1 h2)
theorem nj_30_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_3 (fun _ h1 h2 => treeBlockF_at nb_30_4 h1 h2)
theorem nj_30_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_4 (fun _ h1 h2 => treeBlockF_at nb_30_5 h1 h2)
theorem nj_30_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_5 (fun _ h1 h2 => treeBlockF_at nb_30_6 h1 h2)
theorem nj_30_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_6 (fun _ h1 h2 => treeBlockF_at nb_30_7 h1 h2)
theorem nj_30_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_7 (fun _ h1 h2 => treeBlockF_at nb_30_8 h1 h2)
theorem nj_30_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_8 (fun _ h1 h2 => treeBlockF_at nb_30_9 h1 h2)
theorem nj_30_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_9 (fun _ h1 h2 => treeBlockF_at nb_30_10 h1 h2)
theorem nj_30_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_10 (fun _ h1 h2 => treeBlockF_at nb_30_11 h1 h2)
theorem nj_30_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_11 (fun _ h1 h2 => treeBlockF_at nb_30_12 h1 h2)
theorem nj_30_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_12 (fun _ h1 h2 => treeBlockF_at nb_30_13 h1 h2)
theorem nj_30_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_13 (fun _ h1 h2 => treeBlockF_at nb_30_14 h1 h2)
theorem nj_30_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_14 (fun _ h1 h2 => treeBlockF_at nb_30_15 h1 h2)
theorem nj_30_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_15 (fun _ h1 h2 => treeBlockF_at nb_30_16 h1 h2)
theorem nj_30_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_16 (fun _ h1 h2 => treeBlockF_at nb_30_17 h1 h2)
theorem nj_30_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_17 (fun _ h1 h2 => treeBlockF_at nb_30_18 h1 h2)
theorem nj_30_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_18 (fun _ h1 h2 => treeBlockF_at nb_30_19 h1 h2)
theorem nj_30_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_19 (fun _ h1 h2 => treeBlockF_at nb_30_20 h1 h2)
theorem nj_30_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_20 (fun _ h1 h2 => treeBlockF_at nb_30_21 h1 h2)
theorem nj_30_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_21 (fun _ h1 h2 => treeBlockF_at nb_30_22 h1 h2)
theorem nj_30_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_22 (fun _ h1 h2 => treeBlockF_at nb_30_23 h1 h2)
theorem nj_30_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_23 (fun _ h1 h2 => treeBlockF_at nb_30_24 h1 h2)
theorem nj_30_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := block_join nj_30_24 (fun _ h1 h2 => treeBlockF_at nb_30_25 h1 h2)
theorem nc_30 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 fullMask g_30 ep_30 bds_30 832 (dagTraceF fullMask rootStock 10 f_30) cur_30) i = true := nj_30_25
theorem lb_30 : LowerBin fullMask rootStock g_30 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def wg : List Gate := [⟨GateOp.or, [3, 4]⟩, ⟨GateOp.and, [6, 0]⟩, ⟨GateOp.and, [4, 3]⟩, ⟨GateOp.or, [8, 5]⟩, ⟨GateOp.and, [0, 9]⟩, ⟨GateOp.and, [0, 1]⟩, ⟨GateOp.or, [11, 8]⟩, ⟨GateOp.or, [10, 1]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [12, 14]⟩, ⟨GateOp.or, [2, 15]⟩, ⟨GateOp.and, [16, 13]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4008241384 * 2 ^ 32 + 3939027136) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4008241384 * 2 ^ 32 + 3939027136)) (12 - 1) := by
  rw [show canon fullMask (4008241384 * 2 ^ 32 + 3939027136) = g_30 by decide]
  exact lb_30

end PEqualNP.Outside.L_meta_88207

theorem PEqualNP.Outside.L_meta_88207 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241384 * 2 ^ 32 + 3939027136) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241384 * 2 ^ 32 + 3939027136) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_88207.table2_from_lowerBin (4008241384 * 2 ^ 32 + 3939027136) 12 PEqualNP.Outside.L_meta_88207.root_lb PEqualNP.Outside.L_meta_88207.wg 17 rfl PEqualNP.Outside.L_meta_88207.wfits PEqualNP.Outside.L_meta_88207.weval
