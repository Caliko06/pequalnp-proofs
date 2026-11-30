import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88067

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

def m_1 : Nat := 0x4444000044440000
def s_1 : List Nat := [0x404000004040000, 0x44000000440000, 0x44440000]
def g_1 : Nat := 0x4000004440000
def ep_1 : Nat := 0x440000000000000000000000004000000400000000400000400000000000000000000000000000000000000
theorem epk_1 : ep_1 = edgePack 0x4444000044440000 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0x4444000044440000 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0x22222222
def s_2 : List Nat := [0x2020202, 0x220022, 0x2222]
def g_2 : Nat := 0x20222
def ep_2 : Nat := 0x2200000000000020020000000000002020000000000000000000000000000000000
theorem epk_2 : ep_2 = edgePack 0x22222222 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0x22222222 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xc0c0c0c0
def s_3 : List Nat := [0x40404040, 0xc000c0, 0xc0c0]
def g_3 : Nat := 0x4040c0
def ep_3 : Nat := 0x40800000000000400080000000000000000000000000000000000000000000404000
theorem epk_3 : ep_3 = edgePack 0xc0c0c0c0 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xc0c0c0c0 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xf000f0000000000
def s_4 : List Nat := [0x500050000000000, 0x300030000000000, 0xf0000000000]
def g_4 : Nat := 0x100070000000000
def ep_4 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040000000000
theorem epk_4 : ep_4 = edgePack 0xf000f0000000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xf000f0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xcccc0000
def s_5 : List Nat := [0x44440000, 0xc0c0000, 0xcc0000]
def g_5 : Nat := 0x44c0000
def ep_5 : Nat := 0x480000000000000408000000000000000000000000000004400000
theorem epk_5 : ep_5 = edgePack 0xcccc0000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xcccc0000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0xff0000000000
def s_6 : List Nat := [0x550000000000, 0x330000000000, 0xf0000000000]
def g_6 : Nat := 0x170000000000
def ep_6 : Nat := 0x6000000000000001200000000000000140000000000
theorem epk_6 : ep_6 = edgePack 0xff0000000000 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xff0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0x2222222222222222
def s_7 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_7 : Nat := 0x2020200020222
def ep_7 : Nat := 0x2000000200000002200002000000020020000202020002020000000000000000000000000000000000
theorem epk_7 : ep_7 = edgePack 0x2222222222222222 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_7 : ∀ b ∈ bds_7, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_7 : Nat → List (Nat × Nat) := fun _ => []
def f_7 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 0 bds_7 (dagTraceF m_7 s_7 4 f_7) (cur_7 0) s_7 4 = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_7 g_7 ep_7 bds_7 0 (dagTraceF m_7 s_7 4 f_7) cur_7 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_7 : LowerBin m_7 s_7 g_7 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0x4444444444444444
def s_8 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_8 : Nat := 0x4040404444444
def ep_8 : Nat := 0x440404000000400000040000004000000400000000404040400000000000000000000000000000000000000
theorem epk_8 : ep_8 = edgePack 0x4444444444444444 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_1
theorem sub_8 : ∀ b ∈ bds_8, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := fun _ => []
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xc0c0c0c0c0c0c0c0
def s_9 : List Nat := [0x4040404040404040, 0xc000c000c000c0, 0xc0c00000c0c0, 0xc0c0c0c0]
def g_9 : Nat := 0x4040c0
def ep_9 : Nat := 0x4040c000000000000040800000000000400080000000000000000000000000000000000000000000404000
theorem epk_9 : ep_9 = edgePack 0xc0c0c0c0c0c0c0c0 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_9 : ∀ b ∈ bds_9, 0xc0c0c0c0c0c0c0c0 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := fun _ => []
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0x5500550055005500
def s_10 : List Nat := [0x1100110011001100, 0x500050005000500, 0x550000005500, 0x55005500]
def g_10 : Nat := 0x1100150015005500
def ep_10 : Nat := 0x400400000000400000040000000000000000000000004000400000011001000100000000000000000000000
theorem epk_10 : ep_10 = edgePack 0x5500550055005500 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_10 : ∀ b ∈ bds_10, 0x5500550055005500 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xcc00cc00cc00cc00
def s_11 : List Nat := [0x4400440044004400, 0xc000c000c000c00, 0xcc000000cc00, 0xcc00cc00]
def g_11 : Nat := 0x40004004400
def ep_11 : Nat := 0x400400000000400000040000000000000000000000004000400000000000000000000000000040004004400
theorem epk_11 : ep_11 = edgePack 0xcc00cc00cc00cc00 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_11 : ∀ b ∈ bds_11, 0xcc00cc00cc00cc00 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := fun _ => []
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xf000f000f000f00
def s_12 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_12 : Nat := 0x100070005000700
def ep_12 : Nat := 0x400000000000600000002000000000000000000000000000000000001000200000002000100040005000400
theorem epk_12 : ep_12 = edgePack 0xf000f000f000f00 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_12 : ∀ b ∈ bds_12, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0x5555000055550000
def s_13 : List Nat := [0x1111000011110000, 0x505000005050000, 0x55000000550000, 0x55550000]
def g_13 : Nat := 0x1115000015550000
def ep_13 : Nat := 0x440000000000000000000000004000000400000000400000400000011100000100000000000000000000000
theorem epk_13 : ep_13 = edgePack 0x5555000055550000 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_13 : ∀ b ∈ bds_13, 0x5555000055550000 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xcccc0000cccc0000
def s_14 : List Nat := [0x4444000044440000, 0xc0c00000c0c0000, 0xcc000000cc0000, 0xcccc0000]
def g_14 : Nat := 0xc0000044c0000
def ep_14 : Nat := 0x44000000000000000000000000c000000480000000c00000408000000000000000000000000000004400000
theorem epk_14 : ep_14 = edgePack 0xcccc0000cccc0000 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_5, s_5, 4, g_5)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_5
theorem sub_14 : ∀ b ∈ bds_14, 0xcccc0000cccc0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xff000000ff00
def s_15 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_15 : Nat := 0x170000005700
def ep_15 : Nat := 0x400000000000000000000000000000000000000006000000020000001200000002000000140000005400
theorem epk_15 : ep_15 = edgePack 0xff000000ff00 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_15 : ∀ b ∈ bds_15, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_16 : Nat := 0xa02aa
def ep_16 : Nat := 0x2a000000000000a00a800000000000a020000000000000002000000000000000000
theorem epk_16 : ep_16 = edgePack 0xaaaaaaaa g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_16 : ∀ b ∈ bds_16, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0x33333333
def s_17 : List Nat := [0x11111111, 0x3030303, 0x330033, 0x3333]
def g_17 : Nat := 0x11131333
def ep_17 : Nat := 0x2200000000000020020000000000002020000000000000000000000000011101000
theorem epk_17 : ep_17 = edgePack 0x33333333 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_17 : ∀ b ∈ bds_17, 0x33333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xcccccccc
def s_18 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_18 : Nat := 0x44c44cc
def ep_18 : Nat := 0x40800000000000480088000000000408000000000000000000000000000004404400
theorem epk_18 : ep_18 = edgePack 0xcccccccc g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_5, s_5, 4, g_5)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
  · exact lb_5
theorem sub_18 : ∀ b ∈ bds_18, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xf0f0f0f0
def s_19 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_19 : Nat := 0x105050f0
def ep_19 : Nat := 0x40a000000000004000a0000000000000000000000000100000000000000010505000
theorem epk_19 : ep_19 = edgePack 0xf0f0f0f0 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_19 : ∀ b ∈ bds_19, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := fun _ => []
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xf0f0f0f00000000
def s_20 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_20 : Nat := 0x10f070f00000000
def ep_20 : Nat := 0x60000000000000e000800000000000000000000000001000200000000000100040000000000
theorem epk_20 : ep_20 = edgePack 0xf0f0f0f00000000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_20 : ∀ b ∈ bds_20, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xff00ff00
def s_21 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_21 : Nat := 0x15005700
def ep_21 : Nat := 0x42000000000000000000000000000400020000000000100002000000000015005400
theorem epk_21 : ep_21 = edgePack 0xff00ff00 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_21 : KnownBin bds_21 := by intro b hb; simp [bds_21] at hb
theorem sub_21 : ∀ b ∈ bds_21, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp [bds_21] at hb
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_21] at hb
def cc_21_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_21_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_21_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_21 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_21_2 (Nat.sub p 64)) (cc_21_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_21_0 p) (Nat.blt p 32)
def f_21 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 64 bds_21 (dagTraceF m_21 s_21 5 f_21) (cur_21 0) s_21 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_0 : treeBlockF 0 32 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 64 (dagTraceF m_21 s_21 5 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_1 : treeBlockF 32 64 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 64 (dagTraceF m_21 s_21 5 f_21) cur_21) = true := by decide +kernel
theorem nj_21_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 64 (dagTraceF m_21 s_21 5 f_21) cur_21) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_21_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_21_1 h1 h2)
theorem nc_21 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 64 (dagTraceF m_21 s_21 5 f_21) cur_21) i = true := nj_21_1
theorem lb_21 : LowerBin m_21 s_21 g_21 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xff00ff0000000000
def s_22 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_22 : Nat := 0x1100170000000000
def ep_22 : Nat := 0x600000000000000000000000000000006000000000011001200000000001100140000000000
theorem epk_22 : ep_22 = edgePack 0xff00ff0000000000 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_6, s_6, 4, g_6)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_4
  · exact lb_6
theorem sub_22 : ∀ b ∈ bds_22, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xffff0000
def s_23 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_23 : Nat := 0x155f0000
def ep_23 : Nat := 0x4a000000000000040a000000000000100000000000000015500000
theorem epk_23 : ep_23 = edgePack 0xffff0000 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_23 : ∀ b ∈ bds_23, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := fun _ => []
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xffff00000000
def s_24 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_24 : Nat := 0x171f00000000
def ep_24 : Nat := 0x8000000000000060e0000000000001210000000000000141000000000
theorem epk_24 : ep_24 = edgePack 0xffff00000000 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_24 : ∀ b ∈ bds_24, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := fun _ => []
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 4 f_24) (cur_24 0) s_24 4 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 4 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0x5555555555555555
def s_25 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_25 : Nat := 0x1115151515555555
def ep_25 : Nat := 0x440404000000400000040000004000000400000000404040400000011101010100000000000000000000000
theorem epk_25 : ep_25 = edgePack 0x5555555555555555 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_10, s_10, 5, g_10), (m_13, s_13, 5, g_13)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_8
  · exact lb_10
  · exact lb_13
theorem sub_25 : ∀ b ∈ bds_25, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := fun _ => []
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 5 f_25) (cur_25 0) s_25 5 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 5 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xaaaaaaaaaaaaaaaa
def s_26 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_26 : Nat := 0xa020a000a02aa
def ep_26 : Nat := 0xa000000200000002a0000a0008000a00a8000a020a000a020000000200000002000000000000000000
theorem epk_26 : ep_26 = edgePack 0xaaaaaaaaaaaaaaaa g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 5, g_7), (m_16, s_16, 5, g_16), (m_2, s_2, 4, g_2)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_7
  · exact lb_16
  · exact lb_2
theorem sub_26 : ∀ b ∈ bds_26, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := fun _ => []
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 5 f_26) (cur_26 0) s_26 5 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 5 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0x3333333333333333
def s_27 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_27 : Nat := 0x1113131311131333
def ep_27 : Nat := 0x2000000200000002200002000000020020000202020002020000000000000000001110101011101000
theorem epk_27 : ep_27 = edgePack 0x3333333333333333 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 5, g_7), (m_17, s_17, 5, g_17), (m_2, s_2, 4, g_2)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_7
  · exact lb_17
  · exact lb_2
theorem sub_27 : ∀ b ∈ bds_27, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := fun _ => []
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 5 f_27) (cur_27 0) s_27 5 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 5 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xcccccccccccccccc
def s_28 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_28 : Nat := 0xc040c044c44cc
def ep_28 : Nat := 0x44040c00000040000004080000c000800480088000c040c0408000000000000000000000000040004404400
theorem epk_28 : ep_28 = edgePack 0xcccccccccccccccc g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_9, s_9, 5, g_9), (m_11, s_11, 5, g_11), (m_14, s_14, 5, g_14), (m_18, s_18, 5, g_18), (m_3, s_3, 4, g_3), (m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_5, s_5, 4, g_5)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_8
  · exact lb_9
  · exact lb_11
  · exact lb_14
  · exact lb_18
  · exact lb_3
  · exact lb_0
  · exact lb_1
  · exact lb_5
theorem sub_28 : ∀ b ∈ bds_28, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8bb80a4aa408318208208207c37c060e41028c033001 0x6a5d6a4d6a45794d394979453941484d5849484558416c5e6c52c14d394951453941484d5849484558417c5e7c523b4ea24d5245795e39523939392a4126484d5849484558414835381d48157450484c60406b5e6b52834a53463a3e394a41463929483d883948358831881938116b5d3a51495d594a4946392e3922485d584a5846683a6836382e782a78263822594a49464935685e6852584a58464835382e882a88263822d34f6a4fb237794f3943393b9137392b3127484f2043583b4837102b4827381f881b48173813001f 12 4095 5 31 11 2047 16 65535
def f_28 : Nat → Nat × Nat := unpackForestF 0x5a7e14d146f493449ba34a68a0c1011a32146124e210c415801f 4 11
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 14 bds_28 (dagTraceF m_28 s_28 7 f_28) (cur_28 0) s_28 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28 : treeBlockF 0 14 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 14 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 14 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 14 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := fun _ h1 h2 => treeBlockF_at nb_28 h1 h2
theorem lb_28 : LowerBin m_28 s_28 g_28 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xf0f0f0f0f0f0f0f
def s_29 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_29 : Nat := 0x10f070f050f070f
def ep_29 : Nat := 0x40000000000060000000200000e0008000a0008000000000000000001000200000002000100040005000400
theorem epk_29 : ep_29 = edgePack 0xf0f0f0f0f0f0f0f g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_20, s_20, 5, g_20), (m_4, s_4, 4, g_4)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_12
  · exact lb_20
  · exact lb_4
theorem sub_29 : ∀ b ∈ bds_29, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := fun _ => []
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 5 f_29) (cur_29 0) s_29 5 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 5 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xf0f0f0f0f0f0f0f0
def s_30 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_30 : Nat := 0x10101010105050f0
def ep_30 : Nat := 0x4040e000000000000040a000000000004000a0000000000000000010101010100000001010101010505000
theorem epk_30 : ep_30 = edgePack 0xf0f0f0f0f0f0f0f0 g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_19, s_19, 5, g_19), (m_3, s_3, 4, g_3)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_9
  · exact lb_19
  · exact lb_3
theorem sub_30 : ∀ b ∈ bds_30, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_30_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c2218822088220791e0781d16c9b06c1a1681a0681a059160581514c9304c121409003c4e107401 0x3c911c6b8d95c68a8321416020b92854922451106b87a5c39281a140a040593c249a06480224028300c10048d2069cfa4f7525b091d4486994f44a59851c8286392f18958849c1246001f 10 1023 4 15 10 1023 17 131071
def cc_30_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_30 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_30_1 (Nat.sub p 32)) (cc_30_0 p) (Nat.blt p 32)
def f_30 : Nat → Nat × Nat := unpackForestF 0x74e0c9fe910325e75ccab995432280647aa516042a9206430a9f25102a5b75c6cb8d941a2805474a78a08129a05430a5e14aca180527184028d0291801f 5 10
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

def m_31 : Nat := 0xff00ff00ff00ff00
def s_31 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_31 : Nat := 0x1100170015005700
def ep_31 : Nat := 0x400400000000600000042000000000000000000000006000400020011001200100002001100140015005400
theorem epk_31 : ep_31 = edgePack 0xff00ff00ff00ff00 g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_21, s_21, 6, g_21), (m_11, s_11, 5, g_11), (m_12, s_12, 5, g_12), (m_15, s_15, 5, g_15), (m_10, s_10, 5, g_10), (m_0, s_0, 4, g_0), (m_22, s_22, 5, g_22), (m_4, s_4, 4, g_4)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_21
  · exact lb_11
  · exact lb_12
  · exact lb_15
  · exact lb_10
  · exact lb_0
  · exact lb_22
  · exact lb_4
theorem sub_31 : ∀ b ∈ bds_31, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x2280feb7f039b1cc0c706302ab94c4a415202901442a204f1270534277224b885005e001 0x96b45a4a2d23128f58262392da0948e494c24248522c251717896b45a5e252d12958b4a4b1311c96c84a4724a51212c290e97494b43a561d2a8e8f94464395e1cae96528b28d013e30990e4b8925a48522c251717894b43a561d228e8f92464595e24ad12558b2a43945709f144c8b0a43a341c9a0e8d0d0807144340c1a060d090c35259a50e97944a4924a1d230e8f502bc495a24ab18548a29441461c9e9e148f094781a340c12d3c968e4a4b2521968ec729e494b1ca39250cb27639371c979e48cb076583a2c1b960d8d05e6823340f8e06c702e681325259690c729e494b1ca39650c725e79232c2796138909648472c2196108d05e6823340f8e06c702e68132da792d1c94973243891d8e53c9296394778a1b44ec726e392f1891881082074001f 13 8191 5 31 11 2047 17 131071
def f_31 : Nat → Nat × Nat := unpackForestF 0x51290c8724a431dc13e0a86e4f829d935226944948925115e3a8845488a511460a46110821d001f 5 10
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 21 bds_31 (dagTraceF m_31 s_31 7 f_31) (cur_31 0) s_31 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31 : treeBlockF 0 21 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 21 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 21 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 21 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := fun _ h1 h2 => treeBlockF_at nb_31 h1 h2
theorem lb_31 : LowerBin m_31 s_31 g_31 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xffff0000ffff
def s_32 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_32 : Nat := 0x171f000057ff
def ep_32 : Nat := 0x40e0000000000000000000000008000000a80000060e0000020000001210000002000000141000005400
theorem epk_32 : ep_32 = edgePack 0xffff0000ffff g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 5, g_15), (m_24, s_24, 5, g_24), (m_6, s_6, 4, g_6)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_15
  · exact lb_24
  · exact lb_6
theorem sub_32 : ∀ b ∈ bds_32, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := fun _ => []
def f_32 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 0 bds_32 (dagTraceF m_32 s_32 5 f_32) (cur_32 0) s_32 5 = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_32 g_32 ep_32 bds_32 0 (dagTraceF m_32 s_32 5 f_32) cur_32 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_32 : LowerBin m_32 s_32 g_32 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xffff0000ffff0000
def s_33 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_33 : Nat := 0x111f0000155f0000
def ep_33 : Nat := 0x44000000000000000000000000e0000004a0000000e0000040a000011100000100000001110000015500000
theorem epk_33 : ep_33 = edgePack 0xffff0000ffff0000 g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 5, g_13), (m_14, s_14, 5, g_14), (m_23, s_23, 5, g_23)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_13
  · exact lb_14
  · exact lb_23
theorem sub_33 : ∀ b ∈ bds_33, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := fun _ => []
def f_33 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 0 bds_33 (dagTraceF m_33 s_33 5 f_33) (cur_33 0) s_33 5 = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_33 g_33 ep_33 bds_33 0 (dagTraceF m_33 s_33 5 f_33) cur_33 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_33 : LowerBin m_33 s_33 g_33 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0xffffffff
def s_34 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_34 : Nat := 0x155f57ff
def ep_34 : Nat := 0x42a000000000004a00a800000000040a020000000000100002000000000015505400
theorem epk_34 : ep_34 = edgePack 0xffffffff g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_21, s_21, 6, g_21), (m_19, s_19, 5, g_19), (m_18, s_18, 5, g_18), (m_17, s_17, 5, g_17), (m_16, s_16, 5, g_16), (m_23, s_23, 5, g_23), (m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3), (m_5, s_5, 4, g_5)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_21
  · exact lb_19
  · exact lb_18
  · exact lb_17
  · exact lb_16
  · exact lb_23
  · exact lb_2
  · exact lb_3
  · exact lb_5
theorem sub_34 : ∀ b ∈ bds_34, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xf41837003b3740e81b132264072c16801 0x6b5e3b5d3b5c3b557b524a5e4a4e3a36a05d58594055585130255c5e4c5d6b5e3b5d3b5c3b558b52825d4255485e485d484e584948424841383a3836582a20263b5c515c4a5058504b5e635a43564b523b4a3b4632565a3e585a205658293b4f3b474a4f92473a37484f584b70474843383b3837582b1027001f 11 2047 5 31 11 2047 16 65535
def f_34 : Nat → Nat × Nat := unpackForestF 0x285d191e25d111cb5a5570b562958856109c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 11 bds_34 (dagTraceF m_34 s_34 7 f_34) (cur_34 0) s_34 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34 : treeBlockF 0 11 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 11 (dagTraceF m_34 s_34 7 f_34) cur_34) = true := by decide +kernel
theorem nc_34 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 11 (dagTraceF m_34 s_34 7 f_34) cur_34) i = true := fun _ h1 h2 => treeBlockF_at nb_34 h1 h2
theorem lb_34 : LowerBin m_34 s_34 g_34 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0xffffffff00000000
def s_35 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_35 : Nat := 0x111f171f00000000
def ep_35 : Nat := 0x60000000000000e000800000000000e060e0000000011101210000000001110141000000000
theorem epk_35 : ep_35 = edgePack 0xffffffff00000000 g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_20, s_20, 5, g_20), (m_22, s_22, 5, g_22), (m_24, s_24, 5, g_24)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_20
  · exact lb_22
  · exact lb_24
theorem sub_35 : ∀ b ∈ bds_35, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_35 : Nat → List (Nat × Nat) := fun _ => []
def f_35 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 0 bds_35 (dagTraceF m_35 s_35 5 f_35) (cur_35 0) s_35 5 = true := by decide +kernel
theorem nc_35 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_35 g_35 ep_35 bds_35 0 (dagTraceF m_35 s_35 5 f_35) cur_35 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_35 : LowerBin m_35 s_35 g_35 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def g_36 : Nat := 0x111f171f155f57ff
def ep_36 : Nat := 0x44040e000000600000042a0000e0008004a00a8000e060e040a020011101210100002001110141015505400
theorem epk_36 : ep_36 = edgePack fullMask g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_28, s_28, 8, g_28), (m_31, s_31, 8, g_31), (m_34, s_34, 8, g_34), (m_30, s_30, 7, g_30), (m_29, s_29, 6, g_29), (m_26, s_26, 6, g_26), (m_32, s_32, 6, g_32), (m_33, s_33, 6, g_33), (m_25, s_25, 6, g_25), (m_27, s_27, 6, g_27), (m_7, s_7, 5, g_7), (m_20, s_20, 5, g_20), (m_35, s_35, 6, g_35), (m_13, s_13, 5, g_13), (m_24, s_24, 5, g_24), (m_10, s_10, 5, g_10), (m_23, s_23, 5, g_23), (m_22, s_22, 5, g_22), (m_8, s_8, 5, g_8), (m_12, s_12, 5, g_12), (m_15, s_15, 5, g_15), (m_1, s_1, 4, g_1), (m_14, s_14, 5, g_14), (m_4, s_4, 4, g_4), (m_0, s_0, 4, g_0), (m_17, s_17, 5, g_17), (m_21, s_21, 6, g_21), (m_19, s_19, 5, g_19), (m_16, s_16, 5, g_16), (m_3, s_3, 4, g_3), (m_6, s_6, 4, g_6), (m_9, s_9, 5, g_9), (m_11, s_11, 5, g_11), (m_2, s_2, 4, g_2), (m_5, s_5, 4, g_5), (m_18, s_18, 5, g_18)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_28
  · exact lb_31
  · exact lb_34
  · exact lb_30
  · exact lb_29
  · exact lb_26
  · exact lb_32
  · exact lb_33
  · exact lb_25
  · exact lb_27
  · exact lb_7
  · exact lb_20
  · exact lb_35
  · exact lb_13
  · exact lb_24
  · exact lb_10
  · exact lb_23
  · exact lb_22
  · exact lb_8
  · exact lb_12
  · exact lb_15
  · exact lb_1
  · exact lb_14
  · exact lb_4
  · exact lb_0
  · exact lb_17
  · exact lb_21
  · exact lb_19
  · exact lb_16
  · exact lb_3
  · exact lb_6
  · exact lb_9
  · exact lb_11
  · exact lb_2
  · exact lb_5
  · exact lb_18
theorem sub_36 : ∀ b ∈ bds_36, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_36_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa30c284109b4ba562e904aa2aad84ac1fea87a6a9c4ca69ee98f315d6cd63a4520dd399d4b6611f1d40ae4f992388bcccab2f874a1b924c74753c17eac4b290b6ec1139002840001 0xf5f403d7a02f5d803d7502f1f803c7d00f1a815c6600f17803c5d00ed3417b4500e97803a5200e93407a4901a91403a410368e817a360165c80a96a02e4a80587e0221e8088760161c80a86a02a1980385e00e1680385600e1480384e00e1340384c00e1280784901e1200384602e1141f04400e1080384100e1000b83a05e0d80b81d00f1a80bc66016db808b6a022d9805b6200ed2817a3d05e8d40394e00e5080393d0564a81792602a1880b81a0579f803d7a02f5d803d650571f803c7a0371d803c7200f19403b4d05ed1403a5e00e94803a4d01e92406a4500e90415a3a05e8d80a97202e4a80a87e02e1e81287602a1c80b8650261900385e00e1680385600e1480384e00e1340384c00e1280784901e1200384602e1141d04400e1080384100e1000b83a05e0d80b81d0575b415d6502f1f40bc7502f1b403c6902f19403c61036dd80db6601a9b407a6901a99407a6105e9380da420165c80a95a0364a80587e0361f40587c0221e8088760361d40f8740161c80586e0361b40586c0361a80786901e1a00f8660361940f864016188078610161800a85a02a1580384e0361281384600e1080d81d0579f80de7a0379d815e720575f80bc6d00f1a40bc6500f1840bc55036dd806a6d01e9a406a6501e98417a4e0569080a9720464a80a87e03e1e80f87602a1c81886e0461b41886c0261a80786901e1a009866046194098640461880786101e180118550261500384e0461281384600e1081181d0575bc0dd6700f1bc03c6b00f19c03c6300f16c03c5700edbc03b6b00ed9c03b6300ed6c03b5700ed3c03b4e00ed3417a6f03699c17a5700e93c03a4700e8fc03a3d00e8dc17a3502e5880b95a02e1bc0786b02e19c0786301e16c0b85700e12c0384a00e11c0384600e10c0383700e0d80b83501e0ac0b82701a0740dd6f03759c03c6f00f1ac03c6700f18c03c5b00f15c0db6f036d9c15b5700ed3c03b4700e9bc03a6b00e99c03a6300e96c03a5700e93c03a4e00e93403a3b00e8e803a3705e8d80b96202e5680392a01e1bc0786b01e19c0786301e16c0785700e13c0384d00e12c0384a00e11c0384601e1140604401e0ec0783700e0ac0382a01e0740dd6f03759c0bc6f0371ac0bc6703718c15c5b02f15c07a6f01e9ac07a6701e98c07a5b01e95c07a4f00e93807a4b01e91c07a4300e90807a350365881195a01e4a80786f01e1ac0786a01e19c0d86601e18c0785b01e15c0784f01e12c0784a01e11c1384601e10c0783501e07415d6f03759c0bc6f0371ac0bc6705f18c17c5b02f15c06b6f036dac06b6703ad8c0eb5b01ad5c06b4f00ed380bb4b01ad1c0eb4300ed080da6601e8f80e96203a5680d86f01e1ac0e86a03619c0f86601e18c0785b03a15c0b84f01e12c0e84a02e11c1384601e10c0e83f03a0f80e83d01a07405d6f02b59c05c6f02f1ac0bc6701718c0ac5b02b15c05b6f036d9c0ab5702ed3c0bb470169bc07a6b03699c05a6301e96c0aa5702e93c0ba4e01e92c0ba4701e90c0ba4201e8ec0da3a0368dc0ea3601656c0b95a02a55c1595602e53c0594b02e51c059430164ec0b93701e4bc0b92d0164ac0692a02e49c0692602e494059230161bc0b86d01e1ac0886a02e19c0886602e1940586301e16c0a85702e13c0784b02e1280b84702e1180784301e0ec0b83701607c0681d01e06c0881a02e05c0b81602e0541101401604c0ac6f02f1ac0bc6702b18c0ab6f036d9c0bb4f02ed1c0aa6f01e9ac0da6701e98c0ba4f02e93807a4b02e91c07a4302e90807a3b0468e80ea3703a8d80a96f0565b80996b02a59c0996302e5880b94f02652c0b94702650c0993b02e4dc0792f02e4b40992b01a4a80b92701a4980b92502a1bc0786b02e1a80b86704a1980786302e1540b84f01e12c0b84a02e11c0b84601e10c0783b02e0dc0981f01a07405d6f0175b805d6d0171bc05c6701717c05c5d01715c09c55016dbc05b6b016d9c05b63016d7c04b5d016d6c03b59016d5c04b55016d4c03b5102ad2c0ab470169bc05a6d01699c0da6501697c05a5d01695c0da5502a91c17a3f02e8dc0596b01e5a40596701658c0596101655c0695501e52c0a9470364fc0793b02e4dc0793301e4ac0d9270235bc08d670231bc08c6b02319c08c6302f16c0bc57022dbc08b6703ed5c0bb4f02ed1c07a6f01e99c07a6301e96c07a5701e93c07a4b01e91c07a4301e8ec07a3a01e8dc0ea360225880b95a01e19c0886601e1940785b01e168078570261580784f00e1380784b012128078470121180784300e1080783b01e0e80783703e0d80782f01e0b80782d01e07405c5f02315c05b5f022d6c08b57016d4c0ab4b02ad1c05a5f02295c0aa4702e8fc0ba3701657c0695b01654c0694b01a51c0693f01a4ec0693701a4cc0692b0364a80692701a4980785b02a12c0a84702e0fc0b83b02e0dc0b83302e0ac0b82701606c07d6f01f5b807d6d0231bc09c6d02319c08c6502317c08c57022dbc04b6d022dac03b69022d9c04b65022d8c03b61022d7c08b5b022d5c08b5304ad2c0bb470229bc0fa6d02299c08a6502297c0fa5d02295c08a5503e91c0fa3f02e8dc0896f0165b40895f01e56c0795901e54c0795101e52c0d9470364fc0793b02e4dc0793301e4ac0d92a03649c0f926022188110600221481284a01717c05c5701714c05b5f016d6c05b57016d4c09b4f026d2c09b47026d0c05a5f01695c09a4f02691c0ba3f02e8dc0595f01656c0595701e52c0794701e50c0793f01e4ec0793701e4cc0792b01e49c05c5f01715c04b5f012d6c04b57012d4c04b4b012d1c05a5f01695c0aa470128fc04a3701657c0595b01655c0794b01e51c0493f0124ec049370124cc0792b01e49c05c5f01715c05b5f016d6c05b57016d4c0ab4b02ad1c05a5f01695c05a5302a92c0aa4702e8fc0ba3b02e8dc0ba3301657c0595b01655c0794b01e51c0793f01e4ec0793701e4cc0792b01e49c079230175bc05d670171bc05c6b01719c05c6302b16c0ac57016dbc05b6702ad5c0bb4f02ed1c05a6f0169ac05a6701e96c07a5701e93c07a4b01e91c07a4301e8ec07a370161bc0586e0161b40585d01616c0585a01615c098560161540f05401613c0384e0161340384c01612c0484a01611c048460161140e04401610c038420160f40583b0160e8058370460d8058350340d00582f01e0b80582d01607404b5f012d6c04b57012d4c0aa5f02a95c04a3f0128dc0795f01e56c0795701e54c0493f0124ec049370124cc0792b01e49c0ac6f02b1ac0ac6702b18c0ab6f02ad9c0bb4f02ed1c07a6f01e9ac07a6701e98c07a4f01e92c07a4701e90c07a3b01e8dc0786f0161b80786b01e1a807867022198078630161880785501e13c0384e01e1340384c01e12c0484a01e11c0484601e1140b04401e10c0384201e0ec0783a01e0dc1183601e0bc0782e01e0b40781d0275bc05d6e0275ac08d6a02759c08d6602758c05d6202719807c5e02adbc0ab6b02ad9c0ab63026d7c04b5d026d6c03b59026d5c04b55026d4c03b51026d240aa6f02a99c09a5f05697409a5702695409a4505e8fc0ba3702a5bc0796b02a59c0796301e5240e93f01e4ec0b93701e4cc0792b03a49c09c5f02716c09c5702714c04b5f00ed6c04b5700ed4c04b4f00ed2c04b4702a97c0aa5702693c09a4700e8fc04a3701e57c0795b01e55c0795301e52c0794701e50c0393f0124dc0393301e4ac079270375bc0dd670131bc03c6b01319c03c6300f16c04c57036dbc0db67046d5c03b4f012d1c07a6f01e9ac07a6701e98c07a5b01e95c03a4f00e93804a4700e90c03a4201e8ec07a3a01e8dc0ea3602e5880b95a01e4a80486f0161b80486b0121a804867022198048630121880485d01216c0485a01215c098560121540805401211c048460121140483b0120e8048370460d80482f01e0b80482d0120740dc5f03715c04b5f012d6c04b57012d4c04b4b012d1c0da5f03695c13a470128fc04a3700e57c0395b00e55c0395300e52c0394700e4fc0493e00e4f40392b00e4a80392704e4980b85202e1280381a0575bc0dd670131bc04c6e0131ac08c6a01319c04c6601318c05c6201316c09c5a01315c04c56012dbc03b6b036da804b67012d9803b6300ed6c04b57012d3c04b4e012d3413a6f03699c13a5701293c13a4d01291c04a4500e8fc13a3d0128dc04a350365bc0796b03659c0796301e56c0e95700e53c0394e00e5340393f00e4f80493b0124e40393300e4c8079310184c00792b04e4a80e92704e4980b86202e1680b81a0375bc0dd6702f1bc0bc6b02f19c0bc6302f16c0bc5701e9bc07a6b01e99c07a6301e96c07a5701e93c07a4b01e91c07a4301e1bc0586e01e1ac0786a01e19c0886601e18c0586201e16c0785a01e15c0985601e13c0384e01e12c0484a01e11c0484601e10c0384201e0d40782f01e0b80782d01e07415d6f03759c0bc6f0371ac0bc6705f18c17c5b02f15c11b6f016db80db6b022da80db67022d9811b63016d8811b5b026d6811b57026d5811b4f00ed380bb4b012d280bb47012d1811b4300ed080da6601e8f80d96f01e5ac0d96701e58c0795b03a55c0e94f01e52c0b94701e50c079290375bc0dd6702f1bc0bc6b02f19c0bc6302f16c0bc57036dbc0db67046d5c0bb4f02ed1c06a6f01a9ac06a6701a98c06a5b01a95c06a4f01a93806a4b01a91c06a4301e90806a3b01e8e806a3701a8d80696f0365b80696b01a59c0696301a5880695b01a568069570425580694f01a52c0694701a50c0693b01a4dc0786f01e1ac0786701e18c0785b01e15c0784f01e12c0784a01e11c0b84601e10c0783b01e0dc15d6f03759c0bc6f0371ac0bc6707918c1c45b02f15c1b36f036d9c1a35705ed3c0bb470369bc07a6b03699c07a6301e96c0ea5703a93c1924e01e92c0ba4701e90c1824201e8ec1723a03a8dc162360545881415a0084a80d86f04c1b80786b0481a80d867040198078630301880785b028168158570241580b84f00e1380784b01c1280b8470141180784300e1080783b0100e81183700c0d80201dfed17ff0457f98d7fdc35bf44d5fbe353ea4d2f9b347e4c97f76257d9091f5523fc708df0f15fbd856ecd15796054e1714b7ec51dd913f7244ed8b1375d84cd6112b32849cc405b2d014ca804b2280ec630331280ac2001b00404c0003f 18 262143 7 127 11 2047 22 4194303
def cc_36_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xcbd46580f2c019502c6095e0a2ec097385a6e65124a7b1d25318b4ebf0d5c762cb315a56ab6394b208f2d4642a3201130c70332b1a14e14a70051841dd609ca416700016 0x575bc6eb38bc6f1b8d62f19cbe3197c5b178ae369bc3d358da670f4c61e96c852b90a4f0749c1e92c5d2387a43074841a8d48ca51086f0d0d6361a86c338d8660d0c61a16c842b8b84f0d096461285c23908460d0864209c8413108250f03a569903434108640d6f8f0dc05dae8bb550d4d21a984352c86a511b2c43a4e834910d86e0d0da1a19434310685a110ac1a0e89c1b0681d7aadeed59c5e3797c6b178ce5f18cbe2d8bc570d6de1adac35b386b630d6b61ad5c35a783b4e0d6961ad1c35a183b42744cc1a8f874a5069320d0de1a1ac3435068671f0cc1a18c342d868570d09e1a12c3425068472708c1a10c34128681d0b2d8165804caa038140d4f8429c084be0697007028e15bdbab384c6f078d61319c1e3183c5b098ae46dbc8db391b570769e12d1c35378ea6b0d4ce3a98c752d86a570749e0e938252584a47074860e908751d91a3a0d46e3a8d85cb7b416e0d2d62e59c34b18b9620d2b62e5685cabac1560729e0e5385ca68494b0928e2e5141ca1839420d2762e4e85c9b91936170de121ac5c3384863090b62e15c241d8b8371705e1e0b85c168482b0d04e2e0942411878220703e0e074240d8781a1702e2e0581c0a8381409026175a44e3689c65096da0eda425b283b610b4dc16978552317a3e0d2da1e5a434b2879610d24a461888c1d05d6e0bada171744e2a83b59076a2169748d2a8596d0d2ca161745c2a8781e0f024175bc2eb705d6d0b8de1719c2e2f85c5d0b8ae271542db785b6b0b6ce16d8c2daf84b5d0b6b60ed642dab84b550b6a60ed4455a58ab470b4de1699c2d2f85a5d0b4aed4954552397a3f1746e165bc2cb68596b0b2ce1a5942cad87959152961a51c349f8b93b0d26e364cc6c95869276807436048462f88c5b118ae22d7c45ad88b57116a626d3c4da589b47136862297c452b89a4f1348e2e8fc5d1b8695f0d2b61a54c34a78694b0d28e1a4fc349d869370d2661a4ac349388d6f11ace231bc463588c67118c62f16c5e2b88b6f116ce3ed5c5da78bb470d4de1a9ac353186a5b0d4ae1a93c352586a470d4861a8ec6d1d06a370d46c1a19c4433068650d0ba1a16c342d06857130ac1a155902a0684f0709c1a12c2425068470908c1a10c1c210683b0d0741a0dc7c1b068270d04c1a094340e9101c0dade1b5b836b688c6f138da2319c463288c5f118ae22dbc25b688b6b076d222d9c25b288b63076c222d7c45ad88b57116a64ad2c5da388a6f1f4da2299c453288a5f114ae3e91c7d1f8ba37112c61658434af8695d0d2ae1a55444a98d94b0d28e1a4fc5c9d869371b266364ac6c95069271f24c175bc2eb385c6f0b8d61719c2e318ac5b158ae16dbc2db38ab571769e2ed1c2d3585a670b4c61a96c352b86a4f0d4961a91c352186a3b0d46e2e52834910586f0b0dc161b42c2d8585a0b0ae261582c278384e0b096121282c23848460b0860e1082c1d8583a0b06e460d82c13868260b04a1607456378ac6b158ce2b18c55b78ab671769e2ed1c353786a6b0d4ce1a98c352786a4b0d48e1a90c351d86a37172941a48834378586e0d0d61a1a83433888660d0c616188342a8684f0709c1a12c2425068470908c1a10c1c210683b0d0741a0dc8c1b068270d04c1a094340e89d6e0b8dc231a8463305c62136aa12d341da484b45076822691834a29184a23074175b82eb109c6e0d8bc0ed641da884b45234ba269544d2286945170ba2615424248781e0f024275bc2eb709d6b11ad42759c46b309d630bac4271b8362f0ab6f156d62ad9c55b189b5f096ba26d6c1dac89b57096aa26d4c1da889b45154de2a99c4d2fad25d134ae269544d2297a3f1746e1a5bc54b586967152c61a514349f8b93b0d26e424cc84958692758074420482c3604868250c8121804c2a06a7c214e0a41f0243c08874090e0a95bd42b384c6f078d61319c1e3183c5b098ae46dbc8db391b570769e12d1c353786a6b0d4ce1a98c352d86a570749e0e938252583a43074841a8ec8d1d06a370d46c121bc2c370486b090d41219c443304863090c41216c242d04857130ac1211c24230484509076120e8241b918360904e1a09824128481d45ade8b59c263784c6e098d6231a8263384c66098c617188262d89c5a098ae1315825b783b6b096ce0ed8c1dad84b570969e12d3825a693a6f274ce4e95c252793a4d0948e129141d1f84a370d2de425ac34b390963212b61a55c1ca183942072820e4fc1c9f0693d0926e124d41c998393221256424a83493939260b0d81a1a0943205860130a8901f0343c088740d0e0955bd1ab38bc6f178d62f19c5e318bc5b178ae1a9bc353586a670d4c61a96c352b86a4f0d4961a91c35218b94a0d0de161b834358686a0d0ce221983431858620d0b61a168342b898560d09e0e13834258484a0d08e121183421838420d06a1a09c3413068250d03a8b5bd16b38bc6f2f8d62f19cbe3197c5b178ae42dbc2db710b6b116d442d9c45b310b630b6c442d6c4dad10b57136ac42d3c1da70bb4b096942ed1c25a310b43076841a8f834b79096b0d2ce4258c84ad869570d29e2e52c34a3909430d24a4612a4ab7c7567178df191ac5e33c5463888b62f15e19b7c2367826ae5ed3c5da386a6f214d61a99c853190a5b0d4ae1a93e01270ba4b0d48e4290df92110a3b7c4741a8ddc91b3614a04244421bd98370686b620d44219d8033068635e0c41a16d702d10857560ac2e13c1c270684b4e0942e11d302306843070841a0ed101d108374206c080741e350bc66096dc1eda83db304b62136b426d581da703b4a0768c0ed08bd1e97a350729c0e5081c9e8d92a2f24c16188542d0b81a 17 131071 7 127 11 2047 19 524287
def cc_36_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8014bcfc5e780e8ec73e238a55af58cde76176309098384b437568e288b12e588d2845e2a2f0115887fec39f81a1b8cd8c5bad277990ac46e5c2ce910b705ba816dc002d 0x19e7e07af42f5d81eb29cc7e078f43f1d81e3903c65076bc0e93485248ea45074820e5681ca50b948150fc2e1e8943b0a872070bc0e1681c2b038520709c0e1341c260384a170922e1201c230b845350880e1081c20838402b05c2e0a8d4130b8223bade7759c1e3783c6b078ce0f18c1e2d83c57076de0edac1db383b63076b60ed5c7537dc26b1d4cf6898ced2d8ea570749e0e92c1d2383a430747e0e8ec1d1b83a33072940e4e85c378b86b170ce2e18c5c2d8b8570709e0e1341c258384a0708e0e1185c228383b070742e0bc5c158b827170477117875bf0eb7d1d6ea3edc885b50eb661d4ec3a9d47d3518a66074bc2e9685d2b03a521d47c3e8f474ad0587e110f4221d82c390a86a150cc0e178742d1a856070a41e0f8341d068360f0641e0b874168782c1d0542e0a45c140f8261d04a6a0903c110b8210f0400e9309d220b828350480ed381da10fa6a1d4cc3a52874990586e110d4221982c310a85a150ac0e13874251a84607084160c83c170682a0d04c1e08ad22f0eb7d1f6f43add875ba8ea7e1d4fa429a8cd3303a5e174b42e9581d2910a45b24883a8f87d1e8e95a0b0fc221e8443b05872150d42a1981c2f0e85a350ac0e1483c1f0683a0d06c1e0c82c170e82d0b0583a0a85c148b8282104c3a094d412058221704216080cf3f1dc5e216f43add875b29ca7e1f4f43e9d885390ea65074bc2e9685d2b03a521d2b42a1f86c3d0d876150e40e178742d1a856070a41e0f8341d068360f0641e0b874168782c1d0542e0a45c14108261d04a6a0903c110b8210f0400f1781dae83b5a076ac2ed54e53f03a7a1f4ec0e9c81d3519a66074bc0e9745d1f03a3d072b40e4a85c941a87e170f4361d85c390b86a350cc0e1781c2d03856070a41e0f8341d068360f0640e0b81c168382c070542e0a45c14038261704a6a0901c110382107040165b02cb01a97c172e1555bea2b384c6f078d61319c1e3183c5b098ae0ed3875378ea6b1d4ce3a98c752d8ea570749e1292c252383a43172de6a5b85cb58b967172c62e5885cad8b95a172ae6a5581ca78394e1729a1251c5ca283943072842e4bc5c958b92a1724e3a4985c918b86f090d62e19c24318485b170ae2e0d45c178482b1704e1208c1c0f8381d118be2315c45af88b5b116ae22d4c5da58bb47112be2256c44ab889531b2963651c5c9f8b93b1726e2e4cc5c258b8471707e2e0ec5c1b8b8331703e2e06c5c0b8b81311ade2359c463788c6b118ce2318c5e2d8bc57114de229ac453388a631b4b63695c5d278ba4b1748e2e90c443388866110ca2216c442d08857130ac2213c1c270884b090942211c24230884307084220d444178782e110561a0a8441386826110461e088440ed201c0bade1759c2e3785c6b0b8ce1718c562d8ac570b4de169ac2d3385a63154b62a95c5d278ba4b1748e2e90c5ca50586f0b0dc161b42c2d8585a0b0ae261582c278384e0b096121282c23848460b0860e1082c1a8582f0f05c160ac2c15058270d04c1608c2c110581d158de2b1ac56338ac63154de2a9ac55338aa631749e2e92c5d238ba4317294261bc2c370986b110d42619c4433098630b0c4261544c278384e13096121284c2384846130860e1084c1a8982f0f05c260ac3415098270d04c2608c3c110981d0b0d8121a0943204860130a9341f0243c08874090e1395be62b384c6f078d61319c1e3183c5b098ae0ed3875378ea6b1d4ce3a98c752d8ea570749e1292c252383a43090de161b824358486a090ce22198243184862090b612168242b898560908e121182422848350905e1e0b824158482a0904e1a0982411848220903b895bf0ab38bc6fc08d62f19efa31de45b178af74d387537db26b1d4cf6098eb92d8ea571d49e2e92c5d23d6243a62946a1bcd4370b86ba20d46a19cd4330b863a00c42e16e782d1a857350ac2e13c1c270b84b960942e11cd4230b843070843a0bcd4170b82b440543a09cd4130b82308044375d86eb30bc6d078d22f1941e3099c59336da56d94cdaa86a6d0f4d21a9943d308da593b49c56908ad1d3d23670294364882c3f0887a110ec161c82c371086d0b0d84a1a8343486868250cc421948432058620d0c216180842a898540709ca81291423038424a0748a0d86c0e86a7c0f4e0421f0343c0f8740d0e0375f86eb70bc7d078f22f1d41e38c837d1b6ea369f8353e86a7c0f4f21a9d46d3907a71214e0769386d210da3a7646cdc5286c910d87e210fa421f0443d068790d0f0221d86c3a888741b0e41a1c434380586e110d4221982c310384e500948a1181c212303a4506c360745ebf03d7d07aea0f5c81eb50bd66178ec0f1d41e3515c66078bc0f1741da697b45074bc0e9481d2687a490d48a0e9046d1d17a36072b40e5285ca40b9220b0fc221e8443b05872150d42a1981c2f0385a070ac0e1481c270384d070980e1283424868480708c2e114842203842070820e1005c1d178361703a0f5f41ebd0bd7607aea2f1f81e3e83c6a338cc0f1781e2e83b4d2f68a0e9781d2903a4d0f4921a9141d2097a3a2f46c0e5681ca50b94817244161f8443d088760b0e42a1a854330385e070b40e1581c290384e0709a0e1301c25068490d0900e1185c2290844070840e1041c200b83a2f06c2e074cf3f03d7a17aec0f594e63f03c7a1b8ec0f1c81e3283b4d2f68a0e9781d2903a4d0f4921a9141d2097a3a2f46c0e5681ca50b948172442a1f85c3d12876150e40e1781c2d03856070a40e1381c268384c070941a1243424038461708a421101c2103841070802e0e8bc1b0b81d33ada675945e3e8bc75178da0f1a45e3283c611b6ec36d98353687a690d4ca1e984a52717a4223294364882c3f0887a110ec161c82c371086d0b0d83e1a83434868681f0cc421947c32058620d0c216180542d0a8560709c461289c23038421b03a575f46eba8bc7d078f22f1d41e388bc6d178ca36df86db715b560d4fa1e9e4353a87a712949c36908351aba2341b2e42e5c08ca50d9221b0fc421f4843e0887a0d0f21a1e0443b0d875110e8361c83438868700b0dc221a8443305862150b42a1581c271184a2708c0e1086c0e99e7e1bcf4379d8e73919d7e178da0f1a45e3283c61178aa56dd8353687a690d4ca1e984a52717a422329446488543f0f87a1f0ec2a1c8c4371086d210d8261a8343486868130cc421944c32118620d0c21a180842a898540709c461289c23038422303a775bceeb383c6f078d60f19c1e3183c5b078ae0edbc1db583b67076c60ed6c1dab83b4f0769c0ed34a53794a67294ae0e93c1d2383a3f0747a0e8dca51a8394a072741a1bc3435868670d0c61a16c342b8384f0709a0e12c1c25038470708c1a1141c1d8383a0d0561a09c340e95d6f1bace0f1bc1e3583c67078c60f16c1e2b97b6f1b6ce5ed5c1da783b47074de0e9ac1d3383a63074b60e95c1d2783a4e0749a0e8ec1d1d03a372f46c0e5281c950b86f0d0d62e19c34318685b170ae0e12c1c25038470708c0e10c341d8b8370704e0e0985c128781d 17 131071 6 63 11 2047 19 524287
def cc_36_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xc527c110b4b2b480b441af93ab90a06d9d8b9369904c8c117fb27371686c680166c566c065c4611356aa49f348074800468642cf35f429331fa616a40b2e002c 0x19e7e21e7a19e761ce7219d7e03c6d03c6903c6503c6103c5521b760ea6d10a690ea6510a610394a0a87e0387a0f876038721886e0386d1886c0386a038690386809866038650986403862038610386003855098541582e0382a14826038220381d10a3a0ea360396e0396a06966039620995a099560394a1e93a1e9360592e0392a03926039220384a0eb7e0eb7d0eb7510b7210b6a0eb6610b4a0eb460ea760ea7510a6a19a6603a5e03a5a03a5603a5210a4a1ea460ea3e10a3d0395a0587e0387a08876038720386a0a8660384a1e8460783e0383d0783c0383a068360383565034038320782e0382d0782c0382a038290382810826038257d0240382203821038200381d0e83010a6a0ea660394a0e9320586e0386a08866038620385a0a8567b03e0383a7a036038320782e0382a06826038220381d10a6a0ea660596e0396a03966039620995a099560394a1e93a1e9360792e0392a03926039220384a0eb7d10b7a0eb760eb750ea7e0ea7d10a6a19a6603a5e03a5a03a5603a5210a4d10a4a1ea4610a45792440ea3e10a3d0395a0587e0387a08876038720386a0a8660384a1e8460783e0383a06836038320582e0382d0582c0382a03829038281082603825780240382203821038200381d10a6a0ea660596e0896a08966059620394a1e93a1e9360392a0384a19e7e10b7a0eb760eb651ca7e10a7a21a7610a720ea6503a5e03a5a03a5603a5210a4a1ea460395a0a87e0387a0d8760387203865098640384a1e8460783e0383a06836038320782e0382d0782c0382a03829038281082603825760240382203821038200381d11d6e05d6d03b6903b6103b5505a6e05a5e0aa460e925118620b8600383a03d6909c6d09c6503b6d03b6903b6503b6105a6e05a5e0aa460696d0796906965079610e925118620383a03d6f03d6e03d6d05c6f05c6705c5f05c5d05c5709c5503b6b03b6903b6703b6303b6103b5703b5503b4b03b4705a6f05a6d05a677426505a5f05a5d05a57732550aa4703a3f03a370596f0596b05967059630595f0595d0595b07959059570695505953059510a94b0a9470393f0393b03937039331e92b0e9270383a03d6f03d6e03d6d08c6f09c6d08c6708c6508c5f08c5703b6f03b6d03b5f03b5b03b5903b5303b5103b4b03b4708a6f0fa6d08a6708a6508a5f0fa5d08a5708a550fa4703a3f03a370896f0696d0896b07969089670696508963079610895f0895b08957089530d94b0d9470393f0393b03937039330d92b0d92709d6f05d6e09d6b08d6a09d6708d6609d6305d6209c6603c5e03b6f03b6b03b6703b6303b490aa6f0aa6709a5f1da5d09a5709a5509a4503a3f03a370a96f0a96b0a9670a9630995f0695d0995b0795909957069550995307951099490393f0393b03937039331e92b0e9270383a03a5005b6c11b6812b6405b606f2646d37c08b7808b7411b7003b6903b6103b5d03b5505a6e03a6903a6203a6103a6005a5e11a5905a5211a5109a4a09a460692d06925118620383a6e56f6c56703c6f03c6b03c6703c6303c5b03c5711b6f05b6e11b6b08b6a11b6708b6611b6305b6211b5b09b5a11b5709b566b26603a4e03a3e0e96f1e96b0e9671e9631e95b0e9570394f0394b03947039430e93f0693d1193b079390e9370693511933079310384a0dd6f0dd6703c6f03c6b03c6703c6303c5b03c570db6f0db6715b5703b4f03b4707a6f07a6b07a6a07a670da6607a6307a5b07a5703a4f03a4e03a4703a4303a4207a3b07a3a07a370ea360796f0596e0796b0796a079670896607963059620795b0795a079570995603947039460793b0793a079370e9360392f0392e0392d05a6c12a6806a6405a6009a58109680696406a7c08a7806a74672700697c1097005a6e05a6209a5a06a5614a3a06a3606966069650394e039421093a149360692e1092d0384a6856f6656703c6f03c6b03c6703c6303c5b03c5714b6f14b6714b5703b4f03b4706a6f05a6e06a6b08a6a06a6706a6606a6305a6206a5b09a5a06a5706a5603a4b03a4a06a3b14a3a06a3706a360696f0696b6516a0696706966069630695b069570394f0394e0394b03943039420693b1493a06937069360392f0392e0392d0384a8756f8356703c6f03c6b03c6703c6303c5b03c578236f7f3677e35703b4f03b470ea6f7c26b0ea67772637525b0ea5703a4f03a4b03a4703a431ea3b0ea370394a0386f7206e0386b0386a038677106603863038620385b0385a03857700560383b0383a038376a0360382f6902e0382b0382a038276402603823038220381d0fd760fd660bc6d03c690bc6503c6119c591db4e0ea6d10a690ea6510a6119a595514a0587e0887a08876058720586e1986d0586c1286a0b8690b868128661886512864058620b861058600384e4e04a1a846038420d82e2502a1a8260d8220fd7e0fd6e0bc7d03c790bc7503c711db4e0ea7d0fa790ea7510a715414a0f87e1a87d1a87c0887a0b87908878088760f875088740f8720b8710b8700586e0886a08866058620384e4c04a1a846038420d82e2302a1a8260d8220bd7e03d7d03d7503d7203d6a0bd660bc7603c7503c6a18c6603c5e03c5d03b5e03a4d10a490ea4503a410395a0394a0b9480587e0887a08876058720a86a0a8660385e0385a03856038520384e0384d0384c0384a0b8490b848038460b8451a8440384203841038400d82e0b82a1a8260b82203d7d03d7a0bd7603d750bc7e03c7d03c6a19c6603c5e03c5d03b5e03a4d10a490ea4503a410395a0394a0b9480587e0887a08876058720a86a0a8660385e0385a03856038520384e0384d0384c0384a0b8490b848038460b8451a8440384203841038400d82e0b82a1a8260b822 16 65535 6 63 11 2047 20 1048575
def cc_36_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xfbc17de03d92dd333de966d04b1e95723ab449d44be853b28b48799bdebdc456db0e62d5ac6a12f68802f325b99200c30c4e2725c292c048d1233a60f550740c30140030 0x79280382810a6a0ea66059620a95a039420e93a0e92a0586e0886a08866058620a85a0a8569e03e0e83a9d0360e8320782e0682a06826078220381d0eb7d10b7a0eb760eb750ea7e0ea7d10a6a19a6603a5e04a5a04a5603a5210a4d10a4a1ea4610a459c2440ea3e10a3d059720a96a039520e94a0e93a0e92a0b9280587e0887a08876058720a86a0a8660e84a1e8460783e0683a06836078320582e0e82d0582c0e82a0482904828108260e8251b8240582204821048200381d19e7e10b7a0eb760eb651ca7e10a7a21a7610a720ea6503a5e04a5a04a5603a5210a4a1ea460a972039520e94a0e93a0e92a0b9280a87e0d87a0d8760a8720e84a1d8460783e0683a06836078320782e0e82d0782c0e82a0482904828108260e8251b8240782204821048200381d05c6e05c5e03b5903b5104b4511a5d09a5509a450695d06955099450886a088660b85d09855048490d81e0b81205d6f0ad6704c6f03c6b04c6703c6303c5b04c5705b6f11b670ab5703b4f04b4705a6f0ea6b0ea6705a630aa5b0aa5703a4f04a4b04a4703a430ea3b0ea370596f0b96d0496b0896a0b967089660b965049630495b0a9570493b0b9370b92f0d92e0492b0b927049230b9220585b0b85a0a857990560384f0384e0b84d0484b048470b84503843038420583b0b83a0b837118360b82f0582b0b82a0b8270e826058230481f0881d0381b0381a0b817038160b815038140481304c6f03c6b04c6703c630ab6f11b6703b4f04b470aa6f0ea6b0ea670aa6303a4f04a4b04a4703a430ea3b0ea370a96f0496b0b96a0b96712966049630b9550493b0b9370b92f0e92e0492b0b927049230b9220a86f1d86e0986b0a867098630b8620384f0384e0b84d048470b84503843038420983b0b83a0b837118360b82f0982b0b82a0b8270e826098230381b0381a04d6909c6d09c6504b6d03b6904b6503b6104b5d04b5505a6e05a5e0aa4603a3e0696d0796906965079610e9251186204d6f04d6e04d6d05c6f05c6705c5f05c5d05c5709c5504b6f04b6d03b6b04b6704b6503b5b03b5903b4b04b4705a6f05a6705a5f05a5d05a57962550aa4703a3f04a370596f0596b05967059630595f0595d0595b07959059570695505953059510a94b0a9470393f0493b04937039331e92b0e92708c5f08c5b08c5704b5f03b5b03b5304b4f03b4b04b4708a5f08a5709a4f09a4703a3f04a370895f0895b08957089530994f0994b09947099430393f0493b04937039330d92b0d92708d6f08d6704c6f03c6b03c6303c5b04c5708b6f08b670fb5703b4f04b4708a6f08a6b08a6708a630da5b0da5703a4f04a4b04a4703a430da3b0da37089620b95a0486708866048650485d0485b0485a048570985604855940540484704846048450483b0483a048370f8360482f0782e0482b0482a048270682604823048220481d04d6f04d6e04d6d08c6f09c6d08c6708c6508c5f08c5703b6303b6104b5f04b5d04b5704b5503b5303b4b04b4708a6f0fa6d08a6708a6508a5f08a570fa4703a3f04a370896f0696d0896b07969089670696508963079610895f0895b08957089530d94b0d9470393f0493b04937039330d92b0d9270886203860088521284a05d6f05d6703c6b04c6703c6303c5b04c5705b6f05b670ab5703b4f04b4705a6f05a6b05a6705a630aa5b0aa5703a4f04a4b04a4703a430ea3b0ea370486f0586e0486d0485b0485a04857098560484704846048450483b0483a04837118360482f0782e0482b0482a048270682604823048220481d04c6f03c6b04c6703c630ab6f0ab6703b4f04b470aa6f0aa6b0aa670aa6303a4f04a4b04a4703a430ea3b0ea370486f0586e0486b0486a04867088660486304862048550484704846048450483b0483a04837118360482f0782e0482b0482a048270682604823048220481d09d6e05c6e08c6a08c6605c6204b5504b4509a4603a3e0694d0794906945079411184a09d6f05d6e09d6b08d6a09d6708d6609d6305d6209c6e04c5e04b6f03b6b04b6703b6304b450aa6f0aa6709a5f8f25d09a5709a5509a4503a3f04a370a96f0a96b0a9670a9630995f0695d0995b0795909957069550995307951099450393f0493b04937039331e92b0e9271dd6f1dd6704c6f03c6b04c6703c6303c5b04c5711b6f05b6e11b6b08b6a11b6708b6611b6305b6211b5b09b5a11b5709b5604a4604a3e0e96f1e96b0e9671e9631d95b0e9570394f0494b04947039430e93f0693d1193b079390e9370693511933079310dd6f0dd6704c6f03c6b04c6703c6303c5b04c570db6f0db6715b5703b4f04b4707a6f07a6b07a6707a6307a5b07a5703a4f04a4b04a4a04a4704a4607a3b07a370796f0596e0796b0796a079670896607963059620795b0795a07957099560394f0394e0793b0793a079370e9360492f0492e0492d0d8620e85a0782a0781a038181dd6f1dd6704c6f03c6b04c6703c6303c5b04c5714b6f14b6714b5703b4f04b4706a6f05a6e06a6b08a6a06a6706a6606a6305a6206a5b09a5a06a5706a5603a4303a4206a3b14a3a06a3706a360696f0696b06967069630695b069570494b0494a0494704946039430693b069370492f0492e0492da656fa456704c6f03c6b04c6703c6303c5b04c57a336fa1367a035703b4f04b470ea6f9f26b0ea679b2639a25b0ea5703a4f04a4b04a4703a431ea3b0ea37981629715a039425313a3612a1b86f9506e0486b9306a1b8679206604863910620485b9005a1b8578e0560483b4b03a118378d0360e82f8c02e0482b2702a0e8278b02604823070220381d0b9608906c0386812864038606f03419d7619d6603c6d03c6903c6503c6103c5919b6d8836519b550ea6d10a690ea6510a6119a590394a0587e0387a08876038720586e0386d0586c0386a03869038681286603865128640386203861038600383a6e0360d82e0382a68026038220381d6d07c038780f874038700985404b6c03d6903b656d26d852650696d0796906965079610383a19d7e19d6e03c7d03c7903c7503c718637d19b750ea7d10a790ea7510a710394a1987e0387d8407c0387a03879038780887603875088740387203871038700586e0386a088660386203855098540383a6c0360d82e0382a66026038220381d19d6d19d6503c7d03c7503c6d03c6903c6503c611cb761cb660ea6d10a690ea6510a610394a0587e0387d0587c0387a08876038750f874038720586e0386d0586c0386a03869038680f866038650f8640386203861038600385a0a8560d82e0382a14826038220381d03e7c05a6c1187003d6909c6d09c6503b650696d079690696507961118620383a19d7d19d7503c7d03c7903c7503c7103c6d03c651cb7e1cb6e21b560ea7d10a790ea7510a710ea35119720b9700394a8107e0387d8007c0387a03879038780887603875088740387203871038700586e0386d7406c0386a088660386508864038620385a0a856038356b0340d82e0382a14826038220381d 17 131071 7 127 11 2047 20 1048575
def cc_36_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x97cb48fbe409d14ee8964416d5f558ed756f9cb45dd886ab9aa565a2a33d3bd8932b44749f5b8e55669262f3594cb48de245461cf70e2145cd223ab118105fb41a560034 0x3a4d03a4a03a460ba450396a0995a099560394e0394a03946039421793a179360492e0592a05926049220b86a0384a078220b8200b81a03b5d03b5a03b560bb5505a7e03a7a08a7603a7203a6a0aa6603a5e03a5d03a4a17a460ba3e03a3d0b97a0395a079320b9300392a0b9280b86a158660385e0385a03856038520b84a178460783e0683a06836078320382e0382d0382c0382a0582905828038260b825be0240382203821038200b81d05d6e05c6e09b5504b4d03b4904b4503b4109a460694d0794906945079410f84a1183a05c6e05c5e05b6f0ab6b0ab6705b6309b5f04b5d09b5b03b5909b5704b5509b5303b5109b4505a6f0aa6709a5fbc25d09a5709a5509a4517a3f0ba370596f0a96b0a967059630995f0695d0995b0795909957069550995307951099450e93f0b93b0b937159331592b0e9270a86a9903a1581206a5c07a501b95c0495804954039500394c0494405d6f0ad6703c6b03c6a04c5b09c5a04c5704c5604b6f04b6e03b6b03b6305b6203b5b0ab5a04b5704b5604b4f04b4e04b4d05a6f13a670aa5704a4f13a4d04a4704a4503a3f13a3d04a3704a350596fba16b0e967059630a95b0a9570494f0694d0494b04949049470494504943079410393f0e93d0493b0493704935039331392b0e92705d6f0ad6705c6f0fc6b0bc6705c630ac5b0ac570ab5b09b5a0ab5709b5611b4f03b4e0bb4b04b4a0bb4704b4611b4303b4205a6e0aa560ba4605a3e0596f0f96b0e967059630a95b0a9570e94f0b94b0b947179430e93f0693d1193b079390e9370693511933079310e9251184a05d6f0ad6705c6f0dc6b0bc6705c630ac5b0ac5705b6f0db670ab5717b4f0bb4705a6f05a6e07a6705a6305a6207a5b07a5a07a570aa5607a4f07a4b07a4a07a470ba4607a4307a3b07a3a07a370ea3607967069660795b0795a07957099560794f0394e0794b0494a079470494607943039420793b0793a079370e9360592f0592e0592d05d6f0ad6705c6f0dc6b0bc6705c630ac5b0ac5705b6f0db670ab5714b4f0bb4706a6b07a6a06a5b09a5a06a5706a5606a4f03a4e06a4b04a4a06a4704a4606a4303a4206a3b14a3a06a3706a360596f0596e0696b05963059620695b0a95a06957069560694f0694b0b94a0694706946069430693b1493a06937069360592f0592e0592d0e84a06822110200681205d6f05d6705c6f05c6b05c6705c630ac5b0ac5705b6f05b670ab570bb4f0bb4705a6f05a6b05a6705a630aa5b0aa570ba4f0ba4b0ba470ba430da3b0da370895b089570894f0894b0894a089470b946089430893b089370892f0d92e0892b0892708923089220585b0585a058570a8560584f0584b05847058430583b058370582f0582b058270582305d6f0ad6705c6fc246b0bc6705c630ac5b0ac5705b6fc13670ab5717b4f0bb4705a6fbf26b0ea6705a630aa5b0aa570ea4f0ba4b0ba47bd2431ea3b0ea37b516a9814a151220585bad05a0a857bb0560b84f0384e0584b9104a0b847b904605843038420583b5003a11837b80360e82fb702e0582b2f02a0e827b6026058230c022b501d0bc7d03c790bc7503c710ac6d0bc650ab7e0ab6e0ea7d10a790ea7510a710ea35119720b9700896a1194a0d9221287e0a87d1d87c0887a0987908878088760a875088740a87209871098700586e0886a08866058620384e0a84a13846038420d82e0a82a148260a8220ac6f08c6b08c670ac630ab6f08b670bb4f0bb470aa6f08a6b08a670aa630ba4f0ba4b0ba470ba430da3b0ea370a96f0596e0a96d089670a96509963059620a94f0994b0a947099430993b0a9370a92f0992b0a927099230a8550b84f0884b0b84a0b8470b846088430883b0b8370b82f0e82e0882b0b827088230b8220981f0581d05d6904b6d03b6904b6503b6105a6e05a5e17a3e0696d0796906965079610e925118621183a05d6f05d6e05d6d05b6f05b6b05b6705b6305b5f04b5d05b5b03b5905b5704b5505b5303b5105a6f05a6705a5f05a5d05a57b125517a3f0ba370596f0596b05967059630595f0595d0595b07959059570695505953059510e93f0b93b0b937159331592b0e9270586a1d83a1581208c6f08c6b08c6708c6308b6f08b670bb4f0bb4708a6f08a6b08a6708a630ba4f0ba4b0ba470ba430da3b0da37088670886608865088550884f0384e0884b0484a088470484608843038420883b0883a088370f8360882f0782e0882b0682a088270682608823078220881d08d6f08d6e08d6d08b6f04b6d08b6b03b6908b6704b6508b6303b6108b5f08b5b08b5708b5308a6f0aa6d08a6708a6508a5f08a570fa3f0ba370896f0696d0896b07969089670696508963079610895f0895b08957089530d93f0b93b0b9370d9330d92b0d92705c6f05c6b05c6705c6305b6f05b670bb4f0bb4705a6f05a6b05a6705a630ba4f0ba4b0ba470ba430ea3b0ea370596a0b94a0b9220586f0586e0586d058550584f0384e0584b0484a058470484605843038420583b0583a05837118360582f0782e0582b0582a058270682605823058220581d04c6f04c6e04c6b08c6a04c6704c6604c6305c6204b6f03b6b04b6703b6304b4f04b4e04b4d0aa6f13a6704a4f13a4d04a4704a4503a3f04a370a96f2296b0e9670a9630494f0694d0494b04949049470494504943079410393f0e93d0493b0493704935039331392b0e9270ac6f17c6b0bc670ac630ab6f05b6e11b6b08b6a11b6708b660ab6305b6211b4f03b4e0bb4b04b4a0bb4704b4611b4303b4209a3e0a96f1896b0e9670a9630e94f0b94b0b947179430e93f0693d1193b079390e9370693511933079311184a0ac6f0dc6b0bc670ac630ab6f0db6717b4f0bb4707a6f07a6b07a6707a6307a4f07a4b07a4a07a470ba4607a4307a3b07a370796f0596e0796b0796a079670896607963059620794f0394e0794b0494a079470494607943039420793b0793a079370e9360792f0792e0792d0ac6f15c6b0bc670ac630ab6f14b6714b4f0bb4706a6f05a6e06a6b08a6a06a6706a6606a6305a6206a4f03a4e06a4b04a4a06a4704a4606a4303a4206a3b14a3a06a3706a360696f0696b06967069630694f0694b0b94a0694706946069430693b069370692f0692e0692d0e84a068120ac6f1dc6b0bc670ac630ab6fb336717b4f0bb470aa6f22a6b0ea670aa630ea4f0ba4b0ba471da431ea3b0ea37b216a9714a141220a86fb006e0986baf06a0a867ae06609863ad0620b84f0384e0984b9004a0b847ac04609843038420983b4f03a11837ab0360e82faa02e0982b2e02a0e827a9026098230a0220b9601b86c0486812864048600985419d7619d6604c6d03c6904c6503c6103c5919b6da736519b550ea6d10a690ea6510a6119a5905972059620b960039425513a3812a0587e0887a08876058720586e1986d0586c1286a0486904868128661b8651286405862048610486019855098544e03a1d8360d82e2a02a1d8260d8220381d0b9701b87c048780f8740487019d7e19d6e04c7d03c7904c7503c71a537d19b750ea7d10a790ea7510a71199720b9700a962039425413a3712a1987e1b87d1b87c0887a04879048780887619875088741987204871048700586e0886a08866058624c03a1d8360d82e2802a1d8260d8220381d19d6d19d6504c7d04c7504c6d03c6904c6503c611cb761cb660ea6d10a690ea6510a6105972059620b9600a95a039421192a0587e0887a08876058720586e1186d0586c0f86a04869048680f866118650f8640586204861048600a85a0a8560d82e1182a148260d8220381d04e7c1187019d7d19d7504c7d03c7904c7503c7104c6d04c651cb7e1cb6e21b560ea7d10a790ea7510a710ea35119720b970119621195a039421192aa207e1187d1b87c0887a04879048780887611875088741187204871048700586e0886a08866058620a85a0a8560d82e1182a148260d8220381d19e7e21e7a19e761ce7219d7e04c6d03c6904c6503c6104c5521b760ea6d10a690ea6510a610a9720996a0b968039421192a0a87e0f87a0f8760a8721886e1186d1886c0986a048690486809866118650986411862048610486011855098541582e1182a14826118220381d0eb7e0eb7d0eb7510b7210b6a0eb6610b4a0eb460ea760ea7510a6a19a6603a5e04a5a04a5603a5210a4a1ea460ea3e10a3d0e9720e96a039520e94a0e93a0e92a0b9280587e0887a08876058720a86a0a8660e84a1e8460783e0683a06836078320782e0e82d0782c0e82a0482904828108260e8251b8240782204821048200381d 17 131071 6 63 11 2047 20 1048575
def cc_36_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xd055c56cc3c6c381c302c300bfcdb46eb344b340b283b106abd59fb19569873985c585c0844679ab6b3a606b54314a283df1322f253420d117660f210a140028 0xb6dc08b6a045b3016d88136b409b5601da70369980d2dc0796203cad01a5580d29a04946034a281a5100d2520b83905c1881a0640f02206c7e06e3d01b1d81b8e415c6a0363300f178098ac03c5206dbb01ad380d4fc07a7a0353b01e9c80f4d406a6601d2f01a974094ac06a550352a00e9480d47207a3806cbf01e5e81b2ec0797203cb50565980d2ac06955034a701e535bc2980392e01c9681a124170820682903c1083a0640f0220db7403d1a03e5d1b42980492807c923645300f26807924035b7368d89b26b406b56025a30229a8114cc0d9660349f01a0e4170620b82905c108575bc1bace04c6f01e3581319c078c603c5b0262b81adbc1b6d606b676e1b1b6cd6c0d6ae03b4f01da7012d1c0768603b4206d3301e8f81b2de0496b07cb503659c1f2cc04963024ad84e55c0928e06946034a284e4fdb027c1393d05c3582e18c170b60484b01c2181a0ec170660b81b0740c81204c1d02212c680263200e8c02b2c806a7c6a93800e8c0096ba04b550349c81a4c40d25206921035b701ada41b6c406b61699b0022d680d6ac04a5d0252a81a8f81b47a06969034b081a5640d2a206929034908361b81b0c40683907418b595bda8ace04c6f0363583f1a8098ce06c660363181b16c098ae04b6f01db5812d9c076c603b5b025ab812d3c0d69c13b4d0353781a9ac0d4ce06a630352d81a95c0749e03a4e01d1f80e8f80947606a3901d1980e8c80d46203a30690b301a5380d25c0b86b05c3182e16c09096068490342183a10409076038330341581a08c0d8fc0dc7a0363b0371c82b8d406c6601e2f00f168078ac0db76035a701e9e80d4ec03a5d01d2d00e9580d4aa06a3906cbf00e5e81b2ec0397201cb5056598072bc0395d034a700e534272980692e01c9684e4b00d0920b8410341481e084070340e8190740c00e058070220dd6f06eb38371bc1b8d60dc6706e3185716c2b8ae06b6f035b581ad9c0d6c606b5b035ab81ad3c0d69606b47035a181a9bc0d4d607a6a0353381a9980d4c606a5b0352b81a93c0d49607a4a0352381a9180d4860796f03cb581e5a80f2ce0d96603cb181e56c0f2ae0794f03ca581e51c0f2860d86b06c3183a16c1d0960e8430341d81a0cc0d056068290341181e0840f0360781305cb00161b0170d01286402c3002e5c19a0f8088780443a02e1c0130a8ce56f662b382f1bc178d60bc6705e3182f16c178ae06a6f0753581a99c1d4c60ea5b0352b81a93c1749606a4705d2182e588172b40b9420349502e1bc0b0dc0b86b0443502e19c110cc0b86302c3102e16c130b40b85704c2b02e13c0709c0b84b0242502e11c0908c0b84301c2101a076c0adf5d567ab237d491ae9c8cf454639da2dcd915c0d6df3536e9a1b5cccda80d6cf2f366961b1cacd8a4e6b72635a035abc94d580d69e03b4e8d1a5c44d280d68f0a346801a180ed09e44cccf23e034b7bb85adce2d406967728b338458dbe2b606957034a7b7452dae29406947688a334050d9e2520e86b0743183a16c1d0960e8430341d8880e41d066cb0310340d8e40641d0261601104633023178156de08b6b045b382ad8c136be04b5d04dad80ed64136ae04b5504da980ed44136920aa6f0453382697c254ba09a5704d2a8269142f47e0ba37054b78225ac112ce0a96304caf81a574132b60795904cab81a554132a60795104ca483a4fc172760b93706c998364ac1d24e12d6f046b380f18c078c404c5b04e2d01315c098ac03b6b045b5012d9c096cc03b6301dad812d5c0969e04b4e025a683e9bc114ce13a570252784e9340948e04a4501d1f8128dc1b2de0896b044b383658c1b2b60e957024a781a5340929604949024a3812514092860794101c9f8124ec0926e0393306c9583a49c170c40b85a07eb782359c178de08c6b0463383f18c2f8b60bc5707dad826d681f6ae09b5607da780ed381769604b4a05da3812d181f68603b42045330228f81b2de0896b044b383658c1b2b60e957074a782e52c1728e0d9430749f81a4f41b276079390749b81a4d41b2660793106eb782359c178de08c6b0463383718c2b8b60bc5706db7822d9c2b6ae17b4f05da381e9bc0f4d607a6a03d338229980f4b607a5703d2781e92c0f48e07a4303d1d81e8dc0f2de0596e03cad81e5680f2ae0995603ca780e5380f2960494a03ca38125180f2860394203c9d81e4e80f26e0e93603c9781e4b80f25a0d8620742d0375bc11ace0bc6f0463582319c1b8c615c5b05e2b836dbc116ce14b570a5a782ed1c0d4c605a620352d8269680d4ae06a560352780e9380d49604a4a035238129180d48603a420351d8368e80d46e06a36034b58225a80d2ce06966034b181a56c0d2ae0694f034a581a51c0d2860693b0349b81a4bc0d25c0692d096b782359c178de08c6b0463387318c438b60bc5707db7822d9c316ae17b4f05da38369bc114d608a6706d3183696c1d4ae0ea4f05d2582e91c1b4860da3b0751bad4589642b40885b5782d04a15d920ac0b84f01c2702212d260940b8476402302210c070840883b2881d03e0dd8e06c0d82f630170220ac620540d8276281302208c24044b501d02e3700f188078b40ac5604dad026d58076940fa3d07d1a81a4f40f2720693503c988161a8070940883a05c090175f807afa03d7501eb900f5a815acc05c7601e3a80f1a8158cc03c5e01e2e80ed341f68a03a4d06d24836914074820597a01cad00e528172900b92202c3502a198070b40385601c2900e1180b08ac304402c1d03e0d81b05c0582a06c130160880b03a0ad7d046ba82f1f4078f208c7501e388171b4118ca05b7e02db702ad581b4fa08a790453a8369c41b46a0596a08ca5036488110fc0587d0d43e016168150ac0384e02c2504e118070840d82e02c150360980b0440581d02d37016988154b40aa5606d1d03a8d8132b40995601ca70125280928c0394207c9d03e4d80b2540586a0742501e088110240681002dbf016df4116ea05b72055b502ad981b6940eb4602d3b0229d4114d40aa6601d2f022968174ac03a520452503e9180b47c05a3d02cbd03a5680f26407922044900161a8150cc0385e02c2d2e8158070a40584a07c230160e80d06c0583204413016095800480581d 16 65535 6 63 11 2047 21 2097151
def cc_36_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xf596f580f580f403f204e024d88fd605d600d404d381cf88a8cea880a5869c9285ae8403840080087f027f007a0a61b151a0363732873280289414a811860023 0xdd6e13d6d08b5608b5505a6e05a62ff25913a510aa4a0aa4613a39f62310d96e0d9620d95a139560493a049360d86e0d8620b8190b8110694c079400e84005a6c0aa54079280e82805c5f05c5705b5f05b5b05b5705b530ab4b0ab4705a5f0aa4b0aa47fd23ffc23bfb237fa2330595f0595b0595a05957059560794b069470693f0793b06937079330792b0585b058530a84b0e83b0e8330e82b0e8230681b0781305b6e0da6e14a6d13a4a13a4606a3e08a3d0696e0d94a069460892a0d86e0d862068190d81113c6ce337008a6813a600694405a6c08a64069440e82805a60f646cf537006b44f426c08a64069440d9280e8280dc6f08c670dc5f08c570db6f08b6b08b670db630db5ffe35d08b5b08b570db550db5315b4b15b4706a6f05a6e08a6b07a6906a670da630da62e2261f926006a5f05a5e08a5b0da5906a570da5305a52f825115a4b0aa4a06a470aa4606a3ff723b06a37f32330696f0d96e0896b07969069670d9630d962079610695f0895b0895a06957089560d9530d94b069470693f0d93b0d93a06937d21360d9330d86e0886b0d8630d8620885b0d8530e84b0e83b0e8330682b0e8230681b3a0190d8130d8110395c049540493c03938f11340493005b6e09b5a09b5603b4e04b4a04b4603b4208a6607a3605a340696d06966069650694e07942069290b8390b83105c7e06c7605c720ac6a06c6603c5ef045a06c5603c5208b7606b4e06a7e06a7d06a7606a7506a7407a7207a6a06a6606a5e07a5a06a5607a5206a3907a3806976069750796a159660395e0795a13956039520694e0794def14c07939079380692e0792d068490e84106829078210e81907811049540492c0492006c54ec27c08a7413954ea14c04928139240e82804b440793406b6606b4eea34204a4a04a46089660693ee91260b8290b8210fd6f08d670fc6f08c6b08c670fc6318c5b18c5706b6f05b6e06b670fb6305b6218b5b0ab5a06b570ab5606b4fed34b06b47eb34308a6607a3e0696706966069650795b0f9570f94f0794b0f94a0f94713946079430f93fe813e0f93d079290886b0e8630e85b0e84b0e8430683b0e8330e81b0e819078130e8110fc5f08c570bb5f08b5b08b570fb5317b4b0bb4706a5f06a5b06a5306a4b06a4706a3f06a3b06a3706a33089560692e0885b088570b8530b84b0e8470b83f0b83b0b8370b8330682f0682b068270682306d6f06d6e0fd6d06c6f06c6e06c6706c620fc5f08c5706b6f13b6d06b6b06b6706b6506b630fb5f08b5b08b570fb5318b4b18b4706a6f05a6e06a5f05a5e06a5b06a5906a5305a5206a5106a4b0aa4a06a4706a4606a3f06a3b06a3706a330696e089560692e0686e0686b0686906863068620e861e60600885b0e8530e84b0e83b0e8330682b068230395c04954e31440493c039380f9340493005b6e08b6a06b660ab5a06b5603b4ee334a06b4603b4206a3e07a3d0796a069660794a0694606929068390e831068190781105c7e08c7a06c760ac6a06c6603c5ee445a06c5603c520db7606b4e06a7d07a7a06a7606a7507a5a06a5606a390697e0697d0796a159660395e0795a13956039520694e0794d0f94c07935e21340692e0792d0f92c068490e84106829078210e819078110395c049540493c0393818934049300de7e06c7e0dc7a06c760ac7203c5ee045a06c5603c520db7606b4e07a7a06a7606a6507a5a06a5606a390d97e0797a0d97607972069650395e0795a13956039520694e0794d1894c068490e84106829078210e81907811 16 65535 7 127 11 2047 20 1048575
def cc_36_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xab0156029a4d2448ddd132226043468681013202040017a18bfd57232e405a0ab40168025dd32e46500be317032914472c82310401b16340801a0000 0x23c6f005b7002db6474da00d6c803b6006d3200e5a00d2c803b6804dac01a5b0072c013d7e91ab94895a827acc06c7e90a3d01b1da408e51f46a0363300f1780d8ba06c5c0262b01b154098a803c527b9bb01ad3a384fc0da7a06d3b04e9c8274d51b2660352b01a9540749c03a4d01d263b45e80d2ec0695d024ab01a5540d2a80693901c9483a1641d0a20684905c2083a0a41d0420681905c088131b0078c11445802d360129a0254c804a6004d2a0131f0078e11827c0253c0229d0094e004c6e01e3680f16a2c8ac04a6a0453300e9180948a0394d034a282e1240708212a548a2b744d1b8078c403c55025350229980748c04a4501ca681a51417092038418cab7c5d59c098de04c6e01e3581319c078c71546201e2dc49168098ae04c56025378169b8094d604a6a02533822998094c604a620252d812968094ae09a56025238129180948a0696f780b581a59dc82c6e015b034ab80e53c0d29a04947024a280e50c072560392905c3582e18c170b60484b0242480e10c170820482b05c1481208c090420681b05c098131b0258d004c6402e300271621a08004c7c0463c0131d21e8e10c04086a2fc3115c096be03b5b025ab80ed4c0769604b47034af81a56c0d2ae06953034a581a51c0727e0493b01c9982e17c170b60b85705c2982e12c1708e0483b0241b80e0cc0d0360681703409c415be1cace04c6f026370131ac118d404c670263301318c0b8c404c5b04e2d01315c098ac04b6f01db5812d9c076c603b5b025ab812d3c0969c04b4d0252701a5bc0d2d606967034b181a56c0d2ae0494f024a701a5340727e0493b01c9982e1ac170c60b85b0242701212c09092048430242102e106160800483b01c1981a06c0d02606c6c036323d8dd2126c804a4c034b201b1b00d8c804a4c01dae04ed52064f808a740251e00e8e02746803a30034aa03a0a0076b813b547a9a20169f01b4e804a3c01d1c0368d007460069540741400ed70276a809a640251e01a5501d0510337802db8016db0276d006b64025b03d09d01b4c8ec17803cb401a590096d009b58842bf00f5c807ad5075660363f4191e80d8ed054728223501b198078bc03c5d01e2e00f168078ac06c550362a3ccdd80d69d0227e01d3d0369d8074e403a6a8093300e978074ba06a4e01d26812931d62f40697601cae80e568072ac06955034aa01a4e4072540692909c9403a164070a2068490742080e0a81d0520e82801c1300e0840d0320e811 15 32767 6 63 11 2047 21 2097151
def cc_36_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xab09ab00a78e9a369a00998296cb96818a717df2732b676f601d5a1852dd44b9440242c5376e2a3528c5278526c31e62136c07ee078106450544034801090004 0x13f56e02d370229a8114cc05a6201d2300e4a4170520b82106eb702adb8156c403b4e01da10369980f47c0796a044b300e51a7a27c0793d05c0c81e04688cfc03d7a0aebb00f596828fc03c7a06e3b00f1c8078ca0ab7e095bd04add8156e403b5e01dad488d66246b003b5601da900ed44076a003b4e01da680ed3007695403499f1a400ed180d68a06b4401da100ed040768015a760ad1f0625e8312ec0395a01cab00e53407294079499e0a400e5180d28a0694401ca08564a41d0920384105c1c82e0c42f0321781102d2000e8c0256f005b7002dae4e8d600d6a805b50025a400ed02724a807958034aa01293027cfc0de7a06f3b4e19c807adc15c7a09e3b00f164156fc12b7a095bb02adc8276dc06b6d035b6012da8276d204b68025b301ad94096c813b629b9b0876d800769c04b4a09da4812d200968c03b42839a080ed002b4ec15a3e0c4bd0625d80d2da07969034b281e58409294049460ac9483a1a41d0c20b83905c1882e0641702205d6f02eb70175b40b8de05c6702e2f8171740b8ae09c5502db7816dac0b6ce05b6302daf812d740b6b603b5902dab812d540b6a603b51055a582ad1c0b4cc05a5602cb58165a80b2ce0596602cb181655c0b2ac06955034a581a51c0d27e0693b0349b81a4cc0b0d60586302c2d82e1640b0a6058510542583a0ec1d0660681b0340981b1f80d8fa06c7c0363b01b1d40d8e80dc720ae3501b1980d8bd2145a0362b419148116ec0db74035a701a9d80d4ea0da6a0ad3300e9781b4b413a5601d2901a9381b49a05a4c0451c81e8e00d2fa06976034ba81a5d01b2b4069560349c81a4a40d0920e841074148360840d0320d811046b782359c118de08c6b0463382318c258b612c570353381a9980d4ca08a5b0452d02295c134ac08a4f01d2702292c0949408a470252302290c074840696f034b681a59c0d2ca0896306cad81a55c0d29e0d94b034a383650c11256059290443582218c1d0b60e84b074218220ac17052088230441081a06c1b02608c5b0462b82314c116be08b5b045ab822d4c1369e09b4b04da3826d0c0d2be0695b034a981a53c0d28e069430349f81a4ec0d26e069330442d82214c13096098430741d83a0cc0d036068130262f81316c098ae04c53045af822d5c0969e04b47034af81a56c0d2a60494f024a581251c092860693b0349b82216c110a60484b0242182e0ec0d036068130462f82315c116be08b5b045ab822d4c176960bb47034af81a56c0d2a60694b034a381a4fc0d276069370349982216c110ae0885305c2582e11c1707e0b83b05c1b82e0cc0d036068170340981b5bc0dadc08d6d0363781b1b8138db3246c0363381b1940d8c408c5f0462b81adbc0d6dc04b6d989b601adac076d206b67025b281ad8c0d6c403b6101db0022d7c116b608b57045a984ad2c2568e06a6e034b781a5b80d2da0695f034ad81a54c0d296069470349f81a4ec0d26e069330343701a1ac0d0d2068630343102e186600c00885b0442983a12c1d0760e8330340d81a04c116d009b5802e3e01b1d0114980697403c940171f80d8fa05c7c06e3d01b1d80d8ea06c740563501b1980d8bd2045a0362b4151481b6ecf8374035a701a9f80d4fb2826a9713300e978274b413a5601d2901a9381b49a08a4c9691ab888d00d2fa0f97a034bb01a5d40d2e8dc15a034ab01a4e41f2540692907c9401a1241d0820e8290741081a0641d02205d6f02eb38171bc0b8d605c6702e3182b16c158ae05b6602d378169b80b4da05a5b02d2d01695c134ac05a4f01d2701692c0949405a470252301690c0748405a357c91a0165bc0b2da0596b02cb501659c0b2cc06965054ad81a55c0d29e0d94b034a383650c0b2560592a03c948161ac0b0c60a85b0742583a10c0b0560b82902c118160840d0360d8130363601b1902b6c806a64034b2056de00b6e006b6406d3201a5902549807a3403c944a99f80d8fc15c7a0363b02b1c80d8ca06c640362f47d1680d8ad044520adbb01ad3a524fc0da7a06d3b4a09c80d4ca03a5e09d2d04e958074a41897a034bb01a595b62b4069560349c81a1241d0820e8290741081a0641d02209d6e0563782b1ac158ce0ac63055b30269bc0b4dc09a6b0453502699c114cc09a6302d3101a9541349e03a4e04d258129281348e04a4604d2180e9080d2de0a96b054b501a59c152cc0a963034aa81a53c2b296069470aca182a1ac150c60e84b074218260ac170520982304c1081a06c1d02606d6f02eb701b5ac11ad406d67036b301b58c0bac406c5e055b782adac156ce0ab63035af812d740d6b603b59035ab812d540d6a603b510553301a9780d2de0696b054b501a59c0d2cc06963034af81a5780d2ba0693f0349d81a4dc0d2660a86b0543181a16c0d0b20685305c2883a0ec1d0660681b0340980e8f0078b806c54921aa00e9300d2a803c5c0362a00e9300d2a91e37c045ba00e970094a804a3c01d1c4748d00946005b7c06dba00e970094a8e32440251e00e8e01b46804a3004db200e970094a803a38 16 65535 6 63 11 2047 21 2097151
def cc_36_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x829077eb77c07646758371516b196653577c570152144e8e403a39d938c4325a23bb21c721421e0d1e001e00179a1780135104bb0306030002c1004a00010000 0x1badc08b6602d3700e9380949404a4601d210225a8112cc0d94a6a8a301e4a4170520b8211e00c8360441bafc0dd6e09e3e80f1e41b8ea03c7106dbf01adf40d6f808b7a06dbc822de0116ec06b75035ba036dcabe6e35e37002db7022da8116cc05b6201da745cd2a1c68c03b42045330368f80d2fa07979034ba81e5c4112d40896606ca53505181b2520d8790743888c0e5980623b01906c0881adf0136f006b74ae1b8012d2007680ff3740252601e8e0074dc06a6a0353300e988134b409a5601d270129280948c03a42024a5012518092520b82905c1082e0641702205a6e02d310129780f4b204a5203d28812940154940aa460251d04e8e40946d0923107cb503e598272bc0795909ca901e544092740493605c1482e084170320b81102db7016d88156b40ab56025a5012d181b4cc07a3e034b501a598092940494609c9f01e4f40f2520b83905c1882e0640f02203e7e01f3e84f5b6b6aca0dc7a01e3c8371d8078e20dc6606e32816df8116f408b7602db9012db80d6da04b6c09db5568da6b26d013b66035b281ad90096c413b61025b002ad68156ac03b4e025a504ed240969004b4601da1420d04076800da767f13a04e99ab04c80da3e07cbd03e5d80d2da1396a03cb4d5c5a0272cc06965034b201e584092940494606c9483a1a41d0c20b83905c1882e0641702203a4c06e3700f188078b415c56045b30169b8094d404a6602d31026968134ac03a4e01d2500e918074840896a044b300e4a4170520b821045b5022d980769c03b420453301e8f8092d40896601ca500e5181f27c0793d05c0c81e0441bafc03d7d01eba80f5c807ad415d6606e3b00f1d4078d415c6601e2f00f1740b6fc08b7a045bb016dc8156d40ab6601daf00ed68076ac03b5201da700ed340769803b4aaa9a4d50d200768c06b45035a200ed080768203b400453b0368f8112f40897601cad00e5580729a0394a03ca4d4c5200728c06945034a200e5041b2520384a0742483a1200708c0384105c1c82e0c42f0320d81102db7022da8116cc05b6204daf04ad68256ac09b5201da7012d280968c03b42045330368f8112d40896606cad04a558092940494606c9482e0e4170620b81905c08836dd01b69804a4c024940371b81b8c415c5a09e2b022d980b4dc03a6a01d33016988134b409a5601d270129280948c03a42044b5022598092940494606c9c8124a8092520b82905c1082e0641702203e7e01f3e8375f82bafb5157c06eba8375c81b8fc13c7d06e3700f1a41b8c403c610ae2d04f1581b6fc06b7d035be012de81b6f204b78025bb01add4096e80db72a81b8d3cdc00b6dc08b6a045b3016d88156b40ab5601da7012d280968c03b42045330369901b47c0697d024bd01e5e41f2f004976034ba81a5d00f2e20896a044b30125280928c0d92906c3c83a1c4170720b83105c0c82e0440d6d809b68035b2076d80136a91634801da000e9300f47004a6e0353501a998094c409a5a04d2b00e9380749403a4601d2100e4a4170520b82101e3680f1940b4dc05a620552d02a9580749d2424901d2100e9040748003a3e03d1c80e8c80746203a3007cb503e5980729403946a509f01e4e692264079310bc0c85e0440b6dc05b62055ad02ad580769c03b4206d3301e8f80d2d40696601ca500e51a8e27c0793d03c9482e0640f02203d7d01ebd0375d807aea13c7e01e3e80f1aa9a8cc03c5e01e2e816df8116f408b7602db902ada8156cc03b5e01dad48cd662a6b003b5601da900ed44076a003b4e01da680ed30076954c349a59a400ed180d68a06b4401da100ed04076800da7601d235209101b47c0f97a07cbb00e568072ac0394d01ca501e5268c29003946034a281a510072820d9290742480e104170720b8310bc0c85e0441b8c91435801da84fcd20076800d94802d28016db2866d006b6402db044cd200768015a74a113201e5a00d2c803a4c 16 65535 6 63 11 2047 21 2097151
def cc_36_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xa860299909fcd65f40912d63b928c6521e277f30de2b4722d1b031668b181b15ca7958b4504bd2aad446c9031d3a6ccda9e304cca832244b87c2a192bc4d2f0deac1b39002d40001 0x375a81bacc15c6e01dac80ed440768a08a6a0453300e966fc4920795903ca880e4e80726c178190ac088575bc1bace03c6f01e3580f19c078c603c5b01e2be08dbc0b6dc0db6b045b5036d9c116cd8136302db1600d6c136b57f35704dab00ed3c0769c0da66be92b00e9380747c0d96f03cb583659c0f2c60795b0a4ab80e53c072960394a01ca380e5180f2760493903c948361ac2f0c61785b01c2580e10c2f0760b8390bc1982e0c4210361781903c0985e0441bade0dd6701e3780f1ac078ce03c6301e2d80f15c1b6de0db6709dab80ed3c0768e06a6f03d3581a99c0f4c607a5b0352b80e93c0749c03a4d01d238129140748603a4203d1d81e8e80d46e13a36024b78165b8092d60496a024b3822598092c604962024ad812568092ae0995601ca380e5180928a0493b0249d0124dc2726c0392f01c9700e4b4170d60b86305c2d80e12c070860b83b0341581e08c090360b819024098120442bade0dd6701e3780f1ac078ce03c6301e2d80f15c236de0db6708dab80ed3c0768e0da6f03d3583699c0f4c607a5b0752b80e93c0749603a4703d1d83a8dc172d40b96205cad00e528072840b93a05c9501e488170de0586e05c358221a8170ce0886605c31816188170b60985a05c2b826158070860384205c1d82e0e81706e1083603c118120880703a15c5d0ae2a80edb4076ca03b5d01dac80ed54076a20da6606d2b01a5740f2b20695503ca8842174170b21085505c288575b81bad40dd660aeb10571b8076ba03b5901daa80ed440768a0da66034ae81e5640d2aa079510842e82e164210aa0b8510842285717c1b8ae03b5f01dad80ed5c076a603b4b01da3de497c1b4af7824701d1f80e8dc1b2be0795b06cab81e54c0f2960e94701c9f80e4ec0726e0393303c9583a49c210be0b85b06c2b82e14c170961084701c1f80e0ec070660b82b0841381e07c17036078130aeb783759c078de03c6b01e3380f18c078b603c57c51b7836d9f126ae03b4f01da38369bc0f4d60da6703d3181e96c2b4ae03a4f01d2680e92c0749403a4701d2361c9140f476d023701cb7e185b8072d60396a01cb3e10598072c60396201cad80e568072af8315601ca780e5380729a0393b01c9d00e4def826c0392fbd89700e4b41b0d6bd0630ec2d80e12c070865603b084158fc0a40f0461802101c0d80e06af40337701801c0b00e04c0702203e7e01f3e84f5b42baca0dc7a01e3c8371d8078e20dc6606e328369e81b4ec06a6d06d3501e9a40f4d013a66035328529900f4c204a4a025230368d40b2fc0897a044bb0165c8092dc0d96d024b60365a80f2d20796809cb3036594292c80496203cb0812580152b40a95601ca70125280928c0394206c9a83a1a41d0c20b82905c1082e0641702203d7d01ebd0375d807aea0dc7e01e3e80f1a82b8cc03c5e01e2e8369e81b4ec03a5a01d2b00e9340749407a4903d2400e9180d48a14a4401d208368d40b2fc0897a044bb0165c8152d40a96601caf00e568072ac0395201ca700e534072980394a03ca481e5200728c0d9450a4a200e508072820394006c9a83a124070821782906c1082e0641702215e7e01ebd0375d807aca15c7e01e3d0371d8078e403c650ad3d0569d8074b403a5601d2680e9280f49207a4801d2301a9142948803a410ad1a82a5f8252f412976054b900e578072b40395601ca900e5380729a0394c01ca501e5240f290039460a4a2852510072840394101ca00564d41d092038410bc14856084170320b81109f3f0379e81bcec15e7201eb70371e81b8ec03c590ad3d0569d80d4da07a690353281e9840949404a460ad1a82a5f8252f412976054b904e5b8292da1496c024b501e5a4092d00496609cb2812590272c40796103cb000e538092940494601ca10564d41d0d20e86105c1482e084170320b81106eb782359c1b8de08c6b0463383718c2b8b615c5703d378169b80f4da07a6703d3281e98c0b4c407a5b03d2d01e95c154ac07a4f03d2581e91c0f48607a3503cb38365980f2ca0795b03cab81e53c0f2960794a03ca384e5180f2860793503c978164b4110d60d8630842d84212c210860782b03c1181e06c210320781303c0883717c118ae0bb5f045ad822d5c1b6a615b4b05da383657c0f2b60795303ca583651c1b27e0793b05c9b81e4cc0d24a0785b0442b82e14c170961184705c1f82e0ec1706e0b83305c0d83605c0f02607d6f03eb701f5b41b8de0dc6e036338371881b8be08c5706db784edb40d6d606b6706db2836d8c1b6be08b5b045ab836d4c2b69615b4706cb78365b81b2da0d95f02caf01e56c0f2a60595203ca582a5281b28e0a94606c9f81e4ec1b26e07933034928361b80d0d60d86906c31836188230c3700600442d83614c1d0960e83b0741983606c0f0260dd6f06eb38131bc078d604c6701e3180f16c098ae07a6f03d3581e99c0f4c607a5b03d2b80e93c0749c07a4d0252381e9140748603a4203d1a81e5bc092d60796a03cb3836598092c60495b03cab81251c2728c0794503c9a80e4bc0725a0b86b05c3182e16c090960384303c1581e08c0f036108190240981e0442bade0dd67026378371ac1b8d404c6706e3304f18c278b604c57025b780edac096ce03b6301dad812d5c0969e07b4e03da68365bc0f2d60d96703cb181e56c292ae1394f09ca70525340727e0393e0249d80e4cc072640692505c3582e18c170b60484b08c2482e10c230820483b01c1982e06c0f02605d6f02eb70175b40b8de05c6702e2f8171740b8ae09c5502db7816dac0b6ce05b6302daf812d740b6b603b5902dab812d540b6a603b51055a582ad1c0b2d60596a03cb481659c0b2cc0596302cb081655c0b2ac0695503ca582a51c1b27e0793b06c9b81e4cc0b0d60586302c2d82e1640b0a605851054258720ec390660d81b03c0982317c118ae08b5f045ad822d5c116a60bb4b05da381e57c0f2ae0795303ca581e51c0f27e0793b03c9b81e4cc110b6088570442982e12c1708e0b83f05c1d82e0dc170660781f03c0d81e04c11ade08d67046378231ac118ce08c630962d84b15c0f4de07a6703d3181e96c0f4ae07a4f03d2581e91c0f48607a3503cb38225980f2ca0795b03cad01e55c132ac0794f01ca701e52c0929407947024a301e50c072840793503c9781e4b80f25a0886b0443184216c210961084303c1581e08c0f0360781a05c0cdac0600f02c0781303c0881f16c118ae08c53045af822d6c116ae08b5304da7826d2c1368e09b43044af81e56c0f2a60994f03ca582651c0f2860d93f03c9d8364dc0f2660885b0442982612c130861983b0cc1983606c0f02607d6f03eb701f5b4118de08c6e04e36da51b0118ce08c650463102317c118ae08b6f025b6822dac076d208b67025b2822d8c076c208b5f045ad822d5c116a612b4b095a38225bc0b2da0895f03cad81e5640f2a60795103ca583651c1b27e0793b06c9b81e4cc1b24a0886b0443482218c170c20885b0442984a12c3d0761e83306c0d81e04c0bade05d6702e378171ac0b8ce05c630562d82b15c0b4de05a6b02d3501699c0b4cc07a5b03d2b81e93c0f49607a4703d218165bc0b2dc0596d02cad8165680b2ae0995602ca780e5380b2960494a02ca38125180b2860394202c9abe44d00b25e0792e02c968161ac0b0c60a85b0842584210c0f0560782302c0d82e0640b0260581104eb702b1bc158d60ac670563181e9bc0f4d607a6a03d3382a9980f4c607a4f03d2581e91c0f4860796f02cb701e5ac0f2d407967044b301e58c0b2c40795503ca780e5380f2960494a03ca38125180f2860394203c9a81e4bc0f25c0792d0543582a18c210961084303c1581e08c0f0360b81903c0981e04413ade05d6e04eb58235a813ace08d6604eb18175880f8bc0ab6f055b582ad9c156c609b5f025ae826d6c076b209b57025aa826d4c076a20a96f03cb582a5a8152ce0a96603cb181e5242927e0793b0a49b81e4cc150d60a86304c2d826164130a60b8510cc1d8660cc210360781306eb783759c098de03c6b0263380f18c078b604c5703d3781e9ac0f4ce07a6303d2d81e95c0749e04a4701d218125bc0b2dc0496b024b501259c112cc04963024b101256c092b40495704cab01251c0928c049450249a8124bc0f25c0492d05c3582e18c170b60484b01c2181e0ac0f0460481b05c0c81204c0902215d6f06eb38131bc098dc04c6b0463501319c098cc04c6302e3101316c138b404c570262b012dbc076d604b6701db180ed6c096ae04b4f025a7012d341b2de0796b06cb381e58c0f2b61495701ca780e5340727e0493b0249c80e4cc0f2620b86b05c3182e16c09096048490242182e104090760383305c0d81e04c2bade0dd6705e3782f1ac178ce0bc6305e2d82f15c1b4de07a6b06d3381e98c0f4b60ea5705d2781e92c1748e07a4305cb102e568172940792205c378161b8170d60886a05c33822198170c60586205c2d826168170ae0985605c2780e138170960484a05c23812118170860384203c0e8575bc1bacf7546f06e3583719ee88c77345bb922b8369bc0f4d77126a06d33dbc9980f4c607a5b0a52b85293c0f4976e24a0a523db49180f486cf23506cb7db05b80f2d76a16a06cb3da05980f2c76716203cadd98568292af651560a4a780e5380f2976414a0a4a3d8c5180f286039426789a8361ac3d0c61e85b0f42587a10c210563e02903c1185c084210376201903c098100441baec0dd6609e3680f1a4278ca03c61a222c816df8116f408b7602db9016db80d6da05b6c095b5056da4256d012b66035b281ad900b6c52836102db04a8d64136b003b4e8c9a5440d18076840da76095330569901b47c0f97a07cbb01a5b4252d4079690c4b404a5980d2ca0696403cb08365642b294d614606c9483a1a41d0c225039670188f40642b02208a4c 18 262143 7 127 11 2047 21 2097151
def cc_36_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xdb49ed8076b03b580d747656cb152d752bb48c5a402d2015d97a3d64d4963a611a858d4045a21f86adc4060daa9ed12e427db32ce4116a0409607b102c200a1802060002 0xcea2ee7d154096da04b65025ae812d54274da08a6a0453304e994094ba08a5a0452b012954094a80695d034aa82e164170a204a54034a26755bb38ac59b46e025ae812d540968a08a6a045330129542748a0695d034aa82e164170a3a356fd02b38131bc078d604c6701e3180f16c098ae13b6f02db704edac116d413b67045b304ed8c0b6c413b5b04dad04ed5c136ac04b4b025a56789bb344ac04a460251b01a5bc292d6069670a4b185256c0d2ae0394f024a580e50c0727e0393d0349282e1ac170c60b85b0242580e10c170760b83905c1982e0c4170520681b05c098131b8078d403c6602631027168138ac04b4d01da4812d140768214a4d0a52281a5b40d2ca0394d02ca480e5140b282069390349882e1241708205d7e046bd01b5d80bae40ad6a036b301b1780f8ba14b5d035aa81a9f80d4fa06a7503d3901e9a80d4cc03a5e01d2e80e9380d49203a420352081e8e80d46c06976034ba81e5a82b2cc0695e03caee605700729c0494a024a300e5080f274149360349701e4b40d0b20e85105c0c81e044078dc04c6a0263300f188138b409c56025a680ed240968a03b410a5268529140d2da0696501ca68165240728a059410349c81a4c40f2540692605c2482e1040b8dc08c6a03633017188158b406c56035a701ed372a49a06a45ca12081e5a80d2cc0394e01ca680e4f80d272039320349881e4a80d24c06849074208175f811af406d7602eb902b5a80dacc06c5e03e2e852d740d6aa06a7d03d3d01a9d80d4ea03a5e01d2e80e9380d49203a420352081e8e80d46c0697e034be81e5a82b2cc0695e03caee585700729c0494a024a300e5080f27a0793a0a49b01e4d7262680692e03c9681a1641d0a20b81903c088379f80dafc0dd7a036bb02b5c80d8bc07c5d0a5ae81ad540f4f406a760353280e978074ba03a4e0352480e9080d48207a3a0351b0365f80f2f40d97603cb901a5940d2bc0795d0ecae00e538092940394203c9d0524d80d0b20e85105c0c81e0441bade0dd67026378131ac098ce04c630262d81315c1b6de0db6709dab812d3c0968e06a6f0353581a99c0d4c606a5b0352b80e93c0749c03a4d0351d81e8e80d46e06a36024b78125ac092ce04963024ad81255c0729e0493b0249b80e4bc0725c0392d05c3582e18c170b60484b0242182e0ec0d056068230240d81204c172c00586c05c3404a1900b0c006a7c0853802e5c31c0f8088780443a02e1c0130a98f56fc6ab38131bc078d604c6701e3180f16c098ae11b6f08db3846d5c0769e04b470353783a9ac0d4ce0ea630752d81a95c0749e03a4e0252580e90c074840ea3b08d1d01a8dc1d46c0b96205cad0125280d2540b86f02c3702e1ac110d40b8670443302e18c0b0c40b85b04c2d02e15c130ac0484b0242502e0ec170740b83708c1b00e0ac070540481de42b7f0159c098dfbf46edf235ef51a8098cfb9466dba31ed518b628b7af45a0262beb9158096de03b6b025b380ed8c076b604b57025a7e40d3af669bab26fd4933e9095c2749f9924d02523c289140747e04a37034b7e5c5ac0d2cf92163c88ad81a55c0729e0394e01ca680e4fc0727c0493bc809c80e4cc07265871310a495db44a80d24ed112605c3582e18c170b60484b1382482e10f180820483b01c1982e0ac0d0360b8130aeb6857594078fa03c7501e3680f1a4078ca03c6106dbb036d980d4da07a690353281e9840749a03a4a01d230369140b2fc0397d02cbe00e5e8112ec0397507cba00e5c80b2dc0396d02cb600e5a8072d20396807cb300e5941f2c80396201cb080e580072b40a95601ca700e5341b25c0392d05c3482e1842f0520d82101c0d046066f20300381601c088579f81bcf40de760af390575f8078da03c6901e3280f184078aa0db760353681e9a40d4ca07a6101d2680e9280748c14a45054bf00e5e81f2ec039720c4b700e5b4312d80396a01cb480e5a0132cc0396504cb200e588072c20396001caa8265500729c0394d01c9adf44d02725c0392d05c3482e1842f0521582101c0d046066f00300381601c0883717c1b8ae0db5f06dad836d5c1b6a615b4b0ada383697c1b4ae14a470a51f8528dc0d2be0695b034ab81a54c0d2960694701c9f80e4ec0726e039330349581a49c170b60b85305c2582e0ec170660b82b0340d81a04c1bade0dd670263781b1ac098ce06c630362d81315c1b6de0db670a5ab81ad3c0968e06a6f0353581a99c0d4c606a5b0352b80e93c0749c03a4d0351d81a8dc072de0396b01cb380e58c072b60395701ca781a5380729b8814c01c9d80e4dc0725e0492e01c9682e1ac170c60b85b0242581a10c170760682b0341180e06c070340381601c0980f5bc07adc03d6d02e378171b40b8ce0ac6502e2f8171740b8ae09c5501db780edac076d203b6701db180ed84076be03b5d01dad80ed64076ae03b5501da980ed440769603b4702d378169b40b4ce0da6502d2f8169740b4ae0da550552380e8fc0746e0596f02cb581e5a40b2ce0596302cb081657c0b2ba0595b03cac81655c0d2aa05953024a881e52c1528e0393f01c9d80e4dc072660792b06c938161ac0b0c60585b05c2c81614c0b0a20a84b01c1d80e0cc390560d81b03c0980f16c078ae03c5301daf80ed6c076ae03b5301da780ed2c0768e03b430452f82295c1349e09a4701d1f80e8dc112be0795b044ab81e54c1329e0794b04ca381e50c0727e0393b01c9b80e4cc0f2560d9270442d82214c130960984301c1d80e0cc1f0560d81b03c0980f5bc07adc03d6d046378231b8138db8546c04633823194118c408c5f0962e82315c118aa03b6f01db680edac076d203b6701db280ed8c076c203b5f01dad80ed64076ae03b5301da880ed2c0768e08a6f07d3682299c114ca08a5f07d2e82295c114aa0fa4701d1f80e8dc112de0596d03cb58125a4112ce0696503cb181e584112be0795b03cac82255c0f2a60795103ca583651c0727e0393b01c9b80e4cc0f2560d927044358221a4110c60b8610442d82214c250960383b01c1983e0ac1b0360781304eb78175b813ad608d6a04eb382359813ac605d6204e3300f178076de03b6b01db380ed8c076b603b5901da482a9bc154ce09a5f0ad2e82695c134aa09a4501d1f80e8dc152de0796b054b381e58c0f2b60495903ca480e4fc072760393703c9585649c150d60a86304c2d826164130a60b85101c1d80e0cc330561081b03c09836de00b6e008b6406d320171f01b8e80db740452600e8d00f25009c64bf1b200e8e0136b015a6c 17 131071 7 127 11 2047 21 2097151
def cc_36_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xba975491a7e4d2c268c143df05eb08deae698bac5115f06ad055640a6e89291c7cb0329799400c30e4aae1f8b898c8470a23010f448740c0d5a0307018000a04000a0000 0x26bf0135f409af804d76026ba8135d01bae415d6a026b30131f4098ea04c5e0262e812dd8096ea0db6a0adb3012d781b6ba05b5c01da7012d280968c03b4209d2e8129541b47a13a35034be81a5d4072bc0395d01ca7012524072840694101c9e81a4e40726a0693106c9501a498090b20b85105c1c82e0c411ade08d67026378131b4078d604c670263280f18c078b604c57025b3812d98096ca08b5b045ad022d5c136ac03b4f01da7012d2c0969404b47025a300ed0c0768408a6f0453383e95c0749e04a470451f8228f41146e0fa35034b781a5b4112d606967034b282258c1b2b60695701ca781252c0928e0394301c9f80e4f411276059390349b80e4d4112660793106c958364a80d24e0f9260443582218c170b60484b01c218220ec17072088330441882e0ac0d0360b8130462d82315c118a604b5f01dad812d5c076a604b4f025a380ed0c114be08a5704d2782691c0747e04a37034af81a56c0d2ae06953034a781a51c0d2860393f0249d8124dc072660692b0349382216c110a60984b04c218120ec070660b82b0340d81a04c118be08c570462983ed7c1f6ae08b4f045a381297c094ae03a530252780e92c0948e03a4301d1d8128dc0d2be06957034a981a53c0d29606947034a181a4ec0d26e0392f0249581249c072460b85b05c2982212c110860b83b0241580e08c0d036068130462f82315c096be03b5b025ab80ed4c0769604b470452f82295c1f48e03a3f0251b81a57c0d2b606957034a981a52c0d28e0393f0249d8124dc072660692b06c9501a49c0d24c0885b0442b82214c170960b8470241d8120dc070660b82b05c1381a06c0d02e06813026b78135b811ada04c6f026370271b7788d804c6702632813188118be08c57025b7812db8096da04b5f01dad812d5c076a603b4b025a38129bc094dc0fa6ddd93601299c094ca04a620452f82295c1f48e03a3f0251b8125bc092dc0696d034af81a56c0d2ae06953034a581a51c0727e0493b0249b80e4cc0d2560d92a0349381a498090dc0486b0243481218c090c40b861dd03002216c110a60b84b0241d80e0cc170560681b034098231a0138b00696c03cb00135f809afa04d7c06ebd0135d809aea04d74056b5013598098fa04c750262f013174096fc04b7dd91b56e0d98096bc0db5d045ae00ed380969404b4601da104e974094aa13a3d09d1a81a5f40d2ea0395e01cae80e5380929203942034a080e4f40d272039350349884e4a80d24c0485905c2882e0e41706204c6d02632812db8136b409b5601da7012d280968c03b4202d3702a9580749c05a3e0349e81e4e40d26a07931034928720f8170721783205c1882e0c00bade05d67026378131b4078d604c670263280f18c078b604c57025b7812db8096da05b5b02dad016d5c136ac03b4f01da7012d2c0969404b47025a300ed0c0768405a6f02d3382a95c0749e04a4702d1f8168f40b46fb623502cb78165b40b2d605967034b281658c152b60695701ca781252c0928e0394301c9f80e4f40b2760793902c9b80e4d40b2660593106c9581a49c0b0d6058630542d81212c070860583b05c1c8160cc0b0620b82b0340d82e04c09ad804d64025b20571e00b8e004c64025b201a590256b9b467e026bf0575e809aec0ad72026b2813590098ca04c5e0262eeccdf81b6f40db76d91b9012d940969413a5d0252a84e8f42746a0696501caf00e5740729c0494901ca101a5040727a1392a03493012164170a20b83905c188275b8098aa05b6e045b5022d980b6c404b4a04d1f01a4f43307c0b8390bc1902e0c41706009d6e0263780f1ac098ce03c630262a826dbc0b6dc09b6b045b5026d9c116cc09b6302db1012d540969604b4a0553782a99c0749e04a4704d1f8268f41346fb0235034b782a5ac0d2ce0a963034aa80e53c092960394301c9f80e4f429256069270543582a18c090960384304c1d82e0e4130660983105c1581a06c1702604d6f026b70135ac11ad404d67026b301358c0bac404c5e025b780edac096ce03b63025af812d78096ba0aa6f0553381297c274ba04a570252a80e8fc0946e0696f034b581a59c0d2c60495f024af01a5740727e0493b01c9981a4ac0d24e0a86b0543181216c090b20485305c288120ec070660b82b0340d81a04c098f809c780263a6b51c33e4980697c03cb86a15b758aca05c7e0463d0231d80b8e405c6e026368131b01f8d413c6907e3403f198098ca04c6402e3104f1840b8c00ac5a0562b012df4096ea04b6d01db4812d94076c20db4e06da68369d81b4cc13a4ecf12601a5b40f2d20696503cb080e5380729a0393e06c9c80e4c81b2620b86905c308461242308204c6d02632812db8136b409b5601da7012d280968c03b4206d370569580729c0d94901ca10365040727a0793901c9a81e4c40d24ad312405c1c82e0c42bafa0dd7506e3f0131f4098f808c7a06e3c8231e0118ec04c750263a0371c8278e3aa47002e370231a8118cc05c620562d02b158096fa03b79025ba80edc4096da04b6506da7036d341b4fc0da6e0ad2b01a5f40f2f20697503cb880e5380729a0393e06c9c80e4c81b26206925690920361f8170f20d87205c3882e1c02309211841026360631a0098c805c60ce9260164c01f8f005c700262e69d160098a805c50ce12601e5600d2a809c580c62866c93350cfc0de7a06f3b6999cb4aafc0ac7e07e3d03f1d8158e413c6e026368131b0138d413c6904e34027198098ca04c640c63104f184318c004b6d01db4812d94076c204b5509da704ed342b4ec13a4ecd12601a5b40f2d20696503cb080e5380729a0393e09c9c80e4c8292620b86905c308461242308205b6c095b404ad900b6c009b58ce93666c950094c813b7c045bc022dd3446e1a127c 17 131071 7 127 11 2047 21 2097151
def cc_36_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a462532c932363a25884ca01407acb1d5ab6f4c59b44620996abb556a931494789901b93a8bcd2302c90099b1200cc604011ec446031120c3d8e0e81c3a000e604330d06cc00036 0xb6dc03b6a045b300ed88076b40ab5601da700ed340747be0239ef91a81e5a80d2cc0394a034a480e51807282039360349a81e4881d072038310340c81e0440b8fc03c7a0463b00f1c8078d40ac6601e2f00f1740769a14b450353e81e9e80d4ec06a7501d2d01a964074ac03a5101d2301a9140d2fc0697d03cb5056598072bc0395a01cab00e5480728c07945cc0a201e4f40f2741493603c9af784d00d25c0792d0742480e1040d0520782105c0c81e0441badc05c6e046350231980b8c403b4d0a5268529140d2aa0693901c9882e124170820de7e0563f00f1e81b8ec03c7201e2f00f1740769a14b4503d3d01a9d80d4ca03a5a0352c80e958074a203a46035228365f80f2f40d97603cb901a594072b40395601ca900e5180f28bdc14403c9d0524d81d092038410341481e08417032078110eeb787759c078de03c6b01e3380f18c078b603c5708db7846d9c236ae03b4f01da381a9bc1d4d606a670753183a96c0d4ae03a4b01d2380e90c1d47606a3705cb102e568072840b93a0349502e1bc0b0dc0b86b0443502e19c110cc0b86302c3102e16c130b40b85704c2b00e10c070840b83b05c1d02e0dc2306c0682b0241500e077f4adff656701e3780f1ac078ce03c6301e2d80f15c076dff436e01db580eda8076cff336601db180ed88076b603b5a01dabfc8d580769e03b4e01da6fbc9bfd64cfe625701d2780e91c0747e03a3d01d1bf888d40d2dfe116b034b3f7458fb62b60695701ca580e52bac2920394701ca300e50c072820393701c9b7304d429256069270743583a18c1d0b60384b01c2180e0efb40720383301c1883a0ac0d03640019074098640442bada15d650263e8131d4098da03c690263280f1841b6ec0db660353681e9a40d4ca07a6101d270369341b48a03a4202cbf0225e8112ec0597202cb70365b40b2d80d96a024b48125a01f2cc0d96507cb2016588092c204960054ad02a5582728c0d94501c9700e4b4170d20b86108c0c8360442bcfc0de7a06f3b0579c82bafc04c6d01e34813194078c204c5506dbb01a9b40f4d206a6503d3080e9382949a13a4501d2102a5f81f2f40f976054b90625b8272da1896c04cb50125a4092d00996609cb2826590272c404961024b004e5182728a0392e01c9682e1a4170c21181908c088375bc1bace03c6f01e3580f19c078c603c5b01e2b836dbc1b6ce14b5701da780ed1c0d4de06a6b0353381a98c0d4b606a5701d2380e9180948a06a3b0351b81e5bc092d607967024b181256c0f2ae0394701ca301e517102880493b03c9b80e4bc0725c0392d05c3582e18c170b60384b01c2182e0ec0d0560682303c0d81204c09ade04d6e026b68171bc0b8ce05c5f02e2e81715c138aa04b6f025b680edac096ce04b6501db1812d7c096ba03b5b01dac812d5c096aa03b5301da880ed2c0968e05a6f02d3381697c0b4ba05a5706d2a82a91c0747e04a3702cb78165ac0f2d20596702cb18165840b2be0595d02cad80e5640b2ae0695501ca980e5440f2960a94701c9f8124ec0926e0393303c9583649c0b0d60586302c2d82e1640b0a605851054258120ec070660b82b05c0d81e04c118be08c5b0462b812d7c076b604b5701da9812d3c0769604b470452f82295c1349e09a4701d1f8128dc0f2be0795b03cab81e54c0f2960794703ca180e4fc092760493701c9981e4ac0f24e0885b0442982612c130860483b01c1982e0ac0f03607813046b782359c098de03c6b0263380f18c078b604c57045b7822d9c1f6ae03b4f025a381e9bc0f4d607a6703d3181e96c0f4ae03a4f0252581291c0748607a3b03d1d01e8dc1f46c04967044b3012594092ba0495b024ad01255c132ac04955ea0aa01251c0928c049450249d8124e80926e0f9360249781e4b80925a0886b0443182e16c090960384305c1d81e0ac0f0460481b05c0c81204c0902208c5f0462b812d7c076b604b5701da980ed2c0968e08a5f0452b83e91c0747e04a37044af81e56c112ae0795303ca583651c0727e0493b0249b80e4cc0f2560d92a06c9383a498090b6088570442982e12c1708e0383f0241d8120dc070660b82b05c1381e07c170360b81703c098135bc09adc04d6d046378271b4118ce08c650462f82315c096de04b6d01db580eda4096ce04b6501db180ed84096be04b5d01dad812d5c096aa03b5301da5812d1c114de0fa6d04533822994114be08a5707d2380e8fc0946e0896f02cb680e5ac072d208967034b281e58c072c20895f03cad81e564112ae0795303ca881e52c1b28e0393f0249d8124dc072660792b06c9503649c1f24c0886e044358221a4110c60886205c30f48180110b60885305c258120ec070660b82b05c0d81e04c0b8be05c57025af80ed6c096ae03b5301da5812d1c0b4be05a5702d2982a92c1548e03a3f0251d8128dc0b2be0595b02cab81654c0f2960794701c9f8124ec0926e0393303c9581e49c0f2460585b02c2982a12c090760383305c1582e08c0f0360781302eb781759c098de03c6b0263380f18c078b604c5702db7816d9c156ae03b4f025a38169bc0b4d605a6702d3181e96c0f4ae03a4f0252581291c0748607a3b03d1b8125bc0b2dc0496d024ad812568092ae09956024a38125180928a0493d0249d8124e80926e139360249af404d00925e0792e024968161ac0b0c60a85b0242580e10c170760782b03c1181206c1703204813024088131bc078d604c6701e3182adbc156ce03b4f025a381e9bc0f4d607a6703d3180e93c0948e03a4303d1d81e8dc092de0596e024b58125a8092ce08966024b1812588092aa04947024a3012514092760493a0249b84e4d80925e0792e0249682a1ac150c60484b01c2182e0ec0f056078230240d82e064090260481104eb78175b813ad608d6a04eb382359813ac605d6204e37013178096de03b6b025b380ed8c096ae04b55025a282a9bc154ce09a5f0ad2e82695c134aa03a3f0251b82a5bc0f2d60a96703cb180e56c072b20794901c9f8124dc072660792b0ac9382a1ac150c60985b04c2c82614c170a20483b01c1982e0ac17036078130aeb783759c098de04c6e026358231a8098ce04c6602631817188098b609c5a0262b813158076de03b6b01db380ed8c076b603b5701da7812d380769a13a6f06d3384e95c0949e13a4d025238129140747e03a37034b781a5ac0d2ce06963034ad81a55c0729e0394e01ca680e4fc0727c0393b0249c80e4cc07264039310349584e4a80d24e0692605c3582e18c170b60484b0242481210c170820383b01c1982e0ac0d036068130aeb783759c098de03c6b0263380f18c078b604c5709db7816db81b6d608b6a06db3822d98276c605b6209dad826d68276ae09b56025a3812d181b4cc04a460251f0365bc0f2d60d96703cb181e56c292ae0394f024a380e50c072760393903c9482e1ac170c60b85b0242580e10c170760b83905c1982e0c4170520b81b03c098575bc1bace04c6f01e3581319c078c603c5b0262b846dbc1b6ce11b5701da7812d1c1b4de07a6b06d3381e98c0f4b60ea5701d2780e9380948e03a4301d2101e8ec214740ea370751b0125280f2440b86f02c3702e1ac110d40b8670443302e18c0b0c40b85b04c2d02e15c130ac0484b0242502e0ec170740b8370841b00e08c070440481d0aeb783759c098de03c6b0263380f18c078b604c57ec1b7836d9fae6ae03b4f025a38369bc0f4d60da6703d3181e96c2b4ae03a4f01d277589340948f9024501d2180e9080f4776e23a6e91bb5c8d81b2dfd516e024b5f4c5a81b2cfd1166024b1f3c588092b7ce15a0acabf345580928fcc146c80a28124eec827413937e589b00e4bc0725c0392d05c3582e18c170b60484b01c2182e0ec170560782305c0df28064090260701106ebb0375980b8fc08c7a0463b0171c80b8dc04c6d0263604b1a82b8d212c6809633013194098c805c62d9230817183688b209c58025b680eda4096ca03b6101dac836d381b69ba826d0ad32e949574649b10245034b681e5a40d2ca0796106cac80e5380729a0393e06c9c80e4c81b2621592a6b09302e1a4170c22a049c7820822d70072780793001da001e4c0170600dd6e025b700ed380969404b4601da16888f78c46a0393d03c9c80e4d40f2620b83905c188131f01f8f004c74d12386849300d2f80797001d180375b8118d408c6603da701ed378629c0794d01c9f00e4c80f255c2126084248421041bafc0dd6e06e3f0131f4098f808c7a06e3c8231e0118ec04c750263a0371cb8e8e3c547002e370231a8118cc05c62025be80ede4096ea03b7106da7036d37884fa0da75d0126c389141b2fc0697d034be01e5e40d2ea0d97203cb8f045c00729c0394d01c9f0364e4072640d93106c95350498170f20b87114024e3410409ade05d6e026b68171bc0b8ce04c5f0262e81315c138aa04b6f01db5812d9c076c604b57025ab012d540769604b4702d3781699c094be04a5d0252b84e9541548e03a3f0251b8165bc0b2d60596702cb181255c092ac06955034a581a51c0727e0493b0249b80e4cc0d2560692702c3581618c090b60b85902429812144150960483b01c1982e0ac0d03606813 18 262143 7 127 11 2047 21 2097151
def cc_36_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xc717dced6be5344b59618cac0a4425200485164024dbb8cbac65118a8801400887323f881e234e61655bb298294a049e0e4d041ad78cc14660031040bd9804b402000002 0x6d6f01b5b80ad6d01b1bc05c6e01b17c05c5e01b16c06c5901b14c05c5201b14406b6e01ad3806a6f01a9ac06a6701a98c0aa5f02296c08a5702a94c06a4f01a92c06a4701a90c0696f01a59c0a95f02255c0694f0525340694701a5141492f05249c0686e01a1ac0686301a1880885b02a14c0684b01a10c0e82b03a08c0e81b01b5bc06d6e01b5ac06d6701b58c0ad6202b1bc0ac6b02b19c0ac6301b17c06c5b01b15c06c5302adbc0ab6701ad7c06b57052d3c14b4701a9bc06a6b01e9a806a6701a99806a6301a93c06a4b01a91c06a4301a8ec06a3701e5bc0796b01e59c0796301e53c0794b01e51c0794301e4ec0793702a1ac0a86301a16c0685303a12c0e84303a0ec0682b01a08c0781b01e04c0ac6f02f1ac0bc6702b18c0ab6f046d9c0bb4f02ed1c06a6f03a9ac06a6702a98c06a4f02e92c06a4702e90c0ea3b01a8dc0a96201a4a80a86f0161b80b86b0221a80b8670221980a8630161880b84f00e1380b84b0121280b8470121180b84300e1080b83b02e0e80b8370460d80681d01b5be1656e02b5ae1556a01b59e1256602b58e0b5627f51780ab6f056dac15b6702ad8c15b5f828d7406b5b00ed6406b576b8d5415b5300ed440aa6f05699c14a5f82497406a574949560623f8008dc0696f0565adff16a01a59dfe16602a58dfd14901a4fc1593b01a4dc159330524ac0692703a1ac0a86301a16c2e05903a14dfc05103a0ec0e83303a0ac0681b03a04c0dd7603759803c6d00f1a403c6500f18403c59016df803b7a022dd803b72016db803b6d016db003b6a00eda403b6804ad9803b6504ad9003b6200ed8403b6000ed5409b5400ed3803b4d7a89b415a6579c95403a3d7948d40696d01e5a40696501e5840d95900e5280d94900e5180394100e4d81593502e1a40b8610760e40383107606415811012db00796000f5a40dc5e00edb403b6900ed9403b617909b5f92650125b4079690125940796100e4e80393602e1a40b8610760640d811790df003b7803edd003b700375f80dd6e00f1f403c7900f1d403c71036df803b7d7e0df003b7a00ede403b78022dd803b75022dd003b7200edc403b70016db803b6a022d9803b6200ed3803b4d7dc9f40da7500e8f5e323501a5f40797901a5d40797100e5280d94900e5180394100e4d80d93502e1e40b8710760e4038310760640d81100f5b809c5d02715403b5d00ed6403b5500ed4405a6e0169780aa4600e8d80695d01e5640695501e5440692502e1640b85103a0a403d6f00f5b803d6d0171bc05c6701717c05c5d01715c09c5500edbc03b6b00eda403b6700ed8c03b6100ed7c03b5d00ed6c03b5900ed5c03b5500ed4c03b5100ed2c03b470169bc05a6d01699ded26501697c05a5d01695df525502a91c03a3f00e8dc0596f0165b40596b01659c0696501658c0595f0125740595b01e5640595701a554059530165440a94b01a51c0393f00e4ec0393700e4cc0d92b01a49c0586b01618c0585b02e164058530161440a84b00e0ec0383303a0ac0681b03604c03d6f00f5b803d6d0231bc09c6d02319c08c6502317c08c5700edbc03b6d00edac03b6900ed9c03b6500ed8c03b6100ed7c03b5b00ed6403b5700ed4c03b5100ed2c03b470229bc0fa6d02299c08a6502297c0fa5d02295c08a5503e91c03a3f00e8dc0696f01a5b40896b01e5a406967012594089630165840695f01a5740895b01a55c0695502254c0d94b01a51c0393f00e4ec0393700e4cc0d92b01a49c0886b0221a40886302e1840885b02214c0e84b00e0ec0383303a0ac0681b03604c09d6f0175b809d6b0235a809d6702359809d6301758809c6e00f17803b6f00edac03b6700ed8c03b5b00ed6403b4902a9bc0aa6702697c1da5d02695c09a5502691403a3f00e8dc0696f02a5ac0696702a58c069570125540694500e4ec0393700e4cc1492b01a49c0a86b02a18c0985b0261640985302e1440383b00e0cc0e82b01a06c0e8137c4df003b78026dd003b707a95b5f056500f1f403c7500f1b403c6900f19403c61016df803b7d016df003b7a022dd803b7503edd003b72016db803b6d016db003b6a00eda403b6803ed9803b6503ed9003b6200ed8403b6000ed680ab5600ed3803b4d0369d80da6601a5b40796901a5940796100e5280d94900e5180394100e4d81393502e1a40b8610460e4038310520641781100f5b809c5d02715403b5d00ed6403b5500ed440495d01e5640495501e5440d93900e4c40692502e1640b8510375b805d6d00eda403b6100ed7403b550169b80aa4601a5b40696501a4940d86e03618803b6a022d9803b4e00ed340394a00e5180393601e4d40792502e064078110575f40dd7500f1f403c7900f1d403c7100f1b403c65036df803b7d7b8df003b7a00ede403b78022dd803b75022dd003b7200edc403b70016db803b6d7b4db003b6a022d9803b65022d9003b6200ed680ab5600ed3803b4d0369f80da6e0569580d97e01a5f40697c01e5e4069750365c8079717b05c00394a0365240394600e504039360364d4069250361f80b8790361c80b87103a1c01183900e0c41481903604405b6c00eda018b6400ed8009b5401652009b64016d7003b587a4d5003b5001e56006954016db012b64062d7009b547a99f80de7a0379d9e867279d5f803c6d00f1a403c6500f18403c5502adf803b7a03edd803b72062db803b6d062db003b6a00eda403b68026d9803b65026d9003b6200ed8403b6000ed5409b5400ed3803b4d0569d80696d01e5a40696501e5840394a0525240394600e5040393604e4d40b86902e1841183900e0c41481905e04405c6c04b1a012c6401718009c547911f008c780231d014c707955bde35670531bc05c6e0531ac08c6a05319c08c6605318c05c6205316c09c5a05315c09c5600edbc03b6b00ed9c03b6300ed6c03b5700ed2c03b4900e93803a3e01a5bc1496b01a59c1496305256c0695701a51c0494500e4ec0393a00e4dc0393600e4cc0692503a1ac0e86303a16c0e84b02e1240e84302e1040383b00e0cc0681b0520640e81305e04405c7e00f1e808c7600f1c803c6a02b19803c5e00f17403b4d052d1406a7e01a9f406a7501e9c807a6a01a99803a5a01a96403a5600e94403a4601a91407a3a01a8d80697601a5d40796a0565980395e00e5680395600e5480394601e5159614401e4e81493601a4b80792d03a1240384101a0a40782102e0640781101a5300e840 17 131071 7 127 11 2047 22 4194303
def cc_36_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xb440b2c6b2c0b281b106a62c9be98e7681f275b16d2265dd593353d553c053c05246510549203b382f6f24ea2481234519a7198018841649160115430aea002b 0x3b5c012d221b3408789701495c07a1421c24c00f1721b45402699004a4c01e4a01e82888d5b80ac6f0371ac0dc6702b18c0ab6f016db80db6b022da80db67022d980ab63016d8a2134f00ed3a1f34b012d2a1d347012d1a1a34300ed080da6601e8f80a96f01e5ac1896a03659c1896601e58c1494f01e52c1494701e50c079290361ac0a86307a12c1e84307a0ec0b83907a0cc0b83104206c0781302b1bc0bc6b02f19c0ac6302adbc0db6702ed3c0bb4702a9bc07a6b03699c07a6302e93c07a4b02e91c07a4301e8ec0ea3702e5280792202a1bc0586e02e1ac0886a02e19c0886602a18c0586202e13c0384e02e12c0484a02e11c0484602e10c0384202e0ec0b83a02e0dc1083601e0765756e02b1bc0dc6b03719c0ac6302adbc0db67950d3e4834702a9bc07a6b91c9a80da6791899807a637f4955db24f01e92d9124701e90c07a3b37c8dc0a96f9085b80796b9045a80a967900598079638c0589fd1558b853c0394e01e52dce14a8b051e2b14601e50c0394201e4ed6613a8904de191360361ac0a86326812c7504315c0ec1082b01e08c1081b8600640781302804405d6f0175b805d6d01715805b6f016dac05b67016d8c05b5f012d7405b5b00ed6405b57012d5405b5300ed4405a6f01699c05a5f01697405a5705295414a3f0528dc0596b0165a8059670165980596301655c0595601a5540694901a4fc0693b01a4dc0693301a4ac069270161ac0586301616c0b85901614c0585103a0ec0e83303a0ac0681b01a04c06c6701b19806c65022dbc08b6b022d9c08b63022d3c04b4d022d2c03b49022d1c04b45022d0c03b410229bc08a6702293c08a4d02291c0aa4503e8fc0fa3701a5bc0696d01a59c0696502258c0894b0165240693f0364ec069370364cc0d92b01a49c0886b0221a40886302a1840884b02a124088430221040e83b03a0cc0e82b01a06c0d81302316c08b5f022d6c08b57022d4c09b4f026d2c09b47026d0c08a5f02295c09a4f02691c0fa3f03e8dc0695f01a56c0695301a53c0693f01a4ec0693701a4cc0692b01a49c0885b02214c0984b02610c0e83b03a0cc0e82b01a06c06813022d7c08b5b022d5c08b5302297c08a5702e8fc0ba3701a57c0695b01a54c0693f01a4ec0693701a4cc0692b01a49c0885b02215c0885302e0fc0b83b02e0dc0b83302e0ac0b82701a06c0681701a04c06d6f01b5b808d6d01b1ba1446c01adbc04b6d01adac03b6901ad9c04b6501ad8c03b61022d7c08b5b022d5c08b5301a9bc0fa6d01a99c06a6502297c08a5703e8fc0fa3701a5bc0696e01a5b40695f01a56c0695301a4fc0693b01a4dc0693301a4ac0692701a1b80686b01a1a40686301a1880b86184c1800885b02214c0e83b03a0cc0e82b01a06c068130171b804b4d00ed2404b4500ed0405a6e01699805a4e8208fa042360165a80596601a5340794901a514079410364a40692502e1240b84103a0a40dc6801718009c5801a5300d94003a10005a6c0269500d92801a4900e828016d7c05b57016d4c05a5f01696c05a5701694e1023f83c8ee0e2378348cc0595f01656c0595a01655c0595601a4fc0d93b01a4dc0d93301a4bc0d92b01a49c0d92301616c0585303a0ec0e83303a0ac0e82301a06c0d8130171bc05c6e0171b405b6f016dac05b67016d8c05b4f012d3405b4b00ed2405b47012d1405b4300ed0405a6f01699c05a4f01693405a4a01691c05a468449160c24481c8fe032370165bc0596d0165ac0596a01659c0596601a5940a95901652c0594a01e5240693f0364ec069370364cc0d92b01a49c0586b03a1a4058630161840584b02e124058430161040e83b03a0cc0e82b01a06c0d8130131bc05c6e0131ac04c6a01319c08c6601318c04c62012dbc03b6b012d9c03b63012d1c04b46012d140aa6f04e99c04a4f01293404a4704e91403a3f0128dc0696f0565ac0696702a58c0394b00e5240393f01a4f4049370124d40393304e4ac0692702e1ac0a86301212c0b84901210c048410120ec0383302e0ac0681b02e04c0ac6f0171b814c6b0231a814c670231980ac630171880ab6f056dac15b6702ad8c14b4f012d3414b4b00ed2414b47012d1414b4300ed0406a4601a5bc1496b0565a8069670525980a96301a4fc1493b01a4dc1493301a4940e86b02a18c0e84b02e1240e84302e1040e83b03a0cc0681b03a04c04a4c016d7003b5804ed5003b5082095014e7e03f9e80fe7681d9c814d6e00f1b403c6900f19403c6102adf803b7a036dd803b72052db803b6d04edb003b6a00eda403b6801ad9803b6501ad9003b6200ed8403b6000e91803a360625e8149760525640393d01e4e40693500e4c40b86902e1840e83900e0c40e829036da003b4001a4f00d9300371e005c700131720545801315005c508109500694c03650006b5c0131b004c6401a53014e7e03f9e80fe7680d9c814d6e02b1f80dc7a0371d80ac720531b804c6d0131b006c6a0531a406c6801b19804c6501319014c6280918415c60012db403b69012d9403b6100e93803a3e0625e8149760525641494e01a5340694c01e52406945804508079410565000b86902e1840e84903a10406d6f0175b806d6702b58c05d6201f1780ab6f022dac08b6702ad8c0ab5f01ad6c06b5702ad4c0aa6f02299c0aa5f05697406a5702a95418a3f0628dc0696701a5980696502a57c0a95e04a5741293f01e4ec1293701e4cc0792b03e49c0886b02a18c0685b02a14c0e83b03a0cc0e82b03a06c07813 16 65535 6 63 11 2047 22 4194303
def cc_36_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x9b0336025e3cb819587194a32046408c8119022c1c5808908f37d7fa2ec44bc89508e3210af1f863f007818f001c0834102cf020e040004100608003 0x2361248f897007a508f457004958012550059508e84d004a3800e9023614c01e50005b6e00ed3804b4a012d1803b420169b805a668ec93a3a2460168f80596a0165980793901e4a40792502e0e40b8310420a63614c01e502350400169b009a5401e4a233028016d7c05b5b016d5c05b5301697c05a5701694e3823f8dc8ee342378c88cc0595f01656c0595a01655c0595601e4fc0793b01e4dc0793301e4ac0792701e48c0585b01614c1083b0420cc1082b04208c0781b01e04c05c6f0171ac05c6701718c05b6f016d9e3f34f8f0d1c05a6f0169ac05a6a01699c05a6601e93c07a4b01e91c07a4301e8ec07a370165bc0596e0165b40595501653c0394e01652c0494a01651c0494601650c039420164f40593b0164e8059378e44d8059358c44d00592f01e4b80592d0161ac0586304212c108430420ec0782b01e08c0581b02e0640581301604406a5c01e940049548884d009e7e02b1f803c7a02b1d803c7200f17803c5d00ed362f34501e9e80aa7601e99407a5900e94406a4502a5f80797a02a5d80797201e5940395a01e5640795800e5580395200e5440395000e518079450125100793a8984d80e84900e1041081901e0440394c8784d009e7e02b5f80ad7a02b5d80ad7201f17807c5d8b4d762835501e9e80aa7601e99403a5d01e92407a4102a5f80797a02a5d80797201e5940395e00e5740395c00e5380494a01e5240494800e5080794101e5000793a8944d80e85903a1440b81901e04404c6f0131b804c6b0231a804c6701319804c6301718804b6f00edac04b6700ed8c04b4f012d3804b4d02a9bc0da6701293c13a4d01291c04a4500e8fc04a3702a5bc0796b03659c0796300e53c0394d00e4fc0493b0124e40393301e4c40792b04e49c0b86b02a18c0484b0121240484302e1040483b00e0cc0b82b02e06c0781389c5700495400e4e006a5c8a45700e85089cd6003b50012d122224400ed7004b4800ed021e25c0279f80ac7e02b1e80ac7602b1c803c5e8a916a2845600f1480ab7601ed3807a7a02a9d807a6501e8e40a97e01e5e80a97601e5c8079658985780795a8945580795201e4e40793803a1240e84104206407811022da808b66026d6809b5600ed3803b4202a99809a5601e8f80a96a02a5980995a02655807929880d6003b50012d12222448709122045c01315003a4c 15 32767 6 63 11 2047 22 4194303
def cc_36_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xa68053402950b37a68e5b410c5c782bfc85f01af6055350a70552c1a96014b009f8c4f01a76053a029d004c44a600505566bae2a1794810a3024e861a5a072c005680005 0x169b00aa5401e4a25e1249740a005c5f01715c05b5f016d6c05b57016d4c0ab4b02ad1c05a5f01695c05a5302a92c0aa4798c8fe6223b97c8de5c23301655c0595601e5540794b01e51c0793f01e4ec0793701e4cc0792f01e4ac0792701616c0585302a12c1083b0420cc1082b04208c0781b01e04c05d6f01759c05c6f0171ac05c6701718c0ac5b02b15c05b6f016d9c0ab5703ed3c0fb4701699c05a6601e99407a5b01e95c07a4f01e92c07a4701e90c07a3b01e8dc0596f0165b80596d01656c0595a01655c0a95601653c0594b01651c059430164f40593b0164e80593703e4d80593596c4d00592701e4980586b01618c0a85b04212c1084303e0ec0782b01e08c0581b01604c05d6f02b59c05c6f02f1ac0bc6701718c0ac5b02b15c05b6f036d9c0ab5702ed3c0bb470169bc07a6b03699c07a5b02a95c0ba4f01e92c0ba4701e90c07a3b03a8dc0596202a5680b94a01e488058630161880a85b0261680a8570261580b84f00e1380b84b0121280b8470121180b84300e1080b83b02e0e80b8370420d80782301e0880581d0175bc0ad670171bc0dc6b03719c05c6302b16c0ac57016dbc0db6702ad5ecb34fb08d1c05a6faf09b407a6b9689a80da67b0099abe26501e96c0aa5777493c07a4b64891c07a4301e8ece12370165bebd16eaf05b40595b8c05680a957ae055ab614f00e5380594b73c52ab4147acc5180594300e50ab113d0164ed6713aaa04de97136a184d66513401e4be6412e9684b40d86b01618c0a85b26c12c770431600ec1082b01e08c1081b9640640581303004405c6f02b1ac0ac6701718c05c5f02716c09c5701714c05b6f02ad9c05b5f026d5e5634f94cd1c05a6f01e9ac0aa6a02a99c0aa6601698c05a5f01a97407a5b02696809a5702695806a5501694c0da4f01e92c0da4701e90c07a3b0368dc0596f0265b40796b0225a8099670225980996501658c0595f01a5740795b02256809957026558099558505500595302653c0394e01e52c0994701e50c0394201e4ec0993a0264de2313602a1ac0586302616c0585306612c198430660ec0d82b01e08c0981b01e04c0f96400e5300394000e5325667e02b1f803c7a0371d803c7200ed5803b460629e818a7605299403a4d01e92406a4500e9064517e03e5e80f9768fc5c81496500e5780395a00e5580395200e5380394d00e5300394a01e5240794800e51a5514504e5100394200e5040394003a124038410760e40b81902e0465125c01e9400f96492c5700795001f170049580125525156e01b1a808c669105ba3e16201a554069469405140493a0124d80b81902e04404a580129500695c01f1700495492d5b805c6e0231a808c6601718803b490125140b84902e1062915c94d9f80ad7e0375e80dd7602b5c803b5e00ed3818a7a0629d814a6594897806a5d93c97007a5901a9564e25201e94407a5090c5f80f97a03e5da3c1720525964d15e9305764a15c01256807959012560049568a0554049549245480795101e5400394e0125280494600e5080e85903a1440b81902e0440ad6e02b1bc08c6b02319c0ac6302adbc08b67062d3c18b4701e9bc05a6e01e9b407a6701e99407a6301698807a5501e93c07a4b01e91c07a4301e8ec07a3a01e8dc18a3601e59c0a96601e5940795501e53c0794b01e51c0794301e4ec0793701e4bc0592d0221ac0a86304212c108430420ec0782b01e08c0781b01e04c07d6f01f5b807d6d02b1b80ac5e036dbc06b6b01ad9c0db6302ad7c08b5b022d5c0ab530369bc06a6702a97c08a570628fc18a3702a5bc0d96e02a5b40a95f0165780795b01e54c0595201a5140a93f01e4ec0a93701e4cc0792b02a4a80a9270624980d86e01a1ac0d8630361880885b02a14c0e83b03a0cc0e82b02a06c07813016db003b68036d9003b60036d5004c6c0371a004c640171824414c01e50005d6f0175b805d6d016dbc05b6b016d9c05b63016d7c04b5d016d6c03b59016d5c04b55016d4c03b510169bc05a6d01699c0da6501697c05a5d01695c0da559148fe432370165ac0596a01e5a4059670165980596301658405957016558069550364fc0793b0364dc0793301e4ac0d9270161ac0586301616c0b85901614c058510720ec1c8330720ac0d81b01e04c08d6e0231bc08c6b02319c08c63022dbc08b6703ed3c0fb4701e9bc07a6701e98c07a4f01e92c07a4701e90c07a3b01e8dc079670225980796501e5540794f00e5380794b012528079470125180794300e5080793b01e4e80793703e4d80792f01e4b80792d0221ac0886304212c1084303e0ec0782b01e08c0781b02e0640781301e04407d6f01f5b807d6d0231ba1446c02317808b6f012db408b6b00eda408b67012d9408b6300ed8408b5f022d6c08b57022d4c08a6f02a9b408a6702299408a5f02a97408a570229540fa3f03e8dc0896f0165b40895f01e56c0795901e54c079510364fc0793b0364dc0793301e4ac0d9270221ac0886902218c0a86102216c088530860ec2183303e0ac0d81b01e04c0394c0165201394400e5023b134 17 131071 7 127 11 2047 22 4194303
def cc_36_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c808b038b0089838784791d79007881778267a06780678067806603660063854eaa4e804e804e804415440044004283371722a901c201800180018001800003 0xeb4c9f81301084000e9300e94c9f050003a3e00e8ca6015a03a55805c6e0231a808c660171880ac5a02b15a8234e3f0d3403a4e00e93403a3ea088e403a329dc8c65f16a9c459a8114e01a5368014c01e524069459fc5080794101e5027d04e03a1267b04203a1067a0409e09325d15a03a55803b4d00ed2803b469dcd1405a6e00e9b405a6c00e99403a6200e97403a5a02a95803a5502a95003a4e00e934fc23e00e8f65c16a9bc5980392a01e4a40792800e498039219b00e66803100e0a80e8299d80a00382600e08406b689c8d800e8309c05b0069640165700a94403a06005c5f01f17805c5d022d7c08b5e01ad5c08b52016d3c05b4702297c06a5b01a95c08a5301693c05a4b01691c05a4302a8ec0aa3702257c0695702254c0594f01651c0594302a4ec0a9379d04be7312b9c449e6f1230221780685b02214c0885201612c0584302a0ec0e82b03a08c0e81b03a04e6d34e9b0d0810a6a03a9980e94a03a4c80586e0221a8088660161880a85a02a1580384e03a12a6b04600e1080782e01a0a80682601e0880e81d01a5300794003a1026934e9a0d0810a6a03a9980596202a5680e94203a4e80e92a0161b80586203a1740a85a02a1580e85502a1500384e03a12a6704600e1080782e01e0880e81d01717c0ac57016d7c0db5b036d5c05b5302ad2c0ab4701697c0da5701694c0aa4b02a91e8523fa0c8ee792379d48cc0595f01e56e5b15a03655e6e15601654c0794b02a51dde13f01e4ed9313701e4cc0792b38849c0792303616c0585302a12c9c03b1e40ce6a02b99808c1081b01e04c05d6f02359c05c6f0231ac08c6701718c0ac5b02b15c05b6f022d9c0ab5703ed3c0fb470169bc05a6e01a9b406a6701a99405a6301698807a5b01e96806a5702a95806a4f01e92c06a4701e90c07a3b01e8e806a3703e8d80696701a5980696501e56c0795a01e55c0995601e53c0394e01e52c0494a01e51c0494601e50c0394201e4ec0793a01e4dc0f9360164bc0592e0164b40886b01618c0a85b03a12c0e84303a0ec0682b01e08c0781b02e0640781301e0466114c01e50260040 16 65535 7 127 11 2047 22 4194303
def cc_36_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e80911b9100910090819001819d66376600650262066181608260015d855d01580a580058004a9b4a014a0048833a1d19c10d980d0104120400028301820003 0x5b6e00eda808b6600ed8803b5a02ad5803a4aa7892403a4600e90403a3d00e8e805a390128e003a363ec8d403a3103e5a80f96600e4f40793901a4d40393103a0e40383102e0a40b82101ed300694c0171b808c6a02319805c6202b1680ac5600e93803a4d016924fb24500e90805a4100e90003a3ea708e403a32a6c8c40f96a03e59a9a14e01a5368014c01e52406945a645080794101e5000e84903a10405d6f02b59c05c6f0371ac0dc6701718c0ac5b02b15c05b6f016db80ab5b026d680ab57026d5aa634f00ed3aa434b012d2aa2347012d1a9f34300ed0805a6e0369980aa56a7493a982460168f80596f01e5ac0f96a03659c0f96601e56c0a95705253c0794b05251c0794301e4ec0793901e4a4e21250361ac0586302a16c1e84b07a10c1e83b02e0e41e83302e0c45902904206c07813a585126312ca345728915400e4e28c1340164c26212c9845100694c01e5026012ca4c97007a50a485725f12ca441425d12c016df00ab6401e8e00395ca2055005938a284d0039309704b28f0380171b803c6200f1680ac56016db803b6a016d9803b6200ed680ab5600ed3803b4da3492403a4100e8f68c2393ec8d40596a0165980794900e5040393d01e4e40693500e4c40e83900e0c4079280169b00aa5401e4a005c6e00f1a805c660171880ac5a02b15805b6e016d880ab5a02ad5805b4e016d3403a4d3ec9168a241a248e6882310165b40596a0165980796500e5340794901a5140794101e4e40793103a1240e8410175bc05d670171bc05c6b01719c05c6302b16c0ac57016dbc05b67016d8c0ab5b02ad5e9534fa50d2e90347a38d0c05a6f0169b405a6b0169a805a6701699807a6501e96c07a5701e93c07a4b01e91c07a4301e8ec07a3701e8cc0596f0165b80596d01656c0595a01655c0a95601653e8b14e01652c0594a01651e8714601650c059420164bc0792e0164b65b12c0161ac0586302a16c1084b04210c1083b0420cc0782b01e08c0581b0420640581301604405b6e00eda808b6600ed8803b5a02ad5803b4e00ed3403a4aa1092403a4600e90403a363ec8d66316a9d05980393d01e4e40693500e4c40e83900e0c66d0299a40867824400ed3a8434da08d1403b420169b805a6202a9680aa563ec91a8224500e8f803a3d9885aa7316601e4a40792103a0a40e82101ed327e04c03a10006b5a022d580694c0421327c040 16 65535 7 127 11 2047 22 4194303
def cc_36_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x835bb9ef99e62cc856640326196164ae844ad925208f76458c6274a0d2d0640a320017c28b21851102880130288e14214c0f8206c203404130e09800303818000b02000b 0x1b5bc06d6e01b59c06d6201b1bc06c6b01b19c06c6302b16c0ac5701adbc06b6702ad5c14b4f052d1c05a6f0169b805a6d01a96c06a5701a93c06a4b01a91c06a4301a8ec06a3701a5bc0696e01e5b6bf16c01656c0795701e53c0594b01e51c0594301e4f40593b01e4dc0793501a4bc0692e01e4b40686e01a1ac0686301a1880a85b03a12c0e84303a0ec0682b01a08c0781b01604c05d6f0175b805d6d0171bc05c6701717c05c5d01715c09c55016dbc05b6b016d9c05b63016d7c04b5d016d6c03b59016d5c04b55016d4c03b5102ad2c0ab470169bc05a6701697c05a5d01695c0da5502a91c14a3f0528dc0596b0165a80696901659c0596601658c0596101655c0595601a5540694b01a51c0693f01a4ec0693701a4cc0692b01a49c0586b01618c0585b02e164058530161440a84b03a0ec0e83303a0ac0681b01a04c05d6f01759c05c6f0171ac05c6701718c0ac5b02b15c05b6f016d9c0ab57052d3c14b4701699c05a6601a99406a5b01a95c06a4f01a92c06a4701a90c06a3b01a8dc059670165980595b01655c0594f01652c0594701650c0593d0164ec059370164d40592f01a4b80592d0161ac0586302a16c0e84b03a10c0e83b01a0ac0682301606c0581304edb003b68026d9003b60026d5004c6c0271a004c64057182ba14c01e50005d6f0175b805c6e01717805b6f02adac0ab67016d8c09b5f012d7409b5b00ed6409b57012d5409b5300ed4409b450169bc0aa6702697c15a5d02695c09a55aec8feb92370165bc0796b02a5a80a96702a5980795b01e564079490564fc0793b0564dc0793301e4ac1592702a1ac0586302616c0985902614c0b8510660ec198330660ac1081b01e04c06a5c01e94004954a9c4d005d7e00f5c803d6a02b59805c7e00f1e805c7600f1c803c6a02b19803c5e00f17403b4dadcd1405a7d0169e805a7601e9d407a5900e94403a4d01e92406a4500e9040597e0165f40596a02a5980395a0165640595800e5580395200e5440395000e518059450125100593dac84f00593aaa84d805935a2c4d00792e0164b40e84900e104108190160440394ca8c4d005d7e00f5e805d760175c80ad6a02b59805c7e0171c80ac6a02b19805c5e017176b535dab8d5405a7d0169e805a7601e9d403a5d01e96406a5501e94407a4901e9040597e0165f40596a02a5980395e00e5740395c00e5380494a0165240494800e508059410165000593d04e4f00593aaa44d805935a1c4d00792e0164b40e85903a1440b81901604405d6f02b59c04c6f0131b803c6b00f1a804c6700f19804c6301718804c5b02716804c5701315804b6f012db803b6b012d9c03b63016d8803b5b02ad6804b57012d5804b4f012d3804b4d0169bc0da6702a95c04a4f04e93404a4701291403a3f0128dc0596f01e5ac0d96701658c0795b02a55c0394f00e5340494b0125240494700e5140494301e5040393f0124ec049390124dc0393301e4c40792b04e49c0b86b01618c0a85b01212c0484901210c0b8410120ec0383302e0ac0b81b01e04c05c6e00f18803c5a02b15805b6e00eda805b6600ed8803b5a02ad5803b4e00ed340794900e5040393d01e4e40693500e4c40e83900e0c405d6f01759c05c6f0171ac05c6701718c0ac5b02b15c05a6f0169b405a6b0169a805a6701699807a6501e96c07a5701e93c07a4b01e91c07a430165bc0596e0165b40595b0165680595702a5580594fac85380594b0165280594704e51805943016508059353e44d00592f01e4b80592d0161ac0586302a16c1084b04210c0782b01e08c0581b0420640581301604405b44aac570049543f05100393801a97007a50abc570fb13403a14005b4800e53005948a585100394003e4b003b50a4c97007a50a48570059583ec5500595003e4b2ab35800ed4004b4400e932a724400ed7004b4800ed02a325c3ec95005c7e02b1a80ac6600f17ab045aab915803c52016df805b7602ad9aad35eab0d5805b4e0169f405a7a0169d807a7501e92407a3901e8d40597e0165f40596a02a59aaa15e01656aa9156016548059390164e00792e0164b40f92c03a1240e8410420e4108190160440694c01e502a535800ed4004b44a9c912a1244a9517004c54a78d729c35400e93005a380168d003b5c012d22a0340a8c9701495c01e5401e850a8493003c5ca8115003b5ca6cd5005a7c02a99004a4c00e8e005a3401e4a01e828 17 131071 7 127 11 2047 22 4194303
def cc_36_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xf149726cb5d6d93b6c28edf246e52954bc9ed74b08e3b3af9c86f1bb4e55922abf145554a1b210b046f2d36821b204cb1c630530c197e10b01e57021f980ba8421780021 0x4b6e01eda807b66012d8809b5a026d5803b4e00e9380f96e03e5881895a0525580593d0124e4059350124c40b83902e0c40fe7e03f9f40fd7e0635f6e057c03f5d40fd7203f1f804c7d0131f006c7a03f1e406c7801b1d804c750131d00fc72b7d1c6de4700171b808c6a02319805c6202b1680ac56012df403b79012dd403b7100e93803a3e03e5f81497d03e5b80f96903e588149610625681495601a5340794901a5140794103e1f80b87903e1c80b87102e1c00e84903a10405d6f01b5b805d6d0171bc05c5f01717805c5d01adbc06b6e01ad9c06b62016d7c05b57016d3c05b4d016d1c0ab4501a9bc06a6b01a99c06a6301697c05a5b01695c05a5301693c05a4b01691c05a4302a8ec0aa3701a5bc0696701657c0595701653c0594d01651c0d94502a4dc0f92f03e49c0686e01a1ac0686301a1880585b01614c0584b01610c0a83b03a0ac0e82303a06c06d6f01b5b806d6701b58806c6f01b1ac06c6701b18c12c5b04b15c06b6f01ad9c0fb5703ed3c0fb4701a9bc06a6e01a9b406a5b01e96806a5701a95806a4f01a92c06a4701a90c06a3b01e8e806a3701a8d80696f01e56c0795701e53c0794b01e51c0794301e4ec0793701a4bc0692e01e4b40686e01a1ac0686301a1880e85b03a12c0e84303a0ec0682b01a08c0781b01e04c08b4b022d1c08b4302293c08a4b02291c08a4302a8fc12a3b04a8dc0aa3302253c0894702a4fc0f93703e4bc0f92701a13c0684b01a10c0683f01a0dc0683301a0bc0682b01a09c0682301a06c0681702293c08a4b02291c08a4302253c0894703e4bc0f92701a13c0684b01a10c0682f01a0ac0682701a08c0681b01a05c03c5e01f16808c560171480ab4d02ad1408a5a02295806a4601a9140f94d03e5140584d00e1240684501a1040682d01a0940d81a01a05806d6e0455b006c6f01b1b808c6d01adbc06b6e04adb6da36c01ad9c06b6501ad8ad9360022d3c08b4701a9bed826d01a9ac06a6901a99c06a6501a98c1ba6102293c08a4b02291c08a4304a8ec12a3701a5bc0f96d01a59c0696502253c0894703e4dc0f92f03e49c0686f01a1b80686d01a13c0684e01a12c0684901a10c0884201a1040683b0360e80683701a0d80682f01a0ac0682701a08c0681b0360680681701a05808c5b02315c08c53022d7c08b5b022d5c08b5302ad3c12b4b04ad1c0ab4302297c08a5702a93c0fa4703e8fc0fa3701a57c0695b01a55c0695301a53c0694701a50c0693f01a4ec0693701a4cc0692b0364a80692701a4980885b02215c0885303a11c0a84303a0fc0e83b03a0dc0e83303a0ac0e82701a06c0681701a04c08b5f022d6c08b57022d4c08a5f02295c0fa3f03e8dc0695f01a5780695b01a564069530225480695101a4fc0693b01a4dc0693301a4ac0d92a01a49c0692602216c0885702214c0e83f03a0ec0e83703a0cc0e82b03a09c0681b01a05c0681300f1a808c66016db803b6a022d9803b6200ed680ab5600ed3803b4d00e8f40fa3501a5b8089620365680695600e5340694500e4f40693901a4d4039310364a80692600e1340e84502e0e40e83500e0c406d6f01b5b808d6d01b1bc06c6e04b1b6d646c01b19c06c6501b18ad546002317c08c5701adbc0bb6d01adac06b6901ad9c06b6501ad8ed4361022d7c08b5b022d5c08b5304ad2c12b4701a9bc0fa6d01a99c06a6502297c08a5703e91c0fa3f03e8dc0696f01a5b80696d01a57c0695e01a56c0695901a54c0895201a5440694b0365280694701a5180693f01a4ec0693701a4cc0692b0364a80692701a4980885b02215c0885303a12c0e84703a0fc0e83b03a0dc0e83303a0ac0e82701a06c0681701a04c12d6f02359c0bc6f0231ac08c6702f18c0bc5b02f15c0fb6f022d9c11b5702ed3c0bb4701a9bc08a6b03698c0da5b01a95c06a4f02e92c06a4702e90c0da3b0468e806a3703a8d80896a02e5880b95a02e5280b94202e4e80692a02e4880886b01e1a80b85b0261680b8570261580b84f00e1380b84b0121280b8470121180b84300e1080b83b02e0e80b8370460d80682b0160a80681d00f1b403c6a01719803c65016db803b6d00ed680ab5600ed3803b4d00e8f40fa3500e4f40793901a4d4039310364a80f92602e0e40b83500e0c40ad6e00f1a808c6600f15405b6e00eda808b6600ed8803b5500e8f417a3500e4f40793901a4d4039310564a81792600e0f40b83902e0d4038310235a808d6602b1780bb5d00ed640ab5500ed4411a5d02a9540aa4501a574069550464a80e9260221a80886602a1240b83a02e0d80a81204b17c08c5702ed7c08b5b022d5ed1353b40d2c0bb4703e97c08a5706291c17a3f02e8dc0695f02256c0695703654c0d94b01a51c0693f02e4ec069370364cc0d92b5c04a8069273984980885b02215c0b85302e12ecf04702e0fc0b83b02e0dc0b83302e0ac1182701a06c0681702e04c08d6fb6d5ba6456d04b1bef546ebd11b6f346c01b19e12465bc918812c5f02315eef36fbb8db406b6b00eda406b676e4d96ec36300ed86ea35f022d6c08b57ba0d4ee634bb94d1c0fa6fb909b406a674bc9940fa5f02295c18a47b848fedd23701a5bedc16eaf45b40695fb705780895bb6c5640d953b0054abe15103652e4614a01a51dfe14601a4fc0d93b01a4dc0d9330364ad6f12a01a49ce5126b5c1b80686b0c41a40e863b4c18ad2061b381800885b03a14c0e84b03a0ec0e83303a0ac0681b03604c0394ca584d005c7e00f1e808c7600f1c803c6a02b19803b5600ed1814a7d03e9e80fa760529d403a4d01e92406a4500e9041497e0525f63f16aaec5980395e00e5680395600e5480394e00e5340394c00e5280594901652003946b305141394400e5080394100e502ad135a744d00f92e03e4b40e84900e1045a03902e0640b81101f170049580125529a12498449006c6a0231980696e01a5b63e15aae855806946b245140493a0124da93125a004900b81902e04404a580129529923401a5700492401717003a5c00e93006a5c01e94004954a484d005c6e0131a804c6601718809c5a02715803b4900e93803a3e012534079490125140794102e1240b841abc570039340175f808d7a0235d805d7202b5a80ad6600ed7803b4e0529f40fa7a03e9d814a75b2897806a5db2097007a5901a956c725201e94407a500525f81497d8f05aab9166b1857ac515db105700495a0165640495801255aae155012552c31520165440595000e5380494a01251803942ab04d69813403e4b80f92d03a1640e85102e0640b81101717c05c5b01715c05c5302ad7c0ab57016d3c05b4703697c0da5b03695c0da5301693c05a4b01691c05a4302a8ec0aa3703657c0d95701653c0594702a4dc0f92f03e49c0d85b03614c0584b01610c0a83b03a0ac0e82303a06c05d6f01f5b805d6d0231bc08c6e01b19c08c6201717c05c57022dbc06b6b01ad9c08b63016d7c05b5b016d5c05b5302ad2c0ab470229bc06a6701697c05a5702a91c0fa3f03e8dc0596f0225b80596db045b00595f0165780595d01652c0594a01651c0a9460164fc0593b0164dc059330164b40592b0164a80592703e498059259b84900886e01a1ac088630221880585b01614c0a84b03a0ec0e83303a0ac0581b01604c0ac5f02b15c0db5f036d6c0db57036d4c0ab4b02ad1c0da5f03695c0aa470528fc14a3701657c0595b01a55c0695301a52c0694701a4fc0693b01a4dc0693301a4ac0692703616c0d85302a12c0e83b03a0cc0e82b01a06c06813 17 131071 7 127 11 2047 22 4194303
def cc_36_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c2be2e058aa1e2a018a20e1f137fb05e5b271309a0c8618d572a7556e949194f85922383fd18f39735ee0ca9a2c0d4a31a22ac47f96196d04bb40cec02b1108e3c0935004400002 0x3f5bc08d6703f1bc08c6b02319c0fc6306316c18c57022d9c06b6603ed6c09b5a03ed5c09b5603ed3c03b4e03ed2c04b4a03ed1c04b4603ed0c03b4202299807a3e0365bc0896701e58c0795b05255c1494f01e52c1494701e50c0793b0164e4079290221ac0f86306216c1e84b07a10c0f83b02e0e40f83302e0c41081b01e04c0394c0165201394400e502fb13401a97007a50abc5700495801255005950be84d004a3800e9000694c01e50005b6e026d6809b5600ed3804b4a012d1803b420169b805a6602a95afb24ebe891805a3e0165980792901a4940b83902e0c40e8290175bc05d670171bc05c6b01719c05c6302b16c0ac57016dbc05b6702ad5efd34fbf0d1c05a6f0169b405a6b0169a805a6701699806a6501e96c06a5701a93c07a4b01a91c07a4301e8ec06a370165bc0596e0165b40595b016568059570265580594f00e5380594b012528059470125180594300e5080593d0164ec0593a0164def91360164d4f91340164bc0792e0164b40586b01618c0a85b03a12c0e84303a0ec0682b01e08c0581b02e0640581301604412d6f02359c0bc6f0231ac08c6702f18c0bc5b02f15c0fb6f022d9c11b5702ed3c0bb470369bc08a6701e98c07a5b03a95c0ba4f01e92c0ba4701e90c07a3b0428e80ea3703a8d80896a02e528079220221ac0686a02e16c0985a02e15c0985602e13c0384e02e12c0484a02e11c0484602e10c0384202e0ec0b83a02e0dc1083601e08c0582201e07412d6f02359f0e46f0231ac08c67c3518f0b45bc2915c0fb6f022d9c18b57c24d3f063470369bf0526ec109b408a67b6c99407a6396898807a5b91c96815a577fc959e124f01e92d9724701e90c07a3b5c48e8ee23739c8d808967c0c59adb16501e56e4115a04a55f02156c0453c0394e01e52dd314ac0051eff14601e50c0394201e4ed6a13a03e4defe13601e4bef812e9684b40886b2fc18c2285b27c12c7c04316c0ec1082b01e08c1081bbdc0640781304804406d6f01b5b808d6d02316c08c5702314c06b6fbc4db406b6b01ada406b6701ad9406b63bb4d8408b5f022d6c08b57022d4c0ab4f04ad2c12b4702ad0c06a6f03e9b406a6701a99408a5f02295c0aa4f03e91c0fa3f03e8dc0696f01a5b80696d01a57c0695e01a56c0695901a54c0895201a5440694f01a5380694701a50c0a94201a4fc0693b01a4dc0693301a4ac0d92a01a49c0692601a1bada06c01a1ac0686901a18c0686203a186d606002216c0885303a12c0a84303a0ec0e83303a0ac0681b01a04c08d6b01f5a809c6e02319806c5602adbc08b6b022d9c0ab63026d7c04b5d026d6c03b59026d5c04b55026d4c03b51026d2409b4502a9bc08a6702697c09a5d02695c12a5502691418a3f0628dc0696f0225ac0a96301a57c0595d0265240694501a4fc0d93b01a4dc0d9330364ac069270221ac0a86302616c0b85902614c098510261240e83b03a0cc0e82b01a06c0d81302316c08c5702714c0ab5f022d6c08b5702ad4c09b4f04ad2c12b47026d0c0aa5f02295c09a4f04a91ee323fb808dc0695f02256c0695702a54c0694f01a51c0994301a4fc0d93b01a4dc0d9330364ac0692702216c0a85303a12c0984303a0ec0e83303a0ac0681b03604c06d6f01b5b808d6d01b1ba1446c01adbef036d01adac06b6901ad9c06b6501ad8c1db61022d7c08b5b022d5c08b5301a9bc0fa6d01a99c06a6502297c08a5703e8fc0fa3701a5bc0696e01a5b40695f01a5780695b01a564069530225480695101a4fc0693b01a4dc0693301a4ac0d92a01a49c0692601a1bad906c01a1ac0686901a18c0686203a186d506002216c0885303a0ec0e83303a0ac0681b01a04c03d6e01f5a808d6601758803c5904b15409c51022da808b6601ad5806b5504ad2812b4603e9740fa550165740395901a5540695101a4f4069350364a80692603a1640e85100f5b807d6a02359805d62022da808b6601ad5806b5503e9740fa5501a5b8089620165740395901a5540695101a4f4069350364a80692603a1640e85101b9f808e7d00f5f803d7d00f5f003d6e01f5a808d6601758806c7e04b1f6f147c01b1d406c72bc11c00ac5d02b15406b7a00ede406b7801add804b75012dd003b71022da808b6601ad5806b5503e9f406a7503e9740fa5501a5f80697d01a5b806969022588069610165740395901a554069510365280694601a4f4069350364a80692601a1fad807c01a1e40687202e1c40b87003a1640e85100f5bc03d6e0135ac04d6a01359c08d6601358c03d6204b1bc08c6701317c04c5d01315c09c55012dbc03b6b022da804b67012d9803b63012d5c04b56012d5403b4b012d1c0fa6f02299c04a5f01297404a5704e95413a4700e8fc04a3701a5bc0896b01a59c0d96301257c0495d00e56c0395901255c0695501254c0395103652c0694700e4fc0693d0124ec049370124d4039330364ac1392a01a49c139260221ac0b86301216c0b85901214c0485102e12c0483b00e0cc0b82b01a06c0b81300f1a808c6600f16812c56016db803b6a022d9803b62026d7812b5600ed4803b4e00ed3403a3d03e8d40394d01a5140393d01a4e40693500e4c40e83900e0c406e7e0239f406d7e04b5f6ed57c01b5d406d720775c003c7d00f1e803c7900f1e006c7600f1d406c7400f1a808c6601adf803b7d012df005b6e00eda808b6600ed8803b5a02ad5803b4e00ed340fa7d01a9d403a3d03e8d40697e01a5f40696e01a5a40896201a5840d95a01a5580394d01a5140393d01a4e40693500e4c40d92a01a4980687e06e1f00687901a1c80e871b501c00e83900e0c405c6a01719803b6e016da805b6600ed8809b5a026d5803b4e012d2804b4600ed080fa3d03e8d40596e0165880a95a02a5580393d0124e4039350124c40d92a03e4980b83902e0c408e7e0179f408d7e0175f6eb57c00f5b803d6d0231f80ac7d02b1f008c750231c805c6d02319405c5d02b15404b7d00ede404b7500edc405b6a00eda405b6600ed8405b56022d540fa7d0229d405a6d02299405a5d03e9540597e0165f40596e0225a4059620165840595d01e564069550165440a94a02a5180d92a03e4980887e0221e40887202e1c40b87003a1640585100f5b805d6a00f59803d6202717409c5500eda805b6600ed7403b5900ed5403b5103e9740fa550165b8059620125740395900e5540395102a5280a9460364a80f92602e1640b8510239f805e7d0235f80ad7d02b5f008d750235c803c7d00f1e403c7500f1c403c6d00f1a805c6600f19408b7e00edf6e937c016db803b6d00ed680ab5600ed3803b4d03e9f408a7500e8f40fa350165f80597d0165b8089690165880596102a5680a95600e4f40793901a4d4039310364a80f9260221f8088790221c80b871b441c00e83900e0c403d6e01f5a803d6600f5880ac6e02b17803b6a022d9803b5500ed1418a5d0629540a96e02a5880595d00e5640395500e5441592a0624980b85902e14412e7e02b9f40ad7e0275f00ad6e00f1f403c7900f1d403c7100f1a808c6600f15412b7e00edf6e737c00ede803b7900ede006b7600edd406b7400edc803b7100edc005b6e00eda808b6600ed8803b550629f412a7500e8f418a3502a5f80a97d02a5b81296902a5880a96100e4f40793901a4d4039310564a81892604a1f80b87904a1c80b871b401c00e83900e0c412e7e02b9f40ad7e0135f404d7c01b5e80ad7901b5e006d760135d404d7404b5c80ad710775c005d6e0235a808d660175880ac7e0271f003c5e012df403b79012dd403b71022da808b6600ed2418a7d04a9d418a5d02a9540aa4502a5f80a97d02a5b81296902a5880a96101a5740795901a554079510564a81892604a1f80b87904a1c80b87102e1c00a85903a14408d6b01f5a80fc6f02319c0fc5f0271740fc570271540fb6f022dac08b6703ed8c0fb5f012d740fb5b00ed640fb57012d540fb5300ed4418b4b062d1c08a6601a95ae223e01a5bc0896b03658c0695f0165740d94b01a51c0693f0364ec069370364cc069250221ac0e86303a16c0b85903a14c0b85103a12c0e83b03a0cc0681b03604c05b6e00eda808b6600ed8809b5e00ed6812b5600ed4803a4600e8d80393d01e4e40693500e4c40e83900e0c40e82900ed7403b5a03ed5803b5500e9a808a6600e97403a5a01a95803a550129500392d01a4940b85902e1440fe7e03f9f40fd7e0635f6e357c03f5d40fd7200f1f403c7900f1d403c7103edf803b7d04edf003b7a00ede403b7801add803b7501add003b7200edc403b70016db803b6a022d9803b6200ed680ab5603e9fae227c00e91803a3603e5f81497d03e5b80f96903e588149610625681495600e4f40793901a4d40393103e1f80b87903e1c80b87105e1c00e83900e0c40e8290171b808c6a02319805c6202717812c5a04b15809c5200e93803a3e01a5340794901a5140794103a1240e84101ad7003a5c 18 262143 7 127 11 2047 22 4194303
def cc_36_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x94a1a3cac88cce1c8d810c5e146720c9c6046c2adb0806b619ad016ae0d94ae5f2c15dbe51cb531ab4a04d0fb13e0bce1ad38404d89130ab0a83523ec46bc814cc43b3008cc00046 0xb970c7c1f0088780221d00b8700261532056fc7959c04c6f00f1ac04c6700f18c03c5b01315c03b4e03a9bc0ea6b03a99c0ea6303a96c0ea5700e93c04a4b01291c03a4302e5880b95a0125280b92202e1bc0586e02e1ac0886a02e19c0886602e18c0586202e16c0985a02e15c0985602e0bc0782e02e0ac0682a02e09c0682602e08c078220120775456fd3959c04c6fd351bb4a46bd251a804c67d1119b41463d0118b3945bce116804c57cdd15804b6f00edac04b6700ed8c03b5b012d5c03a4e00e8fb1116fc185aedd167b0858e4815b80055f2c14fc9c5340494b5905240494742851722143c845040393f0124ec0493700e4cc0b86b02e18c0b85b01212c4b04902e10f1d0410120ec0383302e06c0b8130175a405c5e012db403b69012d9403b610269980aa5601a5940a95a02a5580b86902e18405d6b0175a405c6e01717809b6f012db409b6b00eda409b67012d9409b6300ed8405b5f02ad6c0ab57016d4c09a6fc6c9b409a6702699405a5f02a95f1723fc508dc0696701a5940a95b02a5680695702a5580595301a5140693f0364ec069370364cc0d92b01a49c0986b0261a40986302e1840a85b01614c0e83b03a0cc0e82b01a06c0d81300f5bc03d6d0135ac04d6901359c03d6501358c05d610131bc09c6d01319c04c6501717c0ac57012dbc04b6e012db404b5f012d7803b5b012d5c03b53016d4803b4b02ad2804b47012d1804a6f04e9b404a6701299405a5f03695c0aa4700e8fc04a370125bc0696d0125ac0396901259c0496500e58c0396101657c0d95b01a55c0595302a52c0694700e4fc0693d0124ec049370124d4039330364ac069270121ac0486901218c0b86102e16c0585302a12c0483b00e0cc0b82b01a06c0b8130175ac05d6902b1bc09c6d02b19c09c6501717c0ac57036dbc04b6d036dac03b69036d9c04b65036d8c03b61016d7c0db5b036d5c05b5302ad2c0ab470169b805a5e02a9180696701a5940d95b036568069570365580595302a52c0694701a4fc0d93b01a4dc0d93301a4940d86b02e1a40d86302e1840d85b01614c0a84b03a0ec0e83301a06c0d81304edf003b78026dd003b70bf59f814e7d0535b71756500f1b403c6900f19403c61016df803b7a022dd803b72016db803b6d016db003b6a00eda403b68036d9803b65036d9003b6200ed8403b6000ed680ab5600e91803a3603e5e81497903e5d81497103e5980f96500e4f40793901a4d40393102e1a40b86103a0e40383103a0a404c7c0271e004c74c551c00694c03650005b5c0131b004c6401a532fc67e0539f414d6dc5159405c7e0231e808c760171c805c6e0131b404c6c0371ab134690371a00dc6601319404c6401718814c610171800ac5a02b15804b6d00eda404b6500ed8403a4e00e8f80f97a0525e40f9760525c40f96603e5941494e01a5340694c01e52406945c48508079410365000b86902e1840e84903a10405d6f02b59c05c6f02f1ac0bc6701718c0ac5b02b15c05b6f036d9c0ab5702ed3c0bb470369ac06a6701698c0aa5b01a95c06a4f02e92c06a4702e90c0da3b01a8dc0596202a5680692a01618c0586202a16c0985a02a15c0985602e13c0384e02e12c0484a02e11c0484602e10c0384202e0ec0b83a02e0dc1183601a0ac0682a01607405d6fbe15babc56d0171bc0ac6701717e1645d02b15f1a455016dbc0db6b036d9c05b63016d7dbf35d036d6c03b59036d5f19355016d4c03b5102ad2c0ab470169bc0da6701697d3525d03695f1825502a91f1623fc448dc0d96bc145ab0416901a59edc16601658ebc16101a55edc156c0c5540a94b01a51c0693f0364ec069370364cc0d92b01a49c0d86b01618c0d85bc40164058530bc1440a84b03a0ec0e83303a0ac0681b03604c03e7e00f9f405d6d02b59405c7a00f1e405c7600f1c405c6602319405b7d022dd405b6d03ed9405a7e0169f408a750169c805a6d01e9a406a650169840aa5a02a9580da3a03e8d8059760225d405966022596e91640225680a95600e5380494a012518039420224e80f9360164b80592d03a1a40586102e0640881100f5f403d7a0175d803d750171f803c7d00f1a80ac6600f17803c5d00ed340fb450169f805a7d0229d405a7202a9a80aa6600e93407a4901a91403a410368e80fa360165d8089750225a80a96600e5780395a00e5580395200e51808945bac5100893a03e4d80592e0164b40e84900e1040b81902204403c6a02319803b6e00eda806b6600ed8803b4a0628f418a3502a5b80a96200e4f40593900e4d4039310564a81892602e0e40b83102b9f803d7a0235d803d650171f803c7a0231d803c7200f19403b4d062d140aa7e02a9f412a7502a9c803a4d01e92406a4500e90415a3a0628d80a97604a5d40a9650265900395e00e5680395600e5480394e00e5340394c00e5280794901e5200394604a5170c14400e5080394100e5001293a0624d80a92e02a4b40e84900e1040b81902e04405e7e0239e808e760179c803d6e0231e808c7600f16418b6d02ad940ab5502a9f80aa7d04a9d40aa7201a9b407a6901a99407a610568e818a3602a5d81297502a5b81296d0765b00496a01e5a4049680125980a9650125900a96201e5840796000e5380494a0125180394204a4e81893602a4b80a92d02a1a40e86102e0640b8110171f803c7a0231d803c7200f1a80ac6600ed5803b4603e9f814a7d03e9d40fa720629a818a6600e93407a4901a91403a4103e5d80f97503e5a81896600e5780395a00e5580395200e5380394d00e5300394a01e5240794800e5180f94504e5100394200e50403940bf44b80f92d03a124038411700e40b81902e04407c5c0131b806c6a01b19804c6202716809c5600ed240f96e03e5881895a0625580494d016524049450165040b84902e10405d7e0235e808d760175c80ad6a02b59803b5e00ed380fa7e0529f40fa7503e9c818a6a06299806a5d01e96406a5501e9440f97603e5d40f96a06259b0815e03e5770715c012568079590125600495603e5540495403e5480795101e5400394e0125280494600e50afc12e03e4b40e85903a1440b81902e04405d6f0175b805d6d0171bc05c6701717c05c5d01715c0ac55016dbc05b6b016d9c05b63016d7c05b5b016d5c05b5302ad2c0ab470169bc05a6701697c05a5d01695c0da5502a91c0fa3f03e8dc059670165980696501655c05956022556c115401e52c089470224fc0793b0224dc0793301e4ac089270161ac0586301616c0585302a12c0e83b03a0cc0e82b02206c078130175bc06d670171bc06c6b01b19c05c6302b16c0ac57016dbc06b6702ad5c14b4f052d1c06a6701a99806a6501a96c06a5701a93c06a4b01a91c06a4301a8ec06a3701a59c0696601e596bf16401e56c0795701e53c0794b01e51c0794301e4ec079370164bc0592e0164b40686b01618c0a85b03a12c0e84303a0ec0682b01a08c0781b01e04c06d6f01b5b807d6d01b1bc06c6e0271b61446c01b19c06c6501b18805c5f02315c06b6f012db406b6b00eda406b67012d9406b6300ed8405b5f022d6c08b57016d4c0ab4b02ad1c06a6f03e9b406a6701a99405a5f02295c0aa4703e8fc0fa370165bc0596e0165b40595f0165780695b01a564059530165480695101a52c0a94a01a51c0694601a4fc0693b01a4dc0693301a4ac0d92a01a49c0692601a1b80686b01a1a40686301a1880b8610441800885b01614c0a84b03a0ec0e83303a0ac0681b01a04c08d6701b59808c6601f1780ab6f022dac08b6702ad8c09b5f012d7409b5b00ed6409b57012d5409b5300ed4409b4902a9bc08a6702697c12a5d02695c09a5502691418a3f0628dc0a96f02259c0796301e56c0595901e5241593f01e4ec1593701e4cc0792b05649c0886b02a18c0985b0261640985302e1441983b0660cc1882b04206c0781300f5e808d760171f803c7a0231d803c7200f1a80ac6600f17803c5d00ed340fb450229f807a7d01e9d407a7201e9a812a6601e96403a5100e93407a4901a91403a4101e8e80fa360225d80797501e5a81296600e5680795901e5600395600e5480395100e5400394601e5140494401e4e80f93601e4b80792d03a12403841042064078110175f808d7a01b5d803d7202b5a80ad660231e808c7601f17807c5d03ed740fb550229f807a7d01e9d407a7201e9a812a6600e97405a5901a95407a5101e92407a4101e8e80fa360225d80797501e5a81296600e5780395d00e5700394e012528079490125200394201e5040794001e4e80f93601e4b80792d03a1640e85102e0640781104b5bc08d670131bc03c6e0131ac08c6a01319c04c6600f18c03c6201316c09c5a01315c04c56012dbc03b6b022da804b67012d9803b6300ed6c04b57012d3c04b4e012d340fa6f02299c13a5701293c13a4d01291c04a4500e8fc04a370365bc0796b02259c0796301e56c1595700e53c0394d01252c0494901251c0394501250c0794100e4fc0493b0124e40493700e4cc0793101e4ac1392a04e49c139260221ac0b86302e16c0484b0121240484302e1040483b00e0cc0b82b02e06c07813 18 262143 7 127 11 2047 22 4194303
def cc_36_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xbb817216e20dc01b609516e514bf6b7e80f521ea03b487680e911d203a01708edf09713ac085800b0015431d7536906910c6318421d4e05d40028000 0x18c780171c004c64012d933e26404ad7007940cc897007a500125533b134cfd9f804d7e0635e804d7602b5c804d6501359004c65cf4df80fb7a03eddb3c372012d9403a5e00e93b3115d01256404955c945441493dce84e4149359244c40485902e1440b83902e0c409d6e0131bc03c6b01319c03c6301315409b6f016db809b6b022da809b67022d9809b63016d8804b5502a5bc0a96b02a59c0a96300e53c0494b01251c039430264fc0693d0264ec079390264dc069350264cc0793102a1ac0a86301212c038430260ec0b8390260cc0983102e06c0b8130135bc04d6e0135ac08d6a01359c04d6601358c05d6201317804b6f00edac04b6700ed8c04b5f012d7804b5d0129780a96f02a5ac0a96702a58c0495f01a5740495b012564049570125540495301e5440393f0124ec0493700e4cc0a86b02a18c0485b0121640485302e1440483b00e0cc0b81b02e04f3057c0235d005b5c01ed62af35401ad433613801a4d005d7c03f5d006b5c016d600fb54016d433413801a4d009d6401ed633213801a4d003b50cc11e005c700131b2af46801319005c60cbc99007c6802716004d7ecd55e804d76ccd5cb3156a01359b2e47e03f1e80fc760531c814c6acb519804c5e05317407c5c00ed2403a5e00e8f81497eb285ca5216a0525980495a012564049580125580495501255014951012518049450124e8049360121640b85102e1240b84102e0640b8110171b006c6804b19005c600271500696c8f858251158ca91f006c780231d006c7001a5f329170cad5bf2856701b1bc05c6e01b1ac06c6a01b19c08c6601b18c05c6201b16c06c5a01b15c09c56012dbc03b6b012d9c03b6300ed6c04b5700ed2c03b4901a5bc0696e01a5ac0696701a58ec816201a56e4f15a01a55c0695601251c049460125140493b0124e8049370124d80393302e1ac0b86302e16c0684b02e1240684301a1040483b00e0cc0681b01a0640681302e04407a480529100597c03e5d00594c01e5200f94401650007a480529100996401a5300dc780171c004c6c0371a004c6401718006c6802716004d7e0375e804d76c995cb2556a01359803b5e00ed3b1227eb1c9ca4e26a80499814a5d01296804a5901296004a5601295404a5401292804a46c905f80f97a03e5dac31729245ab231660125781495d01a5700394e0124b80492d0121640b85102e0a40b82102e0640b8110375bc0dd670131bc03c6b01319c03c6300f16c04c5701e9bc0da6e01e9ac07a6701e98c07a6201e96c07a5a01e95c15a5600e93c04a4b01292804a470129180796f0165b80796b01e5a807967022598079630165880795b01e568079570265580394f00e5380492f0124b80492d02e1ac0b86302e16c0484b00e10c0782b02e0a40782301e0840781b02e0640781301e0440b9600161b00b86804a19005860 15 32767 6 63 11 2047 22 4194303
def cc_36_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xb572ab689faf9e459e409e409cc6912f866b79746f686f016cc96cc06c426a8761a455ef554253874b613faf385d32582c58251d16f9164214c60ca100ef0003 0x3d6f00f5b803d6d0231bc08c6e0271b75f46c02319c08c6502318808c5f02315c03b6f00edb403b5f00ed6c03b5900ed4c03b5100ed2c03b470225bc0696d0225ac0796902259c0696502258c0796102257c0895b02255c0895303652c0d94700e4fc0393b00e4dc039330221ac0886902218c0b86102216c0885304a12c0383b00e0cc0d81b03604c09d6f0175b809d6b0235a809d6702359809d6301758803c5e00edbc03b6b00ed9c03b6300ed240a96f02a5ac0a96702a58c0995f01a5740995b01e5640995701a5540995301e5440393f00e4ec0393700e4cc0a86b02a18c0985b0261640985302e1440383b00e0cc1781b05e04c0dd6f03759c03c6f00f1ac03c6700f18c03c5b00f15c07a6f01e9ac07a6701e98c07a5b01e95c03a4f00e93803a4700e90c03a4201e5bc0596e01e5ac0796a01e59c0896601e58c0596201e56c0795a01e55c0995600e51c0394600e4bc0392e00e4b40d86b03618c1085b00e12c0384301e0ac0782301e06c0b81901e04c07811016db012b6801ad9005b60026d6006b7c022de006b74d68dc00697cd645c35b56fd6159c03c6f00f1ac03c6700f18c03c5b00f15c06b6f016db806b6b022da806b6701ad9806b63016d8806b5b026d6806b5701ad5803b4b00ed280696f01a5ac0696701a58c0695b01a55c0394f00e5380394b00e50c0394200e4fc0393e00e4f40e86b03a18c0e85b00e12c0384301a0ec0683901a0cc0b83101a06c068130775bc1dd6700f1bc03c6b00f19c03c6300f16c03c5703a9bc0ea6b03a99c0ea6303a96c0ea5700e93c03a4b00e91c03a4302e5880b95a00e5080b92a02e1bc0586e02e1ac0886a02e19c0886602e18c0586202e16c0985a02e15c0985602e0bc0782e02e0ac0682a02e09c0682602e08c0782200e0776356fd8559c03c6f00f1ac03c6700f18c03c5b00f15c03b6fd80db803b6b00eda803b67d78d9803b6300ed8803b5b00ed6803b57d74d5803a4600e8db1616fc245aee1167b2c58e5415b81855c0394f00e52c0394700e50c0393f00e4f40393bd704e403937d5c4d40393300e4c41786b05e18c1785b00e12c0384300e0ef5603900e0cc038311740a41781b05e04c0fd7603f59805c7e0231e808c760171c805c6e0131b404c6c04b1a818c6904b1a012c6601319404c6401718b3c4610171833f45902716004b6d00eda404b6500ed8403b5900e93803a3e0525b4189690525963c16194c5672b14d036525101450365040b86902e1844e049c8010408b5c03f5b804b6e00ed380693d01e4e40693501e4c40b83902e0c403a4001e5032925c01e9435115c0125600495401e5435013403f5f80fd6e03f1f804c7d0131f008c7a03f1e408c780231d804c750131d00fc72d4d1c7524700171b808c6a02319805c62012df403b79012dd403b7100e93803a3e0525f40f97903e5d74f171ca05340d9494385140d94102e1e40b8711301271e0410135bc05d6e0135b405c6f01719c04c5f01317404c5702715403b6b012d9c03b63012d5c04b56012d5403b4b012d1c04a560165bc0596b01659c0596301257c0495d01256c0795901255c0695501254c0495102a52c0a94700e4fc0493b0124dc039330161ac0586301216c0b85901214c0485102a12c0483b00e0cc0b81b02e04c03a4001e5033625c01e942af15c012560049540165434c1340135f804d7d0135f004d760135d404d7403f5c818d6a01359804c7d0131d404b76012dd40fb6a062d9804b5e03ed7405b5c00ed3803a5e00e93b3515d012564049550365440f93dd2c4e41493503e4c40485902e1440b83902e0c408d6f02359c04c6f0131b404c6701319403c6300f16c04c57012d9c04b66012d9408b5b022d6808b57026d5803b4f00ed380896f0225ac0896702258c0d95b03655c0394f01252c0494700e50c0893f01a4f40893b01e4e40893701a4d40893301e4c40886b02218c0b85b01212c038430220ec0b8390220cc0883102e06c0b81302316c08c5702314c04b5f00ed6c03b53012d3c04b4700ed0c0895f02256c0895702254c0994f02652c0994702650c0393f0124ec0493700e4cc0885b02214c0984b02610c0483b00e0cc0b81b02e04c06c5f01b16c06c5701b14c06b5f01ad5c08b4f022d1c04a5f00e96c04a5700e94c04a4f00e92c03a4300e8ec04a3701a16c0685302212c0884302e0ec0482b00e08c08c5f02315c04b5f00ed6c03b5300ed2c04b4701e57c0795b01e55c0795301e52c0794700e4fc0493b0124dc0393302216c0885302e12c0483b00e0cc0781b01e04c08c5f02315c04b5f00ed6c03b5300ed2c04b4702257c0895b02255c0895303652c0d94700e4fc0493b0124dc0393302216c0885702214c0b84b02e11c0483b0120dc0383302e07c0b81b02e05c0b8130135bc04d6e0235b404c6f0131b809c6dd211b004c6701319404c6202317c08c57012dbc04b6e012db404b5f00ed6c03b5300ed2c04b470129b80496f0125b80696dd1c5b00496b0125a4049670125940496301258807961d185800895f02256c0895702254c0d94b03651c0393f0124ec0493700e4cc0486e0121ac0486901218c0486202e1874506002216c0885302e12c0483b00e0cc0b81b02e04c08c680271633425c01e9400f95c0125600495401e54004d7e0135f404d7c03f5e804d760135d404d7402b5a804d660131f404c75012df804b7dcf0dab43366012d780fb5d022d7003b4e00e97803a4eccc57404959012557261510524f7421390524d6c31310121640b85102e0e40b8310175bc05d670131bc04c6d00f1ac04c6701319403c5b01315c04b6f012db804b6d016d6c05b5a016d5c09b5600ed3c03b4e0165bc0596b01659c0596302a56c0a95700e53c0494b01251c039430164fc0593d0164ec079390164dc069350164cc059310161ac0586302a16c0484b00e10c0583b02e0e4058330160c40b81b02e04c04d6c01359004b64 16 65535 6 63 11 2047 22 4194303
def cc_36_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a91c3c62036cf66d7908bb745d226e21c69dd322b17c54b9925a892c14d552e9cf74c2924d510fdc7a3737b5988d4a870492c1f160d29850e21e290e4304d940f5e001e 0x12d7d0235d40bc7d0231e408c7505f1c40bc6d02319408b7e022db812b560369f408a790229d40da710368d40897a0225e00896a0465681194a0465080d92a0364880a85a02a1580384e0461281384600e1080d82e0360a80d8260360880881d00f1b403c6a02319803c65016db803b6d00ed680ab5600ed3803b4d0229b812a560365240394100e4f40d9390364d4039310364940384d05e1140b83905e0d4038310231bc12c6d02319c08c6502317c08c57022dbc0bb6d022dac08b69022d9c08b65022d8f7d361022d7c17b5d022d6c08b57022d5408b5304ad2c12b470229b808a5e04a9180896f0365b40896b0225a408967022594089630365840895f02256c0895702254c0d94b03651c0d93f0364ec0d9370364cc0d92504612c1284705e0fc1183b05e0dc1183303607c0d81b03605c0d81304b5bc08d6702f1bc08c6b02319c0bc6302f16c0bc570369bc08a6b02299c0da6303696c0ea5702e93c0ba4b02e91c0ba430225a80b95a02e5280b94202e4a80b92202e16c0985a02e15c0985602e13c0384e02e12c0484a02e11c0484602e10c0384202e0bc0782e02e0ac0682a02e09c0682602e08c0782202207403c6d00f1a805c6600f19405b6e00edb403b5a02ad5803b4e00ed340393d0364e40d93500e4c40b83902e0d40383102b5b803c6a02319803c55016db803b6a022d9803b6200ed540393d0364e40e93500e4c40383d02e0e40b83500e0c408d6a0235980ac6e02b1780bb5d00ed640ab5500ed440ab4503a5740a95902a5540d95102a5140a84902e0e80b8360360780b81204b17c08c5702ed7c08b5b022d5f7a353de4d2c0bb4703657c0895b02255c0d95303652c0e94703a4fc0b93b02e4dc0d93302e12f7804702e0fc0b83b02e0dc0b83303607c0b81b03a05c0b81304b1bf9246d02319f6f46504b17c08c57e44dbf9036d022dac03b69022d9f44365e3cd8c03b61e34d7f8b35d022d6c08b57e28d5789353e18d2f85347e109bb8425eda09180d96fe0c5b40896b5a85a4089674bc5940d963e085840d95f02256c0895703654c0d94b05651deb13f0364eda91370364ccf2125dfc1b80886b1441a77e063df018b7b061ddc1800885b30414cb304b2840ec7f03310806c0d8130175bc05d6e0175b405c56016dbc05b6b016d9c05b63016d7c04b5d016d6c03b59016d5c04b55016d4c03b5101699805a560165bc0596b01659c0596301657c0595d01656c0795901655c0695501654c059517a84fc1593b6a04dc159330161ac0586301616c0b85901614c058510660ec1983306606c158130235b808c6702319808c65022dbc08b6b022d9c08b63022d3c04b4d022d2c03b49022d1c04b45022d0c03b410225bc0896b02259c0896302253c0694d02252c0794902251c0694502250c079410364fc0d93b0364dc0d9330221ac0886302212c0a84902210c088410860ec2183303606c0d81301317c04c5b01315c04c5301257c0495b01255c0495302253c0894b02251c0894301216c0485302212c0884302e06c0b81301b17c06c5b01b15c06c5301a97c06a5b01a95c06a5302293c08a4b02291c08a4301a16c0685302212c0884303a0ac0e82302317808b5f022d6c08b57022d4c0795f01e56c0795701e54c0793f01e4ec0793701e4cc0885b02214c1083b0420cc0781b01e04c08b5f022d6c08b57022d4c0895f02256c0895702254c0b93f02e4ec0b93702e4cc0885b02215c0885302e0fc0b83b02e0dc0b83302e07c0b81b02e05c0b8130235bc08d6e0235b408c6e02317808b6f022db804b6ddccdb008b6b00eda408b67012d9408b63022d8803b6100ed8008b5f022d6c08b57022d4c08a6e0225bc0896e01a5b77216c0225ac0796902259c0696502258c0896201e5877116002257c0895b02255c089530364fc0d93b0364dc0d9330221b80886b0221a4088630221880b861dc01800885b02214c1983b0660cc0d81b03604c05b5f016d6c05b57016d4c0595f01656c0595701654c0793f01e4ec0793701e4cc0585b01614c1083b0420cc0781b01e04c05b5f016d6c05b57016d4c06b4901697c05a5b01695c05a5301a8fc06a3b01a8dc06a330165580585b01614c0683b01a0cc0e82b03a08c05c6f0171b805c6d016dbc05b6b016d9c05b63016d3c04b4d016d2c03b49016d1c04b45016d0c03b410169980596f0165ac0596701658c0594f0165340594b01652807949db85200594701651806945db451005943016505e813f0564eda61370564cc0586b01618c0584b02e124058430161041c83b0720cc1c81b05604c09c6b0231a809c6902719c08c6601718c09c6102715c08c56016dbc0ab6b02ad9c05b63016d7c09b5d026d6c09b5704ed5405b53026d3c09b4b00ed2409b47026d0c03b4102a99809a560165bc0a96b02a59c0596301657c0995b02655c0595302653c0994b0265240994702650c0d94179c4fc1593b6944dc1593302a1ac0586302616c0585302612c098430660ec1983306606c158130131bc05c6e0131ac04c6a01319c08c6601318c04c62012dbc04b6e00edac04b6700ed8c0ab62012d1c04b46012d140a96f0625ac1896702a58c0494f0125340494b01e5240494701a514049430125040393f0124ec0493700e4cc0b86b02a18c0484b02e124048430121040483b00e0cc0b81b02e04c04d6f0275b809d6b01359c09d6302b58809c6f0271ac09c6702718c03c5f00f17804b6f00edac0ab6a012d9c0ab6600ed8c04b4f026d3803b4b00ed2403b43026d0803b4102a99809a5e02a5bc0a96b02a59c0a96302657c0495b01255c0995302653c0994b02651c0994300e4fc0493b0124dc0393302a1ac0a86301216c0985302612c098430120ec0383302e06c0b8130271bc05c6e02717c05c5e02316c0ac5902b14c05c5202b1440ab6e02ad7812a6f0229ac08a6704a98c0aa5f02a97408a5b02295c12a5502a94c0aa4f02692c09a4702a90c0aa350365bc0896b02259c0d96302a57c0895b02255c0a95302a53c1594d02652c0994702a5140a9430564bc0d92b05649c0d92304a1b80886b04a18c1286202216c0a85302612c0a8430860ac2182305606c0d81301b5bc05d6e01b5ac06d6a01b59c08d6601b58c05d6202adbc15b6b056d9c0ab6301ad7c04b5d01ad6c03b5901ad5c04b5501ad4c03b510569980696f01a5b80696b01a59c0696302a5880695701a5580695501a4fc0693b01a4dc0693303a1ac0a86301a16c0b85901a14c0685103a0ec0e83301a06c068130375b80ac6f0371ac0dc6702b18c07a6f02a9b807a6b01e99c07a6301e98807a4f01e92c07a4701e90c0796f0165b80796b01e5a807967022598079630165880794f00e5380794b012528079470125180794300e5080792f01e4b80792d0361ac0a86304212c1084301e0ac0782301e06c0b81901e04c0781102b1bc0bc6b02f19c0ac6302a9bc0ea6b03a99c0aa6302e93c0ba4b02e91c0ba4302a5880a86f0161b80b86b0221a80b8670221980a8630161880b84f00e1380b84b0121280b8470121180b84300e1080b82f01e0b80b82b01a0a80b82701a0980b82301e0880981d0275bf7556e02b5af7456a02759f6f56602b58f6c562dad1b80ab6f062dac18b6702ad8c18b5fda8d7409b5b00ed6409b57cdcd5418b5300ed4769345da09980a96f0625ac1896702a58c1895fd9c5740995b5985640995749455418953d98545e613f75c4eda41376244cc1886b02a18c0985b13c16418853d94144a003b1f80cc4101b06804c0fd7603f59803c6d00f1a403c6500f18403c59016df803b7a022dd803b72016db803b6d016db003b6a00eda403b6804ad9803b6504ad9003b6200ed8403b6000ed6403b5800e91803a360525b4189690525963f1619585640393d0364e75b13500e4c40b86902e1841d83900e0c41d82901e9235924400e5300794804e5100394003f5f80fd6e00f1f403c7900f1d403c7103edf803b7d04edf003b7a00ede403b78022dd803b75022dd003b7200edc403b70016db803b6a022d9803b6200e91803a360525f40f97903e5d76217100e4f40d939d604d40393102e1e40b8710760e4038310760a403d6f00f5b803d6d0171bc05c6701717c05c5d01715c09c5500edac03b6900ed9c03b6300ed8403b5700ed5403b4b00ed1c0596f0165ac0596701658c0595f0165740595b01e5640595701a554059530165440a94b02a51c0393f00e4ec0393700e4cc0586b01618c0585b02e164058530161440a84b00e0ec0383305e06c1781300f16c03c5700f14c03b5f00ed6c03b5300ed3c03b4b00ed1c03b4302257c0895b02255c0895302653c0994b02651c0994300e4fc0393b00e4dc0393302216c0885302612c0984300e0ec0383303606c0d813 17 131071 6 63 11 2047 22 4194303
def cc_36_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x9b494a9c640d112f68454bf7ade55ae6716d18b36c986d2b63555d5283ad2962892e42a79e5c0ef8c6cad2ff995998a794514a223a0e3b855721e7108ba038341714002e 0x16db808b6a022d9805b6200ed3804b4a012d1803b4203699807a3e012528049460124e40792902e0e40b83102e064078110131bc03c6b01319c03c6302adbc0db6700ed3c04b4701e9bc07a6b01e99c07a6300e93c04a4b01292804a4701291807a3b01e8dc0796f0165b80796b01e5a807967022598079630165880394f00e5380793b01e4e807937e784d80492f0124b80492d02e1ac0a86301212c0384302e0ec0782b02e0a40782301e0840781b02e0640781301e04404c6f00f1ac04c6700f18c0ab6f046d9c03b4f012d1c0aa6f03a9ac0ea6702a98c03a4f01292c04a4700e90c0ea3b03a8dc0494a02a1bc0586e02e1ac0886a02e19c0886602a18c0586202e0ec0b83a02e0dc1183602e0bc0782e02e0ac0682a02e09c0682602e08c0782201207404d6fea15b80ad6be9d5a804d67e955980ad63e8d58803c5e012dbc03b6be88da804b67e84d9803b6300ed240aa6fe1499c13a5fe8097404a57cdc9576924500e8fc04a3702a5bf0a16bb9459c0a96307657f9f15d01256dce15901255dae15507654f9d15100e4fc0493b0124dc039335c84ad3612702e1ac0a86301216c9005902e14f9c0510120ec0383302e0ac0b81b02e04c05c6e01717809b6f012db409b6b00eda409b67012d9409b6300ed8405b5f02ad6c0ab57016d4c0aa560265bc0696d0265ac0796902659c0696502658c0796101657c0a95b02a55c059537c04fc1593b6b04dc159330261ac0986902618c0b86102a16c058530660ec1983306606c1581300f5bc03d6d0171bc05c6701317c05c5700edac05b6a00eda404b67016d9803b6300ed8404b57016d580fb5500ed2c04b4701699805a560165bc0596b01659c0596301257c0595b01655c0495302a52c0a94700e4fc0493b0124dc039330161ac0586301616c0485302a12c0483b00e0cc0b81b02e04c0fd6f03f5b80fd6d02b1bc0fc6e01319c0fc6201717c0ac57012dbc05b6e016db404b5f00ed6c03b5900ed4c03b5100ed2c0ab4a012d1c0ab460229580d96f0125ac0496703658c0595f03656c0f95701654c0a94b02a51c0393f0124ec0493700e4cc0486b02e18c0b85b01614c0a84b0120ec0383302e06c0b81300f5bc03d6d0131bc09c6d01319c04c6501717c0ac57012dbc04b6e012db404b5f012d7803b5b00ed4c05b5200ed2c0ab4a012d1c04b460125bc0696d0125ac0496901259c0496501258c0796101657c0f95b03e55c0595302a52c0a94700e4fc0493b0124dc039330121ac0486901218c0b86102e16c0585302a12c0483b00e0cc0b81b02e04c05d6f02b59c05c6f0371ac0dc6701718c0ac5b02b15c05a6f0169b807a6701698c05a6201e96c07a5a01e95c0aa5601e93c07a4b01e91c07a4301e59c0696601e56c0795a01e55c0995601e53c0394e01e52c0494a01e51c0494601e50c039420164bc0592e0164b40d86b01618c0a85b04212c1084301e0ac0782301e06c0b81901e04c0781101b5ac07d6a0171bc0ac6701b17c09c5d01b15c06c55016dbc0db6b036d9c05b6301ad7c04b5d01ad6c03b5901ad5c04b5501ad4c03b5102ad2c0ab470369980596f0165b80696b01658c0596201657c0595e0165740694b02a5280694701a5180693f01a4ec0693701a4cc0d86b01618c0685b01a1640685302e1440a84b03a0ec0e83301a06c068130175bc0ad670171bc0bc6b02f19c05c6302b16c0ac570169bc0ea6b03a99c05a6302a96c0aa5702e93c0ba4b02e91c0ba430165880a95a02a16c0985a02a15c0985602e13c0384e02e12c0484a02e11c0484602e10c0384202e0bc0782e02e0ac0682a02e09c0682602e08c0782201607405c6f02b19c05c5fdd51740ac57e6915405b6fe64db40fb6b03ed9f98365016d8c05b5fd34d740fb5b00ed640fb57e5cd5405b5300ed440ab4b02ad1f84266e109580596f03e5ac0f96701658c0595f4d45740f95be585640f957e545540595359c5440a94b02a51def13f7604edab1376284cc0f86b01618c0f85be50164058531401440a84b28c0ec8203310c06c1b01302319808c5602adbc08b6b022d9c0ab63026d7c04b5d026d6c03b59026d5c04b55026d4c03b51026d240a96f0225ac0896702a58c0995f01a5740995b01e5640995701a5540995301e544099490564fc0d93b0564dc0d9330221ac0a86302616c0b85902614c098510660ec1983305606c0d81300f5f803d7d00f5f003d6e04b1f408c7502b1740ac55022de803b79022de008b76012dd404b7400edc408b6a022d9804b65022d9008b56022d5408a7e0229b812a460365f4089790225d40d9710365740d9590365540d9510364e40d9310364940887ee041f0088790221c80b87102e1c01185904614403d6f00f5b812c6f02319c04c5f01317404c5702715403b6b022da804b67012d9803b63012d5c04b56012d5403b4b012d1c0d96f0225ac0896703658c0495f0125740495b01e5640495701a554049530125440d94b05651c0393f0124ec049390124dc039330364c40886b02e18c0485b02e164048530121440b84b0120ec0383302e06c0b81304b5f408d7500f1f403c7a00f1e403c780231d803c750231d003c6d00f1a808c6600f19408c64022df803b7d012df005b6e00edb413b6c00ed680ab5600ed3803b4d0229f808a6e04a9580d97d0225e4089750365c40d94900e5040393d0364e40d93500e4c40d9250221f81b87c0221e40887205e1c77d0700460e4038310171a805c6601319409b5a026d5803b4e0169b80aa5601a4f40793901a4d4079310364940b83902e0c408d7e0175f78e57c00f5b803d6d02b1f408c750171b408c650171740ac5500ede404b7500edc405b6a00eda405b66012d9408b6400ed8405b56022d5405a7e0169b805a6c02a9180d97d0225e4089750365c40596d0225a4089650165840595d0365640d9550165440d9250221f8088790221c80b87102e1c0088690161841185901614404c650169b80aa560364940886e02218813d6fe315b813d6d02b1bc08c6701317c0ac5700edac03b69012d9c03b6300ed8404b57022d5808b5500ed2c04b470169b80aa460365bc0896b02259c0d96301257c0d95b04e55c0495302a52c0a94700e4fc0493b0124dc039333f84978006e0221ac0b86305e1880b85b01214c0a84b0120ec0383302e06c0b81300f5bc03d6e0231bc08c6e01319c08c6202317c08c57012dbc08b6e04edb404b5f022d7803b5b00ed6403b53022d4803b5100ed2c12b4a012d1c12b460229b808a5e04a9180896f0125ac0496702258c0895f02256c0895702254c0d94b03651c0393f0124ec0493700e4cc0d9250121ac088630221780885b02214c0885202e12c0483b00e0cc0b81b02e04c0ad7d0235d403c7d00f1e403c7500f1b403c6a01719803c65022df803b7d04edf005b6e00edb413b6c00ed680ab5600ed3803b4d0169f805a6e02a9580d97d0225e4089750365c40393d0364e40d93500e4c40d9250221f8088790221c80b871de81c01183900e0c403d6e00eda808b6600ed540695d01e5640695501e5440b85902e14412d6e0175b403b6900ed8405b5600ed5405a6e0564941286e04a1880ad7e0275f00ad6e00f1f403c7900f1d403c7100f1b403c6a02319803c6504b19003c5504adf803b7de20df003b7a00ede403b78022dd803b75022dd003b7200edc403b70016db803b6de1cdb003b6a022d9803b65022d9003b6200ed540aa7e02a9b81597d04a5e4129750565c40393d0364e41493500e4c41592504a1f80b87904a1c80b871de41c01183900e0c40ad7e0135f404d7c0235e80ad790235e008d760135d404d7404b5c80ad710775c005d6e0235a808d6601758803c5e012df403b79012dd403b71012db408b6a022d9804b6504ad9003b4902a9f80aa6e02a9101597d04a5e4129750565c41495d02a5640a9550365441592504a1f80b87904a1c80b87102e1c00a85904614408b6f022d9c05b5f016d5c05b4f016d3405b4702ad1408a6f0229ac08a6702298c05a5f01697405a5b01695c08a5501694c05a4f01692c05a4701690c0aa3b02a8dc0896f0225ac0896702258c0595f01656c0595701654c0594f0165340594b01651c0d94501650c0a93b02a4dc0d92f0364ac0d92703648c0886e0221ac088630221880585b01614c0584b01610c0a83b0720ac1c82303606c0d81301b5ac05d6901b1bc06c6d01b19c09c6503717c08c5701adbc04b6d01adac03b6901ad9c04b6501ad8c03b61036d7c08b5b022d5c0db53056d2c15b4701a59c0696601a5940695b0225680695701a5580695301a52c0694701a4fc0693e01a4ec0693701a4cc0d93201a1ac0b86901a18c0686102216c0d85303a12c0e83b03a0cc0681b01a04c0dd6f02359c0dc6f0231ac08c6703718c15c5b05715c07a6f01e9ac07a6a01e99c08a6601e96c07a5701e93dec24e01e92c07a4701e90c07a4201e8d40796f0165b80795b01e568079570265580794f00e5380794b012528079470125180794300e508079353e44d00792f01e4b80792d0221ac0d86304216c1084b04210c0782b01e08c0781b02e0640781301e04403c5e02ad340ab4502296808a5602291808a450361340d8490361140d8410360a40d8210235b808c6e04f1b403a6900e98408a460229140596e02a4d80d8150235b85256c022dbc12b6d022d9c08b65022d3c08b470229bf8126d0229ac08a6902299c08a6502298c1ba6102293f8024d02292c08a4702291408a4304a8ec12a370225b80894e04a4d80886f0361b40886b0221a408867022194088630361840884f02212c0884702210c0d83b0360dc0d82f0360ac0d82703608c0d815 17 131071 6 63 11 2047 22 4194303
def cc_36_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xef9f6ed23495b9c90c15a5a2d2c7156203b0c0d8406be095f00ae0357002b7035a03a2954f2464569093379d5b62d97e66a6b14ad11f6c0ea225a3622160b4b831520031 0x175bc0ad6700f1bc03c6d00f1ac03c6a00f19fcf46600f19403c5b00f15c03b6ff38db803b6d00ed6c03b5a00ed5fcd35600ed3c03b4e00ed3405a6fe2499c0aa5700e93c03a4700e8fc03a3d00e8dfc32350165bf0d16bba059c0596302a56c0a95700e53c0394b00e51c0394300e4fc0393d00e4efc113900e4dfc013500e4cc039315d04ad451270721ac0586302a16c0384b00e10c0383befc0e40383300e0c45f02b11406c1e01300f1bc03c6b00f1a803c6702b19803c6300f17c03c5d00f16c03c5a00f15c09c5600f15403c5300edbc03b6d00edac03b6a00ed9c08b6600ed9403b6300ed7c03b5d00ed6c03b5a00ed5c09b5600ed57a635400ed4c05a6f02a99c05a5f02695c03a4f00e91c03a3f00e8f403a37ee08d40596f02a5ac0a96701658c0595f02656c0995701654c0394f00e52c0394700e50c0393f00e4ec0d93900e4dc0393300e4c41592b51049c0a86b01618c0985b01614c0384b00e10c0383b00e0cc1982b06606c1581300f5bc03d6e00f5b40ac6e02b17803b6f04adb803b6d00ed7c05b5e00ed6c03b5300ed4803b4503e9bc04a6702a97c0aa5d02295c12a5500e8fc03a370365bc0496b01259c0d96302a57c0895b02255c0a95300e4fc0393b00e4dc039330364ac159270121ac0b86302216c0a85300e0ec0383302e0ac0b81b02e04c03d6e00ed7403b5900ed5403b510169b805a5e00e8d80695d01e5640695501e5454212502e1640b8510720a403d6f00f5b803d6d00edac03b6a00eda403b67016d9803b6300ed8403b57016d5803b550169bc05a6d01699f8726501697c05a5d01695fbb25500e8fc03a370165bc0596b01659c0596301657c0595d01656c0795901655c0695501654c0595100e4fc0393b00e4dc039330564ad411270161ac0586301616c0b85901614c0585100e0ec038330720ac1c81b05604c03d6f00f5b803d6d0231bba646c02317803b6f00edb403b5f00ed6c03b5900ed4c03b510229bc0aa6d02299c08a6502297c0aa5d02295c08a5500e8fc03a370225bc0696d0225ac0796902259c0696502258c0796102257c0895b02255c0895300e4fc0393b00e4dc039330364ac0d9270221ac0886902218c0a86102216c0885300e0ec0383303e0ac0d81b03604c03c5d00f15408b6a022d9809b5a026d5803a4e00e8f80793901e4c407b4ced852006944ec44d007930ed893007a4001a513b513404f16007b4cecc9300693cec04c017840ec44f007a48ec09100694cee15b803c6f00f1ac03c6700f18c03c5502adbc05b6e062dac08b6a062d9c08b6602ad8c05b6200e93803a3e02a5bc1896b06259c0a96300e53c0394b00e51c03943edc4fc0693ded04ec07939ec84dc06935ebc4cc0793105e1ac0a86300e12c0384305e0ec0b83905e0cc0b83105e06c178130375b805b6e022da808b66016d8803b4e00ed2803b4600ed080da6600e91807a3e00e4e40792902e0e40b8310420a40dd6e00f1bc03c6b00f19c03c6302adbc0db6700ed3c03b4701e9bc0aa6e01e9ac07a6701e98c07a6200e93c03a4e00e91c03a4300e90807a3b01e8e807a374f08d80796f0165b80796b01e5a807967022598079630165880394700e5180793b01e4e807937eb44d80392f00e4b80392d0361ac0a86300e12c038430420ec0782b01e08c0781b02e0640781301e04403c6f00f1ac03c6700f18c06b6f016db806b6b022da806b6701ad9806b63016d8803b4b00ed280aa6f05299c03a4f00e91c06a3f0528f406a3701a8d40696f01a5b80696b01a59c0696302a5880394f00e5380394b00e50c0394200e4fc0393e00e4f40692b0524a80692701a4980e86b02a18c0384b00e10c0683b01a0e40683302e0c40e82b01a06c0681300f1bc03c6b00f19c03c6302adbc11b6700ed3c03b4702a9bc0ea6b03a99c0aa6300e93c03a4b00e91c03a4303a8ec0ea3702a5880394202e4e80b92a02a1bc0586e02e1ac0886a02e19c0886602a18c0586202e0ec0b83a02e0dc1183602e0bc0782e02e0ac0682a02e09c0682602e08c0782200e077bd56e00f1bc03c6b00f1a803c67ef119803c6300f15403b6fee8db803b6b00eda803b67ee4d9803b6300ed8803b5502a9bf8626700e93c03a4700e8fc03a3d00e8dfae23502a5bf0b16bb9859c0a96300e53c0394b00e51c0394300e4fc0393d00e4efac13900e4dfab13500e4cc039315cc4ad3b1270861ac0a86300e12c0384300e0efaa03900e0cc038311780ac4401b07004c04d6f0175b804d6d01315803b6b016da804b67012d9803b63012d5c04b56012d5403b490169bc05a6701297c04a5d01295c13a5502691403a3f0128dc0596f0165ac0596701658c0495f0125740495b01e5640495701a554049530125440393f0124ec0493700e4cc1392b04e49c0586b01618c0485b02e164048530121440483b00e0cc0b82b02e06c0b81301319c04c6601319404b6f012db404b67012d9403b6300ed2c03b490229bc08a6702293c08a4d02291c0aa4500e8fc04a370225bc0896b02259c0896302253c0694d02252c0794902251c0694502250c0794100e4fc0493b0124dc039330364ac0d9270221ac0886902218c0a86102212c0a84902210c088410120ec0383302e0ac0b81b02e04c03c5b012d7c03b5b00ed4c04b4f02297c08a5702693c09a4700e8fc04a3702257c0895b02255c0895302653c0994b02651c0994300e4fc0493b0124dc039330364ac0d92702216c0885302612c098430120ec0383302e0ac0b81b02e04c04d6f0135b808d6d0131bba646c012dbc04b6e012db404b5f00ed6c03b530129bc0fa6d01299c04a6502297c08a5700e8fc04a370125bc0696d0125ac0496901259c0496501258c0796102257c0895b02255c0895300e4fc0493b0124dc039330364ac0d9270121ac0486901218c0b86102216c088530120ec0383302e0ac0b81b02e04c04c6e012db404b65012d3403b49012d1403b410169b805a4e00e8f80694d01e5240694501e5053912502e1240b8410131bc04c6e0131b404b6f012db403b6b016da804b67016d9804b6500ed6403b4b016d2803b490169bc05a6702a95405a4f01693405a47e9091403a3f0128dc0596f0165ac0596701658c0594f0165340594b01e5240594701a514059430165040393f0124ec0493700e4cc1592b4e049c0586b02e1a4058630161840584b02e124058430161040483b00e0cc0b82b02e06c0b8130135bc05d6e01359c0ad6301758803c5e00ed9c04b6600ed9403b5f02ad7803b5d02a9bc08a6702a97c04a5702a91403a3f00e8dc0a96f0225ac0896702a58c0a95f01256c0495702a54c0393f00e4ec0393700e4cc0d92b05649c0886b02a18c0485b02a14c0383b00e0e80383600e0cc0b82b02e06c0b81300f5bc03d6e00f5b404c6f0131b804c5f01317804c5b01316404c5301714804c51012db803b4e0129bc04a6702a97c0aa5d02295c12a5501293c04a4702a8d40496f0125ac0496701258c0a95f02256c0895702a54c0494f01252c0494701250c0d92b04e49c0486b01218c0885b02a14c0484b01210c0b82b02e06c0b81302b5bc05d6e04f5ac08d6a04f59c08d6602b58c05d62012dbc03b6b012d9c03b6301295804a3602a5bc1896b06259c0a96304e57c0695d04e56c0795904e55c0695504e54c0795100e4fc0493b0124dc0393302e1ac0a86302e16c0b85902e14c0b8510120ec0383302e0a40b81b02e04c06d6f0175b806d6b01b5a806d6702359806d6301758804b6f00edac04b6700ed8c03b5b00ed640aa6f05299c06a5f01a97406a5705295403a3f0128dc0696f01a5ac0696701a58c04957012558049550124ec0493a0124dc0493600e4cc0692b01a49c0b86b02a18c0685b02e1640685301a1440483b00e0cc0b82b01a06c0681901a04c0b811 17 131071 7 127 11 2047 22 4194303
def cc_36_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x946d63e278730dfac4780d5cca76c6d997b45fcc55c46540612d46454c0f2c538884c7b529f008e3322e148b0122c00890422400858721600850120a146933184403d48065200032 0x4b5bc08d6700f1bc03c6700f18c03c5b00f15c0fb6f022d9c11b5700ed3c03b470369bc08a6b02299c0da6303696c0ea5700e93c03a4b00e91c03a430368ec0ea370225a80b96202e5680394a00e5080b93a02e4a80b9220221ac0486a02e16c0985a02e15c0985600e10c0384202e0ec0b83a02e0dc1183602e0bc0782e02e0ac0682a02e09c0682602e08c0782200e07412c5f02315c03b5f00ed6c03b5700ed4c03b4b00ed1c0fa5f02295c18a4700e8fc03a3703657c0895b02255c0d95303652c0e94700e4fc0393b00e4dc039330364ac0e92702216c0885702e14c0b84b06e11c0383f00e0ec0383302e0ac1182703607c0b81b03a05c0b81304b5bc08d6700f1bfe546e00f1b403c6700f19403c6300f18803c5b00f16803c57e8915803b67f90d9803b6500ed6c03b5a00ed5fe335600ed3c03b4e00ed340fa6f02299c18a5700e93c03a4700e8fc03a3d00e8dfe22350365bc0896b02259c0d96303656c1595700e53c0394b00e51c0394300e4fc0393d00e4efe013900e4dfdf13500e4cc039310364ad521270221acc206307616c0384b00e10c0383b00e0ebde039f740e00383600e0cc038311800ac4601b03604c03d6f00f5b803d6d00f16c08c5702314c04b6f012db804b6d012d7c04b5e00ed6c03b5900ed4c08b5200ed4404b4f012d3804b4700ed0c0ab420129bc0fa6d01299c04a6502297c0fa5d02295c08a5502a93c0fa4700e8fc04a370125bc0d96d0125ac0496901259c0496501258c0d96102257c0895b02255c0895302a53c0d94b03651c0a94300e4fc0493b0124dc039330364ac0d9270121ac0486901218c0b86102216c0885302e12c0a8430120ec0383302e0ac0b81b02e04c03d6b00f5a809c6e02319804c56012dbc03b6b00ed8c04b5f012d7403b49012d140aa6f02299c09a5f02697409a5704a95409a4500e8fc04a3702a5bc0896b02259c0a96302657c0695d02656c0795902655c0695502654c079510265240994500e4fc0493b0124dc039330364ac159270221ac0a86302616c0b85902614c098510261240483b00e0cc0b82b02e06c0b81300f16c08c5702714c04b5f00ed6c04b5700ed4c04b4f012d1c03b4302a97c08a5702693c12a4700e8fc04a3702a57c0895b02255c0a95302653c0d94b04a51c0994300e4fc0493b0124dc039330364ad5112702216c0a85302e12c098430120ec0383302e0ac0b81b02e04c03d6f00f5b803d6d0131bba646c012dbc04b6e012db404b5f012d7803b5b00ed6403b53022d4803b510129bc0fa6d01299c04a6502297c0fa5d02295c08a5500e8fc04a370125bc0d96d0125ac0496901259c0496501258c0d96102257c0895b02255c0895300e4fc0493b0124dc039330364ac0d9270121ac0486901218c0b86102216c088530120ec0383302e0ac0b81b02e04c03d6f00f5b803d6d00f1bc03c5f00f17803c5d012dbc04b6e012d9c04b62016d7c05b57012d3c04b4d012d1c0ab450129bc04a6701697c05a5d01695c08a5501293c04a4702a8dc0496f0125ac0496701258c0595f01656c0595701654c0494f01252c0494701250c0a93b02a4dc0d92b03649c0486b01218c0585b01614c0484b01210c0a83b02e0ac0b81b02e04c03d6f00f5b40fc6f0271b40fc670271940fc5f02315c04b6f012db404b5f00ed6c03b5300ed2c04b4701299808a560128d80f96f01a5b40d96b01e5a40f96701a5940d96301e5840d95f02256c0895703654c0d94b05651c0393f0124ec0493700e4cc0d92902e1ac0b86902e18c0b86102216c0b85302e12c0483b00e0cc0b82902e06c0b81300f5bc03d6d01b5ac05d6901b59c03d6501b58c05d6101b1bc06c6d01b19c09c6503717c08c57012dbc04b6d00edac03b69012d9c04b6500ed8c03b61012d7c03b5b012d5c03b5300ed2c04b4701a9bc06a6d01a99c0da6503697c08a5705291c03a3f0128dc049670125980496501a57c0695b0225680695701a5580695301a52c0694700e4fc0493b0124e8049370124d80393301a4ac0692701a1ac0b86901a18c0686102216c0b85302e12c0483b00e0cc0b82b01a06c0681901a04c0b811016db808b6a022d9805b62026d6809b5600ed3804b4a012d1803b4202299815a5600e93807a3e01e5a808966012528049460124e40792902e0e40b83102e064078110375bc08d670131bc03c6b01319c03c6300f16c04c57036dbc08b67056d5c03b4f012d1c07a6f01e9ac07a6a01e99c08a6601e98c07a5b01e95c03a4f01292c04a4a01291c04a4600e90c07a3b01e8dc0796f0165b80396b00e5a80796700e598079630165880795b01e568079570265580394f00e5380494b012528049470125180394300e5080793b01e4e807937f504d80492f0124b80492d0221ac0b86302e16c0484b00e10c0b83b01e0ac0b82901e08c0782101e06c0b81901e04c0781104b5bc08d670131bc03c6b00f18c03c5b01315c0fb6f022d9c11b5700ed3c04b470369bc08a6b02299c0da6303696c0ea5700e93c04a4b01291c03a430368ec0ea370225a80494a02e4880386b00e1a80b85b0261680b8570261580484b0121280b83b02e0e80b8370460d80b82f01e0b80b82b01a0a80b82701a0980b82301e0880481d00f5bc03d6e00f5b412c6ff6d1bbda46df651b004c67e95197d846204b17c08c57012dbfd736ef38db404b5ff5cd7803b5b00ed6403b53f3cd4803b5100ed2fbc34a012d1fa134603e9bfd626d01299f4426503e97f9825d02295f8a25506291c03a3f0128dc0d96ff545b40496b74c5a4049676e45940d963f4c5840d95f02256c0895703654c0d94b05651c0393f0124ec0493700e4cc0d92b53849c0486b24c1a40b863f481840885b02e14c0b84b0120ec0383302e0ac0b81b02e04c03c5f00f16c03c5700f14c0ab5f02ad5c05b4f016d1c0fa5f03e95c05a4f01691c0aa3703657c0d95b03655c0d95301653c0594b01651c0594302a4ec0a9370364ac0d92702e16c0b85301612c0584302a0ec0b82b02e06c0b81300f5bc03d6e00f5b408c6f0231b804c6702318805c5f01715c03b6f022db803b6df40db003b5f012d7803b5d00ed2c03b4a00ed1c0ab460229bc04a6701697c05a5702a91c03a3f00e8dc0896f0125ac0496702258c0595f01656c0595701654c0a94b02a51c0393f00e4ec0393700e4cc0d92b03649c0486b02218c0585b01614c0a84b00e0ec0383302e0ac0b81b02e04c03d6f00f5b803d6d0171bc05c6701317c04c5d01315c09c5500edac03b6a00eda403b67012d9803b6300ed8403b57012d5803b5500ed2c03b470169bc05a6d01699c13a6501297c04a5d01295c13a5502a91c03a3f00e8dc0596f0165ac0596701658c0495f0125740495b01e5640495701a554049530125440a94b02a51c0393f00e4ec0393700e4cc0d92b04e49c0586b01618c0485b02e164048530121440a84b00e0ec0383302e0ac0b81b02e04c05d6f0135b805c6e00f17803b6f00edac03b6a00ed9c0ab6600ed6c03b5900ed2405a6f02a99c09a5f07697409a5702695409a4500e8fc03a370165bc0a96b02a59c0596302657c0695d02656c0795902655c0695502654c079510265140393f00e4ec0393700e4cc1592b53449c0a86b01618c0985b0261640985302e1440383b00e0cc1982b06606c1581301ed3003a3cf2c52006944528493c6134f2c93007a4001a513ca13404f16003c5001ed33c824c01a4f3c513005e103c613c01e923c52445248d00694c00e4d005d6f02b59c03c6f00f1b403c6b00f19c03c6500f16c03c57016dbc04b6e02ad6c09b5a02ad5c09b5600ed3c03b4e0169b80aa5600e93803a3e0165bc0f96b03e59c0596302a56c0a95700e53c0394b00e51c03943f304fc0693df244ec07939f1c4dc06935f104cc079315204940f86b01618c0a85b00e12c0384305e0ec0b83905e0cc0b83105e06c17813016db806b6a01ad9805b62026d6809b5600ed3803b4a00ed1803b4203699807a3e00e4e40792902e0e40b8310175bc0ad6700f1bc03c6b00f19c03c6300f16c03c57016dbc0db6702ad5c03b4f00ed1c05a6f0169b807a6b01e99c05a6301698807a5b01e96807a5702a95803a4f00e93803a4b00e91c03a4300e90807a3b01e8e807a375188d80596f0165b80796b01e5a80796701a598059630125880795b01e568079570265580394f00e5380394b00e5280394700e5180394300e5080793b01e4e807937f084d80392f00e4b80392d0361ac0586302a16c0384b00e10c1083b01e0ac0782301e06c0b81901e04c078110175bc0ad6700f1bc03c6b00f19c03c6300f16c03c57016dbc04b6e01adac07b6a01ad9c06b66016d8c05b6201ad6c09b5a01ad5c06b5600ed3c03b4e00ed2c03b4a00ed1c03b4600ed0c03b420169bc0da6702a95c03a4f00e91c06a3f0528f406a3701a8d40596f0165b80696b01a59c059630165880695b02a5680695701a5580394f00e5380394b00e51c0394300e5080393f00e4f80393d01a4ac1492a01a49c069260361ac0586302a16c0384b00e10c0683b01a0e40683302e0c40e82b01a06c068130175bc0ad6700f1bc03c6b00f19c03c5b00f15c05b6f046d9c0ab5700ed3c03b470169bc0ea6b03a99c05a6302a96c0aa5700e93c03a4b00e91c03a4303a8ec0ea370165880a95a00e5080b93a02e4a8058630121880a85b0261680a8570261580384300e1080b83b02e0e80b8370460d80b82f01e0b80b82b01a0a80b82701a0980b82301e0880381d 18 262143 7 127 11 2047 22 4194303
def cc_36_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xb6c82bfb7aaea290b69d4de64a1934be480a8dc8a22a9824cdfd9778ed1ceaa6d4cdaf8b65cc57e32590d15a144d5291b343d928de302f900a3b52051468b1140c4461408d180046 0x2daf80bb5b0176ae016d4c02d2f80da5701747e02e8dc02caf80695b00b2a601a4fc0349d80693700d26601a4ac08c9500692700d24c01617c05c2d80b85700b0a602e0fc05c1d80b83701706602e0ac05c1380581b00d02e01a04c036b5807d6a00d8bc85117002db780db6b01b6ce016d8c035af804b5d00d6b600ed64035ab804b5500d6a600ed4402d3780da6700d4be0529740352b806a5502947e0528dc02cb780596e00d2d601658c02cb100595f00b2bc016574034a480693f00d27601a4dc0349980692b02925401a49c0349300d86b00b0c601a1780342d80685900d0a601a14805c28bfe05001d07603a0cc0741580681b00d0260171bc05e3580bc6700b8c6016dbc08db380bb4f01768e0169bc0753580ea6700b4c602e93c05d2580ba4701748603a8ec0751b80596201709e00e13805c2580484a01708e01211805c2180384201707602e0e805c1b81183601705e01e0b805c1580682a01704e01a09805c1180782200b03afe9199fd22b005b6f0256d604ad9c02db1805b5f7506ba04ad6c01dac812b578046aa016d4c01da8bbd34900b4de04a99c02d2fb7525d0254af000955b5922b6323f6a846e0165bc094b581296700b2c601657d0b0ae81295b7fe2b204a55dfe8aa8059534602a295c524fd09f81593b39026e0564cc0ac959601270250d601618c0942dbfc05900b0a62b41445301d8870330c405612406c0ac09808b6f0116d600eda4045b3808b630076c2016d7c02dad805b5700b6a6016d3c02da5805b4700b6860229bc07d36808a670114ca01697c02d2b805a4f00b48e03e8fc07d1b80896f0112d60225a4044b380896301b2c201657c02cad80595700b2a601653c02ca580594700b2860364fc06c9d80d93701b2660364ac06c9380886b0110c601616c02c2980584b00b0860660ec0cc1980f82b01b03603604c01f3f003e7d007cf800f5a40463f008c5e0116f400ede4045bc008b760096ea012dd001db8808b660116ca022d68045ab00fa7d0114ea03e9b407d3280d97d0112f20225d406cb880d96d01b2d203659406cb08088790170e20661a40cc30803d6b007ad2012d9c025b3004b650076b6022d68025ab804b560076a60129bc02536804a670274ca02a97c0452b803a3f00946e0125bc024b680496b00f2d201259c034b28049630092c202a57c044ad8089570152a600e4fc0249d8049370072660364ac09c9380486b0170d201218c0243080885b0150a60120ec01c1980b82b01703602e04c01e35005c660078b401715801da7003b4d00747a03e8d406c9c803931011afcfdd5f0046b7003c7d0078f400f1e401e3c008c760078ea0231d001e35008c660116fc00edf4025be005b6e00769c00ed3407d3e808a7500747a03e8d406cbe8089790112ea0365c401c9e80d93901b26a00e4c40443c81987103307200e0c407e2f00fb6f0096da03edac01db480fb670096ca03ed8c01db080ab5f0116b6022d5c055a9808a660114ac03e5bc034b680d96b00f2d203e59c034b280d96300f2c202a57c044ad8089570152a67dc4fc06c9d9c413701b26603e1ac05c3480f8630170c202216c054298a503b10c06612006c06c09806d6b00bad201adbc025b6806b6b0076d201ad9c025b2806b630076c202ad7c045ad808b570156a601a9bc03536806a6701b4ca02a97c0452b814a3f02946e01a59c034b300696500d2b6022568034ab80695600d2a601a4fc0349d80d93a00d26e01a4d80349980692b00d24e01a1ac05c3480686300d0c202216c0542980e83b01d06603a0ac0340d80681900d02603604406eb7005b6e0116d4022d9802db1003b4e009694012d1801da1008a666a048c01e8f803cb500896600f29470851803c9c80792901707202e0c40841481081900f0220375b805637808c6b0118ce02b18c055b7808b676c469ed3cd1c03d37807a6b00f4d401e99c04533007a4f00f49601e92803d239c124600f48601e8ec03d1b80796f00b2dc01e53c01ca700794b00929401e51c024a300794300728401e4ec03c9d0079377e626c01e4bc03c9700792d0110d602a18c0842581084302107601e0ac0841480782300f04201e06c05c0c80781300f02202b1bc04635808c670158c602adbc045b380bb4f01768e02a9bc04535808a670154c602e93c05d2580ba470174860368ec0751b80896a01729402e48805c2780384e01709601212805c2380484601708600e10805c1d80b83a01706e0460d805c1780782e01705601a0a805c1380682601704601e0880440ebfa46e7f48bcfe4dbdfc1b6808b6b0076d2022d9dd29b2bf63630076c202ad7c045ad808b570156a603e9bdfa936808a676de4ca02a97c0452bb6123f69c46e0365bdfa0b680896b4822d202259d090b280d9637e42c202a57c044ad8089570152a67d84fc06c9d9c013701b2660364acae89380886b15e0d206618df883080885b0150a62900ec4181986102b08e03603604c02eb4805c5e0096ca012d1404d3300696d00f2d201a59403cb080b8690170c200f5ac01eb4804c6e00b8bc012d9c025b2803b5b0156b4012d5c055ab003b5300968a0269bdf7936809a670134ca01697c0552b803a3f00946e0265bc034b680996b00f2d202659c034b280996300f2c201657c054ad80a95700b2a600e4fc0249d8049370072660564acad89380986b0130d202618c05c3080a85b00b0a60120ec01c1980b82b01703602e04c01eb7803d6e00b8de02b19c0562f809c5d0158ae02715401db5804b670076c6012d5c025aa803b4b00968e0169b80252f00aa4600946c0165bc07cb580f96700b2c604e57c034ae81395b00f2b204e55c034aa81395300f2a202a52c054a380393f0092760124dc01c999581250170d601618c05c2d80b8590170a602e1440542580483b00706602e0a405c0d80b813007cfc00f9f4026b680ad6500b8f400f1e40263b003c710098cc01319402dbe80db750096da04ed9402d3f005a720094dc0129b40253600da650094c40129840253000aa5a0154ac0129280252300da3a02746c00e5f802cbd0059760072e401259806cb28069640152b402a55801ca700494a00928c00e50806c9d01393600925c0124b405c3480486101705202e08405c0c80b81100b6dc01ada8035b3005b620136b4026d5801da7004b4a00968c00ed0806d33007a3e0092940125180249c80792901707202e0c405c0c80781100bade02b59c02637803c6b0098ce00f18c01e2d804c5700b6de036d9c055ab803b4f00968e0169bc02d37007a6b00f4ce01698c02d31007a5b00f4b401e95c0552b003a4f00949601292802523804a4600748601e8ec03d1d007a372ae46c0165bc01cb700796b00f2d401e59c034b30039630072c401e56c03cad0079570132ac00e53c01ca700494b00929401251c024a300394300728401e4ec03c9d0079377d626c0124bc0249700492d0170d601618c0542d80484b00708602e0ec03c1580b82900f04601e08403c0d80b81900f02601e04401f3f005e7a00bcec00f9c801ebf003d7d01badc0135b403eb600ac6d0158ca0131740562a805b7a0076f2012dd801db8804b6d0076d2012d9401db0804b560096aa0169f409d3a813a6d0274ca01297409d2a80597e00b2e40125b8024b680495e0092ba01257006cac8049520092a2012540054a500a9460092740124d809c950139260170d202e18405c2c80485101703202e04401eb7803d6e00dad601f5a8036b3806d6600bac600f58802e3780ac6700d8be0271740362b806c550096de00edac025b3803b630096be012d7401dad803b590096ae012d5401da9803b51007696012d1c02d3780da6700d4be0529740352b806a5501548e00e8fc0251b80596f00b2dc01a5ac034b380596300b2c401257c024af00495d00d29602a528034a380694600727e0124ec0249d00493700926c00e4cc0349581492a00d24e01a49805c3580586300d0b601a1640342980b8510150960120ec01c1980b82b00d03601a0640340980b81100bade02b59c01e35804c670078c600f16c0262b805b6f0236ce02ad5c01da7804b4700b4de03a9ac07533805a630154b602a95c01d27804a4b00948e00e90c0751d80ea3700b2c402a568024a50038630070c402a16c04c2d00a8570130ac01212c0242500b83b01707402e0dc08c1b00b82f00f05c02e0ac0341500b82700d04c02e08c03c1100481d007ade00f5b801eb6805c6f0158ce01317dd422e80ac577dc8aa00edadf29b5003b690096cef5cd9801db1803b610096aef5cd59f21aa803b4b00968e0169bdcc936b8d2677164ca01297da692e813a577da4aa02a91c01d1f804a3700b2dec385ad750b38059630092be6fc575f60adbea1597d22aefa0554024a99cf15101529602a51c01c9f80493b00926e00e4ccba8959561270170d601618c05c2dbe70590090a62441440542580483b00706602e0ac05c0d80b813007ade00f5b801eb6805c6f00b8ce01317c02e2e805c570158aa00ed9c025b3003b650076ae016d5801daabd035400769600ed1c02d37805a670094be01695c05523803a3f00746e0165bc02cb580596700b2c601257c02cad8059570092a602a52c054a380393f00727600e4dc01c9980d92b01b24e0161ac02c3180585b0090a602a12c01c1d80383a00706c00e0cc05c1580b81b01702600f5bc01eb7003d6d0098de0131b804e36ba646c0098ce01319402631005c5f0118ae00edbc025b7003b6d0076be012d7801dad803b590076a600ed4801da8803b4b00769400ed1c025a3004a6f01f4da01299c02532805a5f01f4ba02295c0452a80aa4700747e00e8dc024b780696d0092d60125a4024b38049650092c601e58402caf80895b0112ae01654c054a580a94700727e00e4ec01c9b80393301b25603649c024358048690090c602e1840442d80585301509600e0ec01c1980b82b01703602e04c046b3804d660118cc00f17801db7803b670076c600ed6c01dac803b490154de02299c04d2f812a5d0134ae02695404d22803a3f00746e02a5bc044b58089670152c602657c034ae80995b00f2b202655c034aa80995300f2a202652401c9f80393b00726e00e4cc06c958159270110d602a18c04c2d8098590130a602e14401c1d80383303105605606c06c0980fd6f011ace00f1bc01e36803c670078ca00f18c01e2d803c570116ce012d9807dad809b5a01f6ae026d5801da7803b4e0114cc00e93801d1f00d96f0112d602259c06cb180d95b02b2ae00e53c01ca580394700728603e4fc0349e80d93b00f27203e4dc0349a80d93300f2620221ac07c3181785b00709600e10c07c1d80b83901f06602e0c40bc0d80d81300b6dc022da8045b3005b620136b4026d5801da7003b4a00768c00ed0804533003a4600f47c01e5a8044b300393900f25202e0e405c1881082901bade02359c01e37803c6b0078ce00f18c01e2d803c5701b6de022d9c0adab803b4f00768e01e9bc03d35807a6a00f4ce02299803d31807a5b00f4ae00e93c01d27003a4b00748e00e90c01d21007a3b00f47401e8dca991b00796f00b2dc01e5ac024b50079670112cc01e58c02cb100795b00f2b401e55c04cab00394f00729c00e52c01ca500394700728c00e50c01ca100793b00f27401e4ddf089b00392f00725c00e4b40443580d8630210b600e12c01c2181083b00f05601e08c03c0d80b81900f02601e04406eb7808d670078de00f1ac01e33803c630078b600f15c035b7805b6e00d6d6022da8035b3804b6600d6c6016d88035ad809b5a00d6ae01ad5801da7803b4e00769600ed2801da3803b4600768600ed0806d37808a670294ae00e93c01d23806a3f01b47a01a8dc0351a80696f00d2d60225a8034b380696600d2c601a56c034ab80394f00729c00e52c01ca380394300728400e4fc01c9f00393d00d2560364a8034938069260110d603618c0742d80384b00708601a0ec0341c80683301706203a0ac0340d806813 18 262143 7 127 11 2047 23 8388607
def cc_36_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xe79dd598d8031 0x1eb5803d6a0098bce99170025b7804b6e0076d600ed8c02db1004b5f0096bc012d7401da4805a6f0254ce01297c09d2e804a570094aa04e91401d1f804a3700b2de04a5ac094b38059630092be01a574024ad8049590092ae012554024a980795100727e0124ec0249b80393302725604e49c05c358058630090b60121640242980b85100907600e0cc05c1580b81b017026016d7c05dad80bb5700b6a601657c074ad80e95700b2a602e4fc05c9d80b93701726601617c05c2280b83f01707602e0dc05c1980b81f01703602e05c05c09805b6f01f6d603ed9c02db1812b5f0096ba04ad6c01dac812b570096aa04ad4c01da8805a6e00b4bc0165bc07cb580f96700b2c604a57c034ae81295b00f2b204a55c034aa81295300f2a20564fc0ac9d81593702b26605649407c358058630250bc04a16c05c2c8128530250a402e146008280a703b11006605606c0ac09805c6f01b8d603719c02e31805b6f01b6ce062d3c0c5a3805a6f00b4dc01e99c02d31805a6200f49e01e92c03d23807a4300f47601e8e803d1b818a3600f2ce01a59803ca780394e00f29601252803ca380494600f28600e50803c9d80793a00f26e0624d802c9780592e00b25a0361ac02c3181084b0210860420ec03c1580782300f03602e06403c09807811 13 8191 6 63 11 2047 23 8388607
def cur_36 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_36_32 (Nat.sub p 1024)) (cc_36_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_36_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_36_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_36_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_36_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_36_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_36_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_36_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_36_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_36_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_36_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_36_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_36_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_36_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_36_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_36_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_36_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_36_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_36_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_36_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_36_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_36_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_36_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_36_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_36_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_36_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_36_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_36_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_36_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_36_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_36_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_36_0 p) (Nat.blt p 32)
def f_36 : Nat → Nat × Nat := unpackForestF 0x1fe355802141fe2557f8565ff0507f8555fe05900317df8c5e7e2dbdf8b6d7ef5f1f8b637e29b5f896d7e64d9f89617e218400c577de9b5f3c557ce955f395b7d64d9f39597ce55df39557ce16400b5f7bb1b9eeb667bad59eea357c24d9ee9397ba4d5ee8397ba0e000b5b7a51b9e946d7a51b1e94627a4d79e926d7a45b5ea1367a4585e9061002d5de836c77f199dfb6e77ed59e213f794931e51347884ede424c7884dde313c78a911e213377e8d5e113677e4e5df93577e0e400b537555b9d5466776955d536e754d99d7d6e75e4fddaa4c76a4d1d793b766931d79377624f1d824475e4cdd523575a4d9d51397544d5d5039002d2dce56e7395a9d346c739599d2245739589ce36a738d99ce25d738575cf136738545ce051002d1dca455728db5ca365728d55ca159728555ca05900297dbbc6d6eedbdbbb6d6eed8dc757c6eed7dc656e6eed75bbb556eed4dc3b7c70edb1bbb4b6eed1dbba5e6ee5b5bb9617009b5c024d6ee1b9bb8636fad85bb8626ee185bc3536f0d2dbc0476ee18000a576cb5b9b2d6a6e0db1b816c6e0581b80606cb599b69486da511b2d626cb1b9b2b5d6cad15b2a666ca575b29516ca14400a476ad5bdb11716ad59dab36e6bf1b1ab3666acd59ab1396b15bdacb706b25c1ac5676ac4d5ab0390028fd8ed6f69f1c5a7c706a0571a813469e5c58ed6763b1b9a61346964e58ec6b63b1a9a2c6c68a5b1a296068a1818ec66684d99a113963b18d8ec626759f99f264674df99d3726764d19d13963b16d8ec5a63b1599b13865b5e99a13865b5c99913865b5a997c7865e99196c7e65b1998e94f6515bd94c7c6525c19456763a53591d726475a99197e6465998e94363a5058f56f63e1f18f56763a10400a376369b588455620d558825562f5958823f62b1c1895656251a5891426208dd8805900257d7bc6f5ef18d861445ef16d7bc575eed3d8395e60e5717bb475ee9b97ba6d5ee5997b9565ee53d7b9475ee5197b9365f2d3d7cb475f49397d2465f24d97b92e5ee0640095b59d1b96746d59d1b1674625e11f17847059cdbd6736d5db5f1673635d75f16735f5d2df1673535cedf16734b59cd1d6726d5c55f17127c59c8fd6f57c5bd1c56f47059c8dd6715e59c5656c36c5b0d816c26d59c1b96a46c5a91816a36159c1896706159ed4d67b4b59e11d6706000255d661454b2d3d61a5e59251561a5c5869496195e5865756195c5865492cb475825b12ca6657e5b12ca654b25b92c96d5728fd5d14c5728dd2c95656ed152c94f56ad752c9474b25195914e4b24f554c5a55e57154c56552d7954b56556d615495e5525592c93754e9114c34f54b1714c34b5469714c34754293150454530d0d4f2495309394ca395328c54c94e5325094c2464b24d94b14450ed3d43b4b5229714895c52214143b4751e0e143b435189254623950e539442415108e54423150e5192c9354cc8fd4234d4cc8ed3d2394f45393d14c4f45093f04c4f41393e1404f41093d0404cc8dd3c24c4ecd153b0284cc8cd3792f4de4ad393604de49d3816c4de48d331564d6d3935b424d61193302b4ced3933b424ce119330234b24d12c92e4b88fd2e23b4c0531300404b88dd2e9244ba0a12e2334b64d12c92d4b2064009534315b92ae7e4aa5150c34f4939f924a5e4a15b92814549297124a524925792495d4975b92495c4925490c3474309a90c2664868fd2214c4868dd0c16e4305a90c166462d3d1ea5c47a57118b474749391d2464624d91923f4648ed1a94c46a101192374660a1192334624d10c16245ed150c14f45ad750c14743051912c5a45257112c5644ed611295e44a5590c1374355b911244434d3d1045c434d2d0f25c434d1d0e24c4371510d3434304d90c01900252cfe56e3f95a909c6c426180fe56641891506a3f41a8ed06a3741a8cd062443f9588fe35d3f89750425440f9c8fe23f409161022544039c900c61402508fe2373f85a8fe1663f8524fe05100251ced56f3f2994fbb7c3ee9f4ed5673ea954ed36e3b4d98ed3563e2df0f85653b49bcf637c3d8db0f61703b499cf3e7e3d2d50f3e723cf5f8ed2573c75bcf247c3c759ced2353b45acefa393be8d4ef1343b458cee1443b456ced0390024fce536f394d5ce524d3945b8ea1543945a8e9060394598e8134394588e515a394558e51463944d8e50190024ecc656f3831c4e32353831c0e0a7d384538e11263825c0c65673191b8c646b3191a8dd46c3749b0dd060319198dc36631918cdb235319188d967e364df8d937231916cd8235319168c645635b1c0d65653189bcd547031899cd2e7e34f160d2e7234b5f8c62573355bcd0b703429f0cd56733f154cd26e3375b8cdd623371b8cd256318934cc15c3185acc995c328934ca2413264d0c616331856cc613931b5bcc707c31b59cc60410024dcbbb6f2eed5cc414c2ee914bb96e30b1b0bb9662ee558beb6f2fad8cbeb5b2fad5cbf2492fa958bb9362ee4b8bb8192f097cbc2472ee060009332c51bcb14632c516cb14572c49a8b80602c4998b124a2c4918b116e2d6060b116a2d31b0b11662c4588b115a2c4558b114a2c4518b10190024ac65d6f2bcdc4af37019759cae3702af594abb692aeda0aba642ae5a065c6f2a6d24a9b482a652065c6b29f5f0a7b7129edc065c6728d198a334928cd20a493e2924c8a324428e4f8a314819718c9e67e284da0a12642791f89e34927f5b89e34827a4f89e14819716c9cb582729509be7226ed8465c57196db865b6b196da89846c260db098060196d9896a6625a8d465b63196d889467e2509f894272196d6c65b5a196d58923542375c88dd6a2371e88dc722371a88eb7823ada08da7e23699865b4b2255bc8c27c22559c8b45622518889d6e2271b88945a196d2885d6f21f1c085d6721917c8645721610065b46212d9080d7e20359880c7a2031c880c6a206de080a7e20299865b431fe96479b5d1f48fc7d23b1f48dc7d2331e698079a511e68ec7a46c1e8dc07a26c1e68cc65a661e24d077c5a1de5306596b1d0d2c7627c1d0d0c74b421d24987413e1965a8730601965987145a1c6d287113419658c7045a19656c6f14c19652c6c3631b0d6c6cb621b2d686c13e1965286956f1aa9c0695671a6d8069166196518659431964a46656f19a1f0665671960c40092718a1586284618a0d86282e18a0980085b1861105ac6b16ad9c6002416a9ac5f02416a90c5e25d16a1585d16b16a1185a83616a0b85a82616a07400853152d9c5496a1629545486e1521a854866152188548461520d85482e1520980084b14ed9445d6f14adf445d67116dbc5107e116d9c45b571169ac4e83e13a0d84e24411698c45a5b132158459621165684b2551161b84a0541161a8458661161884585a11e974458561160d84582e1160980083b1121b0443650c95bc4237d10a9944207c0c959c3236f1001f84007c0c8d9c323570fa0903226b0f40f83d0360f09103c0240c898c3b0240c896c39a650e69543206e0c8198320560de99035d6f0dadf035d670d6998320360c80b832d6f0ce9c032d670ca5a8320260020cc25d6f09759c25c6b09718c25c5b096d382e45e0969ac2cc5e0b291025a6309696c25a430a95bc2a5670965282901c0961a8258620961682656f09a1f0265670961280082b0435bc2437d04359c10c6b04318c10c5b042dbc10b67042d5c10a4e04290810a3a0755bc1e37007559c1d2660428d81bd6f06f59c1094a0689541a03a0421b8190540421a8108660421881085a0589741603a0421581456f0521f014567042128108460475bc1207c04759c1083a0420d80081b03e1100146303a1100145b004dbc01357004938012420048e8012360045880115a0041b80106a0221800106601a1500684401a0d0010620161100105a00415804054004128031300041180103a0040d80101d00204c0003f 11 11
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 fullMask g_36 ep_36 1027 bds_36 (dagTraceF fullMask rootStock 10 f_36) (cur_36 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_22 : treeBlockF 704 736 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_23 : treeBlockF 736 768 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_24 : treeBlockF 768 800 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_25 : treeBlockF 800 832 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_26 : treeBlockF 832 864 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_27 : treeBlockF 864 896 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_28 : treeBlockF 896 928 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_29 : treeBlockF 928 960 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_30 : treeBlockF 960 992 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_31 : treeBlockF 992 1024 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_32 : treeBlockF 1024 1027 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
theorem nj_36_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_36_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_36_1 h1 h2)
theorem nj_36_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_1 (fun _ h1 h2 => treeBlockF_at nb_36_2 h1 h2)
theorem nj_36_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_2 (fun _ h1 h2 => treeBlockF_at nb_36_3 h1 h2)
theorem nj_36_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_3 (fun _ h1 h2 => treeBlockF_at nb_36_4 h1 h2)
theorem nj_36_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_4 (fun _ h1 h2 => treeBlockF_at nb_36_5 h1 h2)
theorem nj_36_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_5 (fun _ h1 h2 => treeBlockF_at nb_36_6 h1 h2)
theorem nj_36_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_6 (fun _ h1 h2 => treeBlockF_at nb_36_7 h1 h2)
theorem nj_36_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_7 (fun _ h1 h2 => treeBlockF_at nb_36_8 h1 h2)
theorem nj_36_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_8 (fun _ h1 h2 => treeBlockF_at nb_36_9 h1 h2)
theorem nj_36_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_9 (fun _ h1 h2 => treeBlockF_at nb_36_10 h1 h2)
theorem nj_36_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_10 (fun _ h1 h2 => treeBlockF_at nb_36_11 h1 h2)
theorem nj_36_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_11 (fun _ h1 h2 => treeBlockF_at nb_36_12 h1 h2)
theorem nj_36_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_12 (fun _ h1 h2 => treeBlockF_at nb_36_13 h1 h2)
theorem nj_36_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_13 (fun _ h1 h2 => treeBlockF_at nb_36_14 h1 h2)
theorem nj_36_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_14 (fun _ h1 h2 => treeBlockF_at nb_36_15 h1 h2)
theorem nj_36_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_15 (fun _ h1 h2 => treeBlockF_at nb_36_16 h1 h2)
theorem nj_36_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_16 (fun _ h1 h2 => treeBlockF_at nb_36_17 h1 h2)
theorem nj_36_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_17 (fun _ h1 h2 => treeBlockF_at nb_36_18 h1 h2)
theorem nj_36_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_18 (fun _ h1 h2 => treeBlockF_at nb_36_19 h1 h2)
theorem nj_36_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_19 (fun _ h1 h2 => treeBlockF_at nb_36_20 h1 h2)
theorem nj_36_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_20 (fun _ h1 h2 => treeBlockF_at nb_36_21 h1 h2)
theorem nj_36_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_21 (fun _ h1 h2 => treeBlockF_at nb_36_22 h1 h2)
theorem nj_36_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_22 (fun _ h1 h2 => treeBlockF_at nb_36_23 h1 h2)
theorem nj_36_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_23 (fun _ h1 h2 => treeBlockF_at nb_36_24 h1 h2)
theorem nj_36_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_24 (fun _ h1 h2 => treeBlockF_at nb_36_25 h1 h2)
theorem nj_36_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_25 (fun _ h1 h2 => treeBlockF_at nb_36_26 h1 h2)
theorem nj_36_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_26 (fun _ h1 h2 => treeBlockF_at nb_36_27 h1 h2)
theorem nj_36_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_27 (fun _ h1 h2 => treeBlockF_at nb_36_28 h1 h2)
theorem nj_36_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_28 (fun _ h1 h2 => treeBlockF_at nb_36_29 h1 h2)
theorem nj_36_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_29 (fun _ h1 h2 => treeBlockF_at nb_36_30 h1 h2)
theorem nj_36_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_30 (fun _ h1 h2 => treeBlockF_at nb_36_31 h1 h2)
theorem nj_36_32 : ∀ i, 0 ≤ i → i < 1027 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_31 (fun _ h1 h2 => treeBlockF_at nb_36_32 h1 h2)
theorem nc_36 : ∀ i, 0 ≤ i → i < 1027 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 1027 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := nj_36_32
theorem lb_36 : LowerBin fullMask rootStock g_36 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def wg : List Gate := [⟨GateOp.or, [4, 5]⟩, ⟨GateOp.and, [2, 6]⟩, ⟨GateOp.or, [4, 2]⟩, ⟨GateOp.and, [8, 0]⟩, ⟨GateOp.or, [3, 7]⟩, ⟨GateOp.and, [7, 3]⟩, ⟨GateOp.and, [8, 5]⟩, ⟨GateOp.or, [9, 1]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [14, 11]⟩, ⟨GateOp.and, [15, 10]⟩, ⟨GateOp.and, [16, 13]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4007717088 * 2 ^ 32 + 3936397312) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4007717088 * 2 ^ 32 + 3936397312)) (12 - 1) := by
  rw [show canon fullMask (4007717088 * 2 ^ 32 + 3936397312) = g_36 by decide]
  exact lb_36

end PEqualNP.Outside.L_meta_88067

theorem PEqualNP.Outside.L_meta_88067 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717088 * 2 ^ 32 + 3936397312) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717088 * 2 ^ 32 + 3936397312) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_88067.table2_from_lowerBin (4007717088 * 2 ^ 32 + 3936397312) 12 PEqualNP.Outside.L_meta_88067.root_lb PEqualNP.Outside.L_meta_88067.wg 17 rfl PEqualNP.Outside.L_meta_88067.wfits PEqualNP.Outside.L_meta_88067.weval
