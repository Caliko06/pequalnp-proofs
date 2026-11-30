import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88237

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

def m_3 : Nat := 0xc0c0c0c00000000
def s_3 : List Nat := [0x404040400000000, 0xc000c00000000, 0xc0c00000000]
def g_3 : Nat := 0x4040c00000000
def ep_3 : Nat := 0x408000000000004000800000000000000000000000000000000000000000004040000000000
theorem epk_3 : ep_3 = edgePack 0xc0c0c0c00000000 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xc0c0c0c00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xcc00cc00000000
def s_4 : List Nat := [0x44004400000000, 0xc000c00000000, 0xcc00000000]
def g_4 : Nat := 0x4004c00000000
def ep_4 : Nat := 0x48000000000000000000000000000400080000000000000000000000000004004000000000
theorem epk_4 : ep_4 = edgePack 0xcc00cc00000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xcc00cc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xcccc00000000
def s_5 : List Nat := [0x444400000000, 0xc0c00000000, 0xcc00000000]
def g_5 : Nat := 0x44c00000000
def ep_5 : Nat := 0x4800000000000004080000000000000000000000000000044000000000
theorem epk_5 : ep_5 = edgePack 0xcccc00000000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xcccc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0xf0f000000000000
def s_6 : List Nat := [0x505000000000000, 0x303000000000000, 0xf000000000000]
def g_6 : Nat := 0x107000000000000
def ep_6 : Nat := 0x6000000000000000000000000000001020000000000000104000000000000
theorem epk_6 : ep_6 = edgePack 0xf0f000000000000 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xf0f000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0xff0000
def s_7 : List Nat := [0x550000, 0x330000, 0xf0000]
def g_7 : Nat := 0x170000
def ep_7 : Nat := 0x6000000000000001200000000000000140000
theorem epk_7 : ep_7 = edgePack 0xff0000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xff0000 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_9 : Nat := 0x4444444444444444
def s_9 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_9 : Nat := 0x4044404044444
def ep_9 : Nat := 0x400400000000440000040400004004000000000000404000404000000000000000000000000000000000000
theorem epk_9 : ep_9 = edgePack 0x4444444444444444 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_9 : ∀ b ∈ bds_9, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xc0c0c0c0c0c0c0c
def s_10 : List Nat := [0x404040404040404, 0xc000c000c000c, 0xc0c00000c0c, 0xc0c0c0c]
def g_10 : Nat := 0x4040c0404040c
def ep_10 : Nat := 0x400000000000408000000080004000800000008000000000000000000000000000000000004040004040400
theorem epk_10 : ep_10 = edgePack 0xc0c0c0c0c0c0c0c g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_10 : ∀ b ∈ bds_10, 0xc0c0c0c0c0c0c0c &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xc0c0c0c0c0c0c0c0
def s_11 : List Nat := [0x4040404040404040, 0xc000c000c000c0, 0xc0c00000c0c0, 0xc0c0c0c0]
def g_11 : Nat := 0x40000040c0
def ep_11 : Nat := 0x408000000040000040c00000004000000080000000000000000000000000000000000000004000004000
theorem epk_11 : ep_11 = edgePack 0xc0c0c0c0c0c0c0c0 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_11 : ∀ b ∈ bds_11, 0xc0c0c0c0c0c0c0c0 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0x5500550055005500
def s_12 : List Nat := [0x1100110011001100, 0x500050005000500, 0x550000005500, 0x55005500]
def g_12 : Nat := 0x1100150015005500
def ep_12 : Nat := 0x400400000000400000040000000000000000000000004000400000011001000100000000000000000000000
theorem epk_12 : ep_12 = edgePack 0x5500550055005500 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_12 : ∀ b ∈ bds_12, 0x5500550055005500 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xcc00cc00cc00cc
def s_13 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_13 : Nat := 0x4004c000400cc
def ep_13 : Nat := 0x8000000048000000c80000000000000000000400080004000000000000000000000004004000040000
theorem epk_13 : ep_13 = edgePack 0xcc00cc00cc00cc g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_13 : ∀ b ∈ bds_13, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xcc00cc00cc00cc00
def s_14 : List Nat := [0x4400440044004400, 0xc000c000c000c00, 0xcc000000cc00, 0xcc00cc00]
def g_14 : Nat := 0x40004004400
def ep_14 : Nat := 0x400400000000400000040000000000000000000000004000400000000000000000000000000040004004400
theorem epk_14 : ep_14 = edgePack 0xcc00cc00cc00cc00 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_14 : ∀ b ∈ bds_14, 0xcc00cc00cc00cc00 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xcccc0000cccc
def s_15 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_15 : Nat := 0x44c000044cc
def ep_15 : Nat := 0x408000000000000000000000004800000088000004080000000000000000000000000000044000004400
theorem epk_15 : ep_15 = edgePack 0xcccc0000cccc g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_15 : ∀ b ∈ bds_15, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_16 : Nat := 0x1050000050f0
def ep_16 : Nat := 0x40a0000000000000000000000040000000a0000000000000000000001000000000000000105000005000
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

def m_17 : Nat := 0xf0f00000f0f0000
def s_17 : List Nat := [0x505000005050000, 0x303000003030000, 0xf0000000f0000, 0xf0f0000]
def g_17 : Nat := 0x107000005070000
def ep_17 : Nat := 0x400000000000000000000000006000000020000000000000000000001020000000200000104000005040000
theorem epk_17 : ep_17 = edgePack 0xf0f00000f0f0000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_17 : ∀ b ∈ bds_17, 0xf0f00000f0f0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0x5555555500000000
def s_18 : List Nat := [0x1111111100000000, 0x505050500000000, 0x55005500000000, 0x555500000000]
def g_18 : Nat := 0x1115155500000000
def ep_18 : Nat := 0x440000000000004004000000000000404000000000011101000000000000000000000000000
theorem epk_18 : ep_18 = edgePack 0x5555555500000000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_18 : ∀ b ∈ bds_18, 0x5555555500000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_19 : Nat := 0x4044c00000000
def ep_19 : Nat := 0x448000000000004004800000000000404080000000000000000000000000004044000000000
theorem epk_19 : ep_19 = edgePack 0xcccccccc00000000 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3), (m_4, s_4, 4, g_4), (m_5, s_5, 4, g_5)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_2
  · exact lb_3
  · exact lb_4
  · exact lb_5
theorem sub_19 : ∀ b ∈ bds_19, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_19_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0158025f32648f247823c0ed97223711ac6ce46703381944ca04cca4111088233d21d0cd886c03601a08d006803210ce4070001 0x1f0301c1407a746d082c9d0a420b1e838e81c6c0e35071a405380a94054678a1034f82a7a0d2e0696830e550621429301087075d0321c150808a85003a680c44061a164c03a4814340a1201d25b68206496920875340a94054602a2815103a7c99320e9714488089c1c4d641f030e8186c80326017050a8284c2822020f0107542801d340222010d092601d240a1a050901a680434020a28d001a680444020a220b028480f4e59a1038e554621d4e4ca1074f41a740d36069a834d03a5c4122482701128088c8042061f070f4f05c142a0a1304088183c0c1d2ca0074900888042424980749018680c240a920109008285a400a92011100828152406120305094601524061a0305060780c340c26011102c9c6a420b1f188c83a9c51420e9f104c83a5a152a0a93054942a48384e0225011185084203e061d030d82064142e0e1685078283a0e3f031d818de8466153f029d814de4266152f06958349dc2461c3f021d810dd70661c2f06158309ce0461c1f0a0d8505c1026000f 13 8191 5 31 10 1023 17 131071
def cc_19_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208205194844804801790e4083004000000 0xf4d03a501d180e8a07440327039340c7c063d02a4ce5041a7319310a96d44a42a4af1210224b61041872b0310e16d20a4384a80218920058d01a880d3403a4ced042c9a064a0323019140c88163e8519015382a9b313e069d034d9e264052e029681125a082142934108707650321c151408c49002c680544029a038d00a68052489a0038d00a880524 12 4095 5 31 10 1023 17 131071
def cur_19 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_19_1 (Nat.sub p 32)) (cc_19_0 p) (Nat.blt p 32)
def f_19 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 43 bds_19 (dagTraceF m_19 s_19 6 f_19) (cur_19 0) s_19 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_0 : treeBlockF 0 32 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 43 (dagTraceF m_19 s_19 6 f_19) cur_19) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_19_1 : treeBlockF 32 43 (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 43 (dagTraceF m_19 s_19 6 f_19) cur_19) = true := by decide +kernel
theorem nj_19_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 43 (dagTraceF m_19 s_19 6 f_19) cur_19) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_19_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_19_1 h1 h2)
theorem nc_19 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_19 g_19 ep_19 bds_19 43 (dagTraceF m_19 s_19 6 f_19) cur_19) i = true := nj_19_1
theorem lb_19 : LowerBin m_19 s_19 g_19 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xf0f0f0f00000000
def s_20 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_20 : Nat := 0x107050f00000000
def ep_20 : Nat := 0x408000000000006000a00000000000000000000000001020000000000000104050000000000
theorem epk_20 : ep_20 = edgePack 0xf0f0f0f00000000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_20 : ∀ b ∈ bds_20, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xff00ff
def s_21 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_21 : Nat := 0x1700ff
def ep_21 : Nat := 0xe80000000000000000000000000006000000000000001200000000000000140000
theorem epk_21 : ep_21 = edgePack 0xff00ff g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_21 : ∀ b ∈ bds_21, 0xff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xff00ff00000000
def s_22 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_22 : Nat := 0x17005f00000000
def ep_22 : Nat := 0x480000000000000000000000000006000a0000000000120000000000000014005000000000
theorem epk_22 : ep_22 = edgePack 0xff00ff00000000 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_22 : ∀ b ∈ bds_22, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xffff0000
def s_23 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_23 : Nat := 0x15170000
def ep_23 : Nat := 0x20000000000000406000000000000101200000000000015140000
theorem epk_23 : ep_23 = edgePack 0xffff0000 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_23 : ∀ b ∈ bds_23, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xffff00000000
def s_24 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_24 : Nat := 0x155f00000000
def ep_24 : Nat := 0x4a000000000000040a0000000000001000000000000000155000000000
theorem epk_24 : ep_24 = edgePack 0xffff00000000 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_24 : ∀ b ∈ bds_24, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 4 f_24) (cur_24 0) s_24 4 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 4 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xffff000000000000
def s_25 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_25 : Nat := 0x1117000000000000
def ep_25 : Nat := 0x6000000000000000600000000000011120000000000001114000000000000
theorem epk_25 : ep_25 = edgePack 0xffff000000000000 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_25 : ∀ b ∈ bds_25, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 4 f_25) (cur_25 0) s_25 4 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 4 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0x5555555555555555
def s_26 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_26 : Nat := 0x1115155515155555
def ep_26 : Nat := 0x400400000000440000040400004004000000000000404000404000011101000101000000000000000000000
theorem epk_26 : ep_26 = edgePack 0x5555555555555555 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_9
theorem sub_26 : ∀ b ∈ bds_26, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_27 : Nat := 0x4044c040444cc
def ep_27 : Nat := 0x400408000000448000040c80004004800000088000404080404000000000000000000000004044004044400
theorem epk_27 : ep_27 = edgePack 0xcccccccccccccccc g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 7, g_19), (m_10, s_10, 5, g_10), (m_13, s_13, 5, g_13), (m_11, s_11, 5, g_11), (m_15, s_15, 5, g_15), (m_14, s_14, 5, g_14), (m_9, s_9, 5, g_9), (m_1, s_1, 4, g_1), (m_0, s_0, 4, g_0), (m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_19
  · exact lb_10
  · exact lb_13
  · exact lb_11
  · exact lb_15
  · exact lb_14
  · exact lb_9
  · exact lb_1
  · exact lb_0
  · exact lb_2
  · exact lb_3
theorem sub_27 : ∀ b ∈ bds_27, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_27_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9dc14ee02770138869c404e2026f0537809bc04de026e03338799c04cc0665031cac7aa7b80a9719eb8805a04ac8115322a509520126060e19e619e1ea48534401500001 0x384c0084401b5c03b501d25c1c2500495c019501a03c1903412030153581435001b4803b400493c0193011020122401113401b4f2934e03b4b01b4703b4303b422824f2724b232472024303a3f01a3b01a3703a330494f0794b04947079430393f0393d0193b0193704935009330492f0792b04927079231f04f1e04b1b047180430383f0083b00837008331702f1602b13027100230181f0081b008170081301c5f3945e03c5b01c5703c5303c523835f3635b323572e35303b4f01b4b01b4703b4304a5f07a5b04a5707a5303a4f03a4d01a4b01a4a01a4701a4604a4504a3f07a3b04a3707a330395f2a15e0395b0395a039570695603953039520394f0394e0394d0393f0593e0393b0293a039370293603933039320192f0192e0192d0085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081d0081b0081a00819008180081703816008150f014008130081107b4f07b4b07b4707b4302a4f05a4b02a4705a4302a3f05a3b02a3705a330894f0894b08947089430793f0793b07937079330592f0092b00927009230484f0484b04847048430483f0483b04837048330082f0282b048290282704823048210081f0081b028170081307c5f07c5b07c5707c5302b5f05b5b02b5705b5302b4f05b4b02b4705b4304a5f08a5e04a5b04a5a04a5706a5604a5304a5204a4f03a4e04a4b01a4a04a4701a4604a4303a4204a3f05a3e04a3d0495f0495e0495b0495704953089520494f0494b04947049430293b0293a04939029370293604933049310292702926029250085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082d0082b0082a00829008280082704826008250d02400823008210081f0081b008170081305b5802b5407b400195c029580b154019500394c019440284a068460581e0281d02b5e02b5d03b4e03b4204a3d04a350295a0695605936029350592e0292d0083d0083a0583600835090340626c06a6405a3c0594c029440292c059280592402920009540293402c5e02c5d01b4d03b4901b4503b4102a5d02a5502a4d02a4902a4502a4108959061510494d0594904945059410292e029220084d0084900845008410a45f07c5b08c5707c5302b5f02b5e02b5b02b5702b530835202b4f02b4e02b4b02b4702b4307b4204a5f08a5b04a570725304a4f07a4b04a4707a4302a3f02a3e04a3d02a3702a3502a3302a320295f0515e0295b0295a029570695602953029520294f0394e0294b0194a029470194602943029420293702936029350292f0592e0292d0085f0085b00857008530084f0084b00847008430083f0083d0083b0083700835008330082f0082b00827008230081f0081d0081b008190081700815008130081107c5907c5102b5d02b5502a5e02a5d03a4e01a4a01a4603a4202a3e02a3a02a3602a320495d049550293e0293902932049310492d04929049250492100859008510082d00829008250082107c5f07c5b07c5707c5302b5f02b5e02b5b06b5a02b5702b5602b530335202b4f02b4e02b4b01b4a02b4701b4602b4303b4202a5f02a5b02a5702a5302a4f02a4b02a4702a4302a3f02a3e02a3d0495f0495b04957049530494f0494b04947049430293f0293e0493d0292f0292e0292b029290292302922049210085f0085b00857008530084f0084b00847008430083f0083d0083b00839008370083500833008310082f0082b00827008230081f0081b008170081308c5f07c5b08c5707c5302b5f08b5e05b5b02b5705b5305b5202b4f07b4e05b4b02b4705b4305b4204a5f08a5e08a5b04a5708a5308a5204a4f07a4b04a4707a4304a3f04a3d02a3b02a3a02a3702a3604a350595f0895e0595b0595a059570695605953059520594f0394e0594b0194a059470194605943039420493f0493e0493d0292f0292e0292d0085f0085b00857008530084f0084b00847008430083f0083d0083b0083700835008330082f0082b00827008230081f0081d0081b0081900817008150081300811c034fbe34bbc347bb343ba24fb824bab247982439623f9423b8f2378d2338c14f8a14b84147771436b13f6213b3a1370e1330c12f0412b02127011230084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b00817008130001f 17 131071 7 127 11 2047 20 1048575
def cc_27_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xf50dea03cc165a874aec6456c42d80511496191c2228235206608cc0188229105004a0013020e3014102800402080010002000106020004000010000 0x2ad7201a801a5c074a012171f8283d14c152882ad3c55a58ab47156860693c0d2581a4703486068fc051d80a37014670853e08a5be147782862a4fc549d8a93715266064bc0c9581927032461213c242584847090860e0fc041d8083701066060bc0c1580827030461207c240d84817090260717c0e2f01c5b0d8b4071670a2c01c57038ac0714f022901c51b28a006d7c0dad81b57036a606d3c0da701b4dae4bf5096e692bc52530349e069381526c424c03496069240d2381a4503486069082d20c32400347e068ec0d1b81a33092be1256c24ab849530329e065381ca68193f0327c064ec0c9c8193303264124c424978492b0924e1248c042f8085b010ae0214c04278184e0109aec1300425808490108e021140421808420108202100041f8083d01076020dc041a808330105e020ac0413808230103e0206c040b80813078bc071740d2684a45072b41a5580ca3039450b27c0e4c80c970192d0103a020681c0b0081552028b45b034b20295c072b02255014a800818500280ed700daa0594c05288164f01c9c371340726002061380a2c15c0b2780a4d00c92008184c02806d7014ae2505c010a0941704c2a01c6c078c0129b1a9303416c052d00a5901cb02b15c0d2a8164f0149a3306c010c002061180a0082842048c00b108120593c07270c44d01c98008385e06802061000a03c54076a0b05401e2f03c5d076b20ed440da683b490368a0ed05692eab2550549a16924152285a410f2b21e54424a6819490928a065040426808490108a021041da701b4d0327a124d41d2601a44036b80ed4024ae261504a0b890141101421024 15 32767 7 127 11 2047 19 524287
def cc_27_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xe903a40e31b8c0dd1ac6cb00698aa6029029a2a5068e1a380881a2008219c906c19a0468019826601980601941028a002800000000000000 0x1c58078a01253288a05d04c010800e9700d2a4a12807248020a2d81201b4f0369606d1c0da181a4f034960691c0d21df23fbc477708ded1198194f032960652404a381943092820e4fc249d8493709266124bc249584927092460213c04268084b0108e0211404218083f01076020dc04198082f010560209c04118081f010360205c040981b540d8d1611800e2e08c58038a80b140152605a4084098021000da801a3c0dad15958015ae05b50aa4b8069600d2a05a50820b8021400da802b40034600a4c2001e00830038b80f14024ae511509e0b802140362c514500549816901f82600840136b100d4035a44f34005278164c00e3602c68038c94d180362c52450036d80ed80152605a40092d9405827036008607c098021001d2e01a5403489284a0041448024036b0068f1e81e00830948a016900362c484500549816901e8a6471400dad13158015ae05b50964b8069600d2a05a500749806912489404924780b8021400414460240369e06d2c0da381b430549e0a92c152382a430347e068ec0d1b81a330929e1252c24a3849430327e064ec049b819330525e0a4ac1493829230109e0212c0423808430107e020ec041b808330105e020ac0413808230103e0206c040b808130369e06d2c0da381b430b49e1692c2d2385a430347e068ec0d1b81a330929e1252c24a3849430327e064ec049b819330725e124ac2493849230109e0212c0423808430107e020ec041b808330105e020ac0413808230103e0206c040b80813 14 16383 6 63 11 2047 19 524287
def cc_27_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xd784d18cd082ce05cb06c885c5869f4d921a8f068f008d048c028c008c00870a87008602810a5bcb5984568656015600510a508150804c88274b132800260000 0x194402934008187f01406d688256004a5c812508015c01958019547e1500394c019440593c02934019440092407a5c01a540796c7c13c0392c03d6804d6007c600395c019480794008a4c02a440616c0893c0592c04a4c06a4008a300594c02938089308345f06c5b07c5906c5707c5307c5108b5f06b5b06b5708b5307b4f08b4b7d34707b4304a5f04a5d06a5b06a5a04a5706a5604a5504a4f07a4b04a4707a4304a3f08a3e0723b04a3708a3308a320495f0495e0495d0794f0394e7b14b0194a7a1470194607943039420893f0593e7913b0293a781370293608933059320692f0692e0692d0085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081d0081b008190081700815008130081103c5e03c5d03b5903b5101b4d03b4901b4503b4102a4d05a4902a4505a410495d049550194d04949019450494104939039310084d0084900845008410083d0083502b5c03b5808b5402b5005a3802a3403a4c05a487424403a4001b4c0294001c6c03c607236c02b6802b6403b600496c711607006c0086005a3802a3405b4802b4403a5c01a5403a4c05a486e24403a40008286d02401c5f03c5b01c5703c5303b5f7635e03b5b03b5a03b5706b5603b5303b5203b4f03b4e03b4d7525f7325b6f2576c25303a4f01a4b01a4703a4303a3f02a3d03a3b05a3903a3702a3503a3303a310495f0495b04957049530194b0194a04949019470194603943039410193701936019350492f0492b04927049230085f0085b00857008530084f0084d0084b0084700845008430083f0083d0083b00839008370083500833008310082f0082b00827008230081f0081b00817008130295c01958079540195003b5c01b540593c0193807934019300292401c6c03c6004a6c682600796c0196802964019606706c00860039246523804a340593c019380793401930008386403401c5f01c5e01c5b01c5701c5307c526a35f6935b663576335301b4f01b4b01b4701b4304a5f07a5b04a5707a5301a4f01a4e04a4d01a4701a4501a4301a4204a3f07a3b04a3707a330195f0795e0195b0195a019570695601953019520194701946019450193f0593e0193b0193a019370293601933019320192f0392e0192d0085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081d0081b008190081700815008130081101b4f01b4b01b4701b4301a4f01a4b01a4701a4306a3f06a3b06a3706a330194f0194b00947019430393f0493b04937049330492f0492b04927049230084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b008170081301c5d01c5901c5501c5101b5e01b5d01b4e01b4a01b4601b425825d56259522554c25102a3d05a3902a3505a310495d04959049550495101949049410393d0493903935049310085d0085900855008510084d008450083d008390083500831 16 65535 7 127 11 2047 20 1048575
def cc_27_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x84e02108684202108083e09f9ac7493dc51a67f2d929a5b52d6d0057c715f00544712cc945ab0ee513232cbc9825d2c83281b8a85a28114a8312801b540209004080002000000000 0x6a5802a509f2489e24002a3805a309c04c9b04408b4f06b4b06b4708b4302a4f05a4b05a4a02a4706a4600a4302a3f05a3b02a3705a330294f0094b0094700943a913fa813ba5137a21330592f0092b00927009230884f0684b06847088436d03f6403b460372f0330582f0282b09029028270582305821a101fa001b9d0179a01308c5f06c5b06c5708c5302b5f02b5d05b5b05b5a02b5706b5602b5502b4f05b4b02b4705b4302a5f02a5e02a5d05a4f03a4e05a4b01a4a05a4701a4605a4303a4205a3f05a3e05a3d0895f0695b06957089536c14f6314b451472e1430593f0293b081390293705933059310592f0492d0592baa129059270492505923059210085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082d0082b0082a00829008280082705826008259902400823008210081f0081b008170081302c5e02c5d03b5903b5101b4d03b4901b4503b4102a5d02a5501a4d02a4901a4502a4102a3902a310494d07949049450794102929079210084d00849008450084101c5f03c5b01c5703c5302b5f9735e02b5b02b5a02b5706b5602b5302b5202b4f03b4e02b4d02a5f02a5b02a5702a5301a4b01a4a02a4901a4701a4602a4302a4101a3701a3601a350795f0795b07957079530394f0194b01947039430293f0293d0293b07939029370493502933029310292f0292b029290292702923079210085f0085b00857008530084f0084b00847008430083f0083d0083b00839008370083500833008310082f0082b00827008230081f0081b008170081301c5e07c5201b4e01b4201a4a01a4605a3e05a320895e0695a06956089520194e0194a01946019420393e0293a02936039320192e0192d0081d00819008150081101c5f01c5e01c5b01c5701c5308c5202b5f05b5b02b5705b5301b4f01b4e02b4d01b4701b4501b4301b4201a5f08a5e01a5b01a5a01a5706a5601a5301a5201a4701a4601a4501a3f03a3e01a3d0795f0895b07957089530194f0194b01947019430593f0293b02937059330192f0192d0192b95129019270492501923019210085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082d0082b00829008270082500823008210081f0081b008170081301c5d01c5501b5e01b5d01b4e01b4a01b4601b4202a5d02a5501a4902a4102a3d02a3902a3502a3108959821510493d93139049357e13100859008510083d00839008350083101b4e01b4207a5e8125201a4a01a4602a3a02a369115e0695a069567e1520194e0194a01946019420293e0293a02936029320192e0192d00829008210081d00819008150081101c5f01c5e01c5b06c5a01c5701c5601c539245201b5f01b5b01b5701b5301b4f01b4e01b4d02a5f02a5b02a5702a5301a4f01a4e02a4d01a3f01a3e01a3b01a3901a3301a3202a310795f0895b079577d1530194f0494d0194b01949019470194501943901410193f0193b01937019330292f0292b02927029230085f0085b00857008530084f0084d0084b00849008470084500843008410083f0083b00837008330082f0082b00827008230081f0081b008170081301b4f08b4e03b4b01b4703b4303b4202a4f05a4b02a4705a4302a3f01a3b01a3700a330894f0894b08947089430293f0093b00937009330192f0092b00927009230784f0784b07847078430383f0183b01837038330582f0282b078290282705823058210781f0781b078170781301c5f08c5e03c5b01c5703c5303c5202b5f05b5b02b5705b5302b4f02b4d01b4b01b4a01b4701b4602b4503a5f08a5e03a5b03a5a03a5706a5603a5303a5202a4f02a4e02a4d01a3f01a3e01a3d0795f0795b07957079530394f0194b01947039430593f0293b079390293705933059310392f0392d0392b07929039270492503923039210085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082d0082b0082a00829008280082703826008258e02400823008210081f0081b008170081304c5f8b45e04c5d07b5f06b5b06b5707b5304b4f01b4d04b4b03b4904b4701b4504b4303b4108a5f06a5b06a5708a5304a4f02a4d04a4b05a4904a4702a4504a4304a4107a3f07a3b07a3707a330495b0695a04959049570495604953049510494704946049450493f0493b04937049330492f0492e0492b0492704923089220085f0085b00857008530084f0084d0084b00849008470084500843008410083f0083b00837008330082f0082b00827008230081f0081b008170081306c5907c5104a5d00a5a04a5604a5504a3e08a320495e0495d0394e0194a01946039420593e0293a02936059320092e0092d0081d00819008150081106c5f06c5b06c5906c5706c5307c5106b5f06b5b06b5706b5307b4f08b4b08b4707b4304a5f06a5e04a5d04a5704a5506a5306a5204a4f07a4b04a4707a4304a3f08a3b04a3708a330495704956049550694f0394e0694b0194a069470194606943039420693f0593e0693b0293a069370293606933059320692f8b12e0692d0085f0085b00857008530084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081d0081b008190081700815008130081101b4f01b4b01b4701b4306a4f06a4b06a4706a4301a3f01a3b01a3701a330494f0494b00947049430193f0193b01937019330492f0492b04927049230084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b008170081303b4f03b4b03b4703b4306a4f06a4b06a4706a4303a3f03a3b03a3703a330494f0494b049490094704943049410393f0393b03937039330492f0492b04927049230084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b008170081302b4f02b4b02b4702b4306a4f06a4b06a4706a4302a3f02a3b02a3702a330494f0494b00947049430293f0293b02937029330492f0492b04927049230084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b008170081306b4f06b4b06b4706b4305a4f05a4b05a4705a4305a3f05a3b05a3705a330494f0494e0494b0094704943069420493f0493b04937049330492f0492b04927049230084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b008170081306b4f00b4b00b4700b4307a4f07a4b07a4707a4306a3f06a3b06a3706a330894f0894b08947089430693f0693b06937069330792f0792b07927079230484f0084b00847008430483f0483b00837048330482f0482b04827048230481f0481b048170481304c5f04c5e06c5d04b5f04b5e01b5d8935c04b5b03b5904b5701b5504b5304b5203b518835006b4f06b4b06b4706b4304a5f04a5e02a5d8725c04a5b04a5904a5702a5504a5304a5205a518625006a4f06a4b06a4706a4307a3f07a3b07a3707a330495f0495e0495d0494f0494e0494b049490494306942049410493f0493b04937049330492f0492b04927049230085f0485e0085d8505c0085b008590085700855008530085200851008500084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b008170081303d6c7c25804a540195c0395803954019500394c01944019440293401a4401924 18 262143 7 127 11 2047 20 1048575
def cc_27_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xb867d867a7a9314d177a5b88697996a8a84a54202a0db4c6d8036c01b600d50c6a8033c3146b07b501257030c018000c00060002c08081c0400018100808000800000000 0x1c5f06c5e01c5d01c5701c5503c5303c5201b5701b5601b5503b4f03b4e03b4d06a5f06a5b06a5706a5303a4f01a4b01a4703a4303a3f02a3d03a3b05a3903a3702a3503a3303a310695f0695b069590695706953079510394f0194b01947039430393f0393d0393b07939039370493503933039310792f0792b07927079230085f0085b00857008530084f0084b00847008430083f0083d0083b0083a0083900838008370383600835bf03400833008310082f0082b00827008230081f0081b008170081301c5e01c5906c5201c5106a5a06a5601a4a01a4607a3e08a320495e0395a03956049520194e0194a01946019420593e0293a02936059320192e0192d00829008210081d00819008150081101c5f01c5e03c5d01b5f01b5e01b5d01b4f01b4e01b4b01b4901b4306b4201b4101a5f02a5d01a5b01a5901a5701a5501a5305a5106a4f06a4b06a4706a4301a3f01a3b01a3701a330195f0495d0195b01959019570195501953bd1510694f0694b06947069430193f0193b01937019330792f0892b07927089230085f0085d0085b00859008570085500853008510084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b008170081301c5f01c5d03c5b03c5a01c5706c5601c5501b5f01b5e01b5d03b4f03b4e03b4d08a5f06a5b06a5708a5303a4f01a4b08a4901a4703a4303a4103a3f02a3d03a3b05a3903a3702a3503a3303a310795f0695b079590695707953079510394f0194b079490194703943039410393f0393d0393b07939039370493503933039310792f0792b07927079230085f0085b00857008530084f0084d0084b0084700845008430083f0083d0083b00839008370083500833008310082f0082b00827008230081f0081b008170081302c5f05c5e02c5d08b5f06b5b06b5708b5302b4f01b4d02b4b03b4902b4701b4502b4302b4102a5b06a5a02a5902a5702a5602a5302a5102a4702a4602a4502a3f02a3b02a3702a330895f0695b06957089530294f0294d0294b08949029470494502943029417513f6a13b57137381330292f0292b029290292702923089210085f0085b00857008530084f0084d0084b00849008470084500843008410083f0083b00837008330082f0082b00827008230081f0081b008170081306b5e05b5206a5a06a5605a3e05a320495e0295a02956049520394e0194a01946039420593e0293a02936059320592e0592d0083d008350081d00819008150081106c5f06c5b06c5706c5302b5f06b5e02b5d02b5702b5505b5305b5202b4f05b4b02b4705b4302a5702a5602a5505a4f03a4e05a4b01a4a05a4701a4605a4303a4205a3f05a3e05a3d0695f0695b06957069537314f6914b54147361430593f0293b02937059330592f0492d0592bb9129059270492505923059210085f0085b00857008530084f0084b00847008430083f0083d0083b0083700835008330082f0082d0082b00829008270082500823008210081f0081b008170081301b4f01b4b01b4701b4302a4f02a4b00a4702a4301a3f01a3b01a3701a330694f0694b06947069430193f0193b01937019330292f0292b02927029230084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b008170081303b4f03b4b03b4703b4302a4f02a4b00a4702a4302a3f02a3b02a3702a330694f0694b06947069430393f0393b03937039330292f0292b02927029230084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b008170081304b4f04b4b04b4704b4304a4f04a4b04a4704a4306a3f06a3b06a3706a330294f0294b02947029430293f0293b00937029330292f0292b02927029230084f0084b00847008430083f0083b00837008330082f0082b00827008230081f0081b008170081302b5e06b5206a5e06a5a06a5606a527124e6824a502463524202a3e02a3a02a3602a320495e0595a05956049520394e0194a01946039420293e0293a02936029320292e0292d0083d008350082d0082900825008210081d00819008150081106c585145002a4c05a40b104c008402c15c059540593c0293400818af01406b4f06b4b06b4706b4302a4f02a4e02a4b00a4702a4306a4202a3f02a3b02a3702a330694f0594b0694706943b313fb213bb0137ae1330292f0292b02927029230084f0084b00847008430083f0083b00837008330082f0082d0082b0082700825008230081f0081b008170081305b4f00b4b00b4700b4309a4f09a4b09a4709a4306a3f06a3b06a3706a330294f0094b00947009430293f0293b00937029330292f0292b02927029230984f0984b09847098430683f0683b06837068337002f6702b4e027330230281f0281b028170281302c5f02c5e05c5d02b5f02b5e01b5db735c02b5b02b5902b5701b5502b5302b5203b51b635006b4f06b4b06b4706b4302a5f02a5e02a5d02a4f02a4e02a4b02a4902a4306a4202a4102a3f02a3b02a3702a330295f0295e0495db515c0295b0295902957029550295302952b4151ad1500694f0694b06947069436f13f6613b4d137321330292f0292b02927029230085f0285e0085dac05c0085b008590085700855008530085200851008500084f0084b00847008430083f0083b00837008330082f0082d0082b0082700825008230081f0081b008170081308a5e08a526524a4924605a3e05a320295e0495a04956029520394e0194a01946039420593e0293a02936059320592e0592d0081d008190081500811a413006c5802c5002a4c05a40a3130a704ca6040a4030a32440593c00934 17 131071 7 127 11 2047 20 1048575
def cc_27_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x3c98553c02a 0x1c5901c5107a5e7c25201a4a01a460395e0495a04956039520194e0194a01946019420593e0293a02936059320192e0192d0081d00819008150081101c5f03c5e01c5d01b5b06b5a01b5901b5701b5601b5301b5101b4701b4601b4508a5f06a5b06a5708a5301a4f01a4d01a4b05a4901a4702a4501a4301a4101a3f01a3b01a3901a3701a3308a310795f0695b06957831530194f0194d0194bc1149019470494501943019410193f0193b019390193701933391310792f0a12b07927089230085f0085b00857008530084f0084d0084b00849008470084500843008410083f0083d0083b0083700835008330082f0082b00827008230081f0081b008170081301b4f06b4e00b4b01b4703b4303b4200a4f00a4b01a4700a4303a3f00a3b00a3700a330694f0694b06947069430393f0193b01937039330892f0892b08927089230684f0684b06847068430383f0183b01837038330782f0782b07827078230781f0781b0781707813 14 16383 7 127 11 2047 20 1048575
def cur_27 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_27_6 (Nat.sub p 192)) (cc_27_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_27_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_27_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_27_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_27_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_27_0 p) (Nat.blt p 32)
def f_27 : Nat → Nat × Nat := unpackForestF 0x304a480b4fbf06802d2ef4a880b47016860293ee49480a4bac6b958d42b0ae56151ae27f5c4eec42657137af0295c4ceb0a85605c0148f324a6689fcd13ba60994c102689bd2030a3489344ce680fcd01b9e4913c902680bcd84c9b0893404e641200a43976bc028fe549480a3b932732114a44af481410146f1c09005198094f8b25c0252e15ae42b50854b90a942142e00947788befd581f9283f15c7f028fc541e1a3be13c78296f051de09dbc13701286d8d79b12fba2446c4b6e0db1c0b03806c6c4aeda911b412362530127ec6d7d8dadb3a60670d8c6d5d911c32034636a6024ecee2c1dc525a47eb48ed74262d2375b048b48ccee282c4603b4beab581552e1da5b4e8c09d1414628271604f6809c1b0ed2ba3560464b895141189423c50472808c090ed299da4c3b4807853cf0a59fb503f0a07851cf4a61e1433b098024dc3e2f07b5f372681ed6ccd301996c330d81ed5cbc9a1802c2f0681ed4cad2e961502b4aa1e57841a70824f1049648540902e120501048e420a08412082431009e2012c712e0e2501008e320f0641a080431005e200ac51ac0a3501004e24900449a080230f028024cc34120092f0b2a80b17c241a02b52054a60c54414af0092b036a40249c04918001f 8 11
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 194 bds_27 (dagTraceF m_27 s_27 8 f_27) (cur_27 0) s_27 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_0 : treeBlockF 0 32 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 194 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_1 : treeBlockF 32 64 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 194 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_2 : treeBlockF 64 96 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 194 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_3 : treeBlockF 96 128 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 194 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_4 : treeBlockF 128 160 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 194 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_5 : treeBlockF 160 192 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 194 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27_6 : treeBlockF 192 194 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 194 (dagTraceF m_27 s_27 8 f_27) cur_27) = true := by decide +kernel
theorem nj_27_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 194 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_27_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_27_1 h1 h2)
theorem nj_27_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 194 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_1 (fun _ h1 h2 => treeBlockF_at nb_27_2 h1 h2)
theorem nj_27_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 194 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_2 (fun _ h1 h2 => treeBlockF_at nb_27_3 h1 h2)
theorem nj_27_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 194 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_3 (fun _ h1 h2 => treeBlockF_at nb_27_4 h1 h2)
theorem nj_27_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 194 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_4 (fun _ h1 h2 => treeBlockF_at nb_27_5 h1 h2)
theorem nj_27_6 : ∀ i, 0 ≤ i → i < 194 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 194 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := block_join nj_27_5 (fun _ h1 h2 => treeBlockF_at nb_27_6 h1 h2)
theorem nc_27 : ∀ i, 0 ≤ i → i < 194 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 194 (dagTraceF m_27 s_27 8 f_27) cur_27) i = true := nj_27_6
theorem lb_27 : LowerBin m_27 s_27 g_27 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xf0f0f0f0f0f0f0f
def s_28 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_28 : Nat := 0x107050f0507050f
def ep_28 : Nat := 0x400000000000408000000080006000a0002000a000000000000000001020000000200000104050005040500
theorem epk_28 : ep_28 = edgePack 0xf0f0f0f0f0f0f0f g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_10
theorem sub_28 : ∀ b ∈ bds_28, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 5 f_28) (cur_28 0) s_28 5 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 5 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xf0f0f0f0f0f0f0f0
def s_29 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_29 : Nat := 0x10101050101050f0
def ep_29 : Nat := 0x40a000000040000040e000000040000000a0000000000000000010101000101000001010105010105000
theorem epk_29 : ep_29 = edgePack 0xf0f0f0f0f0f0f0f0 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 5, g_11), (m_16, s_16, 5, g_16)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_11
  · exact lb_16
theorem sub_29 : ∀ b ∈ bds_29, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_29_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x960490a481240920490218d0c086042060050008003e09f00f807c03e01c0ce007003705a84d406a03405886c40600af040dc001 0x1931e488e35c03a803571b2a0d05c64282c0417050a82402262411106b807503d2e1c9401ab869502890160f090681820069e0a4c020401920089a01d3e069c074b03a381d0c0e84fa4f7525b091d4486063f031d818dc0c660d4f06a58351c1a86053f029d814dc0a660d2f0695834a41a4e0d230690a613d109660472021810fc0876043702198e0bc6056202704118307c183c0c1b060b8304c1824001f 13 8191 6 63 10 1023 17 131071
def cc_29_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x30 0x74e74dd29d21c1ec12 3 7 3 7 10 1023 12 4095
def cur_29 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_29_1 (Nat.sub p 32)) (cc_29_0 p) (Nat.blt p 32)
def f_29 : Nat → Nat × Nat := unpackForestF 0x74e0c9fe910325e75ccaa191732280647a8516042a120643089f2110225b75c6cb8d941aa804474878a48121a0443085e10aca9804271a4024d0211801f 5 10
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
def g_30 : Nat := 0x17005f001700ff
def ep_30 : Nat := 0xa000000048000000e800000000000000000006000a0006000000120000001200000014005000140000
theorem epk_30 : ep_30 = edgePack 0xff00ff00ff00ff g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 5, g_13), (m_21, s_21, 5, g_21), (m_7, s_7, 4, g_7), (m_22, s_22, 5, g_22)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_13
  · exact lb_21
  · exact lb_7
  · exact lb_22
theorem sub_30 : ∀ b ∈ bds_30, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x861410a080f057413a01c82e40700b11c0e0001 0x1c48188870a0612435c0ea0c900e2c0c54546864915221a4466a819311221528224870a0612074f0e961d1c3a1d24f9496e91c521863f0c7618dc319954f2a96551caa1853f0a7a14ec29b95350a6654bca9595272a46313c6259c4a188e3118621843f087610dc2198c2f185670a86138c261846307c60f0c1b182e304ca09001f 13 8191 6 63 10 1023 15 32767
def f_30 : Nat → Nat × Nat := unpackForestF 0x64f192e35c191cb545910a443910924190c01f 4 10
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 11 bds_30 (dagTraceF m_30 s_30 6 f_30) (cur_30 0) s_30 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30 : treeBlockF 0 11 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 11 (dagTraceF m_30 s_30 6 f_30) cur_30) = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 11 (dagTraceF m_30 s_30 6 f_30) cur_30) i = true := fun _ h1 h2 => treeBlockF_at nb_30 h1 h2
theorem lb_30 : LowerBin m_30 s_30 g_30 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xff00ff00ff00ff00
def s_31 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_31 : Nat := 0x1100150015005500
def ep_31 : Nat := 0x400400000000400000040000000000000000000000004000400000011001000100000001100150015005500
theorem epk_31 : ep_31 = edgePack 0xff00ff00ff00ff00 g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_12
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
def g_32 : Nat := 0x155f000055ff
def ep_32 : Nat := 0x40a000000000000000000000004a000000aa0000040a0000000000001000000000000000155000005500
theorem epk_32 : ep_32 = edgePack 0xffff0000ffff g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 5, g_15)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_15
theorem sub_32 : ∀ b ∈ bds_32, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_32 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 0 bds_32 (dagTraceF m_32 s_32 5 f_32) (cur_32 0) s_32 5 = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_32 g_32 ep_32 bds_32 0 (dagTraceF m_32 s_32 5 f_32) cur_32 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_32 : LowerBin m_32 s_32 g_32 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xffff0000ffff0000
def s_33 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_33 : Nat := 0x1117000015170000
def ep_33 : Nat := 0x400000000000000000000000006000000020000000600000406000011120000101200001114000015140000
theorem epk_33 : ep_33 = edgePack 0xffff0000ffff0000 g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 5, g_17), (m_23, s_23, 5, g_23), (m_7, s_7, 4, g_7), (m_25, s_25, 5, g_25)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_17
  · exact lb_23
  · exact lb_7
  · exact lb_25
theorem sub_33 : ∀ b ∈ bds_33, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x2084fc27e03f01c8ce4072033180e4001 0x3130e201c3818681971928155c52a03170e281a380c6844e0a9a1c3818690d3dda5a3471686193c32586470c8618fc31d86370c66553caa595472a8654fca9d95372a6614bc297052b0a4e148c2910c4f189c312c6238c43388430fc61d9c3a186e30d8619842f085c10ac21384230844307c60d941a182e3058609801f 13 8191 6 63 10 1023 15 32767
def f_33 : Nat → Nat × Nat := unpackForestF 0x74f3a5d942aa074751c24e0e8601f 3 10
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 9 bds_33 (dagTraceF m_33 s_33 6 f_33) (cur_33 0) s_33 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33 : treeBlockF 0 9 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 9 (dagTraceF m_33 s_33 6 f_33) cur_33) = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 9 (dagTraceF m_33 s_33 6 f_33) cur_33) i = true := fun _ h1 h2 => treeBlockF_at nb_33 h1 h2
theorem lb_33 : LowerBin m_33 s_33 g_33 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0xffffffff
def s_34 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_34 : Nat := 0x151755ff
def ep_34 : Nat := 0x40e800000000000200aa000000000406000000000000101200000000000015145500
theorem epk_34 : ep_34 = edgePack 0xffffffff g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_21, s_21, 5, g_21), (m_23, s_23, 5, g_23)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_21
  · exact lb_23
theorem sub_34 : ∀ b ∈ bds_34, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_34_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e04f027813819814c02601300980461a30110288044022010c182141020810408203b19d80ec0740b905c80e016a1af180dc001 0xe024ea5cda50ca38c234b93805340c38b034a148054480348b5c7b506a4c6244592805240c2850242a30202422342b440c281824054605450c3d0c350c2d0c25fb4ff34bd347ab439a4f924b72474a43423f3a3b32371233054f054b094a054705460543053f053b05370533052f052b052705230c4f0c4b0c470c430c3f0c3d0c3b0c370c350c330c2f0c2d0c2b0c270c250c23041f041b04170413001f 13 8191 6 63 10 1023 16 65535
def cc_34_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x82 0x81480344 4 15 2 3 9 511 16 65535
def cur_34 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_34_1 (Nat.sub p 32)) (cc_34_0 p) (Nat.blt p 32)
def f_34 : Nat → Nat × Nat := unpackForestF 0x8148074f074b6e5c70246e5007475a385a345938583407435148064f064b3f5c40343f5006472a4c2a44292828240643063f063b06370f4412340c240633054a001f 6 10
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

def m_35 : Nat := 0xffffffff00000000
def s_35 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_35 : Nat := 0x1117155f00000000
def ep_35 : Nat := 0x448000000000006004a000000000006040a0000000011121000000000001114155000000000
theorem epk_35 : ep_35 = edgePack 0xffffffff00000000 g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 7, g_19)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_19
theorem sub_35 : ∀ b ∈ bds_35, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_35 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 0 bds_35 (dagTraceF m_35 s_35 7 f_35) (cur_35 0) s_35 7 = true := by decide +kernel
theorem nc_35 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_35 g_35 ep_35 bds_35 0 (dagTraceF m_35 s_35 7 f_35) cur_35 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_35 : LowerBin m_35 s_35 g_35 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def m_36 : Nat := 0x6666666666666666
def s_36 : List Nat := [0x2222222222222222, 0x606060606060606, 0x66006600660066, 0x666600006666, 0x66666666]
def g_36 : Nat := 0x6044604064466
def ep_36 : Nat := 0x400402000000440000040600006004200020022000604020406000000000000000000000000000000000000
theorem epk_36 : ep_36 = edgePack 0x6666666666666666 g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_2, s_2, 4, g_2), (m_0, s_0, 4, g_0)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_9
  · exact lb_2
  · exact lb_0
theorem sub_36 : ∀ b ∈ bds_36, 0x6666666666666666 &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cc_36_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x860a14169719835e217805c097005c017005c015c555095405501540550144451014014f053034b052c04b01281470d1c04508a5c01a0001 0x1f144140340283c2724a262460095e0195a01956009522514e2414a23146221420293e2113a20136029320192e0192d0185a018561e04e018420183a1d0360182a018290202601821020160181501a3c0093c0303c0c24a0a2460184a080460302e01829018220182100b5c193541645800c501524c02a401404c01924070141035800b500f3480e3400c258060340a15801940050340613406048081580714005034032580082c00a5e01a5a1b2591a25801a5600a5201a5100a501824e1724a132461224202a3e1123a0d23602a320b14a091460192e0192d0184a040460202e0182d0201e01819018120181100b4fbc34bb834700b4300a4f02a4b02a4700a43b223f02a3bad23702a330094fa914ba4147009439f13f9413b731375d1330292f5312b44127029230084f0184b01847008433e03f0183b37037018330282f0182b28027018231c01f0181b01017018130001f 14 16383 6 63 11 2047 20 1048575
def cc_36_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa38a20a209e29e09a298161c6006006006006005845805614e44c14c04c04a14430dc0a1062041040021001000000000 0xb5e036b406d5805a901b4e0369ad88f4151cc3235054630853608a29813d80272fc4d510988184a03092e01180c20b80360306a780780c09019440e02806d00280a00a4c018bc071680e2b00c520369c06d35e92682a496248a0a905e0a6a41492628aec505d09eb9135030b406159c0270184d7007c060e40c190183103054a40980c0d04016688b00314198a63214056068c04a178922a044050480a091580a02a40544600a50005af01b5a036ac02d49b1a73534a6268cb8d08052f00a520347c068f5689ea11391a26ab04c4042f0085203094a4118141f0183d0505c060a40c11018213a03c060480c92018403e078064e0a02607014 12 4095 5 31 11 2047 19 524287
def cc_36_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc049188e18c18a18818808618608228205385205205205205204854613e43e03e03c13823613600b60a0081042021001 0xc427b844eb009b5f135d249b9892b89236f245012bdb056b58ab00952d429da4534149f5513ad026c0a4cb38976612d4403b940680c0c81818c802d8c056f00a018119e2680a4901520029389e49806062b00a5c34e056856c92ad12302a3e0547b188d415190095e052b40a55804a95914eb02955c51aa8a1029368c26a0a4b81496a101d03033500540c08d0458018a13c932702601840920692051014920182898049240501520482300127802d7815ad02b56016a548d3a89a54d34696685188f8151eca14a8e28c0a4f8149e8292e8c2520a4881490c503d03072340d40c1881b44030807c0700ca61404c 12 4095 5 31 11 2047 19 524287
def cc_36_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x84042021010807a2bd01e80f407a03d01c0a4282000e087003021800c00408200100060830018008103040060000000000000000 0x7e4587d45001b4c7c14c7b1407745801c507624c752401404c00c5e9345a92459914588e45600c528c45100c507f34e6734d8924e8824d8724c02a494d2458524202a4102a408415a811568014e6a14d8013e7f139711326f1315a12a471267a04e7904d7804c01849130457404201841018404103d390352601d090157214c600147014c5f0140293c6e134018186d01400944620140092461014070146204c6102c0181c 13 8191 6 63 11 2047 20 1048575
def cc_36_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e18e08c18a18a08a07e67e07a27a047a4603c53c03c03c03253202852802801e51e01e01e01450e30e00c1044021001 0x92472134701448d45800c504f24c02a401404c0184001818070149e25a9d2569c24e9b24d7f245662425b23a4a2360095e9a15a9915600952981467f1450293e5813a97136029329612e6612d2702d0b0252401d01819950150181100b5c8b25c862507e05c770508d45c9025c02a508f05c018508d35c8a25c02a507d05c018508b4588a45002a4c7c04c760408645802c504f24c7b04c7504000c5002a40018408302400b5082250029300183000a4c0094c 12 4095 5 31 11 2047 20 1048575
def cc_36_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd02e83a262841a1028408962240890224084161006e59b416d01b406d0165458055c15604da03600d413110c01166858016005801600016 0x8d358be03c0183000c5e00c5dbb45500c5200b56bb35500b4e00b4d02a4902a4102a3d02a3902a3502a31ac15900951a313dbf139bd1356c1310183d01839018350183100b5cbb45e00c5d00b5e00b5d00b4ebb34900b4200b4102a5d02a5902a5502a5100a4d02a4502a3902a31ba15d9a1598e155b91510185d018590185501851b635800b504f23cb503c0183000b5e02b5a02b5600b5202b4e02b4d02a4a02a49b124602a41b123602a355213db7139b4135551315c129029213603d01839b30350183100a4c00c5e02c5a02c5600c5202b4e02b4db124e02a4db123e02a3902a3202a31b014d581494d145af141ae04d0184931045018418d144009388d458ac45900c5100b5d02b5500a5e00a5da525500a529e24a8424602a3e02a3200956a5155ab14e9a14aaa1466c1420293e0293a02936029320092e0092d018590085101829018210181d01819018150181183034821440093401838a70340095ca545e00c5da835da33598e355a635102a5d02a5902a5502a510095e0095d0094ea514900942009419d13a811360292e029220185d018590185501851018190181100b5ea335aa235600b529634e6934d5223d02a39a123502a319c14a9b149801466914180136981354204d3a0451803d01839a003501831 14 16383 6 63 11 2047 20 1048575
def cc_36_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_36 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_36_6 (Nat.sub p 192)) (cc_36_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_36_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_36_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_36_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_36_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_36_0 p) (Nat.blt p 32)
def f_36 : Nat → Nat × Nat := unpackForestF 0xbd2737c0f2f49a80b4bb969372576e4a880b47b32736ad62d41e59935b306a028feb91f5714dae2835c134051bd5459aa29d5451804a5d2b5da70694ad4694a480947a06b540d5a811ad00350127f2a96a552b4aa4e9549b2a56a54ab4a9469526d2a4ba540a8093b748b4e9165d22c47a5c8f0b8e915a35ae3a4518a8b115141d1273a24d744990d161d1213a15a8304904941d0ab3a13e74272f7161ee283d94c7b280e8139d026ba04c758b0ea931d5203a0420126ee453179233814c5e48ada4d1b40a2f15a5e2acbc53978a6af1365e25cbc4b5780d2f0165e02abe4f57c9d2f9365f26abc0500499aa34e54494a891950a72a14a5428cac05150a12a015012568ad3915a5274584e4989c13115a326024456848a529240a242304528c8a4a5141e809273f46a7e534fca29f9393f26a020fce1269c14d38282704f4e09a9c03e0106e52d38a5a5194583229864500a5a3179282f24852d08a49e949312b028548c0a423008271d4943a91874a70e94a1d28c3a508749d0e9361f2883a138741b0081f024b20496065aa0124e024942916051260a04c0248c04908091d073580e6901cd00091b06258022941456008a302958052800c120141a01046034b004078040b8001f 8 11
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 m_36 g_36 ep_36 192 bds_36 (dagTraceF m_36 s_36 7 f_36) (cur_36 0) s_36 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_0 : treeBlockF 0 32 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 192 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_1 : treeBlockF 32 64 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 192 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_2 : treeBlockF 64 96 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 192 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_3 : treeBlockF 96 128 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 192 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_4 : treeBlockF 128 160 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 192 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_5 : treeBlockF 160 192 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 192 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
theorem nj_36_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 192 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_36_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_36_1 h1 h2)
theorem nj_36_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 192 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_1 (fun _ h1 h2 => treeBlockF_at nb_36_2 h1 h2)
theorem nj_36_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 192 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_2 (fun _ h1 h2 => treeBlockF_at nb_36_3 h1 h2)
theorem nj_36_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 192 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_3 (fun _ h1 h2 => treeBlockF_at nb_36_4 h1 h2)
theorem nj_36_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 192 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_4 (fun _ h1 h2 => treeBlockF_at nb_36_5 h1 h2)
theorem nc_36 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 192 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := nj_36_5
theorem lb_36 : LowerBin m_36 s_36 g_36 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def m_37 : Nat := 0xa5a5a5a5a5a5a5a5
def s_37 : List Nat := [0x505050505050505, 0x2121212121212121, 0xa500a500a500a5, 0xa5a50000a5a5, 0xa5a5a5a5]
def g_37 : Nat := 0x1050505050505a5
def ep_37 : Nat := 0x40000a000000400000000a000040000000000a0000000000000000001000000000000000000000000000000
theorem epk_37 : ep_37 = edgePack 0xa5a5a5a5a5a5a5a5 g_37 := by decide +kernel
def bds_37 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_37 : KnownBin bds_37 := by intro b hb; simp [bds_37] at hb
theorem sub_37 : ∀ b ∈ bds_37, 0xa5a5a5a5a5a5a5a5 &&& b.1 = b.1 := by intro b hb; simp [bds_37] at hb
theorem gl_37 : ∀ b ∈ bds_37, canon b.1 g_37 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_37] at hb
def cc_37_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb005316903480a20d1028813c2942c80a3831c08e046063010458204102080f837a0ba0dc82e017003705b80d816c031140e0001 0x1235411954109340f85c0f054060440c0440604c0c02c0e15c0d9540d13c0c9340b8540684c0902c06944091440aa540a05c098540883c080340724406944060440301005a5c0525402810031440314403144022440425403954029240185c010549f34f9eb4b9934998b47953438934186a4f8024d7f24b7ea47792457824375a3f72a3b6d23769a336714f6094d5f94b5f14759945589435613f5313b4d9374a1334692f4312b401273c1233984f3304d3204b318472c0452b0432883f2583b200371c8331902f1582b128270e8230b01f0781b04817008130001f 13 8191 6 63 10 1023 20 1048575
def cc_37_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c46231188c3b9c2e06cb61b0ca52a49128844205005d2c160b0431c88c3211080241001 0x7e173e0a9e83cf01a760b3a0494044d022505334031c25cdd2a6c4a352499854a8265c0b2a4897244c5aa60172f0a9682cb012549129289404488104ed7266a9082088a24491224890144 9 511 3 7 10 1023 17 131071
def cc_37_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0ac0a8aa0a82826b9825c5705c17050d224812048102400d3340c1300b12c0a1280a02807301c00 0x2f8a228044ba48830112d89c5a038aa69380d06f126a6245b829a28516c8275704da0075040d99817230222e03c1c04951220d144ae0b9508d2989a44034aa6b148d4279224e144a02a934172602a44034860890811221a04313084061291624a284824c8e4811853228a041054 10 1023 4 15 11 2047 19 524287
def cc_37_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xac6b0a86a0a4690916318c221881d5741a3609806018054d50541324c13017850104310c03000c00 0xfa913ea44f6113fb54fc953e234f4573c954b6112d044ee923b244ea523a144b21515244d6512d844da4e35134da9106944b41135938d44d39349a4d053a4de292b8246de917724416537614ad251b4145ce512c846ca1172854b21331234c24d22034 10 1023 4 15 10 1023 18 262143
def cc_37_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0502730780402010080401acc9642e970b158234f471381c0d268229008040158841601 0x9d144a5458a4450a324ca22409f1549e04c9c0409a15c991549813c971349601895014841448414c90018901449325c92254911548f0288e0248514c8901885244892448c3548b15c8a15488018870148524484144830447d1208235c813547c1207d244 9 511 3 7 11 2047 20 1048575
def cc_37_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4690a4263982429024088a208092e408f13c0f03c0c3288a0280a02088014c50104400c4300c003 0x2d8a65ea34a1269780d210a25d044b82716e0e2d52206944b069376d06e526c0a45b629d64536ac9d4f9369125cfc48ad026850451503210046152206044b22b95e8d2849a57034b06b15ad42a92254844ab4a9505729caa50934a028942d0280984e830 10 1023 4 15 10 1023 19 524287
def cc_37_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xb86e0b82d199e609826098260982067c5f0785e06559058d425014050113441103c8f03c01e04001 0xdf244dc244e4458e3450e1254e014cde140dd04cdb040d925cd8254d7128d6124d5028d4024b8144b7144d2248d1244b6154d0048cf04485244b8144c6044c8038c5034c8244b71440c044c6138c5134cd349ad3418224dcc24acb246ca245c9244b6146c01450b04dc704ac4046c3045c2044c0154 10 1023 4 15 11 2047 20 1048575
def cc_37_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4681a028094e50942328c212841f2478f2384e0380e02cc9224090240721c043100310c00300000 0x3fd2a7ba4ce2469f84d3ec1a7c938f80710a913d82215244f4289ded27e9a0fba4ef149bd48eb851b7a94d8128b184a5fc90f984d2608a620a49010c214428089e2973891a77134ed069ded63b1a874944e8089d4d539d2e73254e2469c4d037c986e030 10 1023 4 15 10 1023 19 524287
def cc_37_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1b83706e0d07a0340680d01813006007e2f05e03a1740c15802a34c498130260406801001c238070007000 0x8e2348d934220348c9288c1248b8288b02494b4e9434d7623d93a3a9323692a35922345693d9113a8f9368f1358e9342903d8d03a8a8368a035898347ca447c2447ba54889488814487848870447ca44421448284483838820347c2448394414044828388203486349763417ba467fa454114d8594a8514684945841441384d8304a818468104580844 11 2047 5 31 10 1023 20 1048575
def cc_37_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xa067190e40902228822080a00801e25a15154150541505415039ce0380b31d0701c07010c4010004 0x13c45c942283888d142268440349d89e4e80f2704793703c9a91e4d04f27869d2834d7791ece48d56027b361352a81eccc0d6528b9284589811c4bc8d25c2712d1349601c4ac0d1c4469211348c81a48c4a2402491c0288c01248c8d14226917034908944804923605116024 10 1023 4 15 11 2047 21 2097151
def cur_37 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_37_9 (Nat.sub p 288)) (cc_37_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_37_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_37_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_37_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_37_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_37_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_37_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_37_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_37_0 p) (Nat.blt p 32)
def f_37 : Nat → Nat × Nat := unpackForestF 0xb4f00b4b99b4e9d13c9d03c99a359ba3c9b83c999359a23c9a13c9983500b4900b4795a3895a349593895934958389583400b4389b4e89b4d89a3a89a3689a3589a3491a348993a90128901248993689935899348da348d9348983a8b1288b1248b0288b02489836898358983400b418714887144870488704400a4f80b498094a809468094580944839448084a820388203480846808458084400a4d7fa5400a4b00a477d9347d83479b417c1387c03879a4e7b0447994d7a1447984d00a4578a5c00a437635876934768347635000a3f7335474144740447325c7325400a3b6dc586dc50713406da546d94c6fa446d9406d84c6e2446d84000a376a25c6a2546a1286a1246a0286a02400a3367a4867a4467848678440094f613496124a612466124561244642446104a62938629346104661045610440094d601540094b009475e2345e0345a3415d0445a24d5b9385b8385a14e5aa445a04d009455915c0094356b58572345703456b500093f53a5454a44548445395c539540093b4e4584e4504e24c4e24050340501304e1544e04c4e9444e040009374a95c4a9544a93c4a9344a8184a814009334725c47254471544814447028470240092f43b544395c4395444a4443818438140092b41a44419444184440b5c40b54009273cb543ca543ea443ca343d8443c95c3c954009233a2483a2443a1483a1440084f33b4933a4a33a4633a4533a4436a443394a35138351343394633945339440084d328540084b0084730a34309342cb412f9442ca4d2ea442c94d2d1382d0382c84e008452b85c008432935829a3429934293500083f2615427244271442605c260540083b20c5820c5020a4c20a402094c2094021340211302103020854008371d05c1d0541d03c1d0341d02c1d0240083319a5c19a5419928199241a018198540082f163541605c16054172441602c160240082b1424414144140441335c13354008270f3540f154112440f134101440f05c0f054008230b95c0b9540b93c0b9340c02c0b8540081f082540805c08054091440803c080340081b0624406144060440525c052540081701254011540314401124022440105c01054008130001f 9 11
set_option maxHeartbeats 0 in
theorem rc_37 : dagCheckRootsV4 m_37 g_37 ep_37 319 bds_37 (dagTraceF m_37 s_37 6 f_37) (cur_37 0) s_37 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_0 : treeBlockF 0 32 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_1 : treeBlockF 32 64 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_2 : treeBlockF 64 96 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_3 : treeBlockF 96 128 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_4 : treeBlockF 128 160 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_5 : treeBlockF 160 192 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_6 : treeBlockF 192 224 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_7 : treeBlockF 224 256 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_8 : treeBlockF 256 288 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_9 : treeBlockF 288 319 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) = true := by decide +kernel
theorem nj_37_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_37_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_37_1 h1 h2)
theorem nj_37_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) i = true := block_join nj_37_1 (fun _ h1 h2 => treeBlockF_at nb_37_2 h1 h2)
theorem nj_37_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) i = true := block_join nj_37_2 (fun _ h1 h2 => treeBlockF_at nb_37_3 h1 h2)
theorem nj_37_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) i = true := block_join nj_37_3 (fun _ h1 h2 => treeBlockF_at nb_37_4 h1 h2)
theorem nj_37_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) i = true := block_join nj_37_4 (fun _ h1 h2 => treeBlockF_at nb_37_5 h1 h2)
theorem nj_37_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) i = true := block_join nj_37_5 (fun _ h1 h2 => treeBlockF_at nb_37_6 h1 h2)
theorem nj_37_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) i = true := block_join nj_37_6 (fun _ h1 h2 => treeBlockF_at nb_37_7 h1 h2)
theorem nj_37_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) i = true := block_join nj_37_7 (fun _ h1 h2 => treeBlockF_at nb_37_8 h1 h2)
theorem nj_37_9 : ∀ i, 0 ≤ i → i < 319 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) i = true := block_join nj_37_8 (fun _ h1 h2 => treeBlockF_at nb_37_9 h1 h2)
theorem nc_37 : ∀ i, 0 ≤ i → i < 319 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 319 (dagTraceF m_37 s_37 6 f_37) cur_37) i = true := nj_37_9
theorem lb_37 : LowerBin m_37 s_37 g_37 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_37 kn_37 sub_37 gl_37 rc_37 nc_37

def m_38 : Nat := 0x55aa55aa55aa55aa
def s_38 : List Nat := [0xaa00aa00aa00aa, 0x1122112211221122, 0x50a050a050a050a, 0x55aa000055aa, 0x55aa55aa]
def g_38 : Nat := 0x1102150a150255aa
def ep_38 : Nat := 0x40040a000000408000040a800000000000000000002040a0402000011021000100200000000000000000000
theorem epk_38 : ep_38 = edgePack 0x55aa55aa55aa55aa g_38 := by decide +kernel
def bds_38 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_0, s_0, 4, g_0)]
theorem kn_38 : KnownBin bds_38 := by
  intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_12
  · exact lb_0
theorem sub_38 : ∀ b ∈ bds_38, 0x55aa55aa55aa55aa &&& b.1 = b.1 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_38 : ∀ b ∈ bds_38, canon b.1 g_38 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_38_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xee07703599ac0d606b03581946ca06503281805c006003001800b62db02d816c0b605b02b0b580ac05506a81540a6129a80d0001 0x1694a161461593e149321404a120461103e108320f82a0f0260181a0e81600c5c0d8540d04c0043c0c8340c01c00c5c0b0540a84c0a0440783400c5c090540884c08044078340605c058540504c048440043c0042401844004142ea5a2e2562da4e2ca422c15a2a1562794e271422613a259360292d0112a249262392500c5e2305d00c5c2085a200561f8551f05400c521e84e1d04d1c84c1a84a18846170450e0440b8420043e0983d0043c0703a068360403503834004320302e0282d0201e0101d00f4fddb4bd934700f4300e4f0064b00e4700643d5a3f0063bd22370063300d4fce94bc894700d43c513fbe93bb49379e1330052f9912b921270052300c4f8f04b8a04700c438383f7c03b69837618330042f5a82b51827004234781f3b01b2f017008130001f 13 8191 6 63 10 1023 20 1048575
def cc_38_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xe8e8e8e8c5c0c0c0c09d98989875707046403938383130292821121009080801 0xf05cec54dc44543c2834065ce054dc44023cd834d140ad3ccc40883cc830c05cbc54684c503c24340c1c9434a9449834982c9d4c94348d248014 8 255 3 7 9 511 16 65535
def cc_38_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xf2dc8f52662cc188ae1d63a4530e12c017c2f81e0b44604b8541a42480809001e128a500a014028029450005 0x397baa5ae29580e52de93b724ad691b5242018fb4a3acc8d80632be4b8212dc812b0846c00b8302dc007af8199204a38115a110043c03092a944031316034010b2914c56112d254680914044010f00c14ac5100c344e0900c244c052b13c4a090041cae972a944031312034010b11824a20d2883ca68d2914c441128034641119814400d269243e11004143c110042c3a112502c900b22854781318044030f060348a152204c86110043c840d00c5c7613178442c0f05834 11 2047 5 31 10 1023 18 262143
def cc_38_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8788700e00c018030054643480100200400610c0142280500a01021c2380700e01442804088010010810801 0x6387f468300e0cc0e3694c018b88a15068261b844008781e0d2392d46a568c49d1290a20a5429468425d064b57c9281122018bd0416a002b00c527e09cfa129f0233d8420087cf40e9e41b004327804cbe095dc0f0101d746b8e6d41c92e0065000c70e08d1b4a63604c63028d0d219da03282c63280c410002160042c 11 2047 5 31 10 1023 19 524287
def cc_38_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0398730660b8b702e05c0b8160ac0542a43482809da380684b11602c0488809001c220c3084108010001000 0x1a12c6c0980357270aa0053c9b268c6052592e00c5c94468d80d1940a0043c01abd4256a80ab00d529f29d3c52a74a34d14200a7d324ea609b005327725c0a4b65c2d4a8569309d2410a441d4803684055060a58013028216002cf0054062e431446d0691695228920c014510790e502189e2804c4a02890092052e00650 11 2047 5 31 10 1023 19 524287
def cc_38_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c29c09c09c09c09c094494090259c5805615605605605224e24c14c04634414404214204013a338105a040002000000 0xb4468010e0062e5d854ba0597209002102681001ebc01d4803a561346c12957e518029f0053da426a014ca449726122018bc03168062b00c52be09d7a12af0235c0420086d480d6dc173d02ab604c1c088020f0041db446962532c0a054044008480109006ae561540f2681e8c29c1853a3000c81508c298200043c01ebc03d6807ab00f52b369d64d2abda357342a447c018f6b49ecc9396626b564c40296d5125a90954a118021f0043d0085d480a40211004219003c96048029e51134 12 4095 5 31 10 1023 19 524287
def cc_38_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00cf067813c09a149124032008e0c40e1828e04602301084840400a0010007823811b04d806c03409a00c820d60408104080001 0xdc030db020dc240db14c01b50de250dd15cda030d7020d712400a4cd8124d60400084c01c5ef745af345601c52d434ec534df224d00a49af24500a41f114ef014def14c9e1496b145ee142eb141e4140e213de1135df05ad9056d504eca04dd503ed4039d0032ce031bf02aa50268501a61016d2140d104ccf04ccc25c00a5000a38b4234008443302000814c914dc414ad0146ce1459212e4e1220185ecd05acb05601852ca04ec904d0083eb803ac803600832c702e7b02ac602617022c501ec401db404c00814c0140 13 8191 6 63 11 2047 20 1048575
def cc_38_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x8408028007e17e07e04ba4a04a04a04a04244204014004003c23c03c02a92a026226024124024008e080042021020001 0x3694c1a1400c0188315a821568114e8094d6a145621426093a549364412a3212600c5e7f85a7f05600c527e8466a0450043e5e83a7e036004327d82e3e82a7d0261a8227c81e6201d7b25c006507a95c7a1501a24c3694c6b04c71a4c00d5c769541b9440053c76134438283102431814151347412c741447514d749457193d149357392d731257004a6d0466b03e690326002a530264381a7281671940430181bb4070140 12 4095 5 31 10 1023 20 1048575
def cc_38_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xc6d6303085801b045706b03541a41d1058c0c405e12f01702b0258028113049804a0a4051821dc0c086002821400610204100002 0x195e00caec54554032a50614a6f8a30024f8012649712e2c09100615a2a0ab2204e7f8254841199a0840083e00c1d0060d8010652002e4101547c098820440181e00c0eb781100306800b5c00ca6c5c5140107401836828153740992c03c5701200c22114550ac020454508b926154040010b91545e00e2ec74d76246b2f33558e1a8c6c978034bb1a25c0052c806954034a400a5100528464575422b2711558c0a88065362c28a0185e00c2e80613a2a0920184200c20c100e9b206c0082e00411254078a802400a388991a2d08d001498d8024818153600992803c530120d1a2148042160801a14c36026006d7a246b51135600da93e4d399269ab323d8811d0028e4014710f2368711ac348d0014630c14d850a29bc4f612273081354d098c0812a02092d504664820b540d9fa06a9301e278090060520a4b9032346881a33c1100107900034 13 8191 6 63 11 2047 21 2097151
def cc_38_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xca06111fc4fc07e03f01f80fc07e03a15d00e804ca26013009804c02409200900421a1010027c13e01e042341000218100080001 0x9f93d9f1354501972811aba4da6a4ab3246b224500d5eb195d00d5caf15aae956ae155ac95400d52ac14eab94d0053eaa93d0053c9a93aaa136a8935a813400532a792ea692d448292c8214d01da401aa3819a3018a0816a00159e8140b81100d5c9c154949349b8189b0140063e0063d93a350063200d5e00d5a00d5600d529d94e9d14a9c9469a94200536939350052e0052d4c81d9a01999815070119784c9704094a34960289582494a400053c0783400f5e00f5a00f5600f5298b4e9834a96b469534200e5e006520064a9424693a3e0063d0053e0053d0052e9392900522005219303d3d03933035928310042d550250063891a3400c3800c20 13 8191 6 63 10 1023 20 1048575
def cc_38_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x9acc20d007cb71b0ca6429540a0501f4f0783c1a8d068341a08a40201008040200580400 0x162550019e58534b00315f05003ae5593ca92694e4b2960c51014ad8614e4eab49b22c192d02200d127e0a0075cab2a9294d2940c50c14a9ab952550019e52418a10294e55001925315ca5aa94a4f2929a18c14a28b9441527e2650c3ca106818070689022828 9 511 3 7 9 511 19 524287
def cc_38_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xa407967807807807807047006e16a26626416216206205e25a25a05a05a04e617c1601410e30e00a2005000000000000 0x3124b588256c3927618936e648b4d24200caf61056b062ac01952c10a35cc5140127d3a13ac089b0024cb0025d4d12d4f00edfc066fc02a35011bd92e002942f40b979050b6820006d42d806000a4cb5820002530666996b14c3602642c5306e0896d14ab60a35ac4face2650b03d1081a80717af88b57845600e295ccd3a9e69b7724d00524cb4914014837615aba8ab5d053ab029b7413eb989cd984cac82637204eb8826dc0130fa0926b045b78215b8106d40810a03d7081ad6c512b42a96814cb38205945327c0296215400c9e54c4d29803145014 12 4095 5 31 11 2047 21 2097151
def cc_38_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xe60d57aa81540aa0550278d3c09a14d02585281920a981480a404e127013029411ac0c046002c11408a004042000c1060000c000 0xc90006978034bb9425500d2962492aec48c00a3e0051900655b282aba314ec20a568851abc2840093e00c9e8024f00327401936d089ae804d0012640192e00c96a380a4ba042a101dcf80ce7805482023623540051c66c8d0032699a038cc81a5891432e4b80095cca89a0065508a0a99445e00e2ee70d77206b378355cc1a8806d372c68a01a5d0052c806954014a201a4d00d22806578032ba0194eca0a4806508032838813aba89b0024b8012459305d4102c9c4157240a20184d8b022a34064b80238f25c00528068130da27801b5ec81ad638d58036a58034eab9a6cc48f4014738d23500518e1c52b0c29374146ab8a0dd04db0426b0c04d710229bc0f7180738b0353d818a30064b602201924b409a5945100127985134360260cc100032b9621540049e4a44d03003063014 13 8191 6 63 11 2047 21 2097151
def cc_38_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe0fe0fa2cb8c62c22c20b66b60b41b40b407dc7c07c07c07827807804d64a14a04a04434214200fa0c10c0082004000 0x6f84f37a26001c5e00e2eee9154038a401b56dd1aa806d380369a01a5d00d2a8029240148201a3d0051c8068d4014639013de189cf004d6bc2631203ddf81cef00d59a06200b5cdc12e003173706b800a4a00d236e08e4034620193dcb89ad88553748bc01c5d00daf006d740369dba34900da1006d07724bc01a5ddb92e002964034aa01a52005288029400147200a31db0aee10566f02abb515100ca6e58517680baff0597982aecc14760079af03000daf006d68036ac01b52005a7002d34034bc00a52005250029275448c00a41d511b0028d66227bb1139d709acd44c56607bad039d601aae00c4014980195cd40aa4a44d16848801c5e00e2d007158038a400b4e005a6802968034adaa24e00526ea88f80147200a3200518ea4536742932d145d38a08024b65024ba604d5e824abc1174a082c2029004108064e32a2a80093c00ca6e545140125c01922 12 4095 5 31 11 2047 21 2097151
def cc_38_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x88820 0xe13ce0b0 4 15 2 3 6 63 16 65535
def cur_38 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_38_14 (Nat.sub p 448)) (cc_38_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_38_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_38_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_38_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_38_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_38_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_38_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_38_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_38_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_38_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_38_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_38_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_38_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_38_0 p) (Nat.blt p 32)
def f_38 : Nat → Nat × Nat := unpackForestF 0xde139e083ce0830de135de039de93cde930de03500b4bd9b49d9a5edc239d9a5cd995dd9951d985dd985100b47d6139d783cd7830d6135d6039d603500a3fd2a3ed294dd4154d2941d284dd284100a37cf14ecf146cf135cf134cf019cf0150094bc935dcca34cc838cc834c9351cba5cc9345ca934c9149c905dc905100947c5b5ac7a5cc5b56c5a35c5839c58350093fbf25abf256bf24ebf24dc2934bf15abf156bf146bf136bf12ebf019bf0150093bb545abca5cbc85cbc850b5456b524db515ab5156b513eb5139b504eb504db504cb5042b5041b594ab5946b593eb504000937b394cb38409ea46b294c9ea459e95daf954af934af818af8149e95a9e9569e955ad830ad1369e9549e94e9e94dab1549e93d9e936a915ca91549e9359e9349e92ea71549e92da495ca4954a493ca49349e81a9e8199e818a105ca1054a103ca10349e8169e8159f13d9f1359e814009339994e9994a999469b1549b0189b0149994299819998150092b92b4e92b4a9704c9704092b46958289582492b4294a4092a46929299283d928310092791a348f84e8f8468f82e8f8260084b8ab5d8ab518aa5e8aa5c8a95d8a9518ba4c8a9458a8490084789a348435a843568423a8423684235842348414d858408414584139841350083f7c95a82a5c7c95681a347c94e7c94d800347c85a7c8567c8467c8367c82e7c8267c81e0083b6a45a7a25c7a15c7a1506a4566a24d6a14e6a14d6a14c6a14276154761346a1417294d72945741447292d72925728166a140719406a13d6a135701406a05a6d2506d15c6da406d94c6d0306a0566b1246b9246b0406a03e6a03900837689406884c621466784c621456205a6625c620566204e6204d620366202e620266201e6201d008335b3465b14a601405b1465b04e5b04a5b0465c8545c82c5c8245b0425b02e5b0260082b5a2345234e5234a5814c5814052346523425213d5615452131521255204a5323053a3053040520465202900827511344815a481564814e4814a481464d9544d934481424813a481364805a4b25c480564a2344804e480424803a480360081f3ba5a3ba563ba4e45254451243ba423b94a431404313c3b9463b92e3b92d3b85a40a5c3b8563fa343b84e3b84a3b8463b8423b83a3b8363b8263b81e0081b2fa5a3935c393503925c2fa56382342fa4e2fa4a3614c3604c2fa462fa422fa3a33b4833b402fa363282c2f84a31140310402f8462f81e2f819008170125a012560124e2d254012420115a2aa5c2b13c2a94401156282342814c2883c280340114e01142269240113a011362502c011262402c011250105d210542104c21044210340105a0105601055010540104e1d85c1d8540104d0104c1b0541b0441b0340104a191401904019030010461785c17854010450e94a0e9460e93e151440e9320e84a1294c1302c128340e846119240e83e0e832100140e82a0e8260e816010440c0540c04c0c0340c01c010420a0540a04c0a0440103d078540784c07844078340103a010360485c048540484c0484401035010340102e0102d0101e018440101d008130001f 9 11
set_option maxHeartbeats 0 in
theorem rc_38 : dagCheckRootsV4 m_38 g_38 ep_38 452 bds_38 (dagTraceF m_38 s_38 7 f_38) (cur_38 0) s_38 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_0 : treeBlockF 0 32 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 452 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_1 : treeBlockF 32 64 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 452 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_2 : treeBlockF 64 96 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 452 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_3 : treeBlockF 96 128 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 452 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_4 : treeBlockF 128 160 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 452 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_5 : treeBlockF 160 192 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 452 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_6 : treeBlockF 192 224 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 452 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_7 : treeBlockF 224 256 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 452 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_8 : treeBlockF 256 288 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 452 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_9 : treeBlockF 288 320 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 452 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_10 : treeBlockF 320 352 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 452 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_11 : treeBlockF 352 384 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 452 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_12 : treeBlockF 384 416 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 452 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_13 : treeBlockF 416 448 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 452 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_14 : treeBlockF 448 452 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 452 (dagTraceF m_38 s_38 7 f_38) cur_38) = true := by decide +kernel
theorem nj_38_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 452 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_38_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_38_1 h1 h2)
theorem nj_38_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 452 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_1 (fun _ h1 h2 => treeBlockF_at nb_38_2 h1 h2)
theorem nj_38_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 452 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_2 (fun _ h1 h2 => treeBlockF_at nb_38_3 h1 h2)
theorem nj_38_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 452 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_3 (fun _ h1 h2 => treeBlockF_at nb_38_4 h1 h2)
theorem nj_38_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 452 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_4 (fun _ h1 h2 => treeBlockF_at nb_38_5 h1 h2)
theorem nj_38_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 452 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_5 (fun _ h1 h2 => treeBlockF_at nb_38_6 h1 h2)
theorem nj_38_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 452 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_6 (fun _ h1 h2 => treeBlockF_at nb_38_7 h1 h2)
theorem nj_38_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 452 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_7 (fun _ h1 h2 => treeBlockF_at nb_38_8 h1 h2)
theorem nj_38_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 452 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_8 (fun _ h1 h2 => treeBlockF_at nb_38_9 h1 h2)
theorem nj_38_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 452 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_9 (fun _ h1 h2 => treeBlockF_at nb_38_10 h1 h2)
theorem nj_38_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 452 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_10 (fun _ h1 h2 => treeBlockF_at nb_38_11 h1 h2)
theorem nj_38_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 452 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_11 (fun _ h1 h2 => treeBlockF_at nb_38_12 h1 h2)
theorem nj_38_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 452 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_12 (fun _ h1 h2 => treeBlockF_at nb_38_13 h1 h2)
theorem nj_38_14 : ∀ i, 0 ≤ i → i < 452 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 452 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := block_join nj_38_13 (fun _ h1 h2 => treeBlockF_at nb_38_14 h1 h2)
theorem nc_38 : ∀ i, 0 ≤ i → i < 452 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 452 (dagTraceF m_38 s_38 7 f_38) cur_38) i = true := nj_38_14
theorem lb_38 : LowerBin m_38 s_38 g_38 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_38 kn_38 sub_38 gl_38 rc_38 nc_38

def m_39 : Nat := 0xaaaa5555aaaa5555
def s_39 : List Nat := [0x555500005555, 0x2222111122221111, 0xa0a05050a0a0505, 0xaa005500aa0055, 0xaaaa5555]
def g_39 : Nat := 0x2155500025555
def ep_39 : Nat := 0x400000000000000000000002004000020000000204000002000000021000000200000000000000000000
theorem epk_39 : ep_39 = edgePack 0xaaaa5555aaaa5555 g_39 := by decide +kernel
def bds_39 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_39 : KnownBin bds_39 := by intro b hb; simp [bds_39] at hb
theorem sub_39 : ∀ b ∈ bds_39, 0xaaaa5555aaaa5555 &&& b.1 = b.1 := by intro b hb; simp [bds_39] at hb
theorem gl_39 : ∀ b ∈ bds_39, canon b.1 g_39 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_39] at hb
def cc_39_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xac25602b014c3a605302981403a0050028013049804c0260124392049024811838c046023011808c0421210108084031440e0001 0xe03c0a0340882c040240e0440c834038240d0440c8340c0240a84c0a0440802c030240884408034060240704406834060240484c040440383c030341204d1004a0f8460f0450e8440d83d0b83a0b03609835090340782d0582a0502602825020240181e0101d9d34f9ab4b9a34797b439524f92a4b922478fa438d23f8aa3b8a23787a338514f8494b811477d9437b13f7a93b77137739337112f7092b6d127699236904f6684b5f84a5f04754846538435303f5083b4883a480373c0363a8333a02f3782b2e82a2e027208261e8231e01f1781e1681b1601712813008120001f 13 8191 6 63 10 1023 20 1048575
def cc_39_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x88a118060080200789e0781e0709c0701c0689283cce1344d0340d0340d0340670cc300c03000c00 0x80111f8347c070102074931c94c6cd21a93c649218a3876129c0466e0e9a036660a980265c078101d46110c83418091701c060b0112c5617150545213140444e0f1303446110a834120911844440d10824 10 1023 4 15 10 1023 18 262143
def cc_39_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc423e88620809f17c1d2705c0701a268191641905c97058560581425014044d104411038c0e00000 0x3704dd812b5846d41174844ce0f7283ac80db0835c00d2f82692096f01e1604a4828b64d2a124a44c2c1449e4926920aa8e2a138a4912824c9e4a26a3496132503c901123834180922240868c06120b492aca46ae8eab236a653a89429c4fa6132924b9f12d660a630218a0761015 10 1023 4 15 10 1023 18 262143
def cc_39_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc2c3b02c0b02936f9b0649815c561581515410534cd028ca0208802005314023080200800200000 0xfe110641a3f0247b680328c1e8984734a8d68d1493a212142a3e7647b064f5589ac0929802426e0e5f418be02d7904aee1113c123b01c5f04896091281224934730b8e4151c4263804440088c60d12c12200446d068a8091a01e31034680887e0d12812330443f0689e0918c2631044 10 1023 4 15 10 1023 19 524287
def cc_39_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x8ce3084a108421078de0781e0709c0700ee344d02c8a1280a0208801c4701c052140320c01200400 0x1dc22460349f049320b254124c844860689e09258264a844a009b3c12a74234e0459b089340da141acc02d650552e09a5012c98249203c2e04a141c462348f249128c2311c45938896890e1321816422443f46904530fc9e26a34 10 1023 4 15 10 1023 19 524287
def cc_39_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xb86e0b82c2b02a2a82829c67094a508ca21882207cdf07c1f070cee308b128491240812003500c00 0x176122f41e5e02c77689744d1dd265c1288968880d12d51a2014cb3278a49108c2258034af04846d02b12055940bb69d50d36e526c6a45b74736c8c6d0a6ac945b2273624c4ec24d7041ad07b540d6301a2a024a8039340d21c1a43034852894a172902a5183ca2068ee1121c1a4b024 10 1023 4 15 10 1023 19 524287
def cc_39_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc2e1b82d199e609826098260982067c5e1781d17418560153541324c13040d0040100388e03800e 0x860d0301270358df6a1bcd2375a06e03cdb0608409364ae6c154d7299ac513540c6a014cc0897a112f0225d954d1099a01133c1e67034bd089180d310126382cc3049781131c1a2a024c4079860d330235d845cb07b3c0eb281b64835c80698c0b5b01562826c204b82093000f10012 10 1023 4 15 10 1023 19 524287
def cc_39_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x944a250fe7c3e1d4e869b0980b95c2c560a93b9c0e070381c0e0462010064300d8281001 0x10114c800a23fc4f1fc268fd0187e00a3e8111f20487c0447c01c3dc0d06e038170103d8221e80d032068f445879a283c8931e2480f004c778201e40d1da2b8ec1547589e3a84d1d2030e8014730223940d08a068e4028718120cc0701602044034 9 511 3 7 11 2047 21 2097151
def cc_39_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0d0273388ac2611018037586b95c2c5608d44220f47831948a049241048039038000000 0x28024278248f35c8eb548e0388d83427024410341f8348ca5c8c254408448b8288b02489a30328482b044268348904489b444004426034888288802487034868245685486048858441d81c100105604455844118448435c83b508325c82a508205c8185055044 9 511 3 7 10 1023 20 1048575
def cc_39_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xbcde2e370a6d0681399c455f6f1783a5d0c55cae162b046a0500793c1547631180a45005 0x4581a2300d27c4913d2449e0244ec11114068b80443b8224e48e270468b70549b81c4d80d2666809e0584682a22411264049334545b02a22011262071300342a8121500925c6912d344960244ac110a6048b3044200224a493250488b205493814498092464806c0582c82a14811244069233545882a1440d24205120024 9 511 3 7 11 2047 21 2097151
def cur_39 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_39_9 (Nat.sub p 288)) (cc_39_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_39_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_39_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_39_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_39_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_39_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_39_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_39_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_39_0 p) (Nat.blt p 32)
def f_39 : Nat → Nat × Nat := unpackForestF 0x9da489da449d8489d84400b4f9b2389b2349b0389b03400b4b00b479845499024980389803400b4395b4895b44958489584400a4f9324c93244930289302400a4b00a479035491034900289002400a438db5c8db548d8388d83400a3f8b25c8b2548b0288b02400a3b00a378834489044880288802400a33868348682485848858440094f0094b81b5c81b5081a5c81a508185c81850009477e14c7e1447e13c7e1347e0187e014009437c8447c8247b8387b8340093f0093b77c5877c5077a4c77a407784c77840009377415c741547413c74134740187401400933728447283471828718240092f0092b6db586db506db486db406d83c6d830009276a15c6a1546a14c6a1446a0186a014009230084f6704c670446703c670340084b600466003d600366003560034638346002d600266183c6183460025600246001e0084a008475e03c5e02c5534e5d1345524d5c12855239552315aa345514d5993c55139551315783457824550415503d55a405594055035008465401c008430083f5105c510545103c510340083b4904d4f8244904a490464904549044490364c8444902d490264a84c4a84449025490244901e0083a00837479243cb4a3cb4645a38459383ca4e44b443ca424304c4302c3ca3e422443c93d4114c3c9293c9213f0443f0243c8313c82d3d3403d1303c825008363b8443b01c008330082f3805c380543804c380440082b2f04d368342f04a2f0462f0452f044340442f03d330442f03a2f0363104c310442f0352f0342f0262f01e0082a008272d9342124a212462c1442123a212362a2382a1382114e292442114227a4c279282113e26a34211322504c2503c2112e2384423834210212101d21a4021a3021015008261f8441f8341f01c008230081f1804a1ca4c1c94c180461803a1ab481a93c180361802a18a4818a38180260081e1701c0081b008171305c130541304c130441303c13034008130104d1084410834108240104a0104601045010440e0440103d0c0440c0340c0240103a010360a04c0a044010350103408044080340102d0604406034060240102a010260304c030440303c0303401025010240101e0101d008120001f 9 11
set_option maxHeartbeats 0 in
theorem rc_39 : dagCheckRootsV4 m_39 g_39 ep_39 319 bds_39 (dagTraceF m_39 s_39 6 f_39) (cur_39 0) s_39 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_0 : treeBlockF 0 32 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 319 (dagTraceF m_39 s_39 6 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_1 : treeBlockF 32 64 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 319 (dagTraceF m_39 s_39 6 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_2 : treeBlockF 64 96 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 319 (dagTraceF m_39 s_39 6 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_3 : treeBlockF 96 128 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 319 (dagTraceF m_39 s_39 6 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_4 : treeBlockF 128 160 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 319 (dagTraceF m_39 s_39 6 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_5 : treeBlockF 160 192 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 319 (dagTraceF m_39 s_39 6 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_6 : treeBlockF 192 224 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 319 (dagTraceF m_39 s_39 6 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_7 : treeBlockF 224 256 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 319 (dagTraceF m_39 s_39 6 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_8 : treeBlockF 256 288 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 319 (dagTraceF m_39 s_39 6 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_9 : treeBlockF 288 319 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 319 (dagTraceF m_39 s_39 6 f_39) cur_39) = true := by decide +kernel
theorem nj_39_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 319 (dagTraceF m_39 s_39 6 f_39) cur_39) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_39_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_39_1 h1 h2)
theorem nj_39_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 319 (dagTraceF m_39 s_39 6 f_39) cur_39) i = true := block_join nj_39_1 (fun _ h1 h2 => treeBlockF_at nb_39_2 h1 h2)
theorem nj_39_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 319 (dagTraceF m_39 s_39 6 f_39) cur_39) i = true := block_join nj_39_2 (fun _ h1 h2 => treeBlockF_at nb_39_3 h1 h2)
theorem nj_39_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 319 (dagTraceF m_39 s_39 6 f_39) cur_39) i = true := block_join nj_39_3 (fun _ h1 h2 => treeBlockF_at nb_39_4 h1 h2)
theorem nj_39_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 319 (dagTraceF m_39 s_39 6 f_39) cur_39) i = true := block_join nj_39_4 (fun _ h1 h2 => treeBlockF_at nb_39_5 h1 h2)
theorem nj_39_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 319 (dagTraceF m_39 s_39 6 f_39) cur_39) i = true := block_join nj_39_5 (fun _ h1 h2 => treeBlockF_at nb_39_6 h1 h2)
theorem nj_39_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 319 (dagTraceF m_39 s_39 6 f_39) cur_39) i = true := block_join nj_39_6 (fun _ h1 h2 => treeBlockF_at nb_39_7 h1 h2)
theorem nj_39_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 319 (dagTraceF m_39 s_39 6 f_39) cur_39) i = true := block_join nj_39_7 (fun _ h1 h2 => treeBlockF_at nb_39_8 h1 h2)
theorem nj_39_9 : ∀ i, 0 ≤ i → i < 319 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 319 (dagTraceF m_39 s_39 6 f_39) cur_39) i = true := block_join nj_39_8 (fun _ h1 h2 => treeBlockF_at nb_39_9 h1 h2)
theorem nc_39 : ∀ i, 0 ≤ i → i < 319 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 319 (dagTraceF m_39 s_39 6 f_39) cur_39) i = true := nj_39_9
theorem lb_39 : LowerBin m_39 s_39 g_39 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_39 kn_39 sub_39 gl_39 rc_39 nc_39

def m_40 : Nat := 0x5555aaaa5555aaaa
def s_40 : List Nat := [0xaaaa0000aaaa, 0x1111222211112222, 0x5050a0a05050a0a, 0x5500aa005500aa, 0x5555aaaa]
def g_40 : Nat := 0x1115000a151500aa
def ep_40 : Nat := 0x40000a000000000000000000004000a000000aa0004000a0404000011100000101000000000000000000000
theorem epk_40 : ep_40 = edgePack 0x5555aaaa5555aaaa g_40 := by decide +kernel
def bds_40 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_40 : KnownBin bds_40 := by intro b hb; simp [bds_40] at hb
theorem sub_40 : ∀ b ∈ bds_40, 0x5555aaaa5555aaaa &&& b.1 = b.1 := by intro b hb; simp [bds_40] at hb
theorem gl_40 : ∀ b ∈ bds_40, canon b.1 g_40 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_40] at hb
def cc_40_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xf40ec2ec0ec0ec0ec0e42e40e40dc2dc0dc0dc0dc0d42d40d40d40cc2cc0cc0cc0c03c00c00c00c00c00c00ac506a001 0xf84c3c110d24c32900b85c2c150934822d00715c1a5505a5c140f048340c970285c08150184c041138b4fe0d2f7b47d8d0f3a4fcc92f2a47c890f1a3fc48eefa37b08ce894f90536314b8a51e19458250e013f7a4edc137664cd812f524ad41274a48d204f4612d00473a10ce03f360ecc0372a0cca02f260ac80271e08c601f1006c38170204c001f 12 4095 6 63 10 1023 18 262143
def cc_40_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0a2a0a0a0a08480808080646060525050505050502620202012101010100200 0x3f2b9f154f12676903a099c840dcae6c5535031a014c81462092f2b97154b4a658512b03150149cae4c55222b90950 8 255 3 7 10 1023 17 131071
def cc_40_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x802008020080200699a0681a0681a0681374c1124411040500400f116850104310c0120400100000 0xbc972ea54b84a2d924b40a2c824aed22b344aa922a244885529848a41126a34940d26a34948d2834a9ed1a724a9891a21468e516584a9211858190c046395488532214e84536115c 10 1023 4 15 10 1023 18 262143
def cc_40_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x102040810193060c181420408102040802 0xdc0e36834d6d235344d21234044c21330040 7 127 3 7 10 1023 18 262143
def cur_40 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (cc_40_3 (Nat.sub p 96)) (cc_40_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_40_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_40_0 p) (Nat.blt p 32)
def f_40 : Nat → Nat × Nat := unpackForestF 0xe9e074b03a3ed0e368680743d1a468d134091a04403278192c0c8e0643031f818ef00998040031bd9972cca96528b292590a2c8480633a5a452d1294914a44a424521100a9f274a93a34992a6c69264692254a8d2488c054d8eaa0152c0a8f114e02a2c25700a86053f7cae3e5500a76e64c732039131c880053768ae34551a030d0140299b10a18848052f54ae2a5515298a944540c2a0500a5605274cae265500a46044f0225a15710aa004473c261e1100886043f021d99930cc8004372c2e161500866042f021591d208e80042702118d5706aa8041f132e090f04868041b020b8297010b808540426021100826001f 7 10
set_option maxHeartbeats 0 in
theorem rc_40 : dagCheckRootsV4 m_40 g_40 ep_40 114 bds_40 (dagTraceF m_40 s_40 6 f_40) (cur_40 0) s_40 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_0 : treeBlockF 0 32 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 114 (dagTraceF m_40 s_40 6 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_1 : treeBlockF 32 64 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 114 (dagTraceF m_40 s_40 6 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_2 : treeBlockF 64 96 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 114 (dagTraceF m_40 s_40 6 f_40) cur_40) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40_3 : treeBlockF 96 114 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 114 (dagTraceF m_40 s_40 6 f_40) cur_40) = true := by decide +kernel
theorem nj_40_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 114 (dagTraceF m_40 s_40 6 f_40) cur_40) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_40_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_40_1 h1 h2)
theorem nj_40_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 114 (dagTraceF m_40 s_40 6 f_40) cur_40) i = true := block_join nj_40_1 (fun _ h1 h2 => treeBlockF_at nb_40_2 h1 h2)
theorem nj_40_3 : ∀ i, 0 ≤ i → i < 114 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 114 (dagTraceF m_40 s_40 6 f_40) cur_40) i = true := block_join nj_40_2 (fun _ h1 h2 => treeBlockF_at nb_40_3 h1 h2)
theorem nc_40 : ∀ i, 0 ≤ i → i < 114 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 114 (dagTraceF m_40 s_40 6 f_40) cur_40) i = true := nj_40_3
theorem lb_40 : LowerBin m_40 s_40 g_40 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_40 kn_40 sub_40 gl_40 rc_40 nc_40

def m_41 : Nat := 0xff00ff00ff00ff0
def s_41 : List Nat := [0x550055005500550, 0x330033003300330, 0xf000f000f000f0, 0xff000000ff0, 0xff00ff0]
def g_41 : Nat := 0x1100550051005f0
def ep_41 : Nat := 0x40000a000000440000000e00000000000000000000000000000000001100000001000000110055005100500
theorem epk_41 : ep_41 = edgePack 0xff00ff00ff00ff0 g_41 := by decide +kernel
def bds_41 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_41 : KnownBin bds_41 := by intro b hb; simp [bds_41] at hb
theorem sub_41 : ∀ b ∈ bds_41, 0xff00ff00ff00ff0 &&& b.1 = b.1 := by intro b hb; simp [bds_41] at hb
theorem gl_41 : ∀ b ∈ bds_41, canon b.1 g_41 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_41] at hb
def cc_41_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa20d102881440a2051028813c286643021810c08604205e8af017803b05c84e407203901c02d43680b401982cc06602f100dc001 0x7c1a0c9341824848d3889a110a3d2046a3c53874a10e13a1b26c1a4a820930d01e1703a1205054a60a14413278244d0441c071200e4681e91034980482c0b470148c0201802928054680c910109c0184c0208990d3f19a76234bc368f78d0eb1a155a4fa74974091e7521cc23f974772c8de5519ca14f912971451e0ca1bf13f7627ae84edcc9bb413566266c24bd7095ad92757246a813d4025a484748086860fd081d9f8373e0667a0bce015938292604e4a08c58108801f0c0360e05c04098001f 13 8191 6 63 10 1023 19 524287
def cc_41_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x902318c22188211715c0701c0689a0645816018058960509404c5214804e0c421080200441000400 0xa11e320818040b930f02676113a059c824d91a6a0d330682920bca03e132b058c81cac1a30073769da342c91ee28d70295714644970848ad07b6035a816d2096803cb81d691e2e4e234687128 10 1023 4 15 10 1023 17 131071
def cc_41_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xf8f8dcd8d8d8d8c3c0c0aba8a1a08b8888888888814f41404040402419181803 0x3014cbe512f018ba052d244b2532c144ac922aa443c0829934604e2904ca211178289ed7273509a97262509657251505c0a0e9308e8e232348a4e22134384c20a4c80900d820 8 255 3 7 10 1023 18 262143
def cc_41_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xa5690a066298251942416a9a064581601715c1705c17050d40501221b06014441100310c00300000 0x2091c40a3469289000e1fc1a379346b268f00d1a89a3c1287d69cf8d09ed1d3d2366926cea4d5e41d3b8363205242085d4a23493c6f268de901b8a0368406b250d40a1c9a738b4270294d8519a49f3393d6525cb4488c414900210f0320c0459ca63201864268ca5118c1431024 10 1023 4 15 10 1023 19 524287
def cc_41_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xe8dad8d8d8d8bcb8b8b8aaa8a893908988818079474040404040401609080100 0x4f8289e049384e26c9a4d03899068e4d31f1a0382449329924511bc9a371346d26920d723da84725c8d4a0d84d2302e4585089299105121c9e431348503108051ac9a35134 8 255 3 7 10 1023 19 524287
def cc_41_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa82a08de308c212805f17c1f06d1b064990605806016227490240812006218060180601806001800 0xba45cc2238c1234c0138bf134be038bd034b6134af034b51246f134b6128b5124b1028ae0243601923011b1134af128ae024bb34eba34db923ab82367c13db713ab4136b3135b2134b003aad0363402922021aa134a924ca8244a635ca5350a415ca3150a205ca1050 10 1023 4 15 11 2047 20 1048575
def cc_41_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x24c83c444810000000 0x2e9a862b4eba69ae44f71c9a9b82924042de4d315a65db5c 7 127 3 7 10 1023 19 524287
def cur_41 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_41_6 (Nat.sub p 192)) (cc_41_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_41_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_41_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_41_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_41_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_41_0 p) (Nat.blt p 32)
def f_41 : Nat → Nat × Nat := unpackForestF 0x74fc74d4074ec5d30074b01d1ef638bd8d2f538bd4d2f438bd0d00743add3ab74dad8eab636ad4ead528b5492b536ad4d6b534b14d2b43aae4a2b824ad0d807420193ea934a8932a2440192e875ca1d42855ca1542845ca114006479e0a278240190e6538994d26438990d0063f018ec0637018cc054f9253249440152e2f5c8bd422e5c8b9422c5c8b1400547845321144844f211348406210140150dfe387f8d1fc387f0d0053f77d39df42778e9de36770e9e128770d8053d75510053b014dda74e69d09a54a6d901b5406d101a5466a4a1a828694f80535675300533625119134620a18824014bd754c5d51174185d050052b0149d62445853161440148d564855910044f534d1444c51110044b4ad712b504a9712a504a57129500111c0443448e11234444e11134010fc043b409310240010dc0433010bce44c39110e42c39090042b28d38d634350d0a342330d0a23d288d4a14a2f500a146280f4a0352b0d0a02d28094a01e010a404270108c5f4e238d05f42178f45e351f0d05d4e175085d3a174d85c1e184d06124170740421115304544114f04534110e0041f0d9103a340d4c0041b088e02230090b020300105c0a44058d009380213008440104c001f 8 10
set_option maxHeartbeats 0 in
theorem rc_41 : dagCheckRootsV4 m_41 g_41 ep_41 201 bds_41 (dagTraceF m_41 s_41 6 f_41) (cur_41 0) s_41 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_0 : treeBlockF 0 32 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 201 (dagTraceF m_41 s_41 6 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_1 : treeBlockF 32 64 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 201 (dagTraceF m_41 s_41 6 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_2 : treeBlockF 64 96 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 201 (dagTraceF m_41 s_41 6 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_3 : treeBlockF 96 128 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 201 (dagTraceF m_41 s_41 6 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_4 : treeBlockF 128 160 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 201 (dagTraceF m_41 s_41 6 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_5 : treeBlockF 160 192 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 201 (dagTraceF m_41 s_41 6 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_6 : treeBlockF 192 201 (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 201 (dagTraceF m_41 s_41 6 f_41) cur_41) = true := by decide +kernel
theorem nj_41_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 201 (dagTraceF m_41 s_41 6 f_41) cur_41) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_41_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_41_1 h1 h2)
theorem nj_41_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 201 (dagTraceF m_41 s_41 6 f_41) cur_41) i = true := block_join nj_41_1 (fun _ h1 h2 => treeBlockF_at nb_41_2 h1 h2)
theorem nj_41_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 201 (dagTraceF m_41 s_41 6 f_41) cur_41) i = true := block_join nj_41_2 (fun _ h1 h2 => treeBlockF_at nb_41_3 h1 h2)
theorem nj_41_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 201 (dagTraceF m_41 s_41 6 f_41) cur_41) i = true := block_join nj_41_3 (fun _ h1 h2 => treeBlockF_at nb_41_4 h1 h2)
theorem nj_41_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 201 (dagTraceF m_41 s_41 6 f_41) cur_41) i = true := block_join nj_41_4 (fun _ h1 h2 => treeBlockF_at nb_41_5 h1 h2)
theorem nj_41_6 : ∀ i, 0 ≤ i → i < 201 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 201 (dagTraceF m_41 s_41 6 f_41) cur_41) i = true := block_join nj_41_5 (fun _ h1 h2 => treeBlockF_at nb_41_6 h1 h2)
theorem nc_41 : ∀ i, 0 ≤ i → i < 201 → (dagCheckNodeV4 m_41 g_41 ep_41 bds_41 201 (dagTraceF m_41 s_41 6 f_41) cur_41) i = true := nj_41_6
theorem lb_41 : LowerBin m_41 s_41 g_41 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_41 kn_41 sub_41 gl_41 rc_41 nc_41

def m_42 : Nat := 0xf0ff0f00f0ff0f0
def s_42 : List Nat := [0x505505005055050, 0x303303003033030, 0xf0f00000f0f0, 0xf00f0000f00f0, 0xf0ff0f0]
def g_42 : Nat := 0x1071050050750f0
def ep_42 : Nat := 0x40040a0000000000000000000060040000200a0000000000000000001021000000200000104105005045000
theorem epk_42 : ep_42 = edgePack 0xf0ff0f00f0ff0f0 g_42 := by decide +kernel
def bds_42 : List (Nat × List Nat × Nat × Nat) := [(m_16, s_16, 5, g_16), (m_1, s_1, 4, g_1), (m_17, s_17, 5, g_17), (m_6, s_6, 4, g_6)]
theorem kn_42 : KnownBin bds_42 := by
  intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_16
  · exact lb_1
  · exact lb_17
  · exact lb_6
theorem sub_42 : ∀ b ∈ bds_42, 0xf0ff0f00f0ff0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_42 : ∀ b ∈ bds_42, canon b.1 g_42 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_42, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_42_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x91023058a0a2808a0228089062016a79a026609980660184561016c65b016c05b015c457015815601502530544251014014f04b6201b0001 0x1a4c1e2440292800924040240292800924121440194c2335a223562125e2025a1f2561d25201a4e1c24a1b24601a4203a3e03a3d0395a1a1561913e039320092d0292900925029211805e038520384a170460383a038390203603831020260382502948009440092c029201335c01b500095c029501205c01a4c1024403a340292800924040240d4580c4500094c0294003a5000a58082500293c0393c03820042500093c1535e1435a113560f35201b4e0e34a0b34601b420a25a0925603a3e03a3d0395a071560613e0093d0093c02939009350393202931029300512e039220385a030560203e0383d0202e0382903822038210281e02812ee34f01b4be934701b43e424fdb24bc4247a324301a3f9923b8a23701a330094f0294b7814a0094769146029430093f0193b00937019330092f5b12e0292b0092702923441223b04f0384b32047038430183f0383b24037018331602f0382b01027038230281f0081b00817028130001f 14 16383 6 63 11 2047 20 1048575
def cc_42_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b062c08909a60690198364099006401900620984145710c241090404100f443d00f403718d813210c022f04b8106a014104040430100001 0x56b802521e8a203c5e078bac4d340da4c334503682549361124c02453a4820e569f8ab0094d072940a52414a43e1460128a0251014a0bc12e072440e1681c2cb3056070a2cc1181c229802e070440a07814090294801288d84b1a89e040246c4b8d494005ae03c5e078bae8d740dacad355036a2e4975012c91255704a20257414ac80955052a20e529b8a33412e07244cc1781c2eb304e070920e1081c208383a4a06c0e0a818130294801288024f014982f25c5c4a00257014a803b4458470ac8d0149c00934030680ed401da20293801268060d00496029200749806d418a2f3045a5a8aca91480dad293560769c06d3541269c2491648a9c905311c81a31072b4065580ca70094d012980652404a283942032820a500049e809350325c0e4881c2d250560309c061340c1f0383903064060c4b817038220303c060481d1a03850074900a52004a21205c 14 16383 6 63 11 2047 19 524287
def cc_42_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b02281802956b55014c253014c0510944050053434d013404d0120548011c1401d0003e08f803e00f413d00cca08ac20006081800114001 0x2f13401d38074dc09380e42038f40e35055241541be4e6e93103d3c0f4b03d1c0f43d093f3a4bc891f0a43038fc0e3b038dc0e330153c054b015280547b85180543014fc053b014dc0533014bc152e014b5e04f0712da0470710c0c3f030ec0c37030ccc82f070ac28270708c041f0106c041a0105c04160104c1548b4512c25cae942a94492550052c05482935c03d42895ca01701c50901100e4c9c9123954054a00524070a26824038c00d4c90050174e05d3405490150649398e4c6304e071081c3d070d6cb4f03d2eb34703d0ea24fa692e7a479890c0e3f968ee5237038cc154f0552c154a0551e29460550c0d3f054f4153b054dc1535034cc052f014b8052d0713c1c4b0711c1c43030fc1c3b070dc0c33070bc1c2b0709c1c230507c141b0505c1413014b0152082d700f50015701550241701f5c 14 16383 6 63 10 1023 18 262143
def cc_42_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f023428d023018c0208a57ad5c04d293404c05300490d2404805200411d04041010403c1446b10043430d0034008141c107000070000000 0x7e14c02940038407c24a7b2460094a009460292e0292d03829038210381a7a0168934f01b4b8834701b438724f8624b832478024301a3f7f23b7d23701a330094700946009450193f0293d0293b0293702935019330292f7912e0292b0292702923029220384f0384b03847038430183f0383b03837018330382f0382b03827038230281f0281b02817028137324a7024601a3e01a320294a029460193d771350092e0092d7535c73250009580295001a4000c5c02c507125c01a50701406f05c038506d15c0193c6c134038186b01400b4f00b4e02b4d00a4f00a4b00a4700a4301a3f01a3b01a3701a330094f0094b009490094700943761417413f7213b6e1376a1330192f0192b01927019230084f0084e0084b0084700843008423f03f0383b37037038330182f0182b01827018231a01f0381b0701703813511445f25402928009206635c01b505515c6505c038505e1445d2540194c631440092c029240381862014 14 16383 6 63 11 2047 20 1048575
def cc_42_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xd406907481905c80467a2050828404201e8af406e33701b02d806a0b405982cc023110048003c11818c006001470a0050000a000 0x9635c912440292800924038289c024a245e01c52a135aa035601b4e01b4d8d34501b429f25e9e25a9d2569b25201a468d24501a3e01a3d7f15a019560193e4b1320092d0192900925019210184d260451c02d038299a0250382102948009440093c029309635c0095c029509505c038509134401a34029380093403838930349135001b5000a4c0094c9845e9745a944569245201b5a903568d34e01b4d8f25a8e25601a4e01a4d01a3e8d23901a3201a317d15a019560194e0094d0094c01949009458c14201941029400093d009350192e4a1228b04d038490b04503841019446d1447c13c0092c029208535c01b500095c029507b12c8405c0385001a4c82244751240382881024 13 8191 6 63 11 2047 20 1048575
def cc_42_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xb60d616b01406a004a1a4052008a1c5022810058003b15d80ec07603615b00d806c0360180cc00600300150c1a40a08404182003 0xca922912d49400d24b00515809007265ba3cb425164492bc1455824b74957491a08a5361466325c9c488029601520b7488018d298125aa4cb4488014900e145502401a99645100a9657018a902960932bd2201d28ae24808092b0a655944a6278074b2a80c54814a64954a91a0425358466205c9a08af9aedb35ac26ad80d56fd2f5f25d01c9d7a93407264da4abc48d76916e52200e42b847d6c8f600ad351566127c984c80296d992a02a52054a2c4930052500a48054847416d682a03852070a2a01353825a404807086592200e3401ea0039200aa400544 13 8191 6 63 10 1023 19 524287
def cc_42_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xf61f80fb055a0a22d1026892058e0c6063010458204101e0af007803c01e00dc56e03311980cc06602e143501800618300102002 0x5f1547313c0292c491547c13c0092c0092c02920e335ee235dd5355b6352a134a8f346e1256d525501a4e9e24ae024601a42df23eb623d8615a721566713e53132de12e0092d0092c0292900925dd12202921029202303d0a0352002d03829dc0250382101b5cd415cd2150cf05cc80508514a711466612e521229635c0195cd1150ce05cc705000b5c00a5c02c5cd425c01a50cd05cc6050d235cd13500095ccc05c0385003c5ccf25cce250cd05ccc0508403a6f0366501e50012c835cc7350c615c039501205cd545eb845dda35ed935dd835c01b5994355d735201b5101b50d625ebf25dd624ed5249c2242c0241a023a8e236d315e0095d0095c0295900955d015202951029508314a6e1466412e4f122cb05eca05dc905c0385911055c505203851038502202d09025c325cba234a5024c125c0294800944 13 8191 6 63 11 2047 20 1048575
def cc_42_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x1d82ec07117803c00a104f066072829402e71700b41580ac008383c11c08818304006 0x92c029209634c0094c02940f204c038400094401c5e01c5d01b5a01b59ed35601b51ed34601b459824df3249f12459b241a223901a318915a019560094df014a0194902948019460094500944019410093d009350192e591223104d03849ef0450384100b5c029580095458120912445713001c5e01c5ded35e01b5ded34e01b4901b4201b41ec25d9e25994255eb25101a3d902350095d0195900955019518814a019460192e56122ea05d038592d055038510183d290350094402b4cdf45ebe45d9834d01b49e834501b41e325ae2259d6256be251d6246e12458715a741560094de714a0294902948e61460094500944029416812e541221504d03849e504503841c3244c12549635c01b500095c029501205c038500094c0294001a4c9124402928009240382804024 13 8191 6 63 11 2047 20 1048575
def cur_42 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_42_7 (Nat.sub p 224)) (cc_42_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_42_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_42_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_42_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_42_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_42_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_42_0 p) (Nat.blt p 32)
def f_42 : Nat → Nat × Nat := unpackForestF 0xef493e4133bd22f794aef08a02d3fa9a77525dea4a3d417405a3f2b45e5295ca51b942280a4fdc6bdb8d77712b6e246dc47db84bb70916e025014978ad7b15aee2b5cc56a58a93b1524ea25cc52bda2d7345a862952cc4b998943302e66050c50bd8a177142e6335cc66a18c573142900a47c34b948d5b052e52355a44bd489769126d2246a448b7491a91225223eb7489488f6d1265a244a42556451290935724cae4895c49290155494ca928952062a40a52026a404b4a92a952352024014873517a69ad4d3569a4bd3496a692b4e0249a4a534094051dc5c5e8b8b52ad72542e45c56930691714a45a845b568b4b51695a2d1cc59428b09a028dde5a7bcb477949ef292e11ae4205c7948f0291204123ca4379476fc531e51bbd24a7a48cf4059e4970094a7726ad4505d5ae3513f734a0d44edbd2e379406f0b8d44ddacae359346b028d44cc04a32e24f5c496cad71942e2e24762288c40517121aea4e5d272bc4d17498ae1460125cb451115a7aba5c574a08ad1d54a222a4f45496a0d7140ae2805c4548e9a911341222a43454768a8dd189ca4014462628c13914a3009223c68a7892505ae1e2453c2ac78518f4a21e12e0109e66d74cd2e99a513328c6a970d5281992e3309c0211c962f12c5a2e4b85c940962b15a382b4684b14895ab12a4d254824a8e4942b00837176b42ed585d2f0ba5a174ac3c9105d290ba4a1748c2e5585c9f0b85e1708c020bc09af0135a126b82417009ab08244026a404d28322c064500268c04968092b04250022ac044f8089702250020ac040b804138001f 8 11
set_option maxHeartbeats 0 in
theorem rc_42 : dagCheckRootsV4 m_42 g_42 ep_42 244 bds_42 (dagTraceF m_42 s_42 7 f_42) (cur_42 0) s_42 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_0 : treeBlockF 0 32 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 244 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_1 : treeBlockF 32 64 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 244 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_2 : treeBlockF 64 96 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 244 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_3 : treeBlockF 96 128 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 244 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_4 : treeBlockF 128 160 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 244 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_5 : treeBlockF 160 192 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 244 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_6 : treeBlockF 192 224 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 244 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_42_7 : treeBlockF 224 244 (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 244 (dagTraceF m_42 s_42 7 f_42) cur_42) = true := by decide +kernel
theorem nj_42_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 244 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_42_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_42_1 h1 h2)
theorem nj_42_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 244 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_1 (fun _ h1 h2 => treeBlockF_at nb_42_2 h1 h2)
theorem nj_42_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 244 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_2 (fun _ h1 h2 => treeBlockF_at nb_42_3 h1 h2)
theorem nj_42_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 244 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_3 (fun _ h1 h2 => treeBlockF_at nb_42_4 h1 h2)
theorem nj_42_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 244 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_4 (fun _ h1 h2 => treeBlockF_at nb_42_5 h1 h2)
theorem nj_42_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 244 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_5 (fun _ h1 h2 => treeBlockF_at nb_42_6 h1 h2)
theorem nj_42_7 : ∀ i, 0 ≤ i → i < 244 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 244 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := block_join nj_42_6 (fun _ h1 h2 => treeBlockF_at nb_42_7 h1 h2)
theorem nc_42 : ∀ i, 0 ≤ i → i < 244 → (dagCheckNodeV4 m_42 g_42 ep_42 bds_42 244 (dagTraceF m_42 s_42 7 f_42) cur_42) i = true := nj_42_7
theorem lb_42 : LowerBin m_42 s_42 g_42 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_42 kn_42 sub_42 gl_42 rc_42 nc_42

def g_43 : Nat := 0x1117155f151755ff
def ep_43 : Nat := 0x40040a000000448000040e80006004a000200aa0006040a0406000011121000101200001114155015145500
theorem epk_43 : ep_43 = edgePack fullMask g_43 := by decide +kernel
def bds_43 : List (Nat × List Nat × Nat × Nat) := [(m_27, s_27, 9, g_27), (m_35, s_35, 8, g_35), (m_33, s_33, 7, g_33), (m_30, s_30, 7, g_30), (m_29, s_29, 7, g_29), (m_38, s_38, 8, g_38), (m_42, s_42, 8, g_42), (m_26, s_26, 6, g_26), (m_34, s_34, 7, g_34), (m_32, s_32, 6, g_32), (m_31, s_31, 6, g_31), (m_28, s_28, 6, g_28), (m_16, s_16, 5, g_16), (m_17, s_17, 5, g_17), (m_12, s_12, 5, g_12), (m_18, s_18, 5, g_18), (m_37, s_37, 7, g_37), (m_40, s_40, 7, g_40), (m_21, s_21, 5, g_21), (m_39, s_39, 7, g_39), (m_23, s_23, 5, g_23), (m_8, s_8, 4, g_8), (m_20, s_20, 5, g_20), (m_24, s_24, 5, g_24), (m_7, s_7, 4, g_7), (m_36, s_36, 8, g_36), (m_9, s_9, 5, g_9), (m_11, s_11, 5, g_11), (m_6, s_6, 4, g_6), (m_14, s_14, 5, g_14), (m_0, s_0, 4, g_0), (m_2, s_2, 4, g_2), (m_41, s_41, 7, g_41)]
theorem kn_43 : KnownBin bds_43 := by
  intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_27
  · exact lb_35
  · exact lb_33
  · exact lb_30
  · exact lb_29
  · exact lb_38
  · exact lb_42
  · exact lb_26
  · exact lb_34
  · exact lb_32
  · exact lb_31
  · exact lb_28
  · exact lb_16
  · exact lb_17
  · exact lb_12
  · exact lb_18
  · exact lb_37
  · exact lb_40
  · exact lb_21
  · exact lb_39
  · exact lb_23
  · exact lb_8
  · exact lb_20
  · exact lb_24
  · exact lb_7
  · exact lb_36
  · exact lb_9
  · exact lb_11
  · exact lb_6
  · exact lb_14
  · exact lb_0
  · exact lb_2
  · exact lb_41
theorem sub_43 : ∀ b ∈ bds_43, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_43 : ∀ b ∈ bds_43, canon b.1 g_43 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_43, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_43_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xdce1b4ecad2827234ebf336d8c8b5222adceaa622a588a9406a500a802a6aeb8c3d22498892021f8a87c061a8977be1a4f45b9b54d424b108f6eb2fdbc88ed149b41ee7002f00001 0xa93c00a4e01793400a4c0018380220d00dd7e0135f404d750135c800d6a0035980dc760131d400c6e0031a800c6600318804c5e01317403b4d078d2403b45012d0402a4d00a92402a4500a9040f97e00a5e80797600a5c80096e0025a8009660025880495e00a5680495600a5480494e00a5340494c00a5280294900a5200494600a5141794400a5080294100a5000e93e00a4e80393600a4c80192e0064b40887e0061c80086a0021980485e0061480184d0061280184900612004846006114088440061040183a0220d80182a0060a402826006084028160060540a94c00e5100a93c00a4e01793400a4c0088440060e0088340135f404d7a0375d804d750371f804c7d0031b800c6a00319800c6201317804c5d036d6404b5100ed341c34900ed1404b4100a93402a4a00a92402a4801291802a4505e91002a410585f80297a01e5d8029720025b80096a002598009620125780295a012558029520125380294d0125300294a00a524029480125180294505e5100294200a5040294003a4f80293a00e4d8029320064b80192d0221f8018720021a800866012178018520121380184d0121300184900611401842006104018400060e8088360060a80182900a0980182100a0580181503f1f803c7d00f1d405c720031a800c6600edd803b75002db800b6a002d9800b62012d780db5a036d5804b52016d3805b4d00a8f402a3900a8d402a3103e5f80297a01e5d8029720025b80096a002598009620125780295a0345580295202a5380294a00e5180294201e4f80293d01e4f00293a00a4e40293803e4d80293505e4d00293200a4c4029300064b80192d0221f8018720021a800866022178018520061340184a00e118018450221100183d0060e8018390060e0088360060d4088340060c40182a0060a4028260060840281600605403c7d0171e805c7600f1d403b7e00edf400b6e002da800b66002d8804b5e016d680db56012d480fb4e016d3402a3d00a8e402a3500a8c41517e00a5e80797600a5c80096e0025a8009660025880495e00a5680b15600a5480a94e00a5280394600a5080593e00a4f40593c00a4e80293900a4e00593600a4d41793400a4c80293100a4c00192e0064b40887e0061c80086a0021980885e0061480184a00e1180183d0060e8018390060e0058360060d4088340060c40182a0060a402826006084028160060541417c03a5d01796c00a5a00e96400a5800886c0061800dd7e0135c800d6a00359803c5d01316804c5600f1541837e012de80fb76012dc800b6e002da800b66002d8803b5e00ed740db4e012d3402a4900a90402a3d00a8e402a3500a8c41217e00a5e80e97600a5c80096e0025a8009660025880495e00a5680495600a5480a94e00a5280394600a5080493e00a4f40493c00a4e80293900a4e00493600a4d41793400a4c80293100a4c00192e0064b40887e0061c80086a0021980485e0061480184a00e1180183d0060e8018390060e0048360060d4088340060c40182a0060a4028260060840281600605404c6802f1900bb6c00ada002b6400ad800293805e4d005b6800ed9003a6c00a9a002a6400a9800182802209002d64016da003b640509f00fa7405e9b004a6804c99004a600060a00882400b5bc02d6e00b5b400c6f0031ac00c6700318c00c5f00317400c5b00316400c5700315400c530031440db6f03edac0db67058d8c0db5f02ed7417b5b012d640db5702ed5417b53012d4400b4f002d2c00b47002d0c12a6f03e9ac0fa6705498c12a5f00e97417a5b01696412a5700e95417a5301694400a4f00292c00a4700290c12a3f0368ec0da370488cc0196f00a5ac0296900a59c0296300a5840195f0065740195b0065640295700a554019530065440094f00252c0094700250c0293f00a4ec0293700a4cc0292f00a4ac0292700a48c0186f0061b40186b00619c0186500618c0185f0061740185b00616401857006154018530061440084f00212c0084700210c0183f0060ec018370060cc0182f0060ac0182700608c0081f00606c0181700604c02d6f00b5b802d6d0031bc00c6d0031ac00c6900319c00c6500318c00c6100317c00c5b00315c00c5301edbc0bb6d01edac04b6901ed9c07b6501ed8c04b6101ed7c07b5b01ed5c07b53002d3c00b4b002d1c00b4301e9bc03a6d01e9ac07a6901e99c03a6501e98c0aa6101e97c07a5b01e95c07a5300293c00a4b00291c00a4303a8fc0da3b0368dc0ea3300a5bc0296d0065ac0196900659c0196500658c0196100a57c0295b00a5640195700a54c0295100253c0094b00251c0094300a4fc0293b00a4dc0293300a4bc0292b00a49c029230061bc0786e0061b40886c0061ac0186900619c0186500618c018620061840185f01e1780185d00616c01857006154018530061480084f00212c0084a00211c0084600210c0183f0060ec018370060cc0182f0060ac0182a00609c0882600608c0081f00606c0181700604c0bc6d02f1940bb6e02edb400b5e002d6800b56002d4804b4e00ad2802b4600ad0803a3d0168e403a350168c40293d00a4e40293500a4c40183d0060e4018350060c403b5c02ad400e25c01e9600ba5401e9400685c0220d0018280220900883c03097005a5802e95005a500129300ba4401a1700182802209000d6f0035ac00d6700358c0bc6f02f1b80bc6b01f1a80bc6701f1980bc6303d18800c5f00317800c5b00316800c5700315800c530031480bb6f012dac0bb67012d8c00b5f002d6c00b57002d4c02b4f00ad3802b4d04a9bc0d26b04a99c0b26300297c00a5b00295c00a5302e93c03a4d02e92c0aa4902e91c03a4502e90c0aa410128fc0ba3b02e8dc04a3300a5bc0296b00a59c0296300257c0095b00255c0095300a53c0294d00652c0194900651c0194500650c0194100a4fc0293b00a4e40193700a4cc0293100a4bc0292b00a49c029230061bc0886e0061ac0186700618c0186200217c0085b002168008570021580085300613c0884e0061340684c00612c0184900611c0184500610c018420061040183f0120f80183d0060ec018370060d4018330060c80182f0060ac0182a00609c0882600608c0081f00606c0181a00605c0281600604c00d6f0035ac00d6700358c0dc6f03b1ac0dc6703b18c00c5f00316c00c5700314c03b6f02adac03b6702ad8c00b5f002d6c00b57002d4c03b4f02ad2c03b4702ad0c0aa6f0169b80aa6b01e9a80aa6701e9980aa6301698800a5f00297800a5b00296800a5700295800a530029480aa4f0129380aa4b02a9280aa4702e9180aa4301290802a3f00a8f802a3d00a5bc0296b00a59c0296300257c0095b00255c0095300a53c0294b00a51c029430064fc0293b00a4e40293700a4cc029310064bc0192d0064ac0192900a49c0292500648c019210061bc0886e0061ac0186700618c0186200217c0085b002168008570021580085300613c0184b00611c018430060fc0183d0060ec0183a0060dc038360060d4018330060bc0182d0060ac0182a0060a40182702209801825022090018230060840081f00606c0181700604c00d6f0035ac00d6700358c0dc6f0751ac0dc6706d18c00c5f00316c00c5700314c12b6f068dac12b67064d8c00b5f002d6c00b57002d4c12b4f036d2c0db4705cd0c02a6f00a9ac02a6700a98c00a5f00296c00a5700294c02a4f00a92c02a4700a90c02a3f00a8ec02a3700a8cc0296f0445b80296b00a5a8029670405980296300a5880095f0025780095b00256800957002558009530025480294f0125380294b00a528029470285180294300a5080293f0244f80293b00a4e80293700e4d80293300a4c80192f0064b80192d0061bc0886e0061ac0186700618c0186200217c0085b002168008570021580085300613c0884e00612c0184700610c018420060fc0183b0060e8018370220d8018330060ac0182a0060a40182700a098018230060840181700a0580181503f1f803c7d00f1d405c720031a800c6600edd803b75002db800b6a002d9800b62012d780db5a036d5804b52016d3805b4d0229f807a7a01e9d80fa720029b800a6a00299800a6201297815a5a01a95804a5202293803a4a00e9180aa4201e8f808a3d01e8f00fa3a0228e415a380228d808a350228d007a320228c407a300264f4029390264d4029310064b80192d00616808856006134018450060f4018390060d40183100a0b80182d00a078018190060480181100f1f405c7a0171d803c7500edf803b7d002db800b6a002d9800b62012d7805b5a036d5804b5203ed3805b4d0229f807a7a01e9d815a720029b800a6a00299800a6201297815a5a01a95804a5202293803a4a00e9180aa420168f805a3d0168f005a3a0228e415a380168d808a350228d005a320168c405a300164f4029390264d4029310064b80192d006168088560060f40183a0060e4018380160d8018350220d00183100a0b80182d00a07801819006048018110035bc00d6b00359c00d6301f1bc07c6b01f19c07c6300317c00c5b00315c00c5301edbc07b6b01ed9c07b63002d7c00b5b002d5c00b53032d3c0eb4b03ad1c0cb4301e9bc09a6d0069ac07a6701e99402a6300297c00a5b00295c00a5302693c02a4b02691c02a430268fc02a3b0268dc02a3301e59c0796601e5940095f0025780095b00256800957002558009530025480794f0125380794b01e5280794702e518079430125080793f02a4f80793b00e4e80793700e4d80793301e4c80292f00a4b80192b0064a801927006498019230064880186f0061b40186b00619c0186500618c0085f00216c0085700214c0184f00612c0184700610c0183f0060ec018370060cc0182f0060ac0082700608c0181f0060740181b006064018170060540181300604400d6f0035ac00d6700358c1cc6f0331ac0fc6703318c00c5f00316c00c5700314c12b6f03edac0fb67056d8c00b5f002d6c00b57002d4c0cb4f056d2c12b47032d0c09a6f0269b402a6b02699c09a6500698c00a5f00296c00a5700294c09a4f00a92c09a4700a90c09a3f00a8ec09a3700a8cc0896f0225b80896d00257c0095e00256c0095a00255c0095600254c0095203253c0494e05652c0b94a05651c0b94603250c049420564fc0593e04a4ec0393a04a4dc039360564cc0593200a4bc0292e0064ac0192a00649c0192600648c019220061bc0186d0061ac018670061940186300217c0085b00215c0085300613c0184b00612801847022118018430060fc0183b0060dc018330060bc0282e0060ac0082700608c0182200607c0181d00606c0181900605c0181500604c018110035bc00d6b00359c00d6302f1bc04c6b02f19c04c6300317c00c5b00315c00c5304adbc15b6b04ad9c15b63002d7c00b5b002d5c00b53012d3c0bb4b02ed240bb47012d0c0cb410269bc02a6b02699c02a6300297c00a5b00295c00a5301293c06a4d00692c06a4701a91402a430268fc02a3b0268dc02a3302e5bc0c96e02e5ac0796a02e59c0796602e58c0b96200257c0095e00256c0095a00255c0095600254c0095201a51c0694601a5140b93f02a4f80b93b00e4e80b93700e4d80b93302a4c80292f00a4b80192b0064a801927006498019230064880186f0061ac0186700618c0085f00216c0085700214c0184f0061340184b00611c0184500610c0183f0060ec018370060cc0182f0060ac0082700608c0181f0060740181b006064018170060540181300604400d6f0035ac00d6700358c0ec6f0331ac0ec6703318c00c5f00316c00c5700314c03b6f02adac03b6702ad8c00b5f002d6c00b57002d4c03b4f032d380ab4b00ed1c0ab4302ad0809a6f00a9ac09a6700a98c00a5f00296c00a5700294c09a4f00a92c09a4700a90c09a3f0268f402a3b00e8dc09a350068cc0a96f0165b80a96b01e5a80a96701e5980a9630165880095f0025780095b00256800957002558009530025480a94f0125380a94b02a5280a94702e5180a9430125080893f0224f80893d00a4bc0292e0064ac0192a00649c0192600648c019220061bc0186b00619c0186300217c0085b00215c0085300613c0184b00611c018430060fc0183d0060ec018370060d4018330060bc0182b00209c0182300607c0181d00606c0181900605c0181500604c018110035bc00d6b00359c00d630731bc0cc6b07319c0cc6300317c00c5b00315c00c5304adbc0736b04ad9c06363002d7c00b5b002d5c00b53032d3c1cb4b04ad1c0cb430229bc08a6e0229ac0526a02299c08a6602298c0426200297c00a5e00296c00a5a00295c00a5600294c00a5202293c04a4e02292c0324a02291c06a4602290c04a420228fc08a3e0228ec03a3a0228dc03a360228cc022320265bc0296b02659c0296300257c0095b00255c0095302653c0294b02651c029430264fc0293b0264dc029330064bc0192e0064b40186f0061ac0186700618c0085f00216c0085700214c0184f00612c0184a00611c0884600610c0183f0060ec018370060cc0182f00a0b80182d00607c0281e00606c0181900604c0181200604400c5f00316c00c5700314e1235f834d6e06357804d4c00b4f002d2c00b47002d0dfa25f79496dc32576c894c00a4f00292c00a4700290dae23f69c8eda12376608cd7815f5c056d6415754c54c0094f00252c0094700250d3b13f4c84ecfa1373704ccd012f3004acb412729448c9705f00616c8b05700614c0084f00212c0084700210c8203f0060ec6d0370060cc5c02f0060ac1f02700608c0801f00606c0101700604c0003f 18 262143 7 127 11 2047 22 4194303
def cc_43_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x82dee03107dc61bef163d7d890c5f46171185214933a943b290c8441c2d05833793cde0036820da0035820d5023363ccc8233200c9862c0ccaf812be00ac0726c8872d10dbe0006d 0xd6f01ad60359c06b1cf46f1d8d63b19e723180c5f018b60315c062983b6f076da0edac7db503b67076cc0ed940db180b5f016b602d5c05a983b4f076960ed1c1da183a6f074dc0e9b4052f80a5e014b602968052b80a56014a60294a692784a4e944962e92a49238ba4682486129081d1f83a3e1f47a068ec0d1d01a370346c068d40d1a01a3303464e45bc74b58e967292c60257c04ad80957012a6c853ca4a5aa147292860e4fc1c9d8393707267004bc4c969492b05252fc49c4c929492305242061bc0c368186b030d40619c443301865030c60217c042d80857010a60613c0c258184a0308e221180c218183f0707c060ec041b8183303064060bc0c168182b03054060a40c13888260304a160900c11818210303e220780c0d8181703026060485e3704c6d018b4031581da683b450f4d41e99825230ba450747c068c814a4829410309a061145eb70bd6d018ba03164062a80c51176da2ed941dae84b59076aa0ed441d2e83a59074aa0e9444cae82959132aa0a5440c2e81859030aa0614406b780d6b01ace0358c5e378bc6e098d62f19c2631bd462018be0316c062d00c57018ac0314c1db783b6b076ce0ed8c05af80b5b016ae02d4c1da783b4d036960ed1c1da283b43174def09b85d3587a6a174ce1e9985d318ba62014be02978052d80a5a014ae02958052980a520748e0e9181d2283a3f0747c068ec0d1d01a370346c068cc0d190d96f1b2d63659c6cb18095f012b60255c04a98494f172962e5245ca3849431b2820e4fc1c9d83937072662e4bc34968b92b052522e49c34928b92305242061bc0c3581867030c60217c042d80857010a60613c0c268184b0308e061140c218183f03076020dc0c198182f0305a060ac0c14818270304a0608c0c108181f030360605c0c0980d6f01ad60359c06b18fc6f0f8d61f19c7e3180c5f018b60315c062983b6f076dc06dac1db383b631f6c402d7c05ad80b5a016ae02d5805a983b4f076960ed1c1da183a67074cc0e994052f80a5b014ae0294c7d2787a4b1f48e1e90c1d1f83a3e1f47a3e5bc3cb5879671f2c60257c04ad80957012a6c453ca4a5a3147292860e4fc1c9d83937072661e4bc7c958f9270f246061bc0c358186a030ce1e1980c318085f010b60215c04298184f03096061280c238884603086060fc1c1f0183d0305e1e0b80c15818290304e0608c0c11018210303e220780c0d81817030260604875b403b64074d80a9a0153203a60034680a4a04c9201868110c816090153703a6a074cc0a988052f00a5a014ac0294825270ba4a1748c129081d1f01a3a0346c068c83c96829290724a0a4840c16818290304a060841db70eb62016b402d581da704b42074d40e9981d1f0aa3d1327a0e4d40c350886603094221181c1f0183d1105c060a40c11018210503c06048173f02e7d01ada035a406b280d610d8da131a4b63284c61076fc1ede81dbb39372076dc0edb41db617b6a076d2e0da01db303b65076c826d881db089b60016bc02d6805ab00b520769c36d281da304b421f4f40e9d81d3697a6a074d2dc9a01d3303a65074c80e9840d1f01a3d1d2f40a5e474bb029711d2cc3a5941c9f0993d132780a4e41c9a83932052620a4c01c9703922030f4221d80c368186a030d2061a0443301865110c8061840c25088460707c060f41c17018290304406084140f018120f6d40ed981d3702a6a054cc0e988052f00a5a014ac0294825270ba4a1748c129081d1f01a3a0346c068c874b70e962012b4025584c96829290724a0a4840c350786603094221181c1f018321105c060b40c148182503044060840c100281e030240b9f8173e80d7d01af2035d406b896c7d098f21b1d4263883b7e076fa0edf03dbd03b790f6f00edd81dba83b741d6e40edc5a9b803b6e0f6d40ed9875b100b5e016b402d5805a903b4e1b6940ed1825a103a7d074f20e9d41d3887a6a074cc068f80d1e8e97e292fa3a5b814b48e962052c20256804ab0993d052720e4d414988887e030fa221f00c3c81875030e4061c40c380186a0f0cc0612844230383e0307a0e0b80c1481822030420a0780c0904a4c0f49036910252004a5c174a8129306d240da4409480068d0442a018481108816090442a0184811088731f8263d0ec76098e4031b8063500c66018c40b178162e83b7e666f40edd991b900b6e016d402d9805b103b5e096b40ed5825a903b4e0769a0ed3025a503b491b6900ed181da283b44096840ed0425a03127a074ec0e9341d2483a4507482068f80d1e8495a052b21255814a8849460d28a0e4f84c9e8993c052720e4d41c990293105260061e8443b0185d030b4121580c2a888540309a061280c24818480908c061144422018410707c060f41c17018290304406084140f0181207698bcd201da2273400b4900e9100c2408844076b83ad41692e06a580d4a81e940442e0185007478220f01dae0eb50564b81a960352a27250094982e9100d1a0292813248221700c28088440b048169600c2c00a5c504a80a9100d1a049240b04894da81db32926e0f4d41e999393100a5e014b402958052903a4e054940a9181d2103a3e03474068e40d1b01a3203462068c004ad009560929c0a52424a1029410925a0a4a41c9282921030d4221980c268184a1108c0611444220383e03072060c80c188882e0305a060a40c12818220304206080140f01812110880ed7129a82425c0f4a0221700c2808844076dc3ada81db30eb62016bc02d6805ab00b520769c2ed281da304b420f4d41e9981d1f0aa3d012b4025584c9e829390726a0a4c40c350886603094221181c1f0183d1105c060a40c11018210503c0604836bf0ed7a0daecb95c806b700d6a01acc03588162f02c5d076fcb0de81dbb2a372016dc02da805b300b62076bc0ed741dae06b5a076b21ad601dab03b55076a81ad481da8a63500769c2ed281da304b42464f40e9d81d2f03a5d074b80e9641d2a86a52074a2889400d1f01a3d012d40259824af0495d0929c0a52424a1029411327a0a4e41c9a82931030f4221d8342f0185d110b8061640c2a81852030a2061400c268184a1108c0611444220383e0307a0e0b80c1481822030420a0780c0900d6f01ad60359c06b18cc6f198d63319c663180c5f018b60315c062983b6f076d60ed9c1db180b5f016b602d5c05a983b4f076960ed1c1da189a6f294dc269ac3d3509a670f4cc2698c4d3100a5f014bc0296c052d00a57014ac0294c052909a4f0949c2692c352509a470d48c2690c252102a3f0547c068ec0d1d01a370346c068cc0d190996f132dc0a5ac4cb382963292c40257c04ad8095a012ae0255804a98994f1329c0a52c4ca38294319284064fc149d8393a0726e0e4d81499839270724c0e4940c378186b030ce0618c042f8085b010ae0214c0c278184b030940611c4423018430307e060ec041b818330305e060b40c158182a030520609c441301825110480608c0c108181f0503c060740c0d818170302a0604c0c0900d6f01ad60359c06b1d946fae8d75119e8a3180c5f018b60315c062983b6f076dc0edae81b503b67076cc0ed8df1b100b5f016bc02d6c05ad00b57016ac02d4c05a903b4f0769c0ed2dd9a503b470768c0ed0c25a103a6f074d6e89a81d3383a66074c60297c052d80a57014a60e93c1d2583a4707486068fc0d1f01a3d6c2de525ada0b394963012be0256c04ab809536029e5252d08a3949430727e804f41c9d829390726e0e4d41c99829310725e0e4ac1c9383923030de061ac0c3501867110cc0618c042f8085b010ae0214c0c278184b030940611c4423018430307e0e0f80c1e8182f0705c060ac0c148182303044060840c0f8881e030360605c0c0981812 18 262143 7 127 11 2047 19 524287
def cc_43_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xede7695b6dfd7619caacc4b34a3052f34a7111332ad4b9c999846cc193485ed6288d114607c1c3d021e010c850561c2b00140309c084e002308118007c20223807140007 0x6d7e1daf41b5db0ab900d6e01ad40359806b102c5e058bb7cde8adbb06b5e076ba0ed7035ac83b550d6a42ad4455a815a7e114f4569d82d3900a6e014d402998053106a5e114ba56970352d06a590d4b01a958352a86a540d4a422944452804a4e114942e918252101a3e0347a025a804b30495e092ba1253814a48494205282224b414948992505242221f80c390086a010cc1a1780c2e8885c030b2061540c2901851030a0061340c228183a030720e0d80c18838260304a035bc06b580d6701ac6331bc66358cc67198c60317c062d80c57018a626dbc4db709b6b0f6d426d9c3db309b63296c402d7c05af00b5b016b402d5c05ab00b53016a426d3c25a709b4b0d69426d1c35a309b43096840e9bc553583a67154c60297c052d80a57014a60e93c552583a47154860a8fc151e81a3b03472068dc0d1a81a3303462265bc14b589967052c60257c04ad8095a012ae0255804a98994f052962651c14a18893f1127c224f44c978992e052560649c14918a922030de061ac0c3381863010be0216c042b808530309e0612c0c23818430307e060f40c1d818390306e060d40c19818310105e060ac0c13818230303e060740c0d818170302a0604c06b780d6b01ace0358f62378ec6b1d8cfad18c062f80c5b018ae0314c1db78ab6bd46d40ed9f49b30ab63016be02d6c05ab80b530769e2ad2c1da38ab43114dfa09b8453588a6a114cf9c998453185a62014be02978052d80a5a014ae02958052980a521149e12938452588a4a1148f94918452184a420347e068f80d1ee416f1d2d63a59ca4b18095f012b60255c04a9e214f292977851ca4a18a93f072760e4dc54998892f1125a224ac149488927ba24a2248c14908186f110dc061ac0c3381863030c40217c042d8085a010ae0215804298184f030960611c0c218183b03074060e40c1b8383603066060c40c13838260304a0607c0c0d81817030260e9b81d3503a66094c402978052d00a56014a40e9383d2503a46074840e8f80d1d01a3603464264b4149489925052420612844230182d03052060940c108881e030240edb875b100b5a016ac2ed281da303a6a074cc0e8f8551e8293905262061a844330184a1108c0e0f80c1e8882e03052060880c108881e03024139f8273e80d6d01ad20359406b08ec7a098f23b1d826388ec661d8ca0edf83dbd03b769e6e40edb81db683b6c2d6d40eda6d9b403b66076ca0ed905db103b61176c002d7805ad00b56016a40ed385da503b49176900ed1825a103b41096803e9e81d3b03a6d2d4d40e9a6d13403a66074ca0e9901d3083a4907482068f80d1e8696d052d25e59414b08c93d052720e4d414988187a110ec061b40c3501869030d0221980c3288864030c20612844230383e0307a0e0b80c148182203042220780c090ec6e098c403168062b07b6a076cc0e9b83d3503a66074c402978052d00a56014a40e9381d2503a46094840e8f80d1d01a3603464264b414948992505242061a83c330184a0908c0e0f80c190882e0305a060a40c12818220304206080440f018121dafc135f426ba84d7201ad403598763b04c75018dc031a8063300c62098bc131741dbf07b7a076ec3adc805b700b6a016cc02d881daf04b5a076ac12d481da703b4d0769812d281da4d83480768c0ed141da204b420768212d003d3d03a760749a0e9241d2283a410347c068f424a6829492f28a0a504649e829390726a0a4c40c3d07876030b4121580c268184a030920612024230184511088061041c1f0183d0705c060a40c11018211103c060481db707b6a076cc3ad881daf1ab5a076ac7ad481da70bb4a0768c12d083d3503a660347c068f4649e829390726a0a4c40c3507866030b4221580c25088460707c060f41c17018290304406084440f018121d8dc3b188062d00c560f6d40ed981d3704a6a074cc0e988052f00a5a014ac029481d270ba4a0748c0e9081d1f01a3a0346c068c84c96829291324a0a4840c350786603094221181c1f0183903064060c40c168182a03052220980c128882403042220780c0904e7e09cfa3b5f806bed657c01af2035d406b900d7101ae03b1f8b63e8ec6e098d23b188263080c5a018ac0edf81dbe83b7c0f6f40ede43dbc03b76076ea0edd075b903b71aa6e00edb83db503b661d6c402d7805ad00b56016a40ed385da503b46096840e9f41d3c83a75074e21e9a81d3301a3e0347a5e5f414bc86975052e2324f4149c8393505262061f40c3d01879030f01e1d80c3a88874030e2061a83c330184a1108c0e0f80c1e8382e03052060880c108881e030240e9b81d3503a66174c402978052d00a56014a40e9381d2503a46094840e8f80d1d01a3603464264b414948992505242060b40c1481825030420edb875b100b5a016ac0ed3825a103a6a074cc0e8f8551e8c93d0726a061a844330184a0908c0e0f80c1e8882e03052060880c108881e03024135f426bd0ed7609aea5b1f8263e80c6e018d403198063104c5e098ba0edf83dbd03b769c6e402db805b500b66016c40ed7825ad03b597a6b00ed5825a903b51096a00ed381da683b4c096940ed2699a403b460768a0ed1025a103b41096803e9e81d3b03a59074a20e934252503a49a44900e9181d2283a4407482068f80d1e8494d052925e51414a08c93d052720e4d414988187a110ec06168242b0184d03094061240c24048460308a221100c208383e0307a0e0b80c148182203042220780c0900d6f01ad60359c06b187c6f0f8d61f19c3e3180c5f018b60315c062983b6f076da06dac1db383b65076c602d7c05ad80b57016a60ed3c1da583b47076860e99c1d3303a65014be02978052d80a5a014ae02958052980a520f49e129383d2587a4a0f48e2e9183d2184a420747e0e8f80d1d81a3a0346e068d80d1981a320f2de1e5ac3cb387963012be0256c04ab809536629e5252d60a3949430727e0e4ec1c9b839330f25e1e4b43c95829290f24e264943c9182921030de061b40c3581867030ca0618c042f8085b010ae0214c0c278184b0308e0610c0c1f8183b0106e060cc0c178182d03056060a40c138182503046060840c0f8181b0302e0604c1dba0eb68076c80e9b0253403a64074c0129305d2201a34030d0221902c120eb4807688129705d2a03a4c174900e9101d2001a3403090221102c124c258094a02e9100d1a018481108822092412200a64986b82ed500da24b27c1d49806910251e088340305022090252e0ba488e480068d00c2c088541104914952412643124014c812932292201a341104812932192201a341104812d7239aa01b448c4f8029b221320ea4c034882e8f0a4944212411068060a0441201b44294f83a9300d2202a3c29270264d0441a018281104806910151e0992c29240220f00c1808824 17 131071 7 127 11 2047 19 524287
def cc_43_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xfb413ea85ed5afa61edfb3f7a88d9c9f404ec0beeff86baca6c350ab6ae87cc93dc61fdf7a9adb2ef63b216ac84e1950664339c0947421c684ef10ab202a0102110040800e040007 0xdb7c02b4c0d9480994402b4c0993c0d9300884c0184000d6f00d6b00d6700d630bc6f0bc6d04c6b0bc670bc6501c6300c5f00c5b00c5700c5308b6f08b6e08b6d00b5f00b5e00b5b00b5a00b5700b5600b5300b5204b4f04b4e01b4b01b4a01b4701b4601b4301b4212a6f0fa6b0fa677926300a5f00a5b00a5700a5304a4f0ba4b0ba4704a4312a3f03a3d8023b05a3912a3703a357f23305a317516f0d96b0f9670d9630095f0095b00957009530494f0b94b0b947049437e13f0993d0d93b029397d137099350d933029311892f0d92b129270d9230186f0186d0186b0186701865018630085f0085b00857008530184f0184b00847018430183f0183d0183b01839018370183501833018310182f0182b01827018230181f0181b018170181308b6e03b6a03b6608b6200b5e00b5a00b5600b5204b4e01b4a01b4601b420fa6e05a6200a5a00a5603a3d05a3903a3505a310993d0293909935029310183d0183901835018310182d0182508d7e07d7a07d760fd7200d6e00d6a00d6600d6201c5e01c5d0fb7e03b7d03b7505b7200b6a00b6603b5d08b5903b550ab5103a7603a7500a6e00a6a00a6600a6208a5e0fa5d7b25c08a5a07a5907a5808a5608a5508a5408a5207a5107a5004a4e0ba4a0ba4604a4205a3e05a3d1895d0295906955029511894d189450c92d029290c925029210887e018720086a008660485e0185d0484e0184901842018410183d0183a0383601835088340182d0182a0182901828088260182508824018210181a0881605b4803b4403a4c05a4803a4405a40018280882403b6e07b6a07b6603b6200b5e00b5a00b5600b5204b4e01b4a01b4601b4203a3d07a3903a3507a311894d189450993d0293909935029310886e018620085a008560484e018420483e0183d01839018350183201831018300182a038260181a0881608d7e07d7a07d767957200d6e00d6a00d6600d6201c5e01c5d03b7d05b7a05b7603b7508b5e03b5d03b5c08b5903b5508b520ab510ab5003a7e03a7d00a6e00a6a00a6600a6208a5e05a5d7825c05a5a05a5905a5808a5605a5508a5405a5205a5105a5004a4e05a4a0ba4604a420fa3e05a3d1895d0295906955029511894d189450592d029290c925029210887e018720086a008660485e0185d0484e0184901842018410183a038360182d0182a0182901828058260182508824018210181a0881600d6f00d6b00d6700d630bc6f04c6b0bc6704c6300c5f00c5b00c5700c5303b6f0eb6e0ab6b03b670ab630ab6200b5f00b5b00b5a00b5700b5600b5303b4f0ab4b0ab4a03b470bb4601b430aa6f05a6e0aa6b07a6a0aa6707a660aa6305a6200a5f00a5e00a5b00a5a00a5700a5600a5300a5203a4f03a4e01a4b01a4a01a4701a4601a4301a4208a3f08a3e08a3d0e96f0d96b0e9670d9630095f0095b00957009530494f0b94b0b947049430a93f0393b0d939039370a9330a9310a92f0992d0a92b029290a927099250a923029210186f0886e0186b0186701863018620085f0085b0085a0085700856008530184f0184b00847018430183f0183d0183b0183a01837038360183508834018330182f0182d0182b0182a018290182708826018250482401823018210181f0181b018170181306b6c02b6802b6408b60029380993402b6e07b6a07b6602b6200b5e00b5a00b5600b5204b4e01b4a01b4601b4203a3d0aa3903a350aa310994d099450793d0293907935029310c92e0d9220886e018620085a008560484e018420183d0183a01839088360183504834018310182a088260181a0881602e7e02e7d00d6d00d6900d6500d6108c7e07c7a07c767547206c6e06c6d06c6c0cc6a08c697446808c6608c6508c6409c6208c6109c6000c5e00c5a00c5600c5206b6d04b690bb6504b6101b4e01b4d03a6d18a6903a6505a6103a4d08a4903a450ea410d97a029790c976029710c9660c9650894e0994d0994c02949069450894202941029400993d099350c92e0d9220887e018720886e0186d0886c01869018650186201861018600085a008560484e0184d0483e0183901832018310182a088260181a0881608b6e02b6a02b6608b6200b5e00b5a00b5600b5204b4e01b4a01b4601b4203a3d0aa3903a350aa310c96e0d9620095a009560994d099450993d0293908935029310886e018620085a008560484e018420483e0183d01839018350183201831018300182a088260181a0881602e7e02e7d00d7d00d7900d7500d7108c7e08c7d08c7c07c7a08c7907c7806c7606c7506c740cc7208c717247008c6e07c6a07c660fc6200c5e00c5a00c5600c520bb7d04b7906b7504b7101b4e01b4d03a7d0ca7903a7518a7103a4d08a4903a450ea410c97e0c97d0c96e029690d962029610095a009560994d0294906945029410993d099350887e0187d0887c01879018750187201871018700886e018620085a008560484e0184d0483e0183901832018310182a088260181a0881600d6f00d6b00d6700d630bc6f04c6b0bc6704c6300c5f00c5b00c5700c5309b6f0db6e09b6b07b6a09b6707b6609b6309b6200b5f00b5e00b5b00b5a00b5700b5600b5300b5202b4f02b4e01b4b01b4a01b4701b4601b4301b4212a6f18a6b12a6718a6300a5f00a5b00a5700a5304a4f0ba4b0ba4704a4309a3f03a3d09a3b0aa3909a3703a3509a3309a310996f0996e0296b09967029630d9620095f0095b0095a0095700956009530194f0294b0694a0694706946029430693706936069350992f0992e0292b09927029230d9220186f0186b01867018630085f0085b00857008530184f0184b00847018430183f0183d0183b01839018370183501833018310182f0182b01827018230181f0181d0181b01817018150181300d6f00d6b00d6700d6308c6f08c6b08c6708c6300c5f00c5b00c5700c5304b6f04b6b04b6704b6300b5f00b5b00b5700b5304b4f08b4e04b4d12a6f18a6b12a6718a6300a5f00a5b00a5700a5308a4f08a4b08a4708a4304a3f04a3b04a3704a330996f0296b09967029630095f0095b00957009530194f0294b029490694702943029410493704936069350992f0292b09927029230186f0886e0186b0186701863018620085f0085b0085a0085700856008530184f0484e0184d0183f0483e0183b01839018370183301832018310182f0182b0182a0182708826018230181f0181b0181a01817088160181300d6f00d6b00d6700d6306c6f06c6b06c6706c6300c5f00c5b00c5700c5308b6f08b6b08b6708b6300b5f00b5b00b5700b5302b4f02b4e01b4b01b4901b4701b4301b4201b4101b4012a6f18a6b12a6718a6300a5f00a5b00a5700a5306a4f06a4e06a4b06a4706a4306a4208a3f08a3b08a3708a330996f0296b09967029630095f0095b0095a0095700956009530494f0494e0494d0693f0693e0293b02939019370293308932029310992f0292b09927029230186f0886e0186b0186701863018620085f0085b0085a0085700856008530184f0684e0184b01849018470184301842018410183f0483e0183d0182f0182b0182a0182708826018230181f0181b0181a01817088160181300d6f00d6b00d6700d6308c6f08c6e08c6b8146a08c6708c6608c637c46200c5f00c5e00c5b00c5a00c5700c5600c5300c520bb6f04b6b0bb6704b6300b5f00b5b00b5700b5301b4f01b4e01b4d12a6f7a26b12a677726300a5f00a5b00a5700a5308a4f03a4d08a4b08a4908a4703a4508a437624104a3f0ba3b0ba3704a337316f0d96b711670d9630095f0095b00957009530894f7014d0894b02949089470694508943029410493f6f13d0b93b0b9376e135049331892f0d92b129270d9230186f0886e0186b0186701863018620085f0085b0085a0085700856008530184f0484e0184d0183f0483e0183b018390183301832018310182f0182b0182a0182708826018230181f0181b0181a01817088160181304e7e04e7d00d6d00d6900d6500d610ec7a04c790ec7604c710ec660ec650eb7a0eb7603b6d0eb6a0ab690ab6816b6603b6503b6405b610ab490ab410ea7e07a7a07a7605a720ba6e08a6d0ba6c08a6a08a6908a6816a6608a6515a6405a6205a6105a6000a5e00a5a00a5600a5204a4e08a4a0ba4604a4201a3e01a3d0696d0296917965029610892d029290c925029210887e018720186d0186901865018610085a008560183a018390383601831038260182504d7d04d7a0ed7604d750ec7e04c7d00c6e00c6a00c6600c6204c5e04c5d0eb7a0eb760ab5904b5103b4d04b4a0ab490ab4804b4603b4503b4404b410ea7e07a7a07a7605a7200a6e00a6a00a6600a6204a5e04a5a04a5604a5204a4e04a4d04a4c04a4a08a4908a4804a4608a4515a4404a4204a4104a4001a3e01a3d0494d0294917945029410892d029290c925029210887e018720086a008660184d0184901845018410183a018390383601831038260182500d6f00d6b00d6700d630ec6f07c6b07c670ec6300c5f00c5b00c5700c5308b6f05b6e08b6d01b6b07b6708b6505b6305b6200b5f00b5b00b5a00b5700b5600b5308b4f08b4b08b4708b4303a6703a6603a6500a5f00a5b00a5700a530aa4f07a4b0aa4707a4305a3f05a3d01a3b01a3a01a3701a3601a3501a3401a330e96f0796b079670e9630095f0095b00957009536314f1494b5f147149430893f0893b08937089330792f0a92b0a927079230186f0886e0186b0186701863018620085f0085b0085a0085700856008530184f0184b01847018430183703836018350182f0182b0182a01829018270882601823018210181f0181b018170181303d6f03d6e0ad6d00c6f03c6e00c6b00c6700c6300c6200c5f00c5b00c5700c5303b6f03b6e03b6b03b6703b6303b620eb5f07b5b07b570eb5300b4f00b4b00b4700b4303a6f03a6e08a6d05a5f05a5e05a5b01a5705a5305a5200a4f00a4b00a4a00a4700a4600a4308a3f08a3b08a3708a330396f0396e0396b0396703963039620e95f0795b079570e9530094f0094b00947009431593f1493b15937149330892f0892b08927089230186f0386e0186b0186901867018630186201861018600185f0885e0185b0185701853018520084f0084b0084a0084700846008430183f0183b01837018330182703826018250181f0181b018170181305d6f05d6e05d6d00c6f00c6b00c6700c6300c5f00c5d00c5b00c5900c5700c5500c5300c510eb6f0eb6b0eb670eb630eb5f0bb5d0eb5b04b590eb570bb550eb5304b5100b4f00b4b00b4700b4301a6f05a6b05a6a05a6903a6705a6605a6305a6101a5f01a5d01a5b01a5a01a5901a5803a5705a5603a5501a5301a5100a4f00a4b00a4700a4303a3f0aa3b03a370aa330e96f0e96b0e9670e9630e95f0995d0e95b029590e957099550e953029510094f0094b00947009431593f1493b15937149330a92f0392b039270a9230186f0186d0186b0186701865018630185f0185d0185b01859018570185501853018510084f0084b00847008430183f0183b01837018330082f0182b01827018230181f0181b018170181307d6f07d6e07d6d00c6f00c6d00c6b00c6900c6700c6500c6300c6100c5f00c5b00c5700c5307b6f0bb6d07b6b04b6907b6707b6507b6304b6107b5f07b5b07b5707b5300b4f00b4b00b4700b4303a6f03a6d01a6b01a6901a6701a6501a6301a6103a5f07a5b07a5901a5707a530aa5100a4f00a4b00a4700a4303a3f0aa3b03a370aa330796f0996d0796b02969079670796507963029610795f0795b07957079530094f0094b00947009431593f1493b15937149330a92f0392b039270a9230186f0786e0186d0386c0186b0186901867018650186301862018610185f0785e0185d0185b018570185501853018520084f0084b0084a0084700846008430183f0183b01837018330082f0182b0182a0182703826018230181f0181b01817018130bc6d0bc650bb6e0bb6d00b5e00b5a00b5600b5204b4e05b4a05b4604b420aa490aa4103a3d05a3903a3505a310993d0293909935029310183d01839018350183100d6f00d6b00d6700d630bc6f0bc6e0bc6b07c6a0bc6707c660bc636646200c5f00c5e00c5b00c5a00c5700c5600c5300c520bb6f04b6b0bb6704b6300b5f00b5b00b5700b5308b4f08b4e08b4d03a6f0aa6b03a670aa6300a5f00a5b00a5700a5303a4f03a4d01a4b01a4901a4701a4501a4301a4103a3f0aa3b0aa3901a3704a330aa310d96f0d96b0d9670d9630095f0095b00957009530b94f0694d0b94b029490b947069450b943029410493f0b93b0b937049330a92f0392b039270a9230186f0886e0186b0186701863018620085f0085b0085a0085700856008530184f0184d0184b01849018470184501843018410183f0183d0183b0183701835018330082f0182b0182a0182703826018230181f0181b018170181302e7e02e7d00d6d00d6900d6500d6106c6d04c6916c6504c610eb7a0eb7603b6d0eb6a0ab690ab6815b6603b6503b6405b610ea7e07a7a07a7605a7209a6e08a6d09a6c08a6a08a6908a6815a6608a6515a6405a6205a6105a6000a5e00a5a00a5600a5204a4e08a4a0da4604a4201a3e01a3d0e97a029790e976029710e9660e9650a93e0a9320892d0292909925029210887e018720186d0186901865018610085a008560183a018390383601831038260182501a341cc7e04c7a0ec7604c7200c6e00c6a00c6600c6202c5e02c5d6337a15b7603b4d0ab4903b4504b4115a7e08a7a15a7605a7200a6e00a6a00a6600a6204a5e04a5a04a5604a5204a4e04a4d04a4c04a4a08a4908a4804a4608a450da4404a4204a4104a4001a3e01a3d0495a02959049560295104946069450892d0292909925029210887e018720086a008660185d018550184d0184901845018410183a018390383601831038260182505b4803b4415a4c08a4815a4405a400884c0184015a3c15b5c08b506025c07a5001a340885c01850 18 262143 7 127 11 2047 20 1048575
def cc_43_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c7990f33a017a3de497b60cf2c81d1e7b6e6b669e6c8e89839caeab955fec9ddc52cdda36c64464e8860cfde61c76931fde569ac9c221338922388371ac56af0737407dd2013d0018180006 0x1e7e01e7d00d6d00d6900d6500d610ec7e04c7204c6d04c6904c6504c6100c5a00c5603b6d0ab6903b6505b6103b4d04b4a04b4603b450ea7e04a7a07a7604a7208a6e04a6d08a6c04a6a04a6904a6808a6604a650fa6404a6204a6104a6000a5e00a5a00a5600a5203a4e03a4d0ea3e04a3d0896d029690c96502961129390e9310492d0292917925029210187a01879088760187108866018650184a048460883e018320182d0182a0182901828048260182508824018210881e0181201e7e01e7d02d7e02d7d02d6e02d6d02d6c01d6a01d6901d6801d6601d6501d6401d6201d6101d6000c6d00c6900c6500c6100c5d00c5900c5500c5108b6d04b690db6504b6106b5d04b5916b5504b5112a7d0fa7503a6d0ea6903a6505a6103a5d0ea5903a5505a510797a0297907976029710196d0896a02969029680896609965099640296107956079550e92e0e9220187a01879078760187107866018650185d0185a0185901858088560185508854018510183a088360882e018220281e0181202d6f02d6d01d6b01d6901d6701d6501d6301d6100c6f00c6d00c6b00c6900c6700c6500c6300c6100c5f00c5b00c5700c5309b6f06b6d09b6b04b6909b6706b6509b6304b610cb5f0cb5b0cb570cb5300b4f00b4b00b4700b4309a6f03a6d09a6b09a6909a6703a6509a630aa610fa5f0fa5b0fa570fa5300a4f00a4b00a4700a430ca3f0ca3b0ca370ca330896f0896e0896d0995f0995e0295b01957029530f9520094f0094b0094a0094700946009430993f0293b09937029330992f0292b09927029230186f0886e0186d0886c0186b0186901867018650186301862018610085f0185b01857018530084f0084b00847008430183f0183b0183a0183708836018330182f0182b01827018230181f0281e0181d0181b0181701815018130181201e7e01e7d00d6d00d6900d6500d6104c6d04c6904c6504c611cb7e04b7a07b7604b7208b6e04b6d08b6c04b6a04b6904b6808b6604b650db6404b6204b6104b6000b5e00b5a00b5600b5202b4e02b4d03a6d18a6903a6505a6103a3d0ea3903a3504a310896d0296909965029610494a02949049460294104936069350187a01879088760187108866018650184d0184a0484601845088440183d0183a0183901838048360183508834018310882e018220281e0181206b6c01b6801b6401b60018380883401d6e01d6d00c5d00c5900c5500c5108b5d04b590bb5504b5108a5d0aa590ea5505a510895d0295909955029510094a009460186a01869088660186108856018550183a088360882e018220281e0181201e7e01e7d00d6d00d6900d6500d6106c7e07c7a06c769a47206c6e06c6d06c6c08c6a06c690fc6806c6606c6506c6408c6206c6108c6000c5e00c5a00c5600c5208b6d04b690bb6504b6102b4e02b4d03a6d18a6903a6505a6106a4e03a4d12a4c06a4903a4506a420ea41992400896d0296909965029610095a009560494e0494d0493e0293904932029310187a01879088760187108866018650684e0184d0884c01849018450184201841018400183d0183a0883601835088340882e018220281e0181201d6f01d6e01d6d00c6f00c6b00c6700c6300c5f00c5d00c5b00c5900c5700c5500c5300c51a436f0fb6b0fb67a336308b5f08b5d08b5b04b5908b57a235508b5304b5100b4f00b4b00b4700b4312a6f0fa6b0fa67a126308a5f03a5d08a5ba025908a5703a5508a5305a5100a4f00a4b00a4700a4312a3f9f23b12a379e2339d16f0f96b0f967149630895f0895d0895b02959089579c15508953029510094f0094b00947009439b13f1493b98137149331892f1292b12927149230186b0186a01869018670886601863018610185708856018550084f0084b00847008430183f0183b0183a0183708836018330182f0882e0182b0182701823018220181f0881e0181b01817018130181204d6f04d6e01d6b01d6a01d6701d6601d6301d6200c6f00c6b00c6700c6300c5f00c5d00c5b00c5900c5700c5500c5300c5101b6f04b6b07b6a07b6707b6604b6307b5707b5607b5500b4f00b4b00b4700b430ea6f07a6b07a670ea630ba5f03a5d0ba5b0aa590ba5703a550ba530aa5100a4f00a4b00a4700a4304a3f0ba3b0ba390ba3704a330ea310d96f0796b079670d9630b95f0695d0b95b029590b957069550b953029510094f0094b00947009430493f0b93b0b937049330d92f0d92b0d9270d9230186f0886e0186b0086701863018620185f0185d0185b01859018570185501853018510084f0084b0084a0084700846008430183f0183d0183b0183701835018330182f0182b0182a0182708826018230181f0181b018170181307c6a07c6600b6e01b6a00b6601b6200b5e00b5a00b5600b5204b4e01b4a01b4601b420ea490ea4103a3d0aa3903a350aa310993d0293909935029310786e018620085a008560183d0183901835018310182a0882601e7e01e7d07d7e16d7d9557c04d6e04d6d00c7d00c7900c7500c7100c5d00c5900c5500c5101b7d04b7907b7504b7107b6a04b6907b6604b6107b5607b5503a7d07a7903a750ea7103a5d0ea5903a5505a510ea390ea310c97d0297907975029710695d0295917955029510787e0187d0786e0186901862018610185d0185901855018510084a008460182a0882601e7e01e7d00d7d00d7900d7500d7104c7d04c7904c7501c7104c6d04c6a07c6604c6507b7e04b7d16b7c07b6e04b6d00b5e00b5a00b5600b5204b4e04b4d03a7d07a7903a750ea710ea4904a4103a3d0ea3903a3504a310c97d0297907975029710493d0293917935029310787e0187d0786e0186901862018610085a008560183d0183901835018310182a0882600d6f00d6b00d6700d630ec6f07c6b07c670ec6300c5f00c5b00c5700c5303b6f07b6b07b6a03b6707b6601b6300b5f00b5b00b5700b5303b4f12b4e0ab4b03b470ab430ab4203a6f03a6e01a6b01a6a01a6701a6601a6301a6200a5f00a5e00a5b00a5a00a5700a5600a5300a520aa4f04a4e0aa4b0aa4a0aa470ba460aa4304a4207a3f07a3e07a3d0e96f0796b079670e9630095f0095b00957009531894f1494b18947149430a93f0393b039370a9330a92f0992d0a92b029290a927099250a923029210186f0886e0186b0086701863018620085f0085b0085a0085700856008530184f0184b01847018430183f0183d0183b0183a018370383601835018330182f0182d0182b0182a018290182708826018250582401823018210181f0181b018170181302d6f02d6e01d6b01d6a01d6701d6601d6301d6200c6f00c6b00c6700c6300c5f00c5d00c5b00c5900c5700c5500c5300c510cb6f07b6b07b670cb6309b5f06b5d09b5b04b5909b5706b5509b5304b5100b4f00b4b00b4700b430ea6f07a6b07a670ea6309a5f03a5d09a5b0aa5909a5703a5509a5309a5100a4f00a4b00a4700a430ca3f0ca3b0ca370ca330196f0296b0796a0796707966029630795707956079550094f0094b0094a0094700946009430993f0993e0293b09937029330c9320992f0992e0292b09927029230e9220186f0186b00867018630185f0185d0185b01859018570185501853018510084f0084b00847008430183f0183b01837018330182f0182b01827018230181f0181d0181b01817018150181301e7e01e7d07d7e15d7d15d7c02d6e02d6d00c7d00c7900c7500c7100c5d00c5900c5500c510db7d04b7907b7504b7106b5d04b5916b5504b5103a7d07a7903a750ea710ea6d07a6503a5d0ea5903a5505a510197d0297907975029710796a02969079660296107956079550e92e0e9220787e0187d0786e0186901862018610185d0185901855018510084a008460182a0882601e7e01e7d00d7d00d7900d7500d7104c7d04c7904c7504c7108b7e04b7d0db7c04b7a04b7904b7807b7604b7507b7404b7204b7104b701cb6e04b6a07b6604b6200b5e00b5a00b5600b5202b4e02b4d03a7d08a7903a7518a7103a3d0ea3903a3504a310897e0997d0997c02979089750897202971029700494a02949049460294104936069350887e0187d0886e0186901862018610085a008560184d018450183d0183901835018310182a0882606b6e01b6a01b6601b6200b5e00b5a00b5600b5204b4e02b4a02b4604b4203a3d0aa3903a350aa310095a009560494e049420493d0293904935029310886e018620085a008560184d018450883e0183d01839018350183201831018300182a0882616b7c0883c0183001e7e01e7d00d7d00d7900d7500d7106c7e06c7d06c7c07c7a06c7907c7806c7606c7506c7408c7206c718e47006c6e07c6a06c668d46200c5e00c5a00c5600c520bb7d04b7908b7504b7102b4e02b4d03a7d08a7903a7518a7106a4e03a4d12a4c06a4903a4506a420ea410ea400997d0297908975029710095a009560494e0494d0493e0293904932029310887e0187d0886e0186901862018610085a008560684e0184d0884c01849018450184201841018400183d018350182a0882601d6f01d6e01d6d00c6f00c6d00c6b00c6900c6700c6500c6300c6100c5f00c5b00c5700c5308b6f9636d07b6b04b6907b6708b6508b6304b619435f07b5b07b579335300b4f00b4b00b4700b4308a6f03a6d07a6b08a6907a6703a6508a63922610ea5f07a5b07a570ea5300a4f00a4b00a4700a4312a3f0ea3b12a370ea330896f9116d0796b02969079670896508963029619015f0795b07957149530094f0094b00947009438f13f1493b8c137149330e92f1292b129270e9230186f0886e0186d0185f0885e0185b018590185301852018510084f0084b0084a0084700846008430183f0183b01837018330182f0182b0182a0182708826018230181f0181b018170181304d6f04d6e04d6d00c6f00c6b00c6700c6300c5f00c5d00c5b00c5900c5700c5500c5300c5101b6f04b6b04b6904b6704b6304b6101b5f01b5d01b5b01b5904b5704b5501b5301b5100b4f00b4b00b4700b4312a6f0fa6b0fa678726312a5f03a5d16a5b05a5912a5703a5516a5305a5100a4f00a4b00a4700a4304a3f04a3b04a3704a330c96f0f96b0c967149630c95f0995d1495b029590c9570995514953029510094f0094b00947009430493f0493b04937049330c92f1292b0c927149230186f0186d0186b0186701865018630185f0185d0185b01859018570185501853018510084f0084b00847008430083f0183b0183a0183704836018330182f0182b01827018230181f0881e0181b01817018130181204d6f04d6e04d6d00c6f00c6d00c6b00c6900c6700c6500c6300c6100c5f00c5b00c5700c5304b6f04b6d01b6b01b6901b6701b6501b6301b6104b5f04b5b04b5901b5704b5304b5100b4f00b4b00b4700b4307a6f03a6d07a6b07a6907a6703a6507a630aa6107a5f07a5b07a5707a5300a4f00a4b00a4700a4304a3f04a3b04a3704a330796f0996d0796b02969079670796507963029610795f0795b07957079530094f0094b00947009430493f0493b04937049330c92f0e92b0c9270e9230186f0186d0186b01869018670186501863018610185f0185d0185b0185701855018530084f0084b00847008430083f0183b01837018330182f0182b01827018230181f0181b01817018130fc7e04c7a07c7604c7200c6e00c6a00c6600c6201c5e01c5d0fb7e03b7d03b7505b7200b6a00b6603b4d0ab4903b4504b4103a7603a7500a6e00a6a00a6600a6204a5e04a5a04a5604a5204a4e04a4d04a4c04a4a07a4907a4804a460fa4516a4404a4204a4104a4005a3e05a3d0495d189550494d0294918945029410c92d029290c925029210185a01859048560185104846018450183d018350182d0182901825018210881e0181205b7405b6803b6403a6c04a6803a6404a6001828088248747e04c7a07c7604c7200c6e00c6a00c6600c6201c5e01c5d03b7d05b7a05b7603b7503b4d0ab4903b4504b4103a7e03a7d00a6e00a6a00a6600a6204a5e04a5a04a5604a5204a4e04a4d04a4c04a4a05a4905a4804a4605a4516a4404a4204a4104a400fa3e05a3d0495d189550494d0294918945029410592d029290c925029210185a01859048560185104846018450182d0182a0182901828058260182508824018210881e0181200d6f00d6b00d6700d6304c6f04c6b04c6704c6300c5f00c5b00c5700c5303b6f0ab6b03b670ab6300b5f00b5b00b5700b5303b4f04b4e01b4b03b4704b4304b420aa6f05a6e0aa6b07a6a0aa6707a660aa6305a6200a5f00a5e00a5b00a5a00a5700a5600a5300a5201a4f01a4e01a4b01a4a03a4703a4601a4301a4204a3f04a3e04a3d0c96f0e96b0c9670e9630095f0095b00957009530494f0494b04947049430a93f0393b039370a9330a92f0992d0a92b029290a927099250a923029210186f0186b01867018630085f0085b00857008530084f0184b01847018430183f0183d0183b0183701835018330182f0182d0182b01829018270182501823018210181f0181b018170181300d6f00d6b00d6700d6306c6f06c6b06c6706c6300c5f00c5b00c5700c5304b6f04b6b04b6704b6300b5f00b5b00b5700b5304b4f06b4e04b4d12a6f18a6b12a6718a6300a5f00a5b00a5700a5306a4f06a4e06a4b06a4706a4306a4204a3f04a3b04a3704a330996f0296b09967029630095f0095b0095a0095700956009530494f0494e0494d0493f0293b029390193702933029310992f0292b09927029230186f0186b01867018630085f0085b00857008530184f0684e0184b0184901847018430184201841018400183704836018350182f0182b01827018230181f0281e0181b01817018130181200d6f00d6b00d6700d6309c6f09c6e09c6b07c6a09c6707c6609c6314c6200c5f00c5e00c5b00c5a00c5700c5600c5300c5204b6f04b6b04b6704b6300b5f00b5b00b5700b5302b4f02b4d01b4b01b4901b4701b4501b4301b4112a6f18a6b12a6718a6300a5f00a5b00a5700a5309a4f03a4d09a4b09a4909a4703a4509a430aa4104a3f04a3b04a3704a330996f0296b09967029630095f0095b0095a0095700956009530494f0494e0494d0493f0493e0293b0193702933049320992f0292b09927029230186f0186b01867018630085f0085b00857008530184f0884e0184d0684c0184b0184901847018450184301842018410083f0183b0183a0183704836018330182f0182b01827018230181f0281e0181d0181b0181701815018130181200d6f00d6b00d6700d6304c6f04c6b04c6704c6300c5f00c5b00c5700c5304b6f8a36e04b6b04b6a04b678936604b6304b6200b5f00b5e00b5b00b5a00b5700b5600b5300b5201b4f01b4e01b4d12a6f8826b12a678626300a5f00a5b00a5700a5304a4f04a4b04a4704a4304a3f03a3d04a3b8523904a3703a3504a3304a310c96f1496b0c967149630095f0095b00957009530494f0494d0494b0494784145049430493f0493d0493b02939049378313504933029310c92f1292b0c927149230186f0186b01867018630085f0085b00857008530184b0184a01849018470484601843018410183704836018350182f0182b01827018230181f0881e0181b01817018130181200d6f00d6b00d6700d6307c6f0bc6d01c6b07c6707c6504c6300c5f00c5b00c5700c5307b6707b6607b6500b5f00b5e00b5b00b5a00b5700b5600b5300b5204b4f04b4e01b4b01b4a01b4701b4601b4301b4207a6f07a6b07a6707a6300a5f00a5b00a5700a5304a4f0ba4b0ba4704a4307a3f03a3d07a3b0aa3907a3703a3507a3307a310796f0796b07967079630095f0095b00957009530494f0b94b0b947049430793f0793d0793b02939079370993507933029310e92f0d92b0e9270d9230186f0786e0186d0186b018670186501863018620085f0085b0085a0085700856008530184f0184b00847018430183f0183d0183b0183a018390183707836018350483401833018310182f0182b0182a0182708826018230181f0181b018170181312b4c05b4003a4405b4812b4412a7c03a4c0182804824 19 524287 7 127 11 2047 20 1048575
def cc_43_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x8ae8512c621d9041a427c9d6f8619efc23de0374fdadbdc59e72b282960792b596d5075a98904d6b68cfbcfb7d1e89c3b33c6eef0d60f97176275da40dbc6ea60b74c101da16f2812b68004a 0x4e7e04e7d00d6d00d6900d6500d610cc7a04c790dc7604c710dc660cc6503b7e07b7a03b76b937203b6e03b6d03b6c0db6a03b69bf36803b6603b6503b640bb6203b610bb6000b5e00b5a00b5600b5203b4e0bb4a03b490bb4803b4604b4203b4104b4003a6d03a6903a6503a6103a4903a4102a3e02a3d0696d0296909965029610393e0c93d0392e0292903922029210886d0186908865018610883d01839038350183103b6e07b6a03b660eb6203b5e1ab5a03b561eb5203b4e0bb4a03b4604b4202a3e02a3d0393e0c93d0392e0292903922029210883d0183903835018310dc6e0cc6200c5a00c5603a6e04a6a03a6603a6200a5e00a5a00a5600a5203a4e0ba4a03a4603a4203a3e02a3a02a3603a320393e0293903932029310992d0292909925029210882d01829088250182104e7e04e7d0dd7e00d7dbd57c00d7900d7500d7200d7100d700dc7e0cc7d0dc6e04c690cc6204c6100c5a00c5603b7e03b7d03b7c07b7a03b7907b7803b7603b7503b740db7203b71bc37003b6e07b6a03b660eb6200b5e00b5a00b5600b5203b4e0bb4a03b4604b4203a7d03a7903a7503a7102a3e02a3d0997d0297906975029710393e0c93d0392e0292903922029210887d0187908875018710883d01839038350183100d6f00d6b00d6700d6307c6f07c6b07c6707c6300c5f00c5b00c5700c5303b6f03b6d03b6b03b6703b6503b6300b5f00b5b00b5700b5303b4f03b4b03b4703b4303a6703a6603a6500a5f00a5e00a5b00a5a00a5700a5600a5300a5207a4f04a4e07a4b07a4a07a470ba4607a4304a4203a3f03a3e02a3b02a3a03a3702a3603a3303a320796f0996d0296b0796707965029630095f0095b00957009530994f0294b09947029430393f0293b00937029330792f0792d0292b02929079270992502923029210786f0186b07867018630085f0085b00857008530c84f0184b0f847018430383f0183b03837018330782f0782d0182b01829078270882501823018210281f0181b098170181303a6c04a6803a6403a6004a4c0ba440cb5c0bb540ca7c04a3c04a5c0ba480ca4000d6f00d6b00d6700d63b946f0cc6b0ec670cc6300c5f00c5b00c5700c5303b6f03b6d03b6b03b6703b6503b6300b5f00b5b00b5700b5303b4f03b4b03b4703b4303a6f03a6e03a6d00a5f00a5e00a5b00a5a00a5700a5600a5300a520ca4f04a4eb824b0ba4ab72470ba460ca4304a4203a3f03a3e02a3b02a3a03a3702a3603a3303a320996f0996d0296b0996709965029630095f0095b00957009530994f0294b09947029430393f0393e0293b0093702933039320992f0592d0292b02929099270592502923029211286f0186b0e867018630085f0085b00857008530c84f0184b12847018430383f0183b03837018331282f0882d0182b01829128270882501823018210281f0181b098170181300d6f00d6b00d6700d630bc6f0bc6e04c6b0bc6704c630cc6200c5f00c5b00c5a00c5700c5600c5303b6f03b6b03b6703b6300b5f00b5b00b5700b5303b4f03b4d03b4b03b4703b4503b430ba6f0ca6e0ba6b07a6a0ba6707a660ba630ba6200a5f00a5e00a5b00a5a00a5700a5600a5300a5203a4703a4603a4503a3f03a3e02a3b02a3a03a3702a3603a3303a320996f0296b09967029630095f0095b00957009530494f0694d0294b0694706945029430393f0293b00937029330692f0692d0292b02929069270692502923029211286f0186b12867018630085f0085b00857008530484f0184b018490b84701843018410383f0183b03837018330b82f0882d0182b018290b8270882501823018210281f0181b098170181300d6f00d6b00d6700d63be46f0cc6bbb4670cc6300c5f00c5b00c5700c5303b6f03b6e03b6bba36a03b6703b6603b63b636200b5f00b5e00b5b00b5a00b5700b5600b5300b5203b4f03b4e03b4bb534a03b4703b4603b4304b4203a6f03a6b03a6703a6300a5f00a5b00a5700a5303a4f03a4b03a4703a4302a3f02a3e02a3d0996f0296b09967029630095f0095b00957009530994f0294b09947029430393f0393ea613d0392f0392e0292b029290292303922029211286f0186b12867018630085f0085b00857008530c84f0184b12847018430383f0883d0183b01839038370383501833018310382f0182b03827018230281f0181b098170181304c6d04c6a0dc6604c650bb6e02b6a02b6602b6200b5e00b5a00b5600b5204b4e02b4a02b4602b4204a4e0aa4904a4204a4104a4003a3d09a3903a3504a310c96e029620095a009560293d0293902935029310292d0292a03926029250883d01839088350183104d7d04d7a0dd7604d750dc7e04c7d00c6e00c6a00c6600c6204c5e04c5d04b5e0ab5904b5204b5104b5003b4d0ab4903b4504b410ca7e02a7200a6a00a6602a4d02a4902a4502a4102a3d02a3a03a3602a350e97e0297a07976029720096e0096d0096c0096a0096602965ab164009620495e0295a04956029520494e0294d0494c0294a02949029480494602945b31440294202941029400c93e0293d0292e0292d0484d0184908845018410281d01819088150181100d6f00d6b00d6700d6304c6f04c6b04c6704c6300c5f00c5b00c5700c5303b6f03b6b03b6703b6300b5f00b5b00b5700b5303b4f04b4e03b4d02a6f0ca6e02a6b02a6702a6302a6200a5f00a5b00a5a00a5700a5600a5302a4f02a4b02a4702a4302a3f02a3d02a3b02a3702a3502a330296f0296b02967029630095f0095d0095b0095702955009530294f0294b0294a0294704946029430293703936029350292f0292e0292d1286f0186b0e867018630085f0085b00857008530484f0184b04847018430383f0183b03837018330282f0182b02827018230281f0181b028170181300d6f00d6b00d6700d6304c6f0dc6e04c6b04c6704c6304c6200c5f00c5b00c5a00c5700c5600c5304b6f04b6b04b6704b6300b5f00b5b00b5700b5303b4f03b4e03b4d02a6f0ca6e02a6b02a6702a6302a6200a5f00a5b00a5a00a5700a5600a5302a4f02a4b02a4702a4302a3f02a3d02a3b02a3a02a3704a3602a3502a330296f0296b02967029630095f0095d0095b0095702955009530294f0294d0294b0294a029470494602945029430293f0293d0293b0293a02937049360293506934029330292f0292e0292d0e86f0186b0e867018630085f0085b00857008530484f0184b04847018430483f0183b0483a0483704836018330282f0182b02827018230281f0181b028170181302d6a02d6602c6e02c6d00c5e00c5d00b4d00b4509a4d0ca4507959079510a949099410c92e0c92202d6f02d6e02d6d00c6f00c6b00c6700c6300c5f00c5d00c5b00c5700c5500c530db6f0cb6b0db670cb6309b5f0cb5b0cb5709b5300b4f00b4b00b4700b4303a6f0aa6b03a670aa6303a5f03a5d0aa5b03a5703a5509a5300a4f00a4b00a4700a4303a3f0ca3e0aa3b03a370aa330ca320296f0296b0296a02967079660296302957af156029550094f0094d0094b0094702945009430293f0293b02937029330292f0992e0292d0e86f0186b0e867018630985f0185b14857018530084f0084b00847008430c83f0183b0d837018330a82f0182b03827018230281f0181b028170181302d6f02d6e02d6d00c6f00c6b00c6700c6300c5f00c5d00c5b00c5900c5700c5500c5300c510db6f0db6d0eb6b0db670db650eb630db5f0bb5d0eb5b04b590db570bb550eb5304b5100b4f00b4b00b4700b4303a6f05a6b05a6903a6705a6305a6103a5f03a5d05a5b05a5903a5703a5505a5305a5100a4f00a4b00a4700a4303a3f0aa3b03a370aa330296f0296b029690296702963029610295f0295d0295b02959029570295502953029510094f0094b00947009430293f0293b02937029330292f0292b02927009230e86f1486d0186b0e8670e865018630e85f0885d0185b018590e8570885501853018510084f0084b00847008431483f0183b0d837018330a82f0182b03827018230281f0181b028170181302d6f02d6e02d6d00c6f00c6d00c6b00c6900c6700c6500c6300c6100c5f00c5b00c5700c5307b6f0bb6d07b6b04b6907b6707b6507b6304b6107b5f0db5d07b5b07b5707b5507b5300b4f00b4b00b4700b4303a6f03a6d07a6b07a6903a6703a6507a630aa6103a5f07a5b07a5903a5707a530aa5100a4f00a4b00a4700a4303a3f0aa3b03a370aa330296f0796e0296d0296b029690296702965029630296202961029600295f0795e0295b02959029570295302952029510094f0094b0094a0094700946009430293f0293b02937029330292f0292b02927009230786f0786e0886d0886c0186b018690786707865018630786201861018600785f0f85d0185b0785707855018530084f0084b00847008430f83f0183b0d837018330a82f0182b03827018230281f0181b028170181304c6d04c6a0dc6604c650dc5e04c520db6e04b6d1db5e04b5a1eb5604b5204b4e04b4d0aa4904a4103a3d0aa3903a3504a310293d0293902935029310483d0183908835018311ed6e1dd6204c6a0dc660dc5e04c5d04c5504c521eb6e04b6a0eb6604b620db5604b5504b4e04b4d0aa4904a4103a3d0aa3903a3504a310293d0293902935029310483d0183908835018311ec5f0ec5b0ec571dc530db5f0eb5b0db57ab3530db4faa34b0db471db4303a5f0aa5b03a570aa5300a4f0aa4b00a4700a4303a3f0aa3b03a370aa330295f0295b02957029530094f0294b00947009430293f0293b02937029330292f0292b02927009231485f0185b0e857018531484f0184b14847018431483f0183b0d837018330a82f0182b03827018230281f0181b02817018130bc6d0ec6a0bc660bc650bb6e0bb6d00b5e00b5a00b5600b5204b4e0eb4d02b4a02b4602b4502b4402b420aa490aa4103a3d05a3903a3505a310293d0293902935029310883d01839088350183100d6f00d6b00d6700d630bc6f0bc6e0bc6b07c6a0bc6707c660bc63a846200c5f00c5e00c5b00c5a00c5700c5600c5300c520bb6f04b6b0eb6a0bb670bb6604b6300b5f00b5b00b5700b5302b4f02b4e02b4d03a6f0aa6b03a670aa6300a5f00a5b00a5700a5303a4f04a4e03a4d0aa4b06a4903a4703a450aa430ba4206a4106a4003a3f04a3e0aa3b0aa3903a3704a3304a320aa310296f0296b02967029630095f0095b0095a0095700956009530294f0294d0294b02949029470294502943029410293f0293b029390293702933029310292f0292b02927009231486f0186b0e867018630085f0085b00857008530b84f0884d0184b018490b8470884501843018410483f1483d0183b0b8370b835018330a82f0182b03827018230281f0181b028170181300d6f00d6b00d6700d630cc6f0cc6b0cc670cc6300c5f00c5b00c5700c5303b6f03b6b03b6703b6300b5f00b5b00b5700b5303b4f03b4b03b4703b4309a6f05a6e09a6b07a6a09a6707a6609a6305a6200a5f00a5e00a5b00a5a00a5700a5600a5300a5209a4f04a4e09a4b06a4a09a4706a4609a4304a4200a3f00a3e00a3d0296f0996e0296b0296702963029620095f0095b0095a0095700956009530294f0294b02947029430293b0293a02939029370393600933009310292703926029250e86f0186b0e867018630085f0085b00857008530c84f0184b0c847018430383f0183b03837018330982f0882d0182b0982a01829018280982709826088250882401823018210281f0181b028170181300d6f00d6b00d6700d630dc6f0ec6b0dc67b246300c5f00c5b00c5700c5303b6f0ab6b03b670ab6300b5f00b5b00b5700b5303b4fb134e0ab4b03b470ab43b034202a6fae26e02a6b02a6702a6302a6200a5f00a5b00a5a00a5700a5600a5302a4f02a4b02a4702a4302a3f02a3d02a3b02a3a02a3703a3602a350296fad16e0296b0296a02967ac16602963029620095f0095e0095d0095c0095b0095a009570095602955a915400953009520294f0494e0294b0294a02947a714602943029420293fa613e0293d0292f0292e0292d1486f0186b0e867018630085f0085b00857008531484f0184b0d847018430a83f0183b03837018330282f0182b02827018230281f0281d0181b018190281708815018130181101e7e01e7d04d7e04d7d04d6e04d6d04d6c01d6a01d6901d6801d6601d6501d6401d6201d6101d6000c6d00c6900c6500c6100c5d00c5900c5500c5107b7a04b7907b7604b7101b6d08b6a04b6904b6808b660bb650bb6404b6107b5607b5503a6d0ea6903a6505a6103a5d0ea5903a5505a510ea390ea310896d029690c965029610695d0295917955029510187a01879078760187107866018650185d0185a0185901858088560185508854018510183a088360882e018220881e0181201e7e01e7d00d6d00d6900d6500d6104c7d04c7a07c7604c7504c6d04c6a04c6904c6808c6604c650fc6401c610fb7e04b7d08b6e04b6d08b6c01b6a01b6901b6801b6601b6501b6401b6201b6101b6000b5e00b5a00b5600b5204b4e04b4d03a6d0ea6903a6505a610ea4904a4103a3d0ea3903a3504a310896d029690c965029610493d0293917935029310187a01879078760187107866018650184a048460183d0183a0183901838048360183508834018310882e018220881e0181204d6f04d6d01d6b01d6901d6701d6501d6301d6100c6f00c6d00c6b00c6900c6700c6500c6300c6100c5f00c5b00c5700c5308b6f08b6e08b6d0bb5f0bb5e04b5b01b5704b530fb5200b4f00b4b00b4a00b4700b4600b430ba6f03a6d0ba6b0aa690ba6703a650ba630aa610fa5f0fa5b0fa570fa5300a4f00a4b00a4700a4304a3f0ba3b0ba3704a330b96f0696d0b96b029690b967069650b963029610d95f0d95b0d9570d9530094f0094b00947009430493f0b93b0b937049330d92f0d92b0d9270d9230186f0186d0186b01869018670186501863018610085f0185b01857018530084f0084b00847008430183f0183d0183b0183701835018330182f0182b01827018230181f0181b018170181301e7e01e7d00d6d00d6900d6500d6108c6d04c690fc6504c6103b7d05b7a05b7603b7503b6d05b6a05b6905b6808b6603b6503b6401b6103a7e03a7d03a6e03a6d03a6c01a6a01a6901a6801a6601a6501a6401a6201a6101a6000a5e00a5a00a5600a5204a4e05a4a16a4604a4207a3e05a3d0896d029690f965029610592d0292917925029210187a01879078760187107866018650184a088460883e018320182d0182a0182901828058260182508824018210881e0181200d6f00d6b00d6700d630ec6f0ec6b0ec670ec6300c5f00c5b00c5700c5303b6f05b6e01b6b03b6705b6305b6200b5f00b5b00b5a00b5700b5600b5303b4f0ab4b03b470ab4301a6f01a6e01a6b01a6a03a6703a6601a6301a6200a5f00a5e00a5b00a5a00a5700a5600a5300a520aa4f04a4e0aa4b0aa4a0aa470ba460aa4304a4205a3f05a3e05a3d0e96f0e96b0e9670e9630095f0095b00957009531894f1494b18947149430a93f0393b039370a9330a92f0992d0a92b029290a927099250a923029210086f0186b01867018630085f0085b00857008530184f0184b01847018430183f0183d0183b0183701835018330182f0182d0182b01829018270182501823018210181f0181b018170181301e7e01e7d00d6d00d6900d6500d610ec7e0ec7208c6d04c690bc6504c6100c5a00c5603b6d0ab6903b6505b6104b4e03b4d03b4504b420ea7e07a7a07a7605a7208a6e08a6d08a6c08a6a0aa690aa6808a660ea650fa6405a6205a6105a6000a5e00a5a00a5600a5203a4603a4504a3e04a3d0896d029690c965029610692d0292917925029210187a01879088760187108866018650184a088460883e018320882e0182d0882c01829018250182201821018200881e01812 19 524287 7 127 11 2047 20 1048575
def cc_43_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x8303cfe4f9e176b9fc66d4d6cdf957e7b2c66d529c69a1651af2a03653ec34760f0d0f6991a02df8859a48ac4e1344920db640a2080028ff811f90c319b44875884980f724103d806b38001a 0x3b6d05b6a05b6603b6503a6e03a6d00a5e00a5a00a5600a5204a4e04a4a04a4604a4212a3e05a3d0294d029450292d0292902925029210582d0582a08829158280582608825088240582100c5f00c5b00c5700c5304b5f04b5b04b5704b5300b4f00b4b00b4700b4312a5fdf25b12a57de25300a4f00a4b00a4700a4304a3f04a3b04a3704a330295f0295b02957029530094f0094b00947009430293f0293d0293b0293702935009330292f0292b02927029230885f0885b08857088530084f0084b00847008430483f0183b04837048330882f0882b08827088230281f0181b028170281300d6f00d6b00d6700d6304c6f04c6b04c6704c6300c5f00c5b00c5700c5315b6ff736b15b67f536300b5f00b5b00b5700b5304b4f04b4b04b4704b4302a6f02a6b02a6702a6300a5f00a5b00a5700a5302a4f02a4d02a4b02a4a02a4704a4602a4502a3f02a3b02a3702a330296ff016e0296b0296a02967ef16602963029620095f0095e0095d0095c0095b0095a009570095602955e115400953009520294f0494e0294d0293fe013e0293b0293a029370393602933029320292f0292e0292d1486f0186b14867018630085f0085b00857008530484f0184b04847018431483f0183b14837018330282f0182b02827018230281f0281d0181b0281a0181901818028170281608815dd014018130181104e7e04e7d00d6d00d6900d6500d610cc7a04c790dc7604c710dc660cc6503b6d0ab6903b6505b610ab490ab410ea7e07a7a07a7605a720ba6e0ca6d0ba6c0ca6a09a6909a680da660ca6515a6405a6205a6105a6000a5e00a5a00a5600a5204a4e06a4a0ba4604a4202a3e02a3d0c97e0d9720696d0296909965029610095a009560393a02939039360293103926039250886d0186908865018610882d0c82a01829018280c82608825d20240182105d6f05d6e05d6d00c6f00c6b00c6700c6300c5f00c5d00c5b00c5900c5700c5500c5300c510eb6f0cb6b0eb670cb630eb5f0bb5d0cb5b04b590eb570bb550cb5304b5100b4f00b4b00b4700b4303a6f05a6b05a6903a6705a6305a6103a5f03a5d05a5b02a5903a5703a5502a5302a5100a4f00a4b00a4700a4303a3f0aa3b03a370aa330996f0996d0296b0996709965029630395f0395d0295b02959099570395502953029510094f0094b00947009430993f0293b09937029330092f0292b03927029230e86f0186b0e867018630e85f0885d0185b018590e8570885501853018510084f0084b00847008430c83f0183b15837018330a82f0182b03827018230281f0181b098170181300d6f00d6b00d6700d6307c6f07c6b07c6707c6300c5f00c5b00c5700c5303b6f07b6b03b6705b6300b5f00b5b00b5700b5303b4f0ab4b03b470ab4307a6707a6607a6500a5f00a5e00a5b00a5a00a5700a5600a5300a5207a4f04a4e07a4b06a4a07a4706a4607a4304a4207a3f0aa3e07a3d0796f0796e0296b0796702963079620095f0095b0095a0095700956009530994f0294b09947029430093f0293b03937029330792707926099250786f0186b07867018630085f0085b00857008530c84f0184b0c847018430a83f0183b03837018330782f0782d0182b0782a01829018280782707826088250882401823018210281f0181b098170181307d6f07d6e07d6d00c6f07c6e00c6d19c6c00c6b00c6900c6700c6500c6300c6200c6100c6000c5f00c5b00c5700c5307b6f0bb6d07b6b04b6907b6707b6507b6304b6107b5f07b5b07b5707b5300b4f00b4b00b4700b4303a6f03a6d02a6b02a6903a6703a6507a6302a6103a5f07a5b07a5903a5707a530aa5100a4f00a4b00a4700a4303a3f0aa3b03a370aa330796f0796e0396d0396c0296b0296903967039650296307962029610795f0795e0995d0295b079570795502953079520094f0094b0094a0094700946009430993f0293b09937029330092f0292b03927029230786f0886d0186b01869078670786501863018610785f0185b07857018530084f0084b00847008430c83f0183b0f837018330a82f0182b03827018230281f0181b098170181300d6f00d6b00d6700d630bc6f0bc6e0bc6b07c6a0bc6707c660bc630cc6200c5f00c5e00c5b00c5a00c5700c5600c5300c520bb6f04b6b0bb6704b6300b5f00b5b00b5700b5306b4f06b4e06b4d03a6f0aa6b03a670aa6300a5f00a5b00a5700a5303a4f03a4d02a4b02a4903a4703a450aa4302a4103a3f0aa3b0aa3903a3704a330aa310996f0296b09967029630095f0095b0095a0095700956009530694f0394d0294b02949039470394502943029410493f0693d0293b0693706935029330092f0292b03927029231586f0186b0e867018630085f0085b00857008530b84f0884d0184b018490b8470884501843018410483f0183b0b837018330a82f0182b03827018230281f0181b098170181302d6f02d6e02d6d00c6f00c6b00c6700c6300c5f00c5d00c5b00c5700c5500c530cb6f0cb6b0cb670cb6309b5f09b5b09b5709b5300b4f00b4b00b4700b4303a6f0aa6b03a670aa6303a5f03a5d09a5b09a5a03a5709a5603a5509a5300a4f00a4b00a4700a4303a3f0aa3b03a370aa330996f0996d0996b0796a099670796609965099630395f0395d0995b0795a09957099560395503954099530094f0094b00947009430993f0993b09937099330292f0292e0292d0e86f0186b0e867018630985f0185b09857018530084f0084b00847008430c83f0183b0c837018330a82f0182b03827018230981f0181b0981a09817098160181300d6f00d6b00d6700d630dc6f0cc6b0dc670cc6300c5f00c5b00c5700c5303b6f0ab6b03b670ab6300b5f00b5b00b5700b5303b4f0ab4b03b470ab430ea6f09a6b07a6a0ea6707a6609a6300a5f00a5b00a5700a530ca4f09a4b0ca4709a4302a3f02a3e02a3d0296f0996e0296d0095f0095b0095a0095700956009530294f0294b02947029430293f0293b0293a029370393602933029270e926029250e86f0186b0e867018630085f0085b00857008530c84f0184b0d847018430a83f0183b03837018330982f0182b0e82a0e8270e826018230281f0181b028170181300d6f00d6b00d6700d630cc6f0cc6b0cc670cc6300c5f00c5b00c5700c5303b6f0ab6b03b670ab6300b5f00b5b00b5700b5303b4f0ab4b03b470ab4309a6f0ea6e09a6b09a6a09a670ea6609a6309a6200a5f00a5e00a5b00a5a00a5700a5600a5300a5209a4f0ca4e09a4b09a4a09a470ca4609a4309a4202a3f02a3e02a3d0996f0996e0296b09967029630e9620095f0095b0095a0095700956009530994f0294b09947029430293b0393a02939039370393602933029310392703926039250186f0186b01867018630085f0085b00857008530184f0184b01847018430183f0183b0183701833018270982601825088240181f0181b018170181300d6f00d6b00d6700d630cc6f0cc6b0cc670cc6300c5f00c5b00c5700c5303b6f0ab6b03b670ab6300b5f00b5b00b5700b5303b4f0ab4b03b470ab4308a6f0ea6b08a670ea6300a5f00a5b00a5700a5308a4f0ca4b08a470ca4302a3f01a3b03a370aa330996f0e96e0996b0996a099670e96609963099620095f0095e0095b0095a009570095600953009520994f0c94e0994b0994a099470c94609943099420293f0293e0293d0192f0192e0192d0192c0986f0986e0286b09867028630e8620085f0085b0085a0085700856008530984f0284b09847028430283b0383a02839038370383602833028310982f0282b038270182303817038160381504d6e04d6d00c5d00c5900c5500c510cb6a04b690db6604b610db560cb5503a5d0aa5903a5505a510aa390aa310895d0895908955089510685d02859098550285100c5f00c5b00c5700c53d235f0cb5b0eb570cb5300b4f00b4b00b4700b4303a5f0aa5b03a570aa5300a4f00a4b00a4700a4303a3f0aa3b03a370aa330895f0895b08957089530094f0094b00947009430893f0893b08937089330292f0192b03927089230985f0285b09857028530084f0084b00847008430983f0283b09837028330082f0282b03827028230881f0281b038170181300d6f00d6b00d6700d63db46f0cc6b0ec670cc6300c5f00c5b00c5700c5303b6f0ab6b03b670ab6300b5f00b5b00b5700b5303b4f0ab4b03b470ab430ea6fda26e09a6bd926a0ea67d826609a6305a6200a5f00a5e00a5b00a5a00a5700a5600a5300a520ca4f04a4e09a4b06a4a0ca47d724609a4304a4202a3f02a3e02a3d0996fd616e0296b0996702963d51620095f0095b0095a0095700956009530994f0294b09947029430293b0393a02939039370393602933029310392703926039251886f0186b0e867018630085f0085b00857008530c84f0184b18847018430a83f0183b03837018330982f0882d0182bd402a018290182815827d302608825d102401823018210281f0181b09817018130dc6e04c6200c5a00c5602b6e02b6a07b6602b6200b5e00b5a00b5600b5204b4e02b4a02b4602b4203a4e04a4203a3d03a3903a3503a310293d0293902935029310392e029220883d0183908835018310dd7e04d7d04d7504d7200d6a00d660dc7604c7500c6e00c6a00c6600c6204c5e04c5d03b5e04b5203b4d03b4903b4503b4102a4d02a4902a4502a4103a3e02a3d02a3502a320e97e0297a07976029720096e0096a00966009620495e0295a04956029520494e0294d0494c0294a02949029480494602945cf14402942029410294003936029350292e0292d0484d0484a0184901848048460884512844018410281d01819088150181103a4e04a4203a3903a31c716e029620095a009560494e029420993e0293d03926029250983e098320281d088150bb6e02b6a02b6602b6200b5e00b5a00b5600b5204b4e02b4a02b4602b4203a4e04a4203a3d03a3903a3503a310293d0293902935029310292d029250883d01839088350183104d7d04d7a0dd7604d750dc7e04c7d00c6e00c6a00c6600c6204c5e04c5d03b5e03b5904b5203b5104b5003b4d03b4903b4503b4102a4d02a4a02a4902a4804a4602a45cd24402a4103a3e02a3d02a3502a32c917e0297a07976029720096e0096a00966009620495e0295d0495c0295a0495602955c2154029520494e0294d0494c0294a02949029480494602945cc14402942029410294003936029350292e0292d0484d0184908845018410281d01819088150181100d6f00d6b00d6700d6304c6f0dc6e04c6b04c6704c6304c6200c5f00c5b00c5a00c5700c5600c5304b6f04b6b04b6704b6300b5f00b5b00b5700b5303b4f03b4e03b4d02a6f02a6b02a6702a6300a5f00a5b00a5700a5302a4f02a4b02a4702a4302a3f02a3d02a3b02a3702a3502a330296f0296b02967029630095f0095b00957009530294f0294b0294a0294704946029430293704936029350292f0292e0292d1286f0186b0e867018630085f0085b00857008530484f0184b04847018430483f0183b0483a0483704836018330282f0182b02827018230281f0181b028170181304c680bc640bb6c02b6802b6402b6002938c71340dc6c04c600bb64018381283404b5804c680dc640db7c0bb6c02938c713402d6f02d6e02d6d00c6f00c6b00c6700c6300c5f00c5d00c5b00c5900c5700c5500c5300c510db6f0eb6b0db67c93630db5f0bb5dc835b04b590db570bb55c635304b5100b4f00b4b00b4700b4303a6f03a6d03a6b03a6703a6503a6303a5f03a5d03a5b03a5903a5703a5503a5303a5100a4f00a4b00a4700a4303a3f03a3b03a3703a330296f0296b029690296702963029610295f0295d0295b02959029570295502953029510094f0094b00947009430293f0293b02937029330292f0392e0092b0292702923029221286f0186b0e867018631285f0885d0185b01859128570885501853018510084f0084b00847008431283f0183b0d837018330382f0182b03827018230281f0181b028170181302d6f02d6e02d6d00c6f00c6d00c6b00c6900c6700c6500c6300c6100c5f00c5b00c5700c5307b6f0bb6d07b6b04b6907b6707b6507b6304b6107b5f07b5b07b5707b5300b4f00b4b00b4700b4303a6f03a6d03a6b03a6903a6703a6503a6303a6103a5f03a5d03a5b03a5703a5503a5300a4f00a4b00a4700a4303a3f03a3b03a3703a330296f0296d0296b02969029670296502963029610295f0295b029590295702953029510094f0094b00947009430293f0293b02937029330292f0092b02927029230786f0886d0186b01869078670786501863018610785f0185b07857018530084f0084b00847008430f83f0183b0d837018330382f0182b03827018230281f0181b02817018130bc6d0bc650bb6e0bb6d00b5e00b5a00b5600b5204b4e02b4a02b4602b4203a3d03a3903a3503a310293d0293902935029310883d01839088350183107c6a07c660bb6e04b6d00b5a00b560bb4e04b4d03a4e03a4904a4203a4103a3d03a3502939029310483d0883500d6f00d6b00d6700d630bc6f0bc6e0bc6b07c6a0bc6707c660bc63c346200c5f00c5e00c5b00c5a00c5700c5600c5300c520bb6f0bb6e04b6b0bb6704b63c236200b5f00b5b00b5a00b5700b5600b5302b4f02b4e02b4d03a6f03a6b03a6703a6300a5f00a5b00a5700a5303a4f03a4e03a4d03a4c03a4b03a4903a4703a4503a4304a4203a4103a3f03a3e03a3d03a3b03a3703a3503a3304a320296f0296b02967029630095f0095b00957009530294f0294d0294b02949029470294502943029410293f0293b029390293702933029310292f0092b02927029231286f0186b12867018630085f0085b00857008530b84f0884d0184b018490b8470884501843018410483f1283d0183b0b8370b835018330382f0182b03827018230281f0181b028170181300d6f00d6b00d6700d630dc6fce46b0dc67cb46300c5f00c5b00c5700c5303b6f03b6b03b6703b6300b5f00b5b00b5700b5303b4f03b4e03b4b03b4703b43ca34202a6f02a6b02a6702a6300a5f00a5b00a5700a5302a4f02a4b02a4702a4302a3f03a3e02a3d02a3702a3502a3302a320296fc516e0296b0296a02967c416602963029620095f0095e0095b0095a009570095600953009520294f0494e0294b0294a02947c114602943029420293703936029350292f0292e0292d1286f0186b12867018630085f0085b00857008531284f0184b0d847018430383f0183b03837018330282f0182b02827018230281f0281d0181b018190281708815018130181103a6e03a6a03a6604a6200a5e00a5a00a5600a5203a4e07a4a03a4603a4203a3e02a3a02a3603a3202939029310992d0292909925029210882d018290882501821 19 524287 7 127 11 2047 20 1048575
def cc_43_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x82af9fc9c7ba71d0bc661c5960462469634c544912d484ac11260a48c191f873a5b4b2ed2ca00a2a028a00939e24e00849e21200759e1d40474811d00473811927845be03db4001e 0x317c018b600c570062982ed7c096b60bb57025a9802d3c0169600b47005a183a97c154b60ea570552980293c0149600a47005218128fc054760ba370251982657c052b609957014a980253c012960094a004a3802518012860493f0149d8024dc052660492f0149582649c052469905f00c2d83a15c030a60084f0042580211c010860483f00c1d82e0dc030660a82f00c15bfc09c030460281f00c0d82605c0302612a6e01d3680e9940b4c400a5a0052b022938114840396601cb2802578012b400956004a90225381129408946044a10124f8172740b936024990164b80b25a0981d0140c8260540502203a6d02d35016998074ca0396e01cb6802578012b400956004a90225380b29a0894c02ca50225180b28a1694402ca10124f80b2740b9360249904a4b80b25a0581d0140c8260540502200c5f0062d80315c018a608b5f045ad822d5c116a600b4f005a5802d1c016860ba5f0252d82e95c094a600a4f0052580291c0148602a3f00d1d8228dc094661295f7e8ad84a55df82a60094f004a580251c012860893f0449d8224dc112660492f05c9582e49c092460985f0142d82615c050a60084f0042580211c010860483f00c1d8220dc050660482f0141580209c050460981f0140d82605c0502600d6f006b580359c01ac606c6f0363701b1ae628d406c670363301b18e428c400c5f0062f00316c018b400c570062b00314c018a40bb6f025b582ed9c096c600b5f005ad802d5c016a602b4f015a700ad363e4df1826b87133c0898c014be00a5b0052b80294c0d49e06a4e01d26c049300d49606a490352380e9140d48606a4280120bf89000947e0ba3b05d1b8128cc132de0296b04cb380a58c012be0095b004ad00255c012ac00953024a78125380929a0493f0249f00a4ec05272029330249900a4c41325e0292b04c9380a48d300de0186b4603380618c010be0085b0042b80214c0d09e0684e04426bec13003096018490342381a114030860684200c208061000907e8403d00c1d82e0dcdc06a018332f0178060ac4204e018230140f80606c1302e0181302da600ad10074e802a3c01db680ed94054dc02a6a01d3300a988014bc00a5a0052b0029480949c04a4a025230129080b47c02a3a0151b00a8c80525a029290149280a4841105a01829044128060842b8fc03c7d01e3a8171c8018d400c6601dbb00edd4016dc00b6a005b3002d88096bc04b5a025ab012d480b69c05b4d0152e80a968094ac02a550151e80a8e40546a02a317a0bf00a5e80f2ec02972004b70025b4012d80096a004b300a595d22c800962024af00a5741529c0294d054a600a5280728c0294501ca200a5080f27c0293d03c9e00a4e805272029387c89b00a4d5f0268029320149880a4c00525c0292d0a4268521141107a018390441a8060c40503a0281a00c0c8060600502c088156f80a006044076da05b6a02db300ed94074dc02a6a0153300a988014bc00a5a0052b0029480949c04a4a025230129080f47c02a3a0151b00a8c80529a0294a024a300a5140525a029290149280a4841105a1582a00c148060a03104c0882504412006084078fa05c7a02e3b00f1d4076fc03b7d005b7002da8016cc00b62025af012d68096ac04b520ada7016d34054ba02a5a0252b00a9540547a02a390151a80a8c5e62fc0297a03cbb00a5c8012dc0096d004b60025a8012cc02965738b2002588092bc0295d054a700a5280728c0294202c9f00a4f40b2780293a0149c80a4e00b26c029357b09a00a4c805262029300149700a4b40b07a0583a00c1c8060e00b06c088350a41a0060c40503a0281a00c0c8060600502c088156f00a006044076d805b6001d3a0569900b6e805b6801db200e9f0074d802a680153200a98003050148240adbe056db00b6c002a7c01d3a00e9900b6e805b680adb20569f0074d8018280a41200b5bc05adc02d6d006378031ac018ce00c630062f803174018b600c590062b803154018a600c51025b7812dac096d204b67025b1812d84096be04b5d025ad812d64096ae04b55025a9812d440169e00b4b005a3802d0c2b4de15a6d7a13585699c2b4caf32630ad2f80e975e44b605a590ad2b80e955e24a605a510052780292c0148e00a430251f8128ec0946e04a33014b780a5ac052d202967014b180a584052be0295d014ad80a564052ae02955014a980a5440129e0094b004a380250c0527e0293b0149b8024cc0525e0292b0149380a48c290de0186b0a43380618c290be0885d00c2d806164290ae0885500c298061440109e0084b0042380210c0907e0183b0241b8060cc2905e0182b0a41380608c0503e0181b0140b80604c05ade02d6e016b68031bc018da00c6b0063480319c018ca00c630063080317c018b600c5700629812dbc096da04b6b025b4812d9c096ca04b63025b0812d7c096b604b59025ab812d4c096a200b4f005a5802d1c0168607a6f01d3681e9ac0f4d207a6701d3281e98c154c207a5f0752e81e96c0f4ae07a5503d2980293c0149600a47005218128fc0947604a370251980a5bc052da0296b014b480a59c052ca02963014b080a57c052b602959014ab80a54c052a20094f004a580251c012860293f0149d80a4dc012660292f0149580a49c052460786f044368061ac030d20786703c3280618c030c20785f00c2d81e15c030a60084f0042580211c010860483f00c1d8120dc030660e82f00c1583a09c030460281f00c0d80a05c030261bd6e0deb686f1a8378d219c660de30867158338aa04b5d025ac812d54096a204b49005a080e975dc4b203a5502d28b98924374820295d014ac80a554052a20094d004a280a4e80926c0885d00c2c822154030a219d6e0deb68671b8378da19c5e0ce2c86f148378a219b6e025b6836db0096d204b65025b1012d84096c003a6d0cd3480e995d84c20296d014b480a594052c20293a0249b0221b4030d20886500c30856db8076da03b6502db1394d682b6ac03a6601d3286e978334b4ea2560dd290129380949404a46025210168f80b47a0294a024a300a4b40525202925014908520f42906a0882d00c148220940304203b6d02db5016d98076ca03a6e01d3686e9780b4b4e825602d290129380949404a46025210568f80b47a0294a024a300a4b40525202925014908160b40b0540182900c140160981104a1482400c108569500b46805a580ae363995b837ac4e536a0adb3056d78076ba03b550dda93909b8334d4e326602d3100e958074aa04a4e025250129180948415a3e0dd1e80a5280928c0292d0149480a494052420882d00c1482209403042ed45f0de2dbad15c378a604b5f025ad812d5c096a600b4f025a5802d1c0168615a5f7492d85695dce4a615a4f7112585691c3748604a3f0251d8128dc094660295f014ad80a55c052a60094f014a580251c012860293f0149d80a4e80526e049360049980a4bc05256029270149185217c030b61485700c2985213c030961484700c218120fc030760483700c198520bc030561482700c1180a07c030360281700c098035bc01ad600d67006b18131bc098d604c670263180317c018b600c570062980edbc156d60ab6a01db383ad98156c600b5f005ad802d5c016a603b4f025a7012d2c0768e04b43025a102a9bc0b4dc0aa6b03d3502a99c0f4cc0aa6302d3100297c014bc00a5b0052d00295c014ac00a530052901293c0949c04a4b01d2500e91c0748c04a430252100a8fc0547c02a3d014b780a5ac052ce02963004af80256c012ae00953014a780a52c0528e009430149f80a4ec05272029370149980a4c40525e0292d0149580a4a40524e029250149180a4841d0de0186b0743380618c010be0085b0042b80214c0909e0184b0242380610c1507e0183b01c1b8060cc1505e0882d00c158060a41504e0882500c118060840503e0181b0140b80604c256dc03b6d01db2816d88016b400b5601d3300e994014bc00a5a0052b0029480949c04a4a025230129080b47c05a3d014a680a5140525a029290149280a4841107a08835044168220a41104a08821 18 262143 7 127 11 2047 21 2097151
def cc_43_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xc002dfa0ef60f7904bc40da08684994200a041cba922a6715008a40c3c2e1e00fd2467ae324319004c8006341b16096846b38157c42ba09551097a636ea13ef022fa0022 0x3b4002d1800a4c0110780183001da6016d023c4880ec6801e300169923449807a40094260061000769805b40035220168f00b4b006b6e01db500ed980d6c400b5e005ad002d58016a404b4e015a500ad18096851a26e02d31002968014ac06a3e01d1e80e8f00b47203a3502d190168c40927a029390249a80a4c41107a018390441a8060c4c005a24025036bf01f5e80daed1d572006b70035a801acc00d620162f00b176386fc03b7d01dba816dc8016d400b66035af00ed74076b806b5901daa81ad48156a20ab5001d3b00e9d4014dc00a6a005330029880d4bd1b25d8c92e01a9680d4b206a580352b01a9540d4a806a5203d2881e9400949c0ba4a05d230129080b47c05a3d004b5002598092bc0495d024a700a524092840294104c9680a4a41324a029210342f022175fa0b8018590342a81a148030a2018500c426862114be07a23035044168060a41104a01821025a403a4c00306006c6e03e3501b19a268c406c5e0d62d01b15a2e8a402b4e015a680e9380749a03a4c01d2480e9140d48403a41075204585782b2a40494e024a68124f805272049320149881a1381109a1284c00c2481a1140d0840184100c2004a0f42506a06b6e03db501ad980d6c400b5e005ad002d58016a403b4e015a500ad240568c03b4201da080ed00074dc05a620052d0029580747c03a3d01d1c80e8d40d46403a3103518002568012ac0494e014a4812508052820493e0249e80a4e40726a039320149880a4c02509a128450c41f0220f411078018390441a8560c803062018300ac1680e094074a91357c006b802f1f0098e11237c01d1e0168c0132f8029708803e0061c00d6dc08b6a035b483eda00d6cc08b62035b0822d800d6bc07b5a035ab440d480169c00b4a005a3002d08114dc08a620151f00a8f40727c0393d01c9e00e4e40726a0693201c9883a4c001094008460241f0120f40905c028290241100a08407cfd0667d01ebf0035f62aaf800d79006ba8035c801ae200d7001e3f01b1f40d8f803c7a01e3c80f1e0078ec03c7501e3a00f1c80d8e3144700363701f1a80d8cd114620062f003168018ac00c5201dbf02edf4176f803b7901dba80edc8096e204b70015a700ad34074fc03a7d01d3700e9a40b4c403a610052d0029580749c03a4d01d2600e9240748a06a4201d2083a900072fc0997d04cbe00a5e4072ea03972014b880a5c0012b400956024a70125340927c029390249900a4c4070fc0887d8783e0061e4070ea0387200c388061c00d09c0884d094260061240d08a0684200c208061002507a128350ac1680e0940b69003b440252e02e9500749805a4801d22016900052500992400c14414090074790b03c00d1e01a4f21626006a3c0441e00edb80d6d406b6601db1002d78016b400b56005a9012d380569402b46025a10169a80b4cc06a3e01d1e80e8f00d47203a358611901e8c4012b4009560249e80a4e40926a029318501f0220f411078018390441ac240c8030620183001d1e00ed70156a10725c0352c01a9500f4a01285c00c280168e00746805a5a02d2b0224f41126a0084a004230120f80906406c6e03e3501b19a0a8c400c5e0062d003158018a402b4e015a68169a80b4cc06a4e01d2680e9300d49203a450352102a904154800694e044a68225300d29206945034a1022506082800893d0449a802168010ac0484e024268120f805072048320141881b5f80faf406d7686ab90035b801ad400d66006b100b178058ba03b7d02dbd016dd8076ea06b5e01dae80ed700d6b203b55035a902ad44156a003a7e01d3e8029b8014d400a660053101a9780b4bb0825c02d2d0169640b4b006a5602d2a81a9500b4a405a5102d280129380b49a04a4c02d2502e9180b48a0ba44025214188f80b47a0096a004b3012578092ba0494e014a4812508052820592d02c9500a4a4052500592604c92826490052420685e0442ebf0170030b20685503429006144030a01884d0c4228160b40b0540182900c140160981104b0302400c1080317c018b600c570062982ed7c096b60bb57025a9802d3c0169600b47005a180e97c074b603a5701d2980293c0149600a470052180e8fc0547603a3701d1982657c052b609957014a980253c0129600947004a18124fc05276009370149980e4bc05256039270149184a17c030b61285700c2980213c0109600847004218120fc030760b83700c1980e0bc030560382700c1180a07c030360981700c098035bc01ad600d67006b182f1bc098d60bc670263180317c018b600c570062980edbc1d6dc0ab6b055b500ed9c1d6cc0ab63055b1002d7c016bc00b5b005ad002d5c016ac00b53005a900ed3c0969c0ab4b055a500ed1c1768c04b43025a102a9bc0b4dc0aa6b03d3502a99c0f4cc0aa6302d3100297c014bc00a5b0052d00295c014ac00a530052900e93c0749c02a4b0152502a91c0548c04a4301d2101a8fc0d47c06a3d04cb780a5ac132ce02963004af80256c012b400957004ab00254c0929e0294b004a380a50c1327e0993d0149d80a4e40726e099350149980a4c40925e0492d0149580a4a41324e049250149180a4841d0de0186b0743380618c010be0085b0042b80214c0909e0184b05c2380610c1507e0a83d00c1d8060e40706e2203500c198060c41505e0882d00c158060a41504e0882500c118060840503e0181b04c0b80604c116dc0eb6a045b303ad88016bc00b5a005ab002d480769c0bb4a045a3012d08154d40ea6600d1f0068f4012b40095604c9e80a4e41126a0293100c3502219803094088460441f0060f41105c0182900c110060840503c01812 17 131071 7 127 11 2047 21 2097151
def cc_43_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x96e7a38c680dadcfe773c05ae4262d198a8161629506b45fc4df712af9c746f1ce0471841c4046f831be006b091ac0069831a40469001a0086702184305f041760c276d090180048 0x13f36e025b501ed98096c400b5e005ad002d58016a402b4e015a68169a80b4cc03a3d0551c80e8d4094620494d044a28124f41127208935024988121280509204846014208120d80d06a0881e044095051f8098f407c76026390031b8018d400c660063100b178058ba03b7d02dbd016dd8076ea03b4d055a480ed140968203a7e01d3e8029b8014d400a6600531012978094ba04a5c0252d0129580b4aa0da54025290129380949a04a4c025250169240b49004a4602d228369100948404a41025205008f80b47a0495a014ac812558052a204946034a28164b4052520992501490812174310aa0484d00c24822114030820582d02c150060a4030500582604412cf80900304200d6f006b580359c01ac604c6f0263581319c098c600c5f0062d80315c018a603b6f055b580ed9c156c600b5f005ad802d5c016a603b4f025a7012d2c0768e04b43025a102a9bc0b4dc0aa6b03d3502a99c0f4cc0aa6302d3100297c014bc00a5b0052d00295c014ac00a530052901293c0549c04a4b01d2500e91c0748c02a43015210128fc0947c04a3d04cb780a5ac132ce02963004af80256c012ae00953004a780a52c0928e0294304c9f8264f4052760393704c9a80a4cc0d25e0692d0149580a4a41324e069250149180a4841d0de0186b0743380618c010be0085b0042b80214c0909e0184b0242380610c1507e0183b01c1b8060cc1505e0882d00c158060a41504e0882500c118060840503e0181b04c0b80604c01ade00d6b006b380358c098de04c6b0263381318c018be00c5b0062b80314c096df5236e025b5812da8096cf51366025b1812d88016be00b5e005ad802d68016ae00b56005a9802d480569e02b4e015a6d3c9be944d7422679e93180297c014b600a570052981293c0949604a47025218128fc0747a04a3b9e11c8128dc0746a04a33025188265bc052d609967014b180257c012b600957004a980a52c0929402949024a381251805286029410249b8124d80d26a0992f0149582649c052469b06f00c35a3c19c030c60085f0042d80215c010a60484f0242680612c0908e6f04500c218120fc0907a0183b00c1c8120dc1106a0183300c189880bc030563002700c1180a07c030360981700c0980a8f02b8fc03c7d01e3a8171c8018d400c6601dbb00edd4016dc00b6a005b3002d88096bc0bb5a05dab012d480b69c05b4d00535002998094bc02a5d0152a80a9480547a02a390151a80a8c66e2fc0297a03cbb00a5c8012dc0096a004b30025880d2ac02955054a700a5280728c0294203c9f00a4f40f2780293a0149c80a4e27426c029350649a00a4c805262029300149700a4b42909a148450441e8060e41106a018310140e8060641102a0181101e3e8171e80b8ec03c7501dbf00edf4016dc00b6a005b3002d88096bc05b5a05dab012d482b69c05b4d00535002998094bc02a5d0152a80a9480547a02a3a0151c80a8e00b46c02a350651a00a8c66c2fc0297a03cbb00a5c8012dc0096a004b30025880d2ac02955054a700a5280728c0294202c9f00a4f40b2780293a0149c80a4e00b26c029350649a00a4c805262029300149700a4b40b07a0583a00c1c8060e00b06c088350a41a0060c40503a018190440a8060442b4c805b6801db200e9b0054d002a640153000a4a019248018280a41200b5bc05adc02d6d006378031ac018ce00c630062f803174018b600c590062b803154018a600c5105db782edb4096d60bb6705db2812d8c0d6be06b5d025ad812d64176ae06b55025a9812d440169e00b4b005a3802d0c2b4df3726b0ad33cd898c194be03a5d0652d816964194ae03a55065298169440149e00a4b0052380290c0947e0ba3b05d1b8128cc052de0296b014b480a59c052c602961014af80a574052b602959014ab80a554052a602951004a780252c0128e009430149f8024ec0526e029330149780a4ac0524e029230a4378061ac290ce018630642f822174030b6018590642b822154030a6018510042780212c0108e008430241f8060ec1706e018330a4178060ac2904e018230140f80606c0502e01813016b780b5b805ada00c6f006368031ac018d200c670063280318c018c200c5f0062d80315c018a607b6f035b6812dac096d206b67035b2812d8c096c207b5f05dae812d6c0f6ae07b55025a9802d3c0169600b47005a181e9bc074da07a6b03d3481e99c074ca07a630553081e97c0f4b607a5703d2980293c0149600a47005218128fc174760ba370251980a5bc052da0296b014b480a59c052ca02963014b080a57c052b602959014ab80a54c052a20094f004a58025280128e00946004a180a4fc01276029370149980a4bc05256029270149181e1bc0f0dc0886d044360061ac030d20786703c3280618c0f0c40186100c3001e17c030b60785700c2980213c0109600847004218120fc030760b83700c1983a0bc030560e82700c1180a07c030360281700c098035bc01ad600d67006b182f1bc098d60bc670263180317c018b600c570062980edbc156d603b67055b1802d7c016b600b57005a980ed3c156960ab4a01da382ed18096860aa6f02d3702a9ac0f4d40aa6703d3302a98c0b4c400a5f0052f00296c014b400a570052b00294c014a403a4f01d2701a92c0d4940aa470352301290c0748402a3f0151f00a8f4052de0296b014b380a58c012be0095b004ad00255c012ac00953014a780252c0528e029430149f80a4ec05272029370149980a4c40525e0292d0149580a4a40524e029250149180a4841d0de0186b0743380618c010be0085b0042b80214c0909e0184b05c2380610c1507e0183b01c1b8060cc1505e0882d00c1582a0a803052018280541382a0981104a0882400c118060840503e0181b0140b80604c01ade00d6b006b380358c178de04c6b05e3381318c018be00c5b0062b80314c2b6df3936b0adb3ce0d8c016be00b5b005ab802d4c0969e0bb4b05da3812d0c054de02a6b0153380a98c014be00a5b0052d00295c014ac00a53015278129380549a02a470152280a90c0548402a3f0151d80a8dc054660296f9a8b700a5ac052d4029679a0b300a58c052c40095f004af00256c012b400957004ab00254c012a402947034a300a5140527f3313e0149d80a4e80526e039360149980a4c80525e0292e014968521bc030d61486700c3180217c010b6008570042981213c030960b84700c218520fc030761483700c1980a0bc030560282700c1180a07c0503a0181b00c0c80a05c1102a0181300c088035bc01ad600d69006b380358c01ac207c6f05e368131ac0f8ce07c650263180317c018b600c570062981ad9c0d6cc06b65005af802d78016b600b5a005ab802d58016a600b52025a7812d380569602b4a03da380ad180968604b4203d3781e9ac0f4ce07a630052f80296c014ae00a530252782e92c1748e04a4303d1f80e8f40f4760aa3903d1b80e8d40f46607a3103cb78265b4052d60796703cb280a58c012be0095b004ad00255c012ac00953024a780a52c0128e029430249f8124f4052760293903c9b8124d4052660293104c9780a4ac1324e0292303c378061ac0f0ce018630042f80216c010ae008530242780612c1708e0184303c1f81e0f4030760183903c1b8220d40306601831074178060ac1d04e018230140f80606c1302e01813005b24c0df00b6992e24801d224a88d25c69805b4001d2202f160098a005b4c01d1e4a48c01329802940960260061024e4a92a23c09412002d900b4712723402d1c04a8d00b691293449413e0029b24c4c804a5c0152a00e930052500492400c144940902d6f801b4c00c24022110036980883c00c180035bc01ad600d69006b380358c01ac20bc6f05e368131ac178ce0bc650263180317c018b600c570062981adbc0d6dc06b6d005af802d78016b600b5a005ab802d58016a600b52025a7812d380569602b4a05da380ad180968604b4290137c749ae224cf0d2630052f80296c014ae00a530252782e92c1748e04a439791f80e8f65a47605a399591b80e8d64846605a3104cb78265b4052d60996704cb280a58c012be0095b004ab80254c0929e0294b004a380a50c0927e0493d0149d80a4e41326e049350149980a4c41325e0292b04c9380a48d340de0186b4683380618c010be0085b0042b80214c0909e0184b05c2380610e4607e0883d00c1d8060e64406e0883500c198060c4c205e0182b1701380608c0503e0181b04c0b80604c076d805b6802db200ed800b47003a3402f3f00f9f401ada00d69006b28035840d8fc07c7a0363b4811c8078dc03c6d01e3600f1a80d8d20ec6801e3301b1940d8c803c6201e3080f180018bc00c5a0062b003148076da04b6905db280ed840569c02b4d8e13d00e9e4074ec03a7101d3300e9940749c03a4d01d2600e9240748a06a4201d2083a900072da0296904cb280a584012b400956024a70125340927c029390249900a4c4070da01869044328061840d09c0884d094260061240d08a0684200c208061002507a12835 18 262143 7 127 11 2047 21 2097151
def cc_43_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x940f6490e8912a0fa97ad25b7e76be41ab8869a296e714d7c50267333ac956f24818733e1c80871811c404708113f084f8010a68428010a003e090f800311a02148030a004100002 0x7c7e01e3e80f1d40b8e400c6a0063300edd8076ea00b6e005b5002d98016c404b5e03dad036d58096a405b4e02da680a9f4054f407a760153a82a9380548407a3e0151e81e8f00547202a350151900a8c4054600797e014be8025b8012d400966004b1012578052b557156014a90165380529403946014a101e4d80526b5f1340149700a4b41d09a0f84503c1e8060e41106a018310140e8060641102a018110153500a9980f47c02a3204cb700a5b4012b400956014a50325180b27c0293204c9700a4b4078fa05c7a02e3b00f1d4076fc03b7d005b7002da8016cc00b62025af016d681b6ac04b5203da7016d34054fa02a7a03d3b00a9d41549c02a420151e80a8e80547202a3802d1b00a8d6ba46802a31074bf00a5f4012dc0096a004b3002588092bc0295aab0ab00a5480b29c0294d02ca600a5280728c0294501ca200a5080b27c0293d02c9e00a4e8052720293801c9b00a4d407268029320149880a4c00525c0292d02c1e8160e8030720183802c1b0220d429068018310140e8060641102a0181106e37013188018b400c5601da6812d280968c03b4504d370129a8094cc04a620052f002968014ac00a5201d2700a9280548c02a420551f00a8e80546c02a32014b680a5a8192cc029650549f00a4e405264029310149800a4b40525202925014908220b4030520882500c108375f809ae400d6a006b300f174098b404c5601e2a83adf8096f407b76025b9002db8016d400b66005b100ed78076ba0db4e025a680a9f4054f40ca760153a82a9380549202a420152080a9000547a02a390151a80a8c4192fc0297d004b70025a8012cc00962024af00a568092ac02952054a700a5280728c029420249f00a4f4092780293a0149c80a4e00926c02935ad89a00a4c805262029300149700a4b40907a0483a00c1c8060e00906c088350a41a0060c40503a018190440a80604401ade00d6e006b68031bc018d600c670063180317c018ba00c5b0062c80315c018aa00c5300628832dbc0f6d607b67065b1826d7c0d6ba09b5b025ac826d5c0d6aa09b53025a8802d3c0169600b47005a183a9bc0f4d607a670753182697c074ba09a5b02d2c82695c074aa09a5302d2880293c0149600a47005218328fc194760ca370651980a5ac052d402969014b381e598012c600961014ab81e558052aa0094f004a580251c012860293f0149d80a4dc052660292f04c9700a4ac0524e029230149103e1bc030d60786700c3182617c110ba0185b00c2c82615c110aa0185300c2880213c0109600847004218320fc030760c83700c1983a0bc030561482700c1180a07c030360281700c098131a8098cc0bb6e025b6802d68016ac0bb4e025a682a9241548203a3d01d1a80a4e4052620483d0441a80ed70156a00ca5c03d2c02e950094a004a4c05d220829700b4b00ba5402d280129301748802928064920060a02904800d6f006b580359c01ac60bc6f036370131ac098d40bc670263302f18c0d8c400c5f0062f00316c018b400c570062b00314c018a40bb6f05db7012dac176ce04b63ac1b1002d7c016b600b5a005ab802d58016a602b4f015a700ad342b4df5726b0ad33d5898c014be00a5b0052b80294c1749e03a4d05d2582a9241748e03a4505d2182a9040947e15a3d05d1d82e8dc1746a04a33014b780a5ac052ce00963004af80256c012ae00953014a780a5340529602949014a380a51405286029410149f80a4ec05272029370149980a4c40525e0292b0149380a48c290de0186b0a43380618c010be0085b0042b80214c1709e0884d00c258061241708e0884500c218061040907e1483d00c1d82e0dc1706a018330a4178060ac2904e018230140f80606c0502e01813006b78035ac01ace00d6306e3783b1ac1b8ce0ec630062f80316c018ae00c5301db7816db80b6d603b6702db1816d88016be00b5b005ad002d5c016ac00b5301da782ad2c1569403b4706da302ad0c0b4de05a6e02d3580e9a8074ce03a6602d31816988014be00a5e0052d802968014ae00a56005298029481549e04a4e0552582a9281548e0ba46055218129080547e02a3e0151e80a5bc052d602967004b180257c012b600957004a980a53c0529602947014a180a4fc05276029390149b80a4cc052620292f0149680a4ac05252029270149280a48c052420e86f00c3583a19c030c60085f0042d80215c010a61484f00c2583611c030860a83f0541e8060ec0706e1483500c1982a0bc1105a0182b00c1482a09c1104a0182300c1080a07c030360281700c098035bc01ad600d67006b18371bec48d60dc67b023180317c018b600c5700629856dbebc6d615b67ae1b1802d7c016b600b57005a9856d3c1b6960db47ad1a180a9bc054da02a6b0153500a99c234cc02a650052f80296c014ae00a530152780a92c0548e02a430151fb548f80547602a370151980a8c8052df5916e014b680257c012bc0095b004ad00255c012ac00953004a900a53c0929c0294b014a500a51eaa28c02943014a100a4fea827c0293b0149d00a4dc0726c029330149900a4bc0525c0292d0a4378061ac290ce018630042f80216c010ae008530a42780612c1b08e018430a41f8060ec2906e01833014178060ac0504e018230140f80a07403036018190140b8220540302601811026b78135b809ada00c6f0063580319c018c600c5f0062e80316c018b200c570062a80314c018a204b6f025b5812da4096ce04b63025b0812d7c096ba04b5b015ac812d5c096aa02b53015a8802d3c0169600b47005a1d409be9a4d745267a093183697c074ba0da5b02d2c83695c074aa0da5302d2880293c0149600a47005218128fc0947604a37025198265bc132da0296b04cb3826594052c60695f034ae80a56c052b209957034aa80a54c052a20094f004a580251c012860093f0149d8124dc052660992f0149582649c052461c86f00c3587219c030c60d85f0442e80616c030b20d8570442a80614c030a20084f0042580211c010860483f00c1d8120dc030661c82f00c1587209c030460281f00c0d82605c0302604d6f026b70135b4018de07c6e006368671b0018d600c6900633803194018c600c6200630803180018be00c5b0062b80314c096de04b6d015b580ada4096ce04b65025b180ad84096be04b5b025ac812d5c096a604b51005a7802d2c0168e00b4303d3780e9b40f4d607a6903d3380e9940f4c60aa6103d2f81e96c0f4ae07a530052780292c0148e00a430251f8128ec0946e04a3303cb781a5b4052d602969034b381a594052c60296103caf826574052b60795703caa80a54c0129e0094b004a380250c0127e0293b0249b80a4cc1325e0292b04c9380a48c0f0de0886d00c358061a40f0ce0786500c318061840f0be0185b03c2b80614c0109e0084b0042380210c0907e0183b0241b8060cc1d05e0182b0741380608c0503e0181b04c0b80604c07ad805d68026b200f5800b4b003a5402f3f00f9f401ada00d69006b2803584078da04c690263280f186a06fc04b7a03dbb012dc8076dc03b6d01db600eda8096d204b6801db3012d941b6c803b6201db080ed80016bc00b5a005ab002d480569c02b4da613d00e9e4074ec03a7101d3300e9940747a03a3901d1a80e8c4072da0296904cb280a5840929402949024a300a5040926c0693501c368061a4110ca018610242684a1140907a018390441a8060c4076b802950a7132016990094b94d47e0263d01f1d8098e400c6e00635003198018c402c5e0162ed30df8076fa03b7502db9002da8016cc03b4d055a480ed140968203a7601d3a8029b8014d400a6600531012978094b404a56025290129380949a04a4c0252501e9240f49004a46a59228369100948404a41025200168f80b47a0495a014ac812558052a204946034a28264b4052520992501490812174310aa0484d00c24822114030826303d1881a8220b4030520882500c10d18db8096d407b66025b1524d78096b41ab56025a900ad380569a03a3d01d1c80e8d4074620494a014a481251805282049360349a8121342508a0483d00c1c8220d4030634757ca323e0031c01b6f804b7004cbe00a5c2880f801870045b7012d88114dc04a6a0453301298a884bc04a5a03d2b0129480149c00a4a005230029080547c02a3d01c9680e4a40724a039210241d00a0e40906c028310241301a09407cfd4067d01ebf0035f690af800d79006ba8035c801ae200d7001e3f0131f41b8f803c7901e3a80f1c8098e204c7001dbf012df41b6f803b7a01dbc80ede0076ec03b7501dba00edc8096e204b70a29b7012da80f6cc04b62005af002d68016ac00b52015a700ad34074fc03a7d01d3700e9a40b4c403a610052d0029580747a03a3901d1a80e8c4072fc0997d04cbe00a5e4072ea03972014b880a5c00929402949024a300a5040926c0693501c3f0221f6860f80187901c3a80e1c8030e2018700242684a1140907a018390441a8060c42b05a0382502db400ed90074d804a6801d32012980094980da4400c144fc0900949807a4806d220129000b4b003a54 18 262143 7 127 11 2047 21 2097151
def cc_43_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xff517ed20f310bc906ef06b9b42d9f9f493dc4faf049ebd67ad7bca7dc665f38c1adf7f179e81c93d63fcd7fa057b0932d84058cf41a358f0a4e31bdac5f20102f4379204b280025 0x1f9f405cf203e750173880f5f813afa05d7c016b700b5b4018fa00c790063a8031c4018ba00c590062a803144196fa03b7901dba812dc4136ba0cb59065aa826d44074fc03a7d01d375fc988074bc03a5d01d2e00e964134a403a5104d280029280148c03a3e0651900e5f8132fa0997c014bc80e5d4072e402971014b803a5a8052d209966014b0826558132aa0392e04c968264b00724a039220443e8061e4070ea0187104c2e806164250aa018510ac1680e0940fada02d6903eb280b584018da00c6900632803184076da04b6901db2812d841b6bc0cb52005a5002d18074da04a6901d328129840947c04a3203cb680a5a40f2ca029610549702a488110da018690443280618405cfc02e7d006b68035a401aca00d6106e3f0331c80d8da04c6905e32813184018b400c5601db682ada4076ca05b61025a700ed340768a04b420753f01e9e80f4ec05a7204d370329b4134d80ca6a0553482a9a0194cc0da65be9320169880b4c205a600052f002968014ac00a5201d2300e9140947c04a3d06cbd00a5e4192ec02971064b30325941527c0a9320349680a4a41324a02921044368061a4110ca01861044168060a41104a0182101db600ada0056c803b600149c0264d0056dc03b6a01db300ad88016bc00b5a005ab002d480969c0ab4a055a3012d080749c04a4201d1e80e8e40746a03a3103c9e80a4e40726a029310441e8060e41106a018310173f00b9f401ada00d69006b2803584078fc07c7a01e3b5ed1c8078dc03c6d01e360331a8078d37a46801e3300f194078c809c6201e30827180018bc00c5a0062b0031480d6da04b6905db2812d840769c0cb4d01d3680e9a4074ca03a6101d2700e9340747c03a390251900e8c41b2f402979064bb00a5c4192cc0c96501ca7026534132980294901ca280e508052820294001c9700e488110da01869044328061841109a0184901c2280610405ade02d6e016b68031bc018d600c670063180317c018ba00c5b0062c80315c018aa00c5300628e5cdbc196d795367065b1826d7c0d6ba0cb5b025ac832d5f286aa09b53025a8802d3c0169600b47005a1e449bf1e4d786267c113182697c074bb8125bc012cdf895c074aa09a5302d2880293c0149600a47005218328fef8477792370651980a5ac272d40296904cb3da4598052c60296104cabda455aec2aa0094f004a580251c012860993f0149d8264dc052660992f6b09700a4ac1324e02923570912741bc030d69006700c3182617c110ba0185b00c2c85e15c110aa0185300c2880213c0109600847004218320fc030767303700c199900bc030563602700c1180a07c030360981700c098039e401ce204d7d026bd01f5d809aea07c7e0263e8031b8018d400c6600631013178098ba0db59025a880ed341d69203b45025a081e9f8054fa02a75015390029a8014cc02a4d0152480a9140548207976014ba8025b8012da0096c004b5002598052cb75164004b1012578052b404956014a90125180528b6e1440749f00a4e80726c029320149700a4b40909a01849044228061040503a018190440a80604401ade00d6e006b68031bc018da00c6b0063480319c018ca00c630063080317c018b600c570062981edbc0d6da07b6b025b481ed9c0d6ca07b63025b081ed7c0f6b607b5703da9802d3c0169600b47005a181e9bc074da07a6b03d3481e99c074ca07a630553081e97c0f4b607a5703d2980293c0149600a47005218328fc194760ca370651980a5bc0f2dc0296d014af81e578012b600959014a980a548052a20094f004a58025280128e00946004a180a4fc05276029370149980a4bc05256029270149181e1bc0f0dc0886d044360061ac030d20786703c3280618c0f0c40186100c3001e17c030b60785700c2980213c0109600847004218320fc030760c83700c1983a0bc030560e82700c1180a07c030360281700c098035a401ac204c6d0263501f198098ca0dc5e0262901edb8096da00b5e005ad06ad58016a404b4e025a68369240948203a3d0751c80e8d4094620293d0149c80a4d4052620483d00c1c8220d40306200d6e006b10131a80f8cc0dc5e0262e813154098a41ab6e025b501ed98096c40db56025aa812d380969a0da490252080e8f41d47203a350251880a4f40527202935014988120f4030720883500c1880317c018b607c5700629836d7c0f6b607b57ba9a9836d3ee86960db470d5a183a97c0f4b607a570752985693c1d49615a47075218568fc1b4760da370751980a57c012b602957014a980253c0529600947004a180a4fc05276029370149980a4bc05256029270149183e17c030b60785700c2985213c030961484700c218520fc030760d83700c1983a0bc030561482700c1180a07c030360281700c098035bc01ad600d67006b182f1bc098dc07c6b0363501f19c0d8cc04c630263100317c018bc00c5b0062d00315c018ac00c530062902edbc096d607b6a03db381ed98096c600b5f005ad802d5c016a602b4f015a700ad341d4de07a6b03d3383a98c014be00a5b0052b80294c1749e03a4d05d2582a9241748e03a4505d2182a9040947e0ba3b05d1c82e8dc094660ea31014b78025ac052ce02963004af80256c012b400957004ab00254c0529e0294d014a580a5240528e02945014a180a5040527e0293b0149c80a4dc05266029310149780a4ac0524e0292307c378061ac0f0ce018630042f80216c010ae0085305c27822134030960184905c2382211403086018410241f8520f4030760b83705c1a8060cc1d05e0182b0a41380608c0503e0181b0140b80604c01ade00d6b006b380358c1b8de07c6b03e3383b18c018be00c5b0062b80314c076de07b6b03db500ed9c0f6cc0ab63005af802d6c016ae00b5301da782ad2c0768e0ab4301d3780e9b80f4d607a6a03d3381e998154c603a620052f802978014b600a5a0052b802958014a600a5205527812938154960aa4a0552382e9181548604a420151f80a8f80547a0296f074b70025ac052ce02963014b100257c012b60095a004ab802558012a60294f014a580a51c052860293f0149d80a4e40526e029330149880a4bc0525a0292b0149480a49c0524a029230149083a1bc030d60786700c3180217c010b6008570042985213c030960d84700c2182a0fc030760383700c1982a0bc1105a0182b054150060a4030500a82705413022094110480182300c1080a07c030360281700c098035bc01ad600d67006b18371bc0f8d607c67bba3180317c018b600c570062983adbc0f6d607b67075b1802d7c016b600b57005a9856d3c1b6960db47075a180a9bc274dc02a6d0153380a994054c602a620052f80296c014b400a570052b00294c0549e02a4b0152380a90c0547e02a3b0151b80a8cc052cf76166014b280257c012bc0095d004ae00256c012b400957004ab00a556e62a800953004a900a53c0929c0294b014a500a51ee428c02943014a100a4fee227c0293b0149d00a4dc0726c029330149900a4bc0525c0292d07c378061ac0f0ce018630042f80216c010ae008530a42780612c1b08e018430741f8060ec2906e01833014178060ac0504e018230140f80a07403036018190140b8220540302601811026b78135b805ad602d6a03eb380b59817ac604d62006378031ac018ce00c630062f803174018b600c590062b803154018a600c5105db7812dac0f6d407b6703db3012d8c0d6ae06b56035aa802d3c0169c00b4b005a3802d0c016840ea6f03d3581e99c1d4c60ba5f01d2e82e96c154b20ba5701d2a82e94c154a200a4f0052580291c0148604a3f05d1d82e8e41746e04a33065188265bc052d600967014b181a57c0d2ba0295b014ac81a55c0d2aa02953014a880253c012960094a004a3802518012860493f0349e80a4ec0d26e06935014998264bc05256099270149183e1bc030d60786700c3182e17c110ba0185b00c2c82e15c110aa0185300c2880213c0109600847004218120fc030760b83700c1983a0bc030561682700c1180a07c030360981700c0981f1a80f8cc00b6e015b5002d98096c400b5e005ad002d58016a404b4e015a500ad18096840da490652080e8f41547203a350551881e5b80f2c40095a004ab0124f40527204935014988220f4030720883500c1880b9f805cfa07d7e06ebedb95f009adc04d6d0063e8031e4018ea00c710062e803164018aa00c5105dbe812de40d6ea04b7103db5012da40f6cc04b6103dab01ed54074fa07a7901d3a83a9c41d4da07a6501d2e83a964074aa05a5106d1c8328c40f2fc0c97d03cb700a5a40f2c402961034ae80a564132aa02951004a50025180f0fc0887db383e0061e40f0ea0787200c388061c0110ba018590442a80614401ade00d6b006b380358c1d8de07c6b03e3383318c018be00c5b0062b80314c076de07b6b03db500ed9c0f6cc0ab63005af802d78016b600b57005a9802d480769e0cb4e055a580ed1c156860ab4201d3780e9b8054d602a6a03d3380a998154c603a620052f802978014b600a5a0052b802958014a600a5205527812938154960aa4a0552382e9181548604a4203d1f81e8f80f47a0996f074b700a5ac012ce02963074b100257c012b60095a004ab802558012a60994f014a582651c052860993f04c9e80a4ec0726e09935014998264bc0b25a0292b0149482649c0b24a029230149083a1bc030d60786700c3180217c010b6008570042983213c030961884700c2182a0fc030760383700c1982a0bc1105a0182b00c1482a09c1104a0182300c1080a07c030360981700c0980edb8056d402b6601db1002d78016b400b56005a9012d38156940ab46025a100e9380749204a4201d2080e8f40747203a3501d188325b81b2c40095a004ab0264f40527203935014988220f4030720883500c1880b9f805cfa00d7d006bc8035d401ae203c7e01e3e80f1f00f8f403c7903e3c00f1d8078ea03c740663900f1c6d68e003c6e03e3500f1981d8c400c5e0062d003158018a40bb7d025bc81add4096e203b4e065a680e9f4074f203a7501d3880e9380749a03a3e01d1c8128c8074620c97e064be8325b8052d20d962014b0802568012ac0994d014a480e514052820c87e0443e84a1f0030f208875064390061c4030e00884d00c2480e1140308202d6f016b700b5b4018de00c6e006368031b0058be02c5e0162e802dbc016d600b67005b1802d7c016b600b57005a9802d3c0169a00b4b005a3802d140168607a6f03d3581e99c0f4c607a5f03d2d81e95c0f4a609a4f04d2582691c1348600a3f0051d8028dc014660796f03cb581e5a40f2ce07963074b081e57c0f2b60795703ca982653c132960994704ca18024fc0127600937004998324bc192560c9270649181e1bc0f0dc0186b03c3380618c0f0c40785f00c2d81e15c030a60984f00c2582611c030860083f0041d8020dc010660c82f00c1583209c030460e81f00c0d83a05c0302601d6f00eb70075b403ad802c6f0163700b1b4058be01c5b03e2b81f14c016de00b6d005b5802da4016ce00b65005b1802d84016be00b5b005ab802d4c0169e00b4b005a3802d0c0f4de0ca6d03d3581e9a40f4ce07a6503d31832984114be0ca5b0652b82294c0f49e07a4b03d2381e90c0147e00a3b0051b8028cc0f2de0e96d03cb581e5a40f2ce0796503cb183a584112be0e95b074ab82254c0f29e0794b03ca381e50c0127e0093b0049b8024cc1925e0c92b0649383248c0f0de0786e04c3682217c030b6098570142981e13c0f09c0284b0142480a10c0f084028410041f8020ec01074008370041b0020cc1305e0282b04c1380a08c1303e0281b04c0b80a04c118dc01c6a04633023188098bc04c5d005a6802d240168a00b4103d2d0129640f4ac04a5103d2301e9140729a0e94901ca28165041b2520c9210342680a1241308a028410162f80716c0f8ae08c53005af802d6c016ae00b53005a7802d2c0168e00b430452f82296c114ae08a53b392781e92c0f48e0ca430051f8028ec0146e00a33044af82256c112ae08953074a781e52c0f28e0e9430049f8024ec0126e009330649783a4ac2524e0c9230442f80616c110ae0285304c2780a12c0108e028430041f8020ec0106e0083304c1780a0ac1304e0282304c0f80a06c1302e02813016b780b5b805ada00c6f006368031ac018d200c670063280318c018c200c5f0062d80315c018a607b6f065b681edac0f6d207b6703db281ed8c196c207b5f03dad81ed5c0f6a600b4f005a5802d1c0168607a6f0753681e9ac0f4d207a6703d3281e98c1d4c207a5f03d2d81e95c0f4a600a4f0052580291c014860ca3f0651d8328dc194660796f03cb70265b40f2be0795e014ad80a564052a607952014a880253c012960094a004a3802518012860993f0149d8264dc052660992f0149582649c052460186f03c370061b4110d80185f00c2d80615c030a60084f0042580211c010860183f00c1d8060dc030660182f00c1580609c030460181f00c0d80605c0302602d6f016b700b5b4018de00c6d006358031a4018ce00c6500631803184018be00c5b0062b80314c196df6f36d03db5812da40f6ce06b65065b1812d86da6be07b5b03dab832d4c0169e00b4b005a3802d0c1d4de03a6d03d35b649a40f4ce03a6507531db09841d4be07a5b03d2b83a94c0149e00a4b0052380290c1947e0ea3bb511b8328cc132df6916eac8b682657ed22bc0295b014ac80a54c232a402951004a780252c0129400947004a300250c1327e0293b04c9b80a4cc1325e0292b04c9380a48c1f0df6806e04436d981b0030d60186903c33822194030c76506200c308061801f0be0185b03c2b80614c0109e0084b0042380210c1907e0183b3881b8060cc1d05e0182b1a01380608c0503e0181b04c0b80604c0f8dc04c620062d003158056dc00b6a025b3002d88016bc00b5a005ab002d480969c02b4a015a300ad080747a0aa3901d1a82a8c4052d4079660149e80a4e40526a029310649700a4881107a018390441a8060c401cf200e7103ebf0135f409aea04d72006b50035980f8ec04c75006370031a8018cc00c620262f0131740769a0eb4901da2812d04054fa02a7a03d3b00a9d40549a02a490152280a9041947c02a3203cbf00a5f4012dc0096a004b3002588092bc0295a024ab00a5480928c02945b18a203a4f805274039360149900a4b80525a0484d02425006124030900484604422852110030820281d00c0c8220540302202b6a015b30268e4154620996e014b6802568012ac0494e014a10264f80527a0292a01c930260f8130640281d0440a8039e401ce204d7d026bd01f5d809aea0dc7e0263e8031b8018d400c6600631013178098ba0db59025a880ed341d69203b45025a080a9f4054f407a760153a80a9340549402a49015240129180548b61244015208328f8054640c97e014be8025b8012d400966004b1012578052ba0495c014ad012558052ab58154014a90125380529a0494c014a500a5240529004946014a281a5100528402941014a003a4f805274039360149900a4b80525a0484d00c24822114030820281d00c0c8220540302207b6e02db1002d68016ac02a6e0053500e998014c400a5e0052d002958014a404a4e05d2502e9180948405a3e0151d00a8d8054640296a03cb302a4f8052640792e0149680a4a40524a029220149080a4801d07a0f835044168060a41104a01821 18 262143 7 127 11 2047 21 2097151
def cc_43_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xb45be93fb97da64f9f857d1f7bc701bd9b4a638696fbd4e5b537834d61110ca43618ef3d3b214df9a34a68d10334400cb0c32c00be1a25f34938824e0082a2177283b4500bc40005 0x4d6f026b70135b4018de00c6d0063580319c018ca00c630062f803174018b600c590062b803154018a600c51025b7812dac096d204b67025b1812d84096be04b5d025ad80ed64096ae04b5501da980ed440169e00b4b005a3802d0c074de05a6b02d3480e99c0b4c605a6101d2f80e9740b4b605a5901d2b80e9540b4a605a510052780292c0148e00a4301d1f8128ec0746e00a33064b78325b41d2d60c967064b283a58c192be0995d074ad80a564192ae09955074a980a5440129e0094b004a380250c0927e0493b0249b8124cc1525e0392b01c9382a48c1d0de0186b0743380618c1d0be0885d00c2d8061641d0ae0885500c298061440109e0084b0042380210c0907e0183b0241b8060cc1505e0182b01c1380608c3003e0181b0640b80604c09ade04d6e026b68031bc0f8dc00c6d0ce360031ac018d200c670063280318c018c400c610063000317c018ba00c5b0062b803154018a604b6f03db7012db4076d603b69025b3812d94096c604b6201db080ed80096be07b5e025ad812d64096ae04b53025a9012d44096a000b4f005a5802d280168e00b46005a180e9bc074da07a6b03d3480e99c074ca07a630553080e97c0f4b607a5901d2b81e94c154a200a4f0052580291c0148603a3f0251d80e8dc014660796f04cb681e5ac052d20796703cb281e58c052c20795f064ae81e56c0f2ae0795503ca980253c0129600947004a18124fc09276049370249982a4bc07256039270549181e1bc110da0186b00c3481e19c0f0ca0186300c3081e17c030b60785700c2980213c0109600847004218120fc030760483700c1982a0bc030560382700c1183e07c030360c81700c098035bc01ad600d67006b18131bc178dc04c6b0263381318c098c400c5f0062d803168018ae00c560062980edbc076d603b6701db1802d7c016b600b57005a980ed3c0769c03b4d01da380ed140168600b42055378169b8154d607a6a0553381e998154c605a620052f802978014b600a5a0052b802958014a600a5201d2380e9180748a00a3f0051f0028f4192de0d96b064b383658c012be0095b004ab80254c0929e0494b024a381250c0727e0393b01c9b80e4cc1525e0692d0549580a4a41524e069250549180a4841d0de0186b0743380618c010be0085b0042b80214c0909e0184b0242380610c0707e0183b01c1b8060cc1505e0882d00c158060a41504e0882500c118060841b03e0181b0640b80604c134dc09a6d0052f002968014ac00a520252700a9280548c04a4202d1f00a8e80546c05a3204cb683a5a8132cc0996504c9f02a4c80925a0e92a014948124980924a04924014908220b4030520882500c108035bc01ad600d67006b18131bc098d604c670263180317c018b600c570062980edbc156d603b67055b1802d7c016b600b57005a980ed3c0969603b47005a18269bc134dc09a6b03d3502699c0f4cc09a63cd93100297c014bc00a5b0052d00295c014ac00a530052900e93c0749c02a4b0152501291c0548c04a4301d210268fc0d47c02a3b0151d00a8e40746e02a3604d1981a8c81346206a3004cb780a5ac1d2d40996704cb300a58c012be0095b004ad00255c012ac00953024a78125380529604947014a18125081327e0993e0149d80a4e40726e029330549900a4c40925e0492e0249685e1bc030d60e86700c3180217c010b6008570042981213c030960484700c2182a0fc030760383700c198260bc1105a0182b00c1482609c1104a0182300c1080a07c030360981700c0980317c018b600c5700629812d7c096b604b57025a9802d3c0169600b47005a180e97c154b603a570552980293c0149600a470052180e8fc0947603a370051982257c112b608957044a980253c0129600947004a180e4fc0327604937024998224bc03256039270449183217c1d0b60c8570a42980213c0109600847004218120fc09076048370241982a0bc07056038270541182207c1103608817044098035bc01ad600d67006b18131bf3e8dc04c6b0263381318c098c400c5f0062d803168018ae00c560062980edbc156d603b67055b1802d7c016b600b57005a980ed3c0769a04b4b025a500ed1c0968c03b4502537e789b8094d604a6a02533e74998094c604a620052f802978014b600a5a0052b802958014a600a5201d2780e9380749a04a3fce11f0128f4192de0e96b064b3d6858c012be0095b004ab80254c0929e0494b024a381250c1527e0393b6509c80e4dc15266b0131024978124b4092560292902493e6849409246029214f0378061ac1d0ce018630042f80216c010ae008530242780612c0908e018430541f8060ec0706e01833024178120b4030560482a00c148060a00904e0482604412e6409003046018210b80f80606c1902e018130173f00b9f409afc04d7d026b70135b409ad802d6a016b480b5a005acc04d65016b201b5880dac206d60006368031a4018ca00c610062e803164018aa00c5103dbd012de40f6ec04b71035b6832da8096d204b68065b302ed94176c804b6103dab01ed57264fb8b27501d3683a9a4074ca05a6101d2e83a964074aa05a5106d1c8328c40f2f40297903cbb00a5c40f2cc07965034ae836568052b202958064ab026554132a80295106497036488110da0186904432806184110ba018590442a80614405adc02d6d0062e86b164018aa00c51035ae812d64176aa04b5101d2e83a964074aa05a5103cb500a5a40f2cc0296103cab01e5541925c0d9220442e806164110aa018510273f0139f40fafc0cd7db1abe00b5b805ada07c7e0063ee591f0018f200c75006390031c4018e000c5d0062c803154018a207b7e065be81edb8096d207b62025b081ad74096b20bb55025a8802d280168c03a7d03d3c80e9d41d4e20ea6d03d3280e9741d4b203a5502d288265f4052f206975014b881e5a8052d207966014b081e5580f2aa0c92e06c910221f4030f20787500c38822174030b20885500c288135bc09ada02d6b016b482f59c09aca0bd63016b08031bc018da00c6b0063480319c018ca00c630063080317c018b600c570062981adbc0d6dc06b6d05daf82ed78096b60bb57025a9832d480169e00b4b005a5002d1c0168c00b4305d3780e9b4174d60aa6905d3380e994174c60aa61c912fe4096f124af852530052780292c0148e00a430251f82e8ec1746e04a33034b781a5b4052d602969034b381a594052c602961004af80a56c132ae02953004a780252c0128e009430249f81a4f405276069370349a80a4cc1325e0292b04c9380a48c170de0886d00c358061a4170ce0886500c318061842d0be0185b0b42b80614c0109e0084b0042380210c0907e0183b05c1b8060cc2d05e0182b0b41380608c0503e0181b04c0b80604c05ce802d74026b20335f005af00bd7401eb800b9f805cfa05d7e01ebe8175b807ada05d6c016b500b5a405ad002d6601eb280b59007ac403d6101eb00031b4018d200c6500630803174018b200c5500628e4cdf41d6ea06b6d025b4e48d94096c203b5d025ac836d54076a207a7a01d3c80e9d8074e203a6d0753500e9a40b4d003a6601d3280e990074c203a5601d2a81e5e8052f207976014b881e5980f2ca0395d01cad00a564052b00395604caa826550052a20392e01c9104a1f41d0ea0886d00c34822194030c20385d00c2c822154030a20ca7c03d3c02e9d0094e004a4c05d2200b9f805cfa00d6d006b480359401ac206c6d02634e41194098c207b7e01dbe80edd40b6e403b6d02db480ed940b6c200b5a005ab00e9d8074ea15a6603d32856990014bc00a5a0052b0029480949c07a4a06d230129080b47c05a3d03cbd00a5e40f2ec0297103cb301e5941527c0a93203c9701e4b40f2580292904c9281e4880524202920044368061a4110ca018610741e83e0d40f05a0182904412806084054e000a6403cb201e4b00524002d6e016b6803174358b200c550062881ad74096b38a355025a880e974074b203a5501d2881e5a8052d207966014b081e5580f2aa0392e01c91022174030b20885500c2880b5b805ada04c5d05e2c8371540d8a200b5d005ac802d54016a203a5d01d2c80e954074a20796a014b481e598052c20795603caa80e4b8072440885d00c2c822154030a202d64025b800a5c007cf80be7801f3a0339c3148d800c6005db6012d80132d802960c4036006180118dc01c6a04633023188058bc02c5d005a6802d240168a00b41035268129271048a04a4101ca680e5240728a0394103c2d00a1640f0ac0285103c2301e1140703c0381201f3f01f9f407afd8e57dafabe00b5b805ada03c7e0063ee351f0018f200c75006390031c4018e000c5d0062c803154018a203b7e06dbee30df0076f203b7501db9012dc4196e18b36d03db281ad74096b389355025a880e9f8074fa03a6e01d34816988074c203a5d01d2c80e954074a200a4a0052300e5f8132fa0997c014bc80e5d4072e402971014b801e5a8052d207966014b081e5580f2aa0392e01c9100e1f8110fb8707c00c3c80e1d4070e40187100c3803e1b40f0ca0885d00c2c822154030a20e82d01c128329f0054f00ba7402d3800a4a01324801828c201200b5b805ada00c5d0062c803154018a206b5d025ace10d54096a203a6d02d35016998074ca03a5d02d2d0169640b4b018a5601d2a80e9500b4a20395d044ac822554112a20786a0143481e198050c20785603c2a82a0b81504402e7e0173e8035b401ad200d65006b081b1b4098d3854650263080edf40b6f405b7601dba80edb40b6d405b6902db45fcd98076ca03b6402db080e9f8074fa03a6e01d3680e9b0054d402a690153400a998074ca02a6402d310169840b4c000a5e0052d002958014a404a4e02d250369180948407a3e02d1e81e5e8052f207976014b881e5980f2ca0a93e054990164b40b25402929014940164981324a09924014908221b4030d20886500c308160b40b0540182900c140160981104b8302400c1080b9f805cfa00d6d006b480359401ac209c6d06634833194138c20eb7e02db9026db8076da09b6c01db2816d880b6c205b60005ad002d581969c0cb420153f01e9e8074ec02a7201d3300e994074c800a5e0052d002958014a404a4e065250329180948405a3e02d1e83a5e8052f209976014b8826598132ca0993e04c9e8264f01326a0a93204c9701e4b40f2580292904c9282a488052420292004c368061a42f0ca018610741e85e0d41105a018290441280608401ade00d6b006b380358c1d8de0cc6b0763383318c018be00c5b0062b80314c076de05b6e02db580ed9c0b6c605b62005af802d6c016b400b57005ab002d4c0769e0cb4e055a580ed1c156860ab4202d3780a9b80b4d603a6a01d3380e998054c602a620052f802978014b600a5a0052b802958014a600a5205527812938154960aa4a0552382e9181548604a4202d1f8168f80b47a0096f014b582659c052c60095f004ad80255c012a60994f014a582651c052860993f04c9e80a4ec0726e09935014998264bc0f25a0292b0149482649c1324a029230149083a1bc030d60e86700c3180217c010b6008570042983213c030961884700c2182a0fc1507a0183b01c1b8dc0d4030660a82f044168060ac030520a8270441280608c030420281f00c0d82605c0302605d7c01d2e00e9401324818824 18 262143 7 127 11 2047 21 2097151
def cc_43_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f1951be4a1c37c03e9798def2e05e5c03bba077700eea09d55038bbe6aed2c83b575b5aae7a4f5ce929850f6b9e96b36dca5efd8a335911e91b8d6368106bc28a16d0d1e20d99416c88005b 0x135f409af407d76026ba83b1f8098fa00c6e00635003198018c404c5e0262e80edf40b6f405b7601dba82ad64096a203b4d025a5016d240b69004b4601da280ed100968203a7e01d3e8029b8014d400a6600531012978094ba04a5c0252d0129580b4abbd2540252900e9380749a03a4c025250169240b49004a4601d2280e9100948404a410252001e8f80b47a0494d014a4efc514052820592d01494832494052420484d00c24822114030820582d02c150060a4030500582604412ed00900304203c6d02635013198098ca0bb6e025b6802d68016ac0bb4e025a680e9b4074ca07a49025208168e4094620493d06c9a8035bc01ad600d67006b180f1bc078dc04c6b0263502f19c098cc0bc6301e3100317c018bc00c5b0062d00315c018ac00c530062902edbc176dc04b6b05db3812d8f7a6c400b5f005ad802d68016ae00b56005a9816d3c0b69c05b4d01d378169ac074ce00a630052f80296c014ae00a5301d2780e9341549607a4901d2380e914154860aa4101d1f82a8ec1547203a370251982a8c41b2de0d96b06cb383658c012be0095b004ab80254c1729e0694d05ca580a5241728e0694505ca180a5040927e0d93d05c9d82e4dc1726a049330549780e4ac0724e0a9230b4378061ac1d0ce018630042f80216c010ae0085305c27822134030960184905c2382211403086018410241f8060ec1706e01833054178060ac0704e0182306c0f80606c1b02e01813006b78035ac01ace00d6303e3781f1ac0f8ce07c630062f80316c018ae00c5301db780edb8076da03b6701db2802d8c016c400b5f005ad802d68016ae00b56005a980ed3c0769603b4701da180e99c074cc03a650052f802978014b600a5a0052b802958014a600a5203d278129380f49607a4a03d2382e9180f48604a420051f8028f80147a0796f03cb581e59c0f2c60095f004ad80255c012a74014f0aca5c1851c2b2860393f01c9d80e4dc072660792f03c9681e4ac052520792704c9281e48c052420786f00c3581e19c030c60085f0042d80215c010a60f84f00c2583e11c030860383f0541e8060ec0706e0383500c1981e0bc0f05a0182b00c1481e09c1104a0182300c1083e07c030360f81700c098035bc01ad600d67006b18331bc198d60cc670663180317c018b600c570062980edbc0b6d603b67005b1802d7c016b600b57005a980ed3c1569603b47055a180e9bc074dc02a6b0153502699c054cc09a6301d3100297c014bc00a5b0052d00295c014ac00a530052902693c0949c09a4b0352502691c0d48c09a43025210268fc0f47c02a3b0151d00e8dc0546c09a33055190265bc132dc0296b04cb380a58eba2c40095f004ad802568012ae00956004a982653c052960c94a04ca3826518052860993f04c9f00a4ec0726e02933054990164bc0b25c0592d0bc378061ac1d0ce018630042f80216c010ae008530642780612c1908e018430541f8060ec0706e0183304c178220b4030560182904c1382209403046018210140f80606c1302e0181302e2e0135b809ada00c5d0062c803154018a207b6a025b481ed98096c207b5603daa8169a80b4cc03a5d02d2d0169640b4b1b925601d2a80e9500b4a20aa390551880e574112b208955044a881a174050b3b8055014288224f36c26004c6d0263501f198098ca0eb6e025b6802d78016b400b56005a9012d380969a05a6a02d3302a9240948203a3d0251d0168e40b47004a3601d1a80e8d0094620393d0449c8224d4092620483d0141ced40d40506200c5f0062d80315c018a7b735f075ad83ad5f686a600b4f005a5802d1c0168603a5f02d2d816968074ae05a560052980293c0149600a470052180e8fc1547603a370551980e57c032b608957044a980253c0129600947004a18224fc1127608937044998224bc032560392704491e0c17c1d0b60e8570a42980213c010960084700421cf80fc29077030370a41982a0bc07056038270541182207c1103608817044098035bc01ad600d67006b1f011bc1d8d60ec67df23180317c018b600c570062980edbc076da05b6b02db500ed9c0b6cc03b65005af802d6c016ae00b5301da782ad2c0768e0ab4301d3780e9b8074da00a5f0052f00296c014b400a570052b00294c014a405a4f0252701692c0b49405a47de12301690c0948405a3fdd91f0168f7042de0e96b074b3d7058c012be0095b004ab80254e7a29f3814b810a3bd450c1527e0393b01c9b82a4cc0b25e0592d02c9580a4a40b24fba12502c9180a485420de0186b0743380618c010be0085b0042b80214d0c09e0184b3b82380610c1507e0183b01c1b8060cc0b05e0582d00c158160a8030520182802c138160981104bb302400c118060843203e0181b0300b80604c07ade03d6e01eb68031bc018d600c670063180317c018ba00c5b0062c80315c018aa00c5300628812dbc096d604b69025b3812d8c096c204b5f025ae812d6c096b204b57025aa812d4c096a200b4f005a5802d1c0168603a6f01d3680e9ac074ce03a6501d3180e97c074ba03a5b01d2c80e95c074aa03a5301d2880293c0149600a47005218028fc0747603a3901d1b80e8cc074620c96f074b583259c2b2c60c95f04cae85656c052b20c95704caa85654c052a20094f004a580251c012860493f0249d8124dc092660392f01c9580e49c072461286f00c3583a19c030c61285f0442e80616c030b2128570442a80614c030a20084f0042580211c010860483f00c1d8120dc030660382f00c1580e09c030461281f00c0d83205c0302603d6f01eb700f5b4018de00c6d006358031a4018ce00c6500631803184018be00c5b0062b80314c096de04b6d025b5812da4096ce04b65025b1812d84096be04b5b025ac812d5c096a604b51005a7802d2c0168e00b4301d3780e9b4074d603a6901d3380e994074c603a6101d2f80e974074b603a5701d2a80e94c0149e00a4b0052380290c0147e03a3b01d1b80e8cc0f2de0996d03cb580a5a40f2ce0796503cb180a5840f2be0795b03cab81e54c0129e0094b004a380250c0927e0493b0249b8124cc0725e0392b01c9380e48c0f0de0886d00c358061a40f0ce0786500c318061840f0be0185b03c2b80614c0109e0084b0042380210c0907e0183b0241b8060cc0705e0182b01c1380608c1f03e0181b0640b80604c01ade00d6b006b380358c098de04c6b0263381318c018be00c5b0062b80314c136de09b6e04db581eda8136ce07b6604db1856d88016be00b5e005ad802d68016ae00b56005a9802d480969e04b4e015a580ad280968e02b46025a1812d08074de03a6b01d3380e98c014be00a5b0052b80294c0149e03a4b01d2380e90c0747e03a3e01d1e80e8f00747602a3901d1b80e8d40546602a32015188265bc132dc0296b04cb380a58c2b2c40095f004ad802568012ae00956004a981253c0929c0294b024a380a50c092840393f01c9f00e4f40725e0292b01c9500a4a40724e039260149180a484250de0186b0943380618c010be0085b0042b80214c0909e0184b0242380610c1307e0983e0441e8220f0030760183904c1b8220d4030660983200c188060c00705e0182b01c1380608c0503e1281d00c0d82605c1302a01813006b78035ac01ace00d63026378131ac098ce04c630062f80316c018ae00c5301db7ec4db8076d603b6a01db3ec0d98076c603b62005af802d78016b600b5a005ab802d58016a600b5201da7812d380769a03a6f01d3580e99c074c600a5f0052d80295c014a603a4b0252500e9240748e03a4601d2180e9040746e03a3601d1a8325bc2b2d60c9670acb180257c012b600957004a981253c0929604947024a180e4fc0727a0393b0149c80e4df5e26a039330149880e4bc072560392901c9380e48d622421286f00c3584a19c030c60085f0042d80215c010a60484f00c2581211c030860383f01c1e8060ec03072038370441a8060cc030620382f00c1580e09c030461281f00c0d83205c0302604d6f026b70135b4018de00c6b0063380318c018be00c5d0062d80315c018aa00c5301db782adac076ce0ab6301daf80ed74156b60bb5a01dab82ed58076aa0ab53005a7802d2c0168e00b4305d3782e9b4154d607a6a05d3381e998174ca0aa6301d2f80e974154b607a5a05d2b82e958074aa03a540552980293c0149600a47005218128fc0947c04a3d06cb78365ac1b2ce0d96305caf82e56c172ae0b953004a780252c0128e009430549f80e4ec0726e0a9330549782e4ac1724e0a923074378061ac1d0ce0186305c2f80616c170ae018530042780212c0108e008430541f8060ec0706e01833054178060ac1704e0182306c0f80606c1b02e01813006b78035ac01ace00d630263782f1b8098da00c5f0062d803168018ae00c560062980edbc156d603b67055b1802d7c016b600b57005a980ed3c0769a04b4b01da380ed14096860ea6f0553581e9a81d4ce07a660553180297c014b600a570052981291c0948c0ea450251f8128f80947a0c96f06cb583259c1b2c60095f004ad80255c012a60494f024a581251c092860a93f01c9d80e4dc152660a92f06c9583249c152460e86f00c3583a19c030c60085f0042d80215c010a60484f00c2581211c030860a83f00c1d80e0dc030660a82f00c1583a09c030460d81f00c0d83205c0302605d6f02eb70175b4018de00c6b0063380318c018be00c5d0062d803164018ae00c5500629803144176de0bb6d025b582ed9c176ca04b6301daf80ed74096b604b5905dab80ed54096a604b51005a7802d2c0168e00b4301d378169ac0b4d203a6702d31816984074be03a5d02d2d812964074ae03a55025298129440149e00a4b0052380290c0747e00a3b01d1b8128cc1d2de0d96b074b383658c1d2be0995d06cad80a5641d2ae0995506ca980a5440129e0094b004a380250c0927e0b93b05c9b8124cc1525e0392b01c9382a48c1d0de0186b0743380618c1d0be0885d00c2d8061641d0ae0885500c298061440109e0084b0042380210c0907e0183b05c1b8060cc1505e0182b01c1380608c1b03e0181b0e40b80604c01ade00d6b006b380358c0f8de07c6e0263581f19c098c607c620062f80316c018b400c570062b00314c076de07b6b01db3816d8c016be00b5b005ab802d4c0769e00b4b01da3812d0c0f4ce07a6603d3280297c014bc00a5d0052e00296c014b400a570052b01e954334a800a530052901e91c1748c07a4503d1f82a8f80f47a0796f03cb581e59c0f2c60095f004ad80255c012a60494f05ca582e51c092860a93f01c9d80e4dc152660792f0349681e4ac05252079270349281e48c052420786f00c3581e19c030c60085f0042d80215c010a60484f00c2582e11c030860a83f00c1d80e0dc030660782f03c168060ac03052078270441280608c030420d81f00c0d83605c0302607d6f03eb701f5b4018de00c6d006358031a4018ce00c6500631803184018be00c5b0062b80314c0f6de07b6e01db680edb0096d604b6901db380ed94096c607b62025b081ed7c0f6bc0bb5d025ad81ed5c0f6aa04b5303da9002d3c0169600b4a005a3802d180168603a6f01d368129ac094d203a6701d3281e98c094c203a5f03d2d81e964074ae07a530552880293c0149600a470052180e8fc0147603a370251981e5bc132da0796b014b481e59c0f2ca07963014b081e57c0f2b60795703ca980253c0129600947004a18124fc172760b9370249982a4bc07256039270549181e1bc0f0dc0886d044360061ac030d20786703c3280618c0f0c40186100c3001e17c030b60785700c2980213c0109600847004218120fc030760b83700c1982a0bc030560382700c1183607c030360f81700c098035bc01ad600d67006b182f1bc098d60bc670263180317c018b600c570062980edbc156d603b67055b1802d7c016b600b57005a980ed3c0169603b47025a18269bc134dc09a6b03d3502699c0f4cc09a6306d3100297c014bc00a5b0052d00295c014ac00a530052901293c0549c06a4b01d2500e91c0748c02a43015210128fc0947c02a3b0151d00e8dc0546c09a33025190265bc052d609967014b180257c012b600957004a981253c052960694a034a381a518052860993f04c9f00a4ec0726e029330549901a4bc0d25c0692d0bc378061ac1d0ce018630042f80216c010ae008530242780612c1708e018430541f8060ec0706e0183304c178220b4030560182904c1382209403046018210140f80606c1302e01813006b78035ac01ace00d6305e37eb51b8098d60bc6702631eb1188018be00c5b0062d00315c018ac00c5301db782adac076ce0ab63005af802d6c016ae00b5301da7812d380769a03b4701da2812d0c096840ea6fd593702a9af544d40ea67d493302a98c0b4c400a5f0052f00296c014b400a570052b00294c014a403a4701d2300e9140947e04a3e0251edf05bc1b2d60e96706cb180257c012b600957004a981253c172960b947024a182a4fc07276039370549982a4bc0d25a0d92b0149483649f5024a0a92301490a7c1bc030d60e86700c3180217c010b6008570042981213c030960b84700c2182a0fc030760383700c1982a0bc1105a0182b00c1485a09c1104a0182300c1083607c030361c81700c098035bc01ad600d67006b181f1bc178da04c6b03e3381f194098c600c5f0062d80315c018a603b6701db300ed94016be00b5e005ad802d68016ae00b56005a9802d480969e04b4e03da581ed280f68e0bb46025a1812d08074de03a6d01d3580e99c074ca03a630052f80296c014ae00a5301d2780e92c0148e03a4301d1f80e8f40747603a3901d1b80e8d40746603a3103cb781e5ac0f2ce07963004af80256c012ae00953024a782e52c1728e0494303c9f81e4f40f2760293903c9b8264d40f2660293101c9780e4ac0724e0392303c378061ac0f0ce018630042f80216c010ae008530242780612c1708e0184303c1f81e0f4030760183903c1b8220d4030660183101c178060ac0704e0182306c0f80606c1f02e0181306dbe00ad301b29009944015a60264f01b2601284c00c200035bc01ad600d67006b182f1bc178da04c6b05e3382f194098c600c5f0062d80315c018a603b6f01db700edb4016be00b5e005ad802d68016ae00b56005a9802d480969e04b4e05da5816d281768e05b46025a1812d08074de03a6d01d3580e99c074ca03a630052f80296c014ae00a5301d2780e92c0749200a4701d2180e9040747e03a3d01d1d80e8e40746e03a3501d1980e8c6f62de0d96b074b383658c012be0095b004ab80254c0929e0b94b05ca381250f4a27e0993d06c9d80a4e74826e0993506c9980a4c40725e0392b01c9380e48c250de0186b0743380618c010be0085b0042b80214c0909e0184b05c2380610c2507e0883d00c1d8060e42506e0883500c198060c40705e0182b01c1380608c1b03e0181b0940b80604c01ade00d6b006b380358c138de0dc6e04e3581f1a8138ce07c6604e31827188018be00c5e0062d803168018ae00c5600629803148176de04b6b05db3812d8c016be00b5b005ab802d4c0d69e06b4d015a580ad240d68e06b45025a180ad04074de03a6b01d3380e98c014be00a5b0052b80294c0749e03a4d0152580a9240748e03a4501d2180a9040747e03a3b0051b80e8cc132de0996e014b582659c052c60d962004af80256c012b400957004ab00254c0728e0394601ca28124fc052760693a0349b81a4d8052660392f0149580e4a80724e039260149184a1bc030d61286700c3180217c010b6008570042982613c1109a0184b00c2482611c1108a0184300c208120fc030760b83700c1980e0bc030560382700c1180a07c030360181904c0b80604c0302200d6f006b580359c01ac603c6f01e3700f1af4c8d403c6701e3300f18f468c400c5f0062f00316c018b400c570062b00314c018a40bb6f025b582ed9c096c600b5f005ad802d5c016a603b4f01da7670d34074de03a6b01d3380e98c014be00a5b0052b80294c0749e03a4e01d2680e8fc0747c03a3b01d1c80e8cc0946403a31bc8b78365aed42ce0d963004af80256c012ae0095301ca7e88534072960294901ca380e51407286029410249f82e4ec1726e0493301c9780e4ac0724e03923094378061ac250ce018630042f80216c010ae0085301c27822134030960184901c2380e11403086018410241f8060ec1706e0183301c178060ac0704e0182306c0f80606c2502e01813026b5013598098dc04c6d02636003178018ba00b4d005a281e9640f4a20aa490552082e5341928a0d92906c908135bc09adc04d6d006378031ac018ce00c630062f803174018b600c570062a80314c076de0ab6b01db382ad8c076be03b5d055ad80ed5c076aa0ab53005a7802d2c0168e00b43025378129ac094d404a6703d3301298c094afa02560252a80293c0149600a47005218128fc1747c04a3d064b78365ac192ce0d96305caf83656c192ae0b953004a780252c0128e009430549f80e4ec1b27203937054998364c40925e0492b0249381248c1d0de0186b0743380618c170be0185b0b42b80614c0109e0084b0042380210c1507e0183b01c1b8060cc0905e0182b0241501209c0904c0182306c0f80606c1902e01813 19 524287 7 127 11 2047 21 2097151
def cc_43_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f0a25e3c883ee02bc792f1e20573e95c29a70a01bc8c65935891a5ec7168a559e095f904eb28fd7b3c068d23c31468a73c29c009a1a264088c1a1b8f031f90bc142b0801928000c 0x6b7003588358dc07c6a03e33067188058bc02c5df01ae86ad540d69a04b49ef9a2812d04074ba00a5501d2680e9240748a03a4103cb501e5982b2b4029590d4ab00a5443528c159450ac9d4584d80725c039220942e84a1541109a018490442280610403032018110062f81f16c018ae00c53eb9af81ed6c0f6afd3353f19a786ad2c3568fe134301d2f80e96c014ae03a5301d2780292c0148e00a4301d1f80e8ec0746e03a33c68af81e56c0f2ae15953ef0a785652c3528e15943a409f8564ee2a26e1593301c9780e4ac0724e0392307c2f80616c0f0ae018530942780612c2508e018430941f8060ec2506e0183301c178060ac0704e018230940f80606c2502e01813026b78135b80fad607d6a03eb381f59817ac604d62006378031ac018ce00c630062f803174018b600c590062b803154018a600c5105db782edb8096d607b6a03db381ed98096c7d236201dab80ed58076aa00b4f005a7002d2c0169400b47005a3002d0c0168403a6f01d3580299c074c603a5f01d2e80e96c074b203a5701d2a80e94c074a200a4f0052580291c0148603a3f01d1e80e8ec0747203a3701d1a80e8cc074620d96f03cb581e59c1b2c60b95f034ae82e56c052b20b957034aa82e54c052a20094f004a580251c012860493f06c9e82e4ec172720b93705c9a8124cc1b2620392f01c9580e49c072460f86f00c3581e19c030c60b85f0442e80616c030b20b8570442a80614c030a20084f0042580211c010860483f0941e8060ec030720b83705c1a8060cc030620382f00c1580e09c030460d81f00c0d83605c03027d245f03e2d81f15c178a600b5f005ad802d5c016a600b4f005a5802d1c0168603a5f01d2d80295c074a603a4f01d2580e91c0748600a3f0051d8028dc014678c15f03cad81e55c1b2a60b94f06ca583651c172860093f0049d8024dc012660392f01c9580e49c072460f85f00c2d81e15c030a60b84f00c2584a11c030860083f0041d8020dc010660382f00c1580e09c030460d81f00c0d84a05c0302600c5f0062d80315c018a604b5f025ad812d5c096a600b4f005a5802d1c0168603a5f01d2d80295c074a600a4f0052580291c0148603a3f01d1d80e8dc074660c95f03cad81e55c2b2a60094f004a580251c012860493f0249d8124dc092660392f01c9580e49c072460f85f00c2d81e15c030a60084f0042580211c010860483f00c1d8120dc030660382f00c1580e09c030461281f00c0d83205c0302607c64025b8002d900f69003b4003e3501f198016dc03b6a005b3012d88016bc00b5a005ab002d480769c07b4a03da480ed180768403b4101da000e9b80b4c400a5a0052b00e9240748203a3d01d1c80e8d4074620993d0149c8264d4052620883d00c1c8220d4030620e82d01c128135b809ada00c5d0d62c803154018a207b6a025b481ed98096c207b5603daa80e974074b203a5501d2880e8e4074620695d014acf58554052a20885d00c2c822154030a209d7c016bc00f5d01bae1d647c0063802edf0096e00997c014b87201f0030e003e7e03f3e80f5fbb2afbd857c026b70135b4078fc00c7deba3e0031e4018ea00c72006388031c0018da00c650062e803164018aa00c5101dbf02edf4176f803b7901dba80edc8096e204b7003db5012da40f6cc04b6103dab01ed54074fc03a7d01d3700e9a40b4c403a6101d2e80e964074aa03a51005250029180747203a3101cbf0325f7982f80297901cba80e5c8052e20d970c58b681e5940d2ba02959ea8aa80a544070fc0887de383e0061e4070ea0387200c388061c0110ba018590442a8061441d05a03825026368131a80f8cc04c6503db7012db4356bc00b5a005ab002d480969c04b4d01d2480e9040747a03a3901d1a80e8c40927a02939e809a80a4c40907a018390441a8060c40fad407d69026b30135840f6dc04b6d03dab012d540169c00b4a005a3002d08074d203a6101d2c80e9440747a03a3901d1a80e8c40927a0293906c9a80a4c40907a018390441a8060c401adc03d6a006b3013588018ba00c590062a803144096d407b6601daf00ed74076b803b5901daa812d48096a203a6e02d3100e974074b203a5501d288029280148c03a3901d18826574052b209955014a8822174030b20885500c2883a0b40704a0883c00c187415f001ae00dc7c02638026df0056f003b7406db800e8f0154600997c014b87181f0030e00883c00c1800f9f80fcfa03d7e006bef4d5f001af200d75006b90035c401ae003c7e0263ef491f0078f203c7501e390131c4098e004c6d0263501f198098ca07c6401dbf012df7a26f807b6e025b6802d78016b400b56005a9012d380969a03a7e01d3e80e9b8074d205a6201d30802968014ac03a4901d2080e8f40747203a3501d1880e5f8192fa0c97c014bc80e5d4072e402971e50b80124f405273cf1350149880e1f8110fbc507c00c3c80e1d4070e40187100c380120f4030720883500c1883a0b40704a07d6f03eb680b5ac05ad207d6703eb282758c05ac200c6f006368031ac018d200c670063280318c018c200c5f0062d80315c018a609b6f035b6826dac096d209b67035b2826d8c096c20cb5f03dad81ed5c196a600b4f005a5802d1c0168603a6f01d3680a9ac054d203a6701d3280e98c054c203a5f01d2d80295c074a600a4f0052580291c0148603a3f01d1d80e8dc074660396701cb300e594132be0995e014ad81e5680f2ae07956014a98465480129e0094e004a58025280128e00946004a18025081327e0993e0149d8324e81326e09936014998324c80725e0392e0149580e4a80724e039260149180e488130de0886d00c358061a4130ce0886500c318061841f0be0185b03c2b80614c0109e0084b0042380210c1907e0183b0641b8060cc0705e0182b01c1380608c0503e1281d00c0d8060641302e0981500c09806044138dc02c6a0663301b188098bc04c5d005a6802d240168a00b4103d2d0129640f4ac04a5103d2301e9140729a0394901ca280e5040725203921044268061241108a0184103e2f84716c0f8ae09c53005af802d6c016ae00b53005a7802d2c0168e00b4304d2f83296c194ae09a53e612781e92c0f48e0ca430051f8028ec0146e00a3301caf80e56c072ae0395301ca780e52c0128e039430049f8024ec0126e0093301c9780e4ac0724e0392304c2f80616c250ae0185307c2780612c0f08e018430041f8020ec0106e00833064178060ac2504e0182301c0f80606c0702e01813026368131a80f8cc04c6503db7012db4016bc00b5a005ab002d480969c04b4d01d2480e9040747a03a3901d1a80e8c40527a029390149a80a4c40907a018390441a8060c4018be00c5b0062b80314c1b6be07b5b03dabf28d4c0169e00b4b005a3802d0c074be03a5b0052b80e94c0149e00a4b0052380290c0747e03a3b01d1b80e8cc052be0295b014ab80a54c0129e0094b004a380250c0527e0293b0149b80a4cc0525e0292b0149380a48c1f0be0185b03c2b80614c0109e0084b0042380210c2507e0183b06c1b8060cc0705e0182b01c1380608c0503e0181b0140b80604c118dc01c6a04633023188098bc04c5d005a6802d240168a00b4103d2d0129640f4ac04a5103d2301e9140729a0394901ca280e50407252039210342680a1279008a0284107d34022980096ba04b5a03dab012d54114dc01a6a045330129880f4bc04a5d005270029280148c00a420251f0128f4072720393101c9680e4a40724a039210241680a0a78c04a0282103e2f80716c0f8ae08c53005af802d6c016ae00b53005a7802d2c0168e00b430452f82296c114ae08a53e392781e92c0f48fc52430051f8028ec0146e00a3301caf80656c072ae0395301ca780e52c0128e039430049f8024ec0126e0093301c9780e4ac0724e039230442f82216c110ae08853c382781e12c0f08e148430041f8020ec0106e00833a18178520ae1e04e1482301c0f80e06c0702e0381301eb780f5bb76ada00c6f01e370031b7ba8d800c6b0063480319c018ca00c6300631003184018c000c5f0062d80315c018a603b6f01db7770db7b66d803b6b01db480ed9c076ca03b6301db1012d87b46c1d435f03dad81ed5f9c6a600b4f005a5802d1c0168603a6f01d3700e9b4074be03a5e01d2d80e964074a605a5201d2880293c0149600a4a005238029180148603a3f01d1d80e8dc074660396f01cb77345b7962d80396b014b480e59c072ca0396301cb100a587922c18615f03cad81e55c2b2a60094f004a580251c012874213f0ac9dc384dc2b2660392f01c9580e49c072460386f01c370221b7880d80186b00c3480e19c070ca0186301c31006184030c00f85f00c2d81e15c030a60084f0042580211c010861283f00c1d84a0dc030660382f348168060ac0704e0382500c1184a07c030361281700c098175b0074b803a5005d1a6e40901b4d804a6804d32016980094980ba4400c146e009009cfc04e7d006b68035a401aca00d6103e3d0131e40f8ec04c7103e3301f194076fa05b7a02dbb00edd4076da05b6a02db4816da3846cc03b6501db2016d84156920ab4101d3f00e9f4074dc03a6d01d360129a8094d204a680253300e994074c805a6202d30816980014bc00a5a0052b0029480949c05a4d025260169281748c05a4505d220129080f47c05a3d034b680a5a7822ca0296102c9680a4a41924a02921044368061a4110ca0186102c168160a8030520182802c130220976e048018210252e0369502b49805a4804d2201690005250099240442600610003051b5024 18 262143 7 127 11 2047 21 2097151
def cc_43_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xa162262478afb5f37170395be056ec199cbd65e29793d53959490a4acf12806428f0d4eb35200d08834200cc882baf0ab8629e2089bc151ac1fe907e00109e03e08009e000040000 0xedb01d6d009b6401db000e5b0052c00883c00c180179f807cfa00d6d006b480359401ac204c7d0263d01f1d8098ea0ec7401e3680f1a8098d204c6801e330131941d8c803c61075bf012df4076dc03b6d01db600eda8096d204b6801db3012d940b6c803b6201db080ed80016bc00b5a005ab002d480969c04b4d03d3d00e9e4074ec03a7101d3300e9940749203a4101d1e8128e80747205a3801d1b00e8d40746803a3101cb680a5a4192ca029610249e80a4e7fc26a0293101c368061a4110ca018610241e8060e41106a01831026b78135b40bad605d6905eb381359417ac605d61006378031b4018d600c6900633803194018c600c610062f80316c018ae00c5301db780edb8076da0bb5f05daf012d6c176ae04b53075a9002d3c0169600b4a005a3802d180168603a6f01d3680e9ac074d203a6701d3280e98c074c200a5f01d2d80e95c074a600a4f0052580291c0148603a3f01d1e80e8ec0746e03a3501d1982e5bc0d2da0b96b014b482e59c0d2ca0b963014b083657c1b2b60d95706ca980253c0129600947004a18124fc172760b9370249980e4bc072560392701c9182e1bc110da0186b00c3482e19c110ca0186300c3083a17c030b60e85700c2980213c0109600847004218120fc030760b83700c1980e0bc030560382700c1183607c030360d81700c098175bc0badc02d6b016b502759c05acc09d6302eb10031bc018d600c670063180317c018ba00c5b0062c80315c018aa00c5300628832dbc196d60cb67065b1826d7c0d6ba09b5b025ac826d5c0d6aa09b53025a8802d3c0169600b47005a18029bc074d603a6701d3180e97c074ba03a5b0152c80e95c074aa02a530152880293c0149600a470052180e8fc0747603a3701d198265bc132dc0296b04cb380a58c1d2c40395f01caf00e5740129e0094b004a500251c0128c0094304c9f80a4ec1326e0293301c9780a4ac072540392701c9300a48c1d0de0186b0743380618c130be0985e0442e822170030b60185904c2b822154030a60985200c288061400109e0084b0042380210c1907e0183b0641b8060cc0705e0182b01c1380608c0503e0181b04c0b80604c07ade05d6e01eb68031bc018d600c670063180317c018ba00c5b0062c80315c018aa00c5300628ffcdbc1d6d60eb67fe9b180ed7c076ba03b5b025ac80ed5ff86aa03b5301da8802d3c0169600b47005a180e9afe84d403a6901d3380e998074c603a6101d2b80e958074aa00a4f0052580291c0148603a3f01d1d80e8dc074679116f074b583a59c2b2c60395f01cae80e56c052b203957fd8aa80e54c052a20094f004a580251c012874f13f0ac9dc7c4dc2b2660392f01c9580e49c072461286f00c3583a19c030c60385f01c2e80616c030b2038570442a80614c030a20084f0042580211c010861283f00c1d84a0dc030660382f00c1580e09c030461281f00c0d84a05c0302604e7c006b600edb0096c007b5406d3601e9a0134c802a600149402649009cfc04e7d006b68035a401aca00d6103e3d0131e40f8ec04c7103e3301f1940f6fc03b7d01dba816dc8076da05b6901db2816d84016b400b56055a482ad04074ec03a75fc93301e997a24c800a5e0052d002958014a404a4e03d2501e9240f4900ba460252101e9040948005a3e02d1e81a5b4052d3f8165014b081e4b4052520c925014908221b4030d20886500c3083a0f41f06a0782d00c148220940304203b4c055a00369300f49009a440152000a4a0132480884c00c200135f409af407d76026ba81f1f8098fa00c6e00635003198018c404c5e0262e81edf8076fa03b7502db9002da8016cc0ab59025a880ed340b69203b45025a080e9d8074ea00a6e00535002998014c404a5e0252d01e9640f4b004a5602529012944094a004a4603d22f609100b47c05a3d024a680a527ec28a0294103c9680a4a41924a02921024268061241108a018410741e83e0d40f05a018290441280608407ade05d6e01eb68031bc018d600c670063180317c018ba00c5b0062b803154018a607b6f03db581ed9c0f6c603b5f01dad80ed5c076a600b4f005a5802d1c0168603a6701d3300e994074ae03a5602d2a8169500149e00a4b0052380290c0f47e07a3b03d1b81e8cc0f2de0796b03cb381e58c072be0395b01cab80e54c0129e0094b004a380250e9827e1593b8e09b8564cc0f25e0792b03c9381e48c0f0de0186b03c3380618c070be0385d00c2d80e15c110aa018530042780212c0108e0084307c1f8060ec1f06e0183303c178060ac0f04e0182307c0f80606c1f02e0181301da602ad020e49807a480352200a903dc250099240442600610009af407d7603e3f00f1e8078ec04c72006370031a8018cc00c620262f0131740f6fc03b7d01dba816dc8016d400b66055ac812d440769a05b4901da2812d04074ec03a75005370029a8014cc00a620252d01e9640f4b004a5602529012944094a004a4603d2282e9100b47c05a3d024a680a527e628a0294103c96fb44a41924a07921024268061241108a018410541e83e0d40f05a0182907c12806084094b802a5806d2a01e9401b2500992403ebf00f5e807aec04d72006b70035a801acc00d6203e3d01f1d80f8bc07c5d03dbf00edf4076ea05b72005b5002d98076ba05b5901daa816d44156920ab4101d3b00e9d4014dc00a6a00533002988094bc04a5d0252e0129380f49407a4903d240129080f48207a4002d1f0168f7e22ba02959034aa80a5440f25a0d929f409281e484110ba018590442a8061441507a0f83503c168060a41f04a01821006b78035ac01ace00d6305e378131b80f8d603c6a01e3380f198098c604c620062f803178018b600c5a0062b803158018a600c5205db7812dac0f6d407b6703db3012d8c016be00b5b005ab802d4c0f69e07b4e03da680e9bc014d603a6702d3180297c014b600a570052980e93c0749a05a4b02d2480e91c0748a0aa4302d2080e8fc154760aa3901d1b8128cc154620d96f03cb581e59c1b2c60095f004ad80255c012a60b94f034a682e52c052920b947034a282e50c052820493f05c9d82e4dc092660a92f01c9580e49c152460f86f00c3581e19c030c60085f0042d80215c010a60b84f0442680612c030920b8470442280610c030820483f00c1d82e0dc030660a82f00c1580e09c030460d81f00c0d83605c0302602a48f7122012573d82a80494c014a441c5100528003b5c055a841c9700f4b006a54025287b09301748807c7e01e3e80f1d40b8e400c6a0063300edd8076ea00b6e005b5002d98016c5ed35e03dad036d580f6a405b4e02da680a9e80f4ec0aa4e0152101e8f80547a07a3c0151a80a8c80546202a3003cbf00a5e8072ec02972004b70025a8012cc00962024af00a56bd62ac0295202ca700a5280728c0294203c9b00a4d4132680292e0149682a1341f08a0783d00c1c83e0d4030620281d00c0c822054030220cb5c05daa0128f0054700ca3403d18012970054b006a540ad2802e920094800995c014a801f1f8078fa03c7502e390031a8018cc07b7e01dbd00edd8056e400b6e005b5002d98016c404b5ef49ad01ad58096a405b4e015a500ed180b68403a7601d3a8029b8014d400a66005310329780f4b5e825603d290169380b49a02a3e0151e80a8f00f2f407976054a702a5080f27c0793d03c9701e4b40f2580292903c9100a4840f2400a84d07c228220f4030720883500c1881e0b4030520f82500c108035bc01ad600d67006b18331bc0f8d607c670663180317c018b600c570062980edbc016d603b6702db1802d7c016b600b57005a980ed3c1569603b47055a18269bc054dc07a6b01d3500e99c074cc02a630153100297c014bc00a5b0052d00295c014ac00a530052902693c0949c09a4b0352502691c0d48c09a43025210168fc0b47c02a3b0151d00e8dc0546c09a3302d190265bc052d60796a03cb381e598052c60095f004ad80255c012a60994f014a582651c052860993f04c9f00a4ec0726e029330549901e4bc0f25c0792d07c378061ac0f0ce018630042f80216c010ae008530642780612c1908e018430541f8060ec0706e0183304c178220b4030560182904c1382209403046018210140f80606c1302e01813006b78035ac01ace00d63fba3781f1ac0f8cff54630062f80316c018ae00c5301db7fd0db8076da03b6701db2816d8c0b6c400b5f005ad802d68016ae00b56005a980ed3c1569603b47055a180e99c074cc03a650052f802978014b600a5a0052b802958014a600a52f91278129380f497aa24af8123fbc9180f48604a4202d1f8168f80b47b8f16f03cb581e59ebc2c60095f004ad80255c012a74a14f9c8a5c6051dee2860a93f01c9d80e4dc152660792f6c896fa84ac05253e7127f309281e48c052420f86f00c3581e19c030c60085f0042d80215c010a68804f00c259e811c030860a83f3501e8060ec0706e3a03500c1981e0bc1105a0182b00c1483e09c1104a0182300c1086807c030360701700c0986b1b80f8d407c660ce31013178098ba07b6a03db306ad68096b21ab56025a886ad183568a03a4d01d2480e9140748203a3901d18f80574352aa0694d014a4f90514052820884d00c24822114030820883c00c180035b801ac404c6a03e33013174098b41ac560262a86adb8096d407b66025b106ad78096ba04b4e025a680e9240748203a3d01d1c80e8d4074620493d0149cf884d4052620483d00c1c8220d40306215c54 18 262143 7 127 11 2047 21 2097151
def cc_43_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x8468afabc5e422b91ed6bcceca3ad78b7ab9ef53778999ad1a71a20a84057875b60cdbb963ef25cd64056866f3895710b5ea09d9c12820004a 0x4e7e0139f400d6d0035a400d650035840ec7a0131e40bc760131c40bc6602f1940eb7e016dc80bb6e00edb40bb6c00ed9405b62016d8405b60002d6800b5602ed280ab4902ed200bb4602ad0404a7e01e9e803a760129c803a6600e99403a6400297800a5a00295800a5200e93807a4a02a92407a4802e91804a4202a90404a400168f805a3d02e5b40d9690365940b9610364e40d9310324b4029290324940292102e1b40186905a1940186103a0f4168350220b401829022094018210035bc00d6b00359c00d630031bc04c6b02f19c04c6300317c00c5b00315c00c5300edbc05b6e016dac03b67016d8c05b62002d7c00b5b002d6800b57002d5800b5300ed3c0ab4b02ad2803b4702ed1804b430169bc04a6e0169ac03a6a00e99c03a6601298c04a6200297c00a5e00296c00a5a00295c00a5600294c00a5200e93c03a4e02a92c07a4a02a91c0ba4601290c03a420168fc05a3e0168f40e96f0365ac0e96703658c0095f00256c0095700254c0494f02e52c0b94701250c0a93f00e4ec0d93900e4dc0a93302a4c40a92f0264b40a92b00a4a40a9270264940a92300a4840e86f0061ac0e86700618c0085f00216c0085700214c0484f00612c0b84700610c0a83f02a0f40183b00e0dc5a0350060cc0a82f0220b40182b0060a40a827022094018230060840d81f00606c1c81700604c03e7e01f9e803e760139c804d7e0135f403d6e02f5b405d6c0031b400c6900319400c6100317400c5900315400c5103ade804b7902edd804b7100edb80bb6d02edb003b6900ed9403b62012d8404b6002ed580bb5500e9f9c227200e9b803a6d00e97803a5d00e97003a5902e94803a5102e94000a4a0029180ba3a00e8e40ba3800e8d803a310325b40296900e5940296102e5740d9590365540b95100e4a40d9210221b40186900e1940186102e1740185904a1540185105a0b4038250135bc04d6e00b5ac02d6a02759c02d6602758c04d620031bc00c6b00319c00c6300317c00c5d00316c00c5900315c00c5500314c00c51002dbc04b6b02ed9c04b6301ad7c06b5d012d6c02b5901ad5c06b5500ad4c02b51002d3c00b4b002d1c00b438009bdf826b75499dc126302697c03a5d02696c09a5902695c03a5502694c0aa5100293c00a4b00291c00a430128fc0ba3b02e8dc04a330265bc0996e00a5ac0996700a58c0d96201a57c0695e01a5740094f00252c0094a00251c0094600250c0493f00a4ec0693a01a4dc0693600a4cc0992f00a4ac0992700a48c1786f0061ac1786700618c0985f0221740185b00616409857022154018530061440084f00212c0084700210c0483f0060ec0b8370060cc1782f0060ac1782700608c0281f00606c0981700604c04d6f0135b804d6d0031bc00c6b00319c00c6300317c00c5d00316c00c5900315c00c5500314c00c51012dac10b6a012da40bb67824d9804b63012d840bb57824d5a11355002d3c00b4b002d1c00b437fc9bdf726b75099dc026302e97c03a5d85896e1525985095c03a5502e94c05a5100293c00a4b00291c00a430128fc0ba3b6b48e40ba370128cd9f23165c5bc0d96b5b459c0d96302e57c0695d03656c0295903655e1315502e54c0295100253c0094b00251c009430124fc0b93b02e4dc0493336c4bc0d92b2f849c0d9232901bc0186b25019c0186302e17c0885d00616c0185905a15c0885500614c0185100213c0084b00211c008430120fc0183b02e0dc018331b00bc0182b16409c0182303607c0181b07205c018130035bc00d6e0035b400c6f01f1b800c6d0671b000c6b0031a400c6700319400c6300318800c6100318000c5f00316c00c5700314c04b6f01edb804b6d012d7c07b5e002d6c00b59012d4c04b52012d4400b4f002d2c00b4a002d1c00b46002d0c07a6f00e9b407a6b01e9a407a6700e99407a6302a98407a5f01e96c07a5701e94c00a4f00292c00a4700290c04a3f0128ec04a370128cc0796f01a5b40796b00a5a40796701a5940796300a5840795f01e56c0795701e54c0094f00252c0094700250c0493f0124ec049370124cc0c92f0364ac0c92703648c0786f0221b40186b0061a40786701e194018630061840785f00616c0785700614c0084f00212c0084700210c0483f0060ec048370060cc0e82f0060ac0e82700608c0d81f00606c0c81700604c00d6f0035ac00d6700358c04c6f03b1b800c6b01319c04c6301318800c5f00316c00c5a00315c00c5600314c03b6f01edac07b6a00ed9c07b6602ad8c00b5f002d6c00b57002d4c03b4f012d3804b4b00ed1c04b43012d0803a6f00e9b807a6b01e9a807a6701e9980aa6300e98800a5f00297800a5b00296800a5700295800a5300294804a4f01293804a4b00e92803a4700e91804a4301290804a3f0128f804a3d0325bc0796b01e59c0e96300257c0095b00255c0095301253c0494b01251c0494302a4fc0393b00e4dc0a93302a4bc0992d02a4ac0292902a49c0992502a48c0292103a1bc0186b01e19c0186300217c0085b00215c0085301213c0184b01211c0184302a0fc0183b00e0dc0183302a0bc0882d0060ac0182902a09c0882500608c0182107807c0181b03205c018130035bc00d6b00359c00d630131bc00c6b01319c04c6300317c00c5b00315c00c53026dbc02b6e01edac06b6a01ed9c06b6600ad8c02b62002d7c00b5e002d6c00b5a002d5c00b56002d4c00b52012d3c04b4e00ad2c02b4a012d1c02b46012d0c04b4203a9bc07a6b01e99c0ea6300297c00a5b00295c00a5301293c04a4b01291c04a430268fc03a3d0268ec09a390268dc03a350268cc0aa310265bc0296b01e5a80796701e5980296300257c0095b002568009570025580095301253c0494e00a52c0494700a50c049420124fc0493e0124f40992f0264b80292b02649c0292303a4880f86f0061ac0786700618c0085f00216c0085700214c0484f00612c0484700610c0983f0220f40183b0060e4098370220d4018330060c40e82f0060ac1782700608c0281f00606c0981700604c00c5f00316c00c5700314c04b5f002d6c04b57012d4c00b4f002d2c00b47002d0c08a5f01e96c07a5700694c00a4f00292c00a4700290c04a3f0068ec04a370128cc0e95f01e56c0795703a54c0094f00252c0094700250c0493f0124ec049370124cc0892f0224ac0892702248c0c85f01e16c0785705214c0084f00212c0084700210c0483f0120ec048370120cc0882f0220ac0882702208c0c81f04a06c0c81703a04c00d6f0035ac00d6700358c04c6f0431b804c6d01319c04c6501318c04c6200317c00c5b00316800c5700315800c53012d9e11366012d9400b5f002d7800b5b002d6800b57002d5800b53002d4804b4f012d3804b4d03a9bc07a6b01e99c0ea6300297c00a5b00295c00a5301293c04a4b01291c04a430128fc03a3d0128ee102390128dc03a350128cc04a310325bc0796b01e59d6216300257c0095b00255c0095301253c0494b01251c049430124fc0493d0124ec029390124de0f1350124cc029310324bcce12b03249c0e92303e1bc0186b01e19c0186300217c0085b00215c0085301213c0184b01211c018430120fc0483d0060ec0483a0060e4018380120dc048360220d60e0340060cc0183103a0bc0182b15c09c0182307407c0181b03205c018130135bc04d6e0135b400c6f0031b800c6d0031b000c5f01316c00c5700314c07b6f01edb80bb6d01ed7c07b5e012d6c04b59012d4c07b52012d440bb4f02ed3800b4b002d1c00b43002d0807a6f03a9b407a6b01e9a407a6701e99407a6303a98407a5f01e96c07a5701e94c0ea4f03a92c0ea4703a90c04a3f02e8ec0ba370128cc0796f0365b40796b01e5a40796701e594079630365840795f01e56c0795701e54c0d94f03652c0d94703650c0493f02e4ec0b9370124cc0d92f0364ac0d92703648c0786f03e1b40186b0061a40786701e194018630061840785f00616c0785700614c0f84f00612c0f84700610c0483f0060ec0b8370060cc0e82f0060ac0e82700608c0d81f00606c0d81700604c00d6e0035881ac6e0131a804c6603318802c5e00b1740bb5d002d5406b4d012d240bb45012d041ea5d06a95403a4d03a92403a450329040796a01e5980d95a00a5640c95600a5440c9460325140b93a02e4d80c92e0364881c85d06a1540884d006124088450061040181900604400c5f01316c00c5700314c0bb5f012d6c00b57012d4c0bb4f002d2c00b47002d0c0ea5f01e96c07a5703a94c1ea4f03a92c1aa4703a90c04a3f02e8ec0ba370128cd9615f01e56c0795703654e0b14f03652c1a94703650c0493f02e4ec0b9370124cc0e92f0364acbd12703648c0f85f00616c0785700614c1f84f00612c1a84700610c0483f0060ec0b8370060cc0e82f0060ac5602700608c0d81f00606c1c81700604c04d6f0135b804d6d0031bc00c6e0031b400c6c01317c04c5e01317400b6f01edb800b6b002d9c00b63002d8800b5f002d6c00b57002d4c00b4f002d3400b4b002d1c00b45002d0c07a6f01e9ac07a6901e99c07a6303a98407a5f01e96c07a5701e94c0ba4f02e92c0ba4702e90c00a3f0028ec00a370028cc0796f01e5ac0796701e58c0795f01e56c0795701e54c0b94f02e52c0b94702e50c0093f0024ec009370024cc0d92f0364ac0d92703648c0786f0061ac0786700618c0785f00616c0785700614c0b84f00612c0b84700610c0083f0020ec008370020cc0e82f0060ac0e82700608c0d81f00606c0d81700604c00d6f0035ac00d6700358c0bc6f03b1b804c6b00319c04c6303b18800c5f00316c00c5a00315c00c5600314c03b6f01edac07b6a00ed9c07b6602ad8c00b5f002d6c00b57002d4c03b4f02ad2c0ab4a00ed1c0bb46012d0c03a6f00e9b804a6b0129a807a670129980aa6300e98800a5f00297800a5b00296800a5700295800a5300294803a4f00e9380aa4b0169280aa4701691804a4300e90807a3f01e8f807a3d03a5bc0796b01e59c0d96300257c0095b00255c0095301253c0b94b02e51c0494302a4fc0393b0364e40393702a4cc0a93102a4bc0992d02a4ac0292902a49c0992502a48c0292103a1bc0186b01e19c0186300217c0085b00215c0085301213c0184b02e11c0184302a0fc0183b0060e4038370060cc0183102a0bc0882d0060ac0a82a0060a40182802a09c0a8260220940882400608c0182103607c0181b07205c018130135bc04d6d00b5ac02d6901f59c04d6502758c02d610031bc00c6d0031ac00c6900319c00c6500318c00c6100317c00c5b00315c00c5301adbc06b6d00adac02b6901ad9c06b65012d8c02b6102ed7c04b5b002d5c04b53002d3c00b4b002d1c00b430269bc03a6d0269ac0aa6902699c03a6502698c09a6103a97c07a5b01e95c0ea5300293c00a4b00291c00a430128fc0ba3b02e8dc04a3301a59c0696601a5940995f00a56c0795a01e55c0795600a54c0094f00252c0094700250c0493f00a4ec0693a01a4dc0693600a4cc0992f0264b80292b02649c029230364880986f0221b40186b0061a409867022194018630061840f85f00616c0785700614c0084f00212c0084700210c0483f0060ec0b8370060cc0e82f0060ac1782700608c0281f00606c0181902605c0181300604404d6f0135b804d6d0031be0c46e0031b60a46c0031ac00c6900319c00c6500318c00c6200318400c6000317c00c5b00315c00c5302edbe0936e810db40bb5f824d7804b5b012d6404b53814d4804b51002d3c00b4b002d2800b47002d1800b4303a9bc03a6d01e9adaa26901e99c03a6503a98e0826103a97c07a5b01e95c0ea5300293c00a4b00291c00a430128fc0ba3b02e8dc04a330365be0716d01e5ac0296901e59c0696503658c0296165457c0795b01e55c0d95300253c0094b00251c009430124fc0b93b02e4dc0493303a4bc0d92b2ec49c0d92303e1bc0886d0061ac0186901e19c0886500618c0186103e17c0185b01e15c0185300213c0084b00211c008430120fc0183b02e0dc0183303a0bc0182b15009c0182303607c0181b07205c018130135bc04d6e0135b400c6f01f1b800c6b00319c00c6300318800c5f00316c00c5700314c04b6f01edb804b6d042db004b5f01ed7804b5d002d3c00b4b002d2800b47002d1800b4301e9bc07a6b01e9a407a6701e98c0ea6101e97c0ea5d01e96c07a5701e95407a5300293c00a4b00291c00a430128fc04a3b0128dc04a3301e5bc0796b01e59c0796301e57c0795b01e55c0795300253c0094b00251c009430124fc0493b0124dc049330324bc0d92b03249c0d92301e1bc0186b01e19c0186301e17c0185b01e15c0185300213c0084b00211c008430120fc0183b0120dc0183303a0bc0182b03a09c0182303607c0181b03205c018130035bc00d6e0035b400c6f0031ac00c6700318c00c5f00317400c5b00316400c5700315400c5300314404b6b012da804b69012d9c07b66002d8c00b61012d5c07b56012d5400b4f002d2c00b47002d0c0ea6f01e9ac07a6703a98c0ba5f00e9740ba5b0169640ba5700e9540ba5301694400a4f00292c00a4700290c04a3f0128ec0ba390128dc04a330128c40c96f01e5ac0796703658c0b95f01a5740b95b00a5640b95701a5540b95300a5440094f00252c0094700250c0493f0124ec049370124cc0c92f0364ac0c92703648c0f86f0061ac0786700618c0b85f0221740185b0061640b857022154018530061440084f00212c0084700210c0483f0060ec048370060cc0e82f0060ac1682700608c0d81f00606c0c81700604c00d6f0035ac00d6700358c04c6f0131ac04c6700318c00c5f00316c00c5700314c03b6f016db805b6b00ed9c05b63016d8800b5f002d6c00b5a002d5c00b56002d4c03b4f012d3804b4b00ed1c04b43012d0805a6f0169b805a6b00e9a803a6700e99805a6301698800a5f00297800a5b00296800a5700295800a5300294804a4f01293804a4b00e92803a4700e91804a4301290804a3f0128f804a3d0325bc0e96b03259c0e96300257c0095b00255c0095301253c0494b01251c0494302a4fc0a93d00e4ec039370324d40a93302a4bc0992d02a4ac0292902a49c0992502a48c0292103a1bc0186b03a19c0186300217c0085b00215c0085301213c0184b01211c0184302a0fc0a83d0060ec038371480d40183302a0bc0882d0060ac0182902a09c0882500608c0182107007c0181b03205c018130035bc00d6b00359c00d630131bc04c6b01319c00c6300317c00c5b00315c00c53026dbc06b6e00adac02b6a026d9c02b66026d8c06b62002d7c00b5e002d6c00b5a002d5c00b56002d4c00b52012d3c04b4e00ad2c02b4a012d1c02b46012d0c04b427f89bdf626b73c99dbf26300297c00a5b00295c00a5301293c04a4b01291c04a430268fc03a3d0268ec09a390268dc03a350268cc0aa310265bc0996e00a5ac0996700a58d6116200257c0095b002568009570025580095301253c0494e00a52c0494700a50c049420124fc0493e0124f40992f00a4accd12a02649c0992600a48c1786f0061ac1786700618c0085f00216c0085700214c0484f00612c0484700610c0983f0260f80883d0220f00183b0060e4098370220d4018330260c8018310060c01782f0060ac1782700608c0281f05e0740181b02605c0981500604c00d6f0035ac00d6700358c04c6f0131b404c6b0131a804c6781519804c6500317c00c5b00315c00c53012dbe0436e012db400b5f002d7800b5b002d6800b57002d5800b53002d4804b4f012d3804b4d7f49bdf526b73899dbe26300297c00a5b00295c00a5301293c04a4b6b092404a4701290c04a410128fc03a3d0128ee032390128dc03a350128cc04a310325bd7716b03259d6016300257c0095b00255c0095301253c0494b01251c049430124fc0493d0124ec029390124de021350124cc029310324bccb12b03249cb212328c1bc0186b24c19c0186300217c0085b00215c0085301213c0184b01211c018430120fc0483d0060ec018390120dc088350060cc018311ac0bc0182b14409c0182306c07c0181b03205c0181300f5b00dd6802759003d600179f803e7d0135f804d7d00f5b803d6d00f5b003d6a0175a405d6800f59804d6501359003d6200f58403d600031f400c750031b400c6900319400c6100317400c5900315400c5101ede804b7901edd804b7100edb403b6a012da404b6800ed980bb6502ed9003b6101ed5807b5501e9e803a7900e9d803a7100e99803a6500e9740ea5a00e96405a5800e95803a5500e95003a5100e8e403a3164c5f40e97500e5b4029690325940296101a574029598005540295100e1b401869022194018610221740185902215401851 19 524287 7 127 11 2047 22 4194303
def cur_43 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_43_16 (Nat.sub p 512)) (cc_43_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_43_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_43_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_43_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_43_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_43_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_43_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_43_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_43_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_43_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_43_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_43_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_43_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_43_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_43_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_43_0 p) (Nat.blt p 32)
def f_43 : Nat → Nat × Nat := unpackForestF 0x42696e134b309a5784caa802d7e0e6cd072398389ac1c0d0016b703c6e82ca7c0f1b2076bd03a6181cb6802d5e028cd0136e8091cc044d4016a7001557edb7bfc4d5fb6c6fdb557ecaa80297df84ccfc16579a37bec515e68c6f336e7cca2bcc93df12baf3247799233dc911eb6bcf624c7acab3cc4ade86b4f425679893bcc494014b6f2145779a7bc44d5de686efb5d77da2bbc53dc48d8e236d711b6388d81d5afaead7c7563e3ad1f1d52aae235f73ebe39f1f1cf6f8e857c73c9ab88d4dc42dae624f710b6394d4dc42c0e404571527b8c095c5486e206c0052bb82d99c12cad9c6f6fca2b6718dbd6c4d9a466cd1f366495b84acdc0556d1afb6c4c1b506ada3536cc1200294daf6dcd7b666bc9a8028fda88dcd44626a1373509a9a84ccd41250051db451a9a427ed213768a313445340146ed0256666373329b9994cccca3e66d313324959904800a335e5b7b2d1f1796cebcb55649beb24d95794dec84655e535b0f5f5878f8c3b7c61db6b151b1876aac424561c3e2f299d838cac235560c122f298d794b6bca595fd312f295d7d4c8bca3b5ea392f51a17946e0095f5c631ae2599746a6ba34b5c4aa2e25197127c0095b595b6add5f1656beb2a615ae382ca8dd652bcb286e59d27aca1b1650c40095758ca22a91ad61488aa46357c9a2a8dad5d468aa36356c9a2a8d0d542dcab36255935aac98d5428caa13e004a9a78db93c6cca837e4f137a9c9914b8fca5b7e52d22a789ad496bca1d7c51abe28d1f1436dca225e50c3e27899d3e8fc9f23e4fdb727c0913c4c69e2390049fa744d9336d699b634d935a6c98d332dc999664cc9f0024ecfb8d49837c4891fa5cd31224769604c4891ba548f12568892a7c49d1a24a99125048912334881fa440dcfb8c4904723ed37a3c91119ae48cb7e4652ea349b9194b87da6b45a2922c5790faf887c7044abe224df10f8c48835243c3e1f699d03ae484a3242c982120f90906481a5c41d2e2068f9048c48214040c121f698cfb4987da413fc139f6900fc2b67e1533ec260024dcf826c7c134375b59ec4d0dd6c678a6b3c5319e296cf14a66e96e374b31dc964e28be7626138a2b9d4958e24b674256389299c75b8e36d471a6e38d331c492cdd2a86e93e3792d9bc94cdd02800933346379a29b8d14d468a66345231a25b8d12c46882a344131a4d7cd10480092f33ca21831accc4886614430631982d08c66c66335b31c9a18cd4cc12dc6096630a31184d88c128c0092b2fdb416b1bcbcaf85e3702d63396ada8b78de5ba4b2dd2396ad88b5694009272cca214d18ca669c533422bcab14c9b8a62dc531662a9a9954d2ca62a854462298a314c4f8012464c36f261b1930d54984c64c2592611d9308cc982de4c1552609f9331c8994804c1370042f918db495af84635f231a99189848c2da4615f2309f91b1c08d8c4461370042b906db8836cc41a6b21e3f10698c834724194520c9a8020fc6e8d43ea3b1f5198fa4fc7d26e374621ed2e0dc9ac78ae43c25c1b9318dc904748e43a4681b8b78e51c06e2ce3714d1b89e8dc4d40106e2ec6f176318bada85d6cc2ea6e175330cd1885d48c2e96f18dbd0ba53c5fae43025c17dbd0ba51c5d24a0082f169b40b49a0208de2c348082358ab5f0556e010467149a40a4920208c61036a0fe3787f18c3f49e25b5c12d3e07e92c3f48e2424c109aa0849f0454882126410d220844903f4861f92f0fc93840d883c8c41e26e081a50409a8376e41bb680dd340405bc356e0101670c5bd062dc8314f41014f0bda40455c82d4b81137a0ad2e044dc8274dc1425409d31044d40246a01225c0893d0449402028e1013d0041383cd24098d60e34902631812dac096c60c37e025a1824d8c124c609a7c04d320248cc092dc0496602e3101c9700b4d60625c02d318125180927c0081f009b5804d8c024d401262009250048c80102e0003f 10 11
set_option maxHeartbeats 0 in
theorem rc_43 : dagCheckRootsV4 fullMask g_43 ep_43 535 bds_43 (dagTraceF fullMask rootStock 10 f_43) (cur_43 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_43_16 : treeBlockF 512 535 (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) = true := by decide +kernel
theorem nj_43_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_43_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_43_1 h1 h2)
theorem nj_43_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) i = true := block_join nj_43_1 (fun _ h1 h2 => treeBlockF_at nb_43_2 h1 h2)
theorem nj_43_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) i = true := block_join nj_43_2 (fun _ h1 h2 => treeBlockF_at nb_43_3 h1 h2)
theorem nj_43_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) i = true := block_join nj_43_3 (fun _ h1 h2 => treeBlockF_at nb_43_4 h1 h2)
theorem nj_43_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) i = true := block_join nj_43_4 (fun _ h1 h2 => treeBlockF_at nb_43_5 h1 h2)
theorem nj_43_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) i = true := block_join nj_43_5 (fun _ h1 h2 => treeBlockF_at nb_43_6 h1 h2)
theorem nj_43_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) i = true := block_join nj_43_6 (fun _ h1 h2 => treeBlockF_at nb_43_7 h1 h2)
theorem nj_43_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) i = true := block_join nj_43_7 (fun _ h1 h2 => treeBlockF_at nb_43_8 h1 h2)
theorem nj_43_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) i = true := block_join nj_43_8 (fun _ h1 h2 => treeBlockF_at nb_43_9 h1 h2)
theorem nj_43_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) i = true := block_join nj_43_9 (fun _ h1 h2 => treeBlockF_at nb_43_10 h1 h2)
theorem nj_43_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) i = true := block_join nj_43_10 (fun _ h1 h2 => treeBlockF_at nb_43_11 h1 h2)
theorem nj_43_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) i = true := block_join nj_43_11 (fun _ h1 h2 => treeBlockF_at nb_43_12 h1 h2)
theorem nj_43_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) i = true := block_join nj_43_12 (fun _ h1 h2 => treeBlockF_at nb_43_13 h1 h2)
theorem nj_43_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) i = true := block_join nj_43_13 (fun _ h1 h2 => treeBlockF_at nb_43_14 h1 h2)
theorem nj_43_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) i = true := block_join nj_43_14 (fun _ h1 h2 => treeBlockF_at nb_43_15 h1 h2)
theorem nj_43_16 : ∀ i, 0 ≤ i → i < 535 → (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) i = true := block_join nj_43_15 (fun _ h1 h2 => treeBlockF_at nb_43_16 h1 h2)
theorem nc_43 : ∀ i, 0 ≤ i → i < 535 → (dagCheckNodeV4 fullMask g_43 ep_43 bds_43 535 (dagTraceF fullMask rootStock 10 f_43) cur_43) i = true := nj_43_16
theorem lb_43 : LowerBin fullMask rootStock g_43 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_43 kn_43 sub_43 gl_43 rc_43 nc_43

def wg : List Gate := [⟨GateOp.and, [4, 2]⟩, ⟨GateOp.and, [4, 3]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.and, [8, 9]⟩, ⟨GateOp.and, [0, 10]⟩, ⟨GateOp.and, [1, 4]⟩, ⟨GateOp.and, [10, 1]⟩, ⟨GateOp.or, [12, 11]⟩, ⟨GateOp.or, [14, 3]⟩, ⟨GateOp.or, [0, 13]⟩, ⟨GateOp.and, [15, 16]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4008241824 * 2 ^ 32 + 3941116416) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4008241824 * 2 ^ 32 + 3941116416)) (12 - 1) := by
  rw [show canon fullMask (4008241824 * 2 ^ 32 + 3941116416) = g_43 by decide]
  exact lb_43

end PEqualNP.Outside.L_meta_88237

theorem PEqualNP.Outside.L_meta_88237 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241824 * 2 ^ 32 + 3941116416) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241824 * 2 ^ 32 + 3941116416) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_88237.table2_from_lowerBin (4008241824 * 2 ^ 32 + 3941116416) 12 PEqualNP.Outside.L_meta_88237.root_lb PEqualNP.Outside.L_meta_88237.wg 17 rfl PEqualNP.Outside.L_meta_88237.wfits PEqualNP.Outside.L_meta_88237.weval
