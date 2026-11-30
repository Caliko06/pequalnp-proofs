import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88205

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

def m_0 : Nat := 0xf0000000f0
def s_0 : List Nat := [0x5000000050, 0x3000000030, 0xf0]
def g_0 : Nat := 0x1000000070
def ep_0 : Nat := 0x6000000000000000000000000000000000000000000000000000000010000000200000001000000040
theorem epk_0 : ep_0 = edgePack 0xf0000000f0 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0xf0000000f0 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_2 : Nat := 0xf0f000000000000
def s_2 : List Nat := [0x505000000000000, 0x303000000000000, 0xf000000000000]
def g_2 : Nat := 0x107000000000000
def ep_2 : Nat := 0x6000000000000000000000000000001020000000000000104000000000000
theorem epk_2 : ep_2 = edgePack 0xf0f000000000000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xf0f000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xff00000000
def s_3 : List Nat := [0x5500000000, 0x3300000000, 0xf00000000]
def g_3 : Nat := 0x1700000000
def ep_3 : Nat := 0x60000000000000012000000000000001400000000
theorem epk_3 : ep_3 = edgePack 0xff00000000 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xff00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xff0000000000
def s_4 : List Nat := [0x550000000000, 0x330000000000, 0xf0000000000]
def g_4 : Nat := 0x170000000000
def ep_4 : Nat := 0x6000000000000001200000000000000140000000000
theorem epk_4 : ep_4 = edgePack 0xff0000000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xff0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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
def g_6 : Nat := 0x4040404040444
def ep_6 : Nat := 0x400004000000400000000400004000000000040000404040404040000000000000000000000000000000000
theorem epk_6 : ep_6 = edgePack 0x4444444444444444 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0xf000f000f000f0
def s_7 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_7 : Nat := 0x10001000300070
def ep_7 : Nat := 0x20006000000000000000400000000000000000000000000000000000100010003000200010001000000040
theorem epk_7 : ep_7 = edgePack 0xf000f000f000f0 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_7 : ∀ b ∈ bds_7, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_7 : Nat → List (Nat × Nat) := fun _ => []
def f_7 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 0 bds_7 (dagTraceF m_7 s_7 4 f_7) (cur_7 0) s_7 4 = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_7 g_7 ep_7 bds_7 0 (dagTraceF m_7 s_7 4 f_7) cur_7 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_7 : LowerBin m_7 s_7 g_7 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xf000f000f000f00
def s_8 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_8 : Nat := 0x100070005000700
def ep_8 : Nat := 0x400000000000600000002000000000000000000000000000000000001000200000002000100040005000400
theorem epk_8 : ep_8 = edgePack 0xf000f000f000f00 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_8 : ∀ b ∈ bds_8, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := fun _ => []
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xf0f00000f0f0
def s_9 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_9 : Nat := 0x101000003070
def ep_9 : Nat := 0x206000000000000000000000000000000040000000000000000000001010000030200000101000000040
theorem epk_9 : ep_9 = edgePack 0xf0f00000f0f0 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_9 : ∀ b ∈ bds_9, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := fun _ => []
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xf0f00000f0f0000
def s_10 : List Nat := [0x505000005050000, 0x303000003030000, 0xf0000000f0000, 0xf0f0000]
def g_10 : Nat := 0x107000005070000
def ep_10 : Nat := 0x400000000000000000000000006000000020000000000000000000001020000000200000104000005040000
theorem epk_10 : ep_10 = edgePack 0xf0f00000f0f0000 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_10 : ∀ b ∈ bds_10, 0xf0f00000f0f0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xff000000ff
def s_11 : List Nat := [0x5500000055, 0x3300000033, 0xf0000000f, 0xff]
def g_11 : Nat := 0x1700000077
def ep_11 : Nat := 0x6000000000000000000000000000000000000000060000000000000012000000220000001400000044
theorem epk_11 : ep_11 = edgePack 0xff000000ff g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_3, s_3, 4, g_3)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_3
theorem sub_11 : ∀ b ∈ bds_11, 0xff000000ff &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := fun _ => []
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xff000000ff00
def s_12 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_12 : Nat := 0x170000003700
def ep_12 : Nat := 0x200000000000000000000000000000000000000006000000040000001200000032000000140000000400
theorem epk_12 : ep_12 = edgePack 0xff000000ff00 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_12 : ∀ b ∈ bds_12, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xff000000ff0000
def s_13 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_13 : Nat := 0x17000000370000
def ep_13 : Nat := 0x20000000000000000000000000000000000000000600000004000000120000003200000014000000040000
theorem epk_13 : ep_13 = edgePack 0xff000000ff0000 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_13 : ∀ b ∈ bds_13, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xf0f0f0f0
def s_14 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_14 : Nat := 0x10303070
def ep_14 : Nat := 0x20400000000000200040000000000000000000000000103030200000000010000040
theorem epk_14 : ep_14 = edgePack 0xf0f0f0f0 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_14 : KnownBin bds_14 := by intro b hb; simp [bds_14] at hb
theorem sub_14 : ∀ b ∈ bds_14, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp [bds_14] at hb
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_14] at hb
def cc_14_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682b1560ac148a80d009c3382704e09c1382704648c1182304607c8f81f03a2740e81b1341680c841c001 0xf138749a360b1a048b8305ca226d212680893c40981c130d088602c2c12125308288304c1422040402249fa3ff91df28df4467893fb89dda4deb267512fa495c849df246e03f641db00dd6066a82f50159e09ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_14_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707062606052494841404040404040242020202004 0x3d299e140ec26741038251b924d8146a09330719034c00c5e052c2616244a1a44ed02607928308ca64451210310014 8 255 3 7 10 1023 17 131071
def cc_14_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_14 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_14_2 (Nat.sub p 64)) (cc_14_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_14_0 p) (Nat.blt p 32)
def f_14 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633c838c834053fbc18bc14053b0537b2440533052f052b97489740943c94300527814c814480188014052375387534043f682c6824043b04375d440433042f042b43484340413c413004272c4c2c442c2c2c240423214c2144041f144c1444041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 64 bds_14 (dagTraceF m_14 s_14 5 f_14) (cur_14 0) s_14 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_0 : treeBlockF 0 32 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 64 (dagTraceF m_14 s_14 5 f_14) cur_14) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_14_1 : treeBlockF 32 64 (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 64 (dagTraceF m_14 s_14 5 f_14) cur_14) = true := by decide +kernel
theorem nj_14_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 64 (dagTraceF m_14 s_14 5 f_14) cur_14) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_14_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_14_1 h1 h2)
theorem nc_14 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_14 g_14 ep_14 bds_14 64 (dagTraceF m_14 s_14 5 f_14) cur_14) i = true := nj_14_1
theorem lb_14 : LowerBin m_14 s_14 g_14 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xf0f0f0f00000000
def s_15 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_15 : Nat := 0x107070700000000
def ep_15 : Nat := 0x600000000000006000000000000000000000000000001020202000000000104040400000000
theorem epk_15 : ep_15 = edgePack 0xf0f0f0f00000000 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_2
theorem sub_15 : ∀ b ∈ bds_15, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xff00ff0000000000
def s_16 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_16 : Nat := 0x1100170000000000
def ep_16 : Nat := 0x600000000000000000000000000000006000000000011001200000000001100140000000000
theorem epk_16 : ep_16 = edgePack 0xff00ff0000000000 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_4, s_4, 4, g_4)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_4
theorem sub_16 : ∀ b ∈ bds_16, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xffff000000000000
def s_17 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_17 : Nat := 0x1117000000000000
def ep_17 : Nat := 0x6000000000000000600000000000011120000000000001114000000000000
theorem epk_17 : ep_17 = edgePack 0xffff000000000000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_5, s_5, 4, g_5)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
  · exact lb_5
theorem sub_17 : ∀ b ∈ bds_17, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0x5555555555555555
def s_18 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_18 : Nat := 0x1115151515151555
def ep_18 : Nat := 0x400004000000400000000400004000000000040000404040404040011101010101010000000000000000000
theorem epk_18 : ep_18 = edgePack 0x5555555555555555 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 6, g_6)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_18 : ∀ b ∈ bds_18, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 6 f_18) (cur_18 0) s_18 6 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 6 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xcccccccccccccccc
def s_19 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_19 : Nat := 0x4040404040444
def ep_19 : Nat := 0x400004000000400000000400004000000000040000404040404040000000000000000000004040404040444
theorem epk_19 : ep_19 = edgePack 0xcccccccccccccccc g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 6, g_6)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_19 : ∀ b ∈ bds_19, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := fun _ => []
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 6 f_19) (cur_19 0) s_19 6 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 6 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xf0f0f0f0f0f0f0f
def s_20 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_20 : Nat := 0x107070705070707
def ep_20 : Nat := 0x400000000000600000002000006000000020000000000000000000001020202000202020104040405040404
theorem epk_20 : ep_20 = edgePack 0xf0f0f0f0f0f0f0f g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_10, s_10, 5, g_10), (m_15, s_15, 5, g_15)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_8
  · exact lb_10
  · exact lb_15
theorem sub_20 : ∀ b ∈ bds_20, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 5 f_20) (cur_20 0) s_20 5 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 5 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xf0f0f0f0f0f0f0f0
def s_21 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_21 : Nat := 0x1010101010303070
def ep_21 : Nat := 0x20206000000000000020400000000000200040000000000000000010101010103030201010101010000040
theorem epk_21 : ep_21 = edgePack 0xf0f0f0f0f0f0f0f0 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 6, g_14), (m_9, s_9, 5, g_9), (m_7, s_7, 5, g_7), (m_0, s_0, 4, g_0)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_14
  · exact lb_9
  · exact lb_7
  · exact lb_0
theorem sub_21 : ∀ b ∈ bds_21, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_21_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x801002003d37a0cad88b10620b8d702e0566ac158229422841082014007c4f81f03e070ce01c03623b40e801 0x1d2400a1401c040204591f4511a25a0e2421e14e1014a1b146051420393e039321a12d071241724807148160481413c0a12c130181825a022421515e1215a11156101520393e039320212d0a1240c13c0a1500813c0712c06018039340e2520224a03a320d15e0b15a09156051520393e0413d0313c03935039320212d9c34f9334b76347533434a24b422433823b2a2332114b191430f13b01133039230001f 11 2047 4 15 11 2047 20 1048575
def cc_21_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0f40d0313c4310a26719c27098660946509425088e1184210535314851144110441103c80f00000 0xc492200a43f04866478f44a1e0144135a5a684f8979d92d3a256724a4b48f41c948392166468d44a199283123c60250bc0a01c92373525a694d8979a12d322565c4a4b48f41c98ac12a07252ac4a01c9303921482788c4f0389c2434946682a516542289a252304940e8c938a71214a4c28c2c5081c9f2513d442780e4d41c991a12d 10 1023 4 15 11 2047 19 524287
def cc_21_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a08a08a08a08248208018008007e17644784414214014004004004003c21ef1e01e01e01e01e018318002b001000000 0x5e238ba469704e2d89a56120ac241640a6c010d7019aa023b1177522d73456dc8abb4d7b61aeeb34ed469b449664128e923ad04739c8e3311b2e231502b27c547189d62139c22717c4d82898da03aa8071344a26094312389a69330d06922cd1451866a504d2a81273b24a9e48cd090a191e839319c2540e4a658940392607242cc90230a045040928b32114619ad373428e49ce492a21232e2428647a0e4a41c90b1234 12 4095 5 31 11 2047 19 524287
def cc_21_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8190320621c4188300d08528a014024248090120240388700e01c038058cb01601c83807008310020040004 0x79120791207e34e7d349743426f3417c0297b0217a019780119145e6b45d9235e6d35d9234e91349733426e3419025e3b2598f2528e2518c2508a15e121598715286151841507f052770507535c740507235c71250701506f05065138601345e0383123c64128039245d02865238642345c0380723c60128039245b028 11 2047 5 31 11 2047 20 1048575
def cc_21_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x8608416cc6a16816806236205c35c05c03d03a13432c42442402402022001841801801041001000c20c00c00c00c0006 0x9e13c9645e6c45d9b35a9a359923566c35192346983459f249392419d149101417534472354332500a150990503123807138970389b45e9a45d914556a45298356913559634e6a34d522594925195239342312915920151941390b1317e0508d250851507d0503345c0395c89150830508d45c8b15c88150820508d349713410a45c0395c8b150810508545c8925c882508005085349703417d45c7e35c8325c822508115c80150 12 4095 5 31 11 2047 20 1048575
def cc_21_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x28128 2 3 1 1 9 511 18 262143
def cur_21 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_21_5 (Nat.sub p 160)) (cc_21_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_21_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_21_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_21_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_21_0 p) (Nat.blt p 32)
def f_21 : Nat → Nat × Nat := unpackForestF 0x501289d4933c4f274a480b4f948bd2917664284a3569707128d3a511cca13901696eed39dda4bba5e774a4ee94635a4bba508b2a0ee57a212e44250772a4ee54615a4bb950804b90094200ae40150770a4f0d39e1a4bc02978042f0065e4903c011770a002d1dd1ae3a050548acded71bd28379506f0a0a915551af2a35d5469ca8d35511d2a23954470a88d9911c3223454274a84e5509c301285426cb68e16d1a2d9385b268a80e95414aa82155032ac4815408aa03801686971652e28a5a4e4b48c964a931a4a63414b2500292d0e2ca1c514349c8a501142021a464347a0290ce5ad1f9483f09072978f0941e028394b472958e52900a3b2b6a456978d49415a5a334a056958bd1e179282f05056948ad1e9592a2b250028cc8a2c914512229c44518889e91b4923682444f004a58d4591a8a23453871200e0401a28c344b404a18825a164902c12040af0993c130302056840ab08152012760494808af0613c022b41454008ab0313c062580c06008a90113d02278044b404998001f 8 11
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 161 bds_21 (dagTraceF m_21 s_21 7 f_21) (cur_21 0) s_21 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_0 : treeBlockF 0 32 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 161 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_1 : treeBlockF 32 64 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 161 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_2 : treeBlockF 64 96 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 161 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_3 : treeBlockF 96 128 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 161 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_4 : treeBlockF 128 160 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 161 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_21_5 : treeBlockF 160 161 (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 161 (dagTraceF m_21 s_21 7 f_21) cur_21) = true := by decide +kernel
theorem nj_21_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 161 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_21_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_21_1 h1 h2)
theorem nj_21_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 161 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_1 (fun _ h1 h2 => treeBlockF_at nb_21_2 h1 h2)
theorem nj_21_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 161 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_2 (fun _ h1 h2 => treeBlockF_at nb_21_3 h1 h2)
theorem nj_21_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 161 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_3 (fun _ h1 h2 => treeBlockF_at nb_21_4 h1 h2)
theorem nj_21_5 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 161 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := block_join nj_21_4 (fun _ h1 h2 => treeBlockF_at nb_21_5 h1 h2)
theorem nc_21 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_21 g_21 ep_21 bds_21 161 (dagTraceF m_21 s_21 7 f_21) cur_21) i = true := nj_21_5
theorem lb_21 : LowerBin m_21 s_21 g_21 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xff00ff00ff00ff
def s_22 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_22 : Nat := 0x17001700370077
def ep_22 : Nat := 0x20006000000000000000400000000000000000000600060004000000120012003200220014001400040044
theorem epk_22 : ep_22 = edgePack 0xff00ff00ff00ff g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 5, g_7), (m_11, s_11, 5, g_11), (m_3, s_3, 4, g_3), (m_13, s_13, 5, g_13)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_7
  · exact lb_11
  · exact lb_3
  · exact lb_13
theorem sub_22 : ∀ b ∈ bds_22, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x38e9d1a29d0a0ec701 0x7500e9c325c3aa0a170d1a1d3820690d3dda5a34716867508e9d001f 7 127 3 7 10 1023 15 32767
def f_22 : Nat → Nat × Nat := unpackForestF 0x74f3a5d9728b874751a20d0e8601f 3 10
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 9 bds_22 (dagTraceF m_22 s_22 6 f_22) (cur_22 0) s_22 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22 : treeBlockF 0 9 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 9 (dagTraceF m_22 s_22 6 f_22) cur_22) = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 9 (dagTraceF m_22 s_22 6 f_22) cur_22) i = true := fun _ h1 h2 => treeBlockF_at nb_22 h1 h2
theorem lb_22 : LowerBin m_22 s_22 g_22 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xff00ff00ff00ff00
def s_23 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_23 : Nat := 0x1100170015003700
def ep_23 : Nat := 0x400200000000600000022000000000000000000000006000400040011001200100032001100140015000400
theorem epk_23 : ep_23 = edgePack 0xff00ff00ff00ff00 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_12, s_12, 5, g_12), (m_16, s_16, 5, g_16), (m_4, s_4, 4, g_4), (m_1, s_1, 4, g_1)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_8
  · exact lb_12
  · exact lb_16
  · exact lb_4
  · exact lb_1
theorem sub_23 : ∀ b ∈ bds_23, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_23_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa80a80a428cc8c08c088288070c7007007006c26c06c06636414cc4c04c04c04c04c046346042242040140028c033001 0x1d1500805c0c34d1e3491c3450f34104a4904a41039490394117056170460e03e0381e19238040341a35d14359073551835104a5904a5103959039511705e1704e030360482e132500805c112381013804034082441535e1435a123560f35204a3904a3103939039310e05e02046020360482e0a250091500805c0613804034043500c45e0b45a074560545204a4904a410394903941030560204e0203e0381edf34fd634bbb3479a3439224b882437c23b6b2336514b5d1434e13b3c1331f1231b04f160470d03f010370482f0381f0001f 12 4095 5 31 11 2047 20 1048575
def cc_23_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd41a0657c62883085f13e07c0f05e03a1740e81d0343680d0190b20602c0180300546a81502a0540a8112011 0x3e0249a8bd3114a51293d24a704652457a40ad44156802a4fc4f930993d12d0705a0e0741c0ab4154480288c051100a2b14442028d8051a1203214c62288c0051680a2b130522b8a0551380a24242464748852908993b35274694e4969c1213715e6a2b4cc55978a92e14e58294a851930a10381d07034940581c0aa0014 11 2047 5 31 11 2047 19 524287
def cc_23_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0513a20440804f85f03e0706e01c03616c0d05a030222040080100184300600c0180300318600c018001800 0x2f8a54b132c24b52890b20a75314ac628d0050b109f2f132c225a0e0741c0d600160702b7805210925002484291604f2309657014a8028f80b280a53e132b88bd6d14ad12d3d242b22bd5856aa8ab53152a427cb04c9e8968381d07035440581c0acf0148c2492c0923928461508a0b90c4f2109641014 11 2047 5 31 11 2047 19 524287
def cc_23_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4390b36a2a82a0a4690a0680a028094e41902318c2308493e4c13040d004003d0c0210801100400 0x4335a716850697a012d3fa567e4a4e28f4e898be9292c242090f412168242577468dc091e4123ba5075478e84a1cc12368246d278dc909b51d3db5271694f4979e12d3b256724a4e28f5c094931210485a090a9bc13024256c048d48e1089c34834614a4b4928e5193414e56294ce51920a13313e35264c24b40e1681c1d0382a8c5017c0a2f82c 10 1023 4 15 10 1023 19 524287
def cc_23_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c09449409405fb5e05e05c15c05c05a15623703603603603603603033002e12e010f1000c20c00c0063060060003000 0xa1128a01249f0289e024b345db145ab8456b5455b435eb335db234eb134d9825990251b023aaf239ae238ad236722315b1494c141aa13aa9139a8138a5136401310f03da203a9d0369c0359b034752388b13c8b2428723a99459984518a3528634a9724e8024a96246782428a23d95129351210482d0482a940260482593024772408e1408d04c8b03491459904518a35a7b3428f24e7e24a8c246722428a23d3b131891292f1210483d0482d0482575234870247524885148840447723c8212881024 12 4095 5 31 11 2047 20 1048575
def cc_23_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1b8322b776c0d8191320640b89702e05c0b81322604c0714e01c0288500a0140280294500a000a00000000 0x4a5cbe2500395cbd1500805cd445eb245dd535eb435dd534ed4349b8342b5341d325e80259d2252d1251cf250cc15e56159c9152c8151c6150c105ec005dbf05c07055bc052ba35cb9150b735cb6250ac138a7134a4038a10347523cab128a612404828a0024ac238ab234a30389f0344223ca7128a6124038289e024a423804a34a31380393404034 11 2047 5 31 11 2047 20 1048575
def cc_23_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xd83a8721de3bc1782e0dc07a0e85c0ae548a90120202400800b29602c0314600c01042004008010001000000 0xba344b735477250461500805c752384213804034d9014de45edd45dd4455b1452dc356d4355db34eb134d9925991251da23978231d8139481311403dd7035c7150d02507745cce15ccb150c505c04850d045ccd15cca150c405cbe050d0349b63414645cce15ccd150c305c03850c735ccb25cca250c205cbd050c734eb9342c515cc4150c305cc2050 11 2047 5 31 11 2047 20 1048575
def cc_23_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x2208060080010 0xe3024db45eb345dde35add359d5356b3351d5346dc345e22497e241e1149531415c1394d1310c04de0045 10 1023 5 31 11 2047 20 1048575
def cur_23 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_23_7 (Nat.sub p 224)) (cc_23_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_23_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_23_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_23_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_23_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_23_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_23_0 p) (Nat.blt p 32)
def f_23 : Nat → Nat × Nat := unpackForestF 0xe3049c092780a4f00450169faf17b5e2eebb56d769dae8e7640a6b939d706a02d2ef1a75e349bc4bd7894af128e8349bc4a19a57334a85e15eca4b994942f0a95e151c769d7854308ae61150c20b984142f02f5e05dbc0b97a942f4a85e0520168f72d72e4a84dc56b66b96c9426e2acdb5e9b6bb36d3a6da6cda3a9b473368e26d1b55a38ab469364ea6c9ccd938a62514c4926c9b51a38a3271360ea78944f1249e0513c0926c1b4d8359b06802d0e4e2cc9c519349d2691a4c94c9826930480292e262cc4c518949d1a502342644a468b069128f6249480a4387048fad6a10a4420447d4bd024a204123ea5a7d4acfa949f49480a3b6c6a4d8979e4123625a774a0d8959cd1e3992873048d8949b11eb61296c04cda909b51d3602401466d28e1a41a3314e6628ccc4f804a5af14e5e28cbc4f97896af0165f294bc05004a1a7c5e4f8a49e9693caf2b93c570289e5693cab2a0144f2a49e4f93c0b2814a4f028024ecf62f1ec524b0487a948f4af1e95a454a08a541142e1e95641278824b1040a1e9523d27c7c090f49680933206a440d28812d10242202bc6c05080ad1a240202ac60530c0a218014202a440538b40a1014a2b260405189cae139542702840508800b10a4221474425288499100140124638d2474a80e3450109e2ed74651c0bb511709c0211c39af0735a134a01cd58411c081380e6a41c178041f8145e028b41094020a80405c028ac0c4e00a2902350020ac040f8041b8001f 8 11
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 228 bds_23 (dagTraceF m_23 s_23 7 f_23) (cur_23 0) s_23 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_0 : treeBlockF 0 32 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_1 : treeBlockF 32 64 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_2 : treeBlockF 64 96 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_3 : treeBlockF 96 128 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_4 : treeBlockF 128 160 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_5 : treeBlockF 160 192 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_6 : treeBlockF 192 224 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_7 : treeBlockF 224 228 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) = true := by decide +kernel
theorem nj_23_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_23_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_23_1 h1 h2)
theorem nj_23_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_1 (fun _ h1 h2 => treeBlockF_at nb_23_2 h1 h2)
theorem nj_23_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_2 (fun _ h1 h2 => treeBlockF_at nb_23_3 h1 h2)
theorem nj_23_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_3 (fun _ h1 h2 => treeBlockF_at nb_23_4 h1 h2)
theorem nj_23_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_4 (fun _ h1 h2 => treeBlockF_at nb_23_5 h1 h2)
theorem nj_23_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_5 (fun _ h1 h2 => treeBlockF_at nb_23_6 h1 h2)
theorem nj_23_7 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := block_join nj_23_6 (fun _ h1 h2 => treeBlockF_at nb_23_7 h1 h2)
theorem nc_23 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 228 (dagTraceF m_23 s_23 7 f_23) cur_23) i = true := nj_23_7
theorem lb_23 : LowerBin m_23 s_23 g_23 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xffff0000ffff
def s_24 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_24 : Nat := 0x171700003777
def ep_24 : Nat := 0x206000000000000000000000000000000040000006060000040000001212000032220000141400000444
theorem epk_24 : ep_24 = edgePack 0xffff0000ffff g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_11, s_11, 5, g_11), (m_3, s_3, 4, g_3), (m_12, s_12, 5, g_12)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_9
  · exact lb_11
  · exact lb_3
  · exact lb_12
theorem sub_24 : ∀ b ∈ bds_24, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x38e9d1a29d0a0ec701 0x7500e9c325c3aa0a170d1a1d3820690d3dda5a34716867508e9d001f 7 127 3 7 10 1023 15 32767
def f_24 : Nat → Nat × Nat := unpackForestF 0x74f3a5d9728b874751a20d0e8601f 3 10
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 9 bds_24 (dagTraceF m_24 s_24 6 f_24) (cur_24 0) s_24 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_24 : treeBlockF 0 9 (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 9 (dagTraceF m_24 s_24 6 f_24) cur_24) = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_24 g_24 ep_24 bds_24 9 (dagTraceF m_24 s_24 6 f_24) cur_24) i = true := fun _ h1 h2 => treeBlockF_at nb_24 h1 h2
theorem lb_24 : LowerBin m_24 s_24 g_24 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xffff0000ffff0000
def s_25 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_25 : Nat := 0x1117000015370000
def ep_25 : Nat := 0x420000000000000000000000006000000220000000600000404000011120000103200001114000015040000
theorem epk_25 : ep_25 = edgePack 0xffff0000ffff0000 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_13, s_13, 5, g_13), (m_17, s_17, 5, g_17), (m_5, s_5, 4, g_5), (m_2, s_2, 4, g_2)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_10
  · exact lb_13
  · exact lb_17
  · exact lb_5
  · exact lb_2
theorem sub_25 : ∀ b ∈ bds_25, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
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

def m_26 : Nat := 0xffffffff
def s_26 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_26 : Nat := 0x15373777
def ep_26 : Nat := 0x22400000000000220040000000000404040000000000103232220000000015040444
theorem epk_26 : ep_26 = edgePack 0xffffffff g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 6, g_14)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_14
theorem sub_26 : ∀ b ∈ bds_26, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := fun _ => []
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 6 f_26) (cur_26 0) s_26 6 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 6 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xffffffff00000000
def s_27 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_27 : Nat := 0x1117171700000000
def ep_27 : Nat := 0x600000000000006000000000000000606060000000011121212000000001114141400000000
theorem epk_27 : ep_27 = edgePack 0xffffffff00000000 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 5, g_15), (m_16, s_16, 5, g_16), (m_17, s_17, 5, g_17)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_15
  · exact lb_16
  · exact lb_17
theorem sub_27 : ∀ b ∈ bds_27, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := fun _ => []
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 5 f_27) (cur_27 0) s_27 5 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 5 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def g_28 : Nat := 0x1117171715373777
def ep_28 : Nat := 0x420206000000600000022400006000000220040000606060404040011121212103232221114141415040444
theorem epk_28 : ep_28 = edgePack fullMask g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_21, s_21, 8, g_21), (m_23, s_23, 8, g_23), (m_25, s_25, 8, g_25), (m_19, s_19, 7, g_19), (m_22, s_22, 7, g_22), (m_26, s_26, 7, g_26), (m_18, s_18, 7, g_18), (m_24, s_24, 7, g_24), (m_6, s_6, 6, g_6), (m_27, s_27, 6, g_27), (m_20, s_20, 6, g_20), (m_11, s_11, 5, g_11), (m_14, s_14, 6, g_14), (m_15, s_15, 5, g_15), (m_8, s_8, 5, g_8), (m_4, s_4, 4, g_4), (m_10, s_10, 5, g_10), (m_16, s_16, 5, g_16), (m_5, s_5, 4, g_5), (m_17, s_17, 5, g_17), (m_9, s_9, 5, g_9), (m_7, s_7, 5, g_7), (m_12, s_12, 5, g_12), (m_13, s_13, 5, g_13), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_21
  · exact lb_23
  · exact lb_25
  · exact lb_19
  · exact lb_22
  · exact lb_26
  · exact lb_18
  · exact lb_24
  · exact lb_6
  · exact lb_27
  · exact lb_20
  · exact lb_11
  · exact lb_14
  · exact lb_15
  · exact lb_8
  · exact lb_4
  · exact lb_10
  · exact lb_16
  · exact lb_5
  · exact lb_17
  · exact lb_9
  · exact lb_7
  · exact lb_12
  · exact lb_13
  · exact lb_1
  · exact lb_2
theorem sub_28 : ∀ b ∈ bds_28, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_28_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa90ca747a740a683a602a5439eda9ec09e429c099c009c009b8297908b3289c5888586498409796b6bf660ec55ec47f839f833d827b1221615f108b500610001 0x235b81c56d07d15808c5502ad740ab5501297404a5501e4980585505c0e8140360719f008e7401b1b00ba4401e5100984800e11004a4401e5100884404a0e00883404a9100794400e11008d6d02359408c6e0711b403c5e01f16807c5600f1480ab4d02ad1404a4d06c9281a24601291404a4401e5180792600e1341904a0261240884600e114038440221041603a0480d804a440321101756e05958807c5e01f17404a5d012954079260261740583504cd20049440515b81256201f17807c5d016d6405b51016d2405b410369b80da460168f80495d0125540593e0164c8078160815bc1e56e0235ac06d6a02359c06d6607558c185620231bc03c6b02319c03c6301f17c07c5e01f1740db6f022d9c0db5f02ad740db5702ad5403b4f036d1c0ba6f02299c0ba5f0129740ba5701295403a4f02e91c0ba3701e4980586f0221ac0586702618c0385f00e1740384f02612c0984900e10c098410260ec1503a0160dc110360260ac0582702b1b008c6802319014c6002adb003c5c0531600ac5400f1400ab5402b1f006c7801b1d014c7002adf00ba7c01e5f00587c0261c003c5c0531600ac5400f1400ab5402e950079540261600585403d5bc0e56b03559c0c56302b1bc0ac6e02b1ac06c6a02b19c06c6602b18c14c6202b17c03c5e02b16c14c5a02b15c0ac5602b14c03c5202adb80ab5601ed380ba6f02e99c0ba5f02e95c0aa4f0129340aa47012914079260161bc0986b01619c0986301617c0985b01615c098530260e40982b01609c4756f1155ac4356710558c0dc6f03719c0dc5f03715c0bb6f02ed9c0bb5f02ed5c0bb4701e8d80596f0265ac0596702658c0595f02656c0595702654c0994b0e4528059470bc5180993b0164dc0592501e1bc2206e01e1ac0686a01e19c0686601e18c0786201e17c0385e01e16c0785a01e15c1005601e14c0385201e12c0784a01e11c0b04601e0ec0483a01e0dc0483601609403e7e00f9f406d7a00f5e406d7600f5c406d6601b5940cc6d02319404b6d012d9405a7e01a9e805a760229c805a6e0169b405a6c0229a805a690229a005a6601699405a6402298805a6104a98003a5e02296805a5600e9480ca4a01691804a3a0128d80592e0161b405869016194058610321280584601606406e7e00f9f403e7500f9c806d7600f5d403d6e00f5b403c5d03315403b5d012d5405a7e01a9e805a7601a9c803a6e00e9a803a6600e98803a5e00e97403a5c00e96805a5904a96003a5601695405a5400e94803a5100e9400ca4a01691804a3a0128d80592e00e17405859016154038510321280584601606403e7e00f9f406d7e0235f406d6e00f5a406d6200f58406c7e0331f419c7c01b1d406c7201adf804b7d02edf004b7501adc805a7e0169f405a7c01a9e805a7901a9e005a760169d405a7401a9c805a7104a9c005a6e01a9a805a6601a98803a5e02296805a5600e9480ca4a01691804a3a0128d80697e01e5f00592e0161f80587d0161f0058790161d4068720161c40f8700321280584601606403e7d00f9e806e7600f9d408d7e00f5f403d6e00f5b403c5d00f16803c5603315419c5400ed7403b5a00ed5804b5502ed5005a7e01a9e805a760229c803a6e00e9a803a6600e98803a5e00e97403a5c00e96805a5904a96003a5601695405a5400e94803a5100e9400ca4a01691804a3a0128d80395601e5500592e00e1740385a0161640f85800e15805855016150038510321280584601606405d6e00f5a803d6601758808c6e02318812c5e0231740ab5d02ad5408b4d032d1404a5d0129540795e0161780585d016164058550221480585101a1400c83a0160d808d6f01b5ac06d6702358c0cc6f01b19c08c5f03315c0bb6f01ad9c08b5f02ed5c0bb470165bc0596e0165b40895f00e5781295b04a568129570145580895300e5480c94b02a5280c94702a5180b93b0124e80b9370124d80586f0161b40586b01619c0586501617c0585b01615c0585301612c0c84a01611c058460160ec0583701606c058190235b812d6d0231b408c6501717403c5901715403c5102ad740ab5501297404a5501e5580585d0221680385900e16005856016154038510320e8058360235bc03d6b02359c03d630331bc08c6700f17c0cc5702edbc08b6700ed7c0bb5702ed1c1296f00c5b80896b01a5a80896701a5981296304a588059570165580595503252c0a94a03251c0a94602e4ec0493a02e4dc049360161bc0586b01619c0586300e17c0585d01615c0585500e14c0584b032128058470161180583b0160dc0381b00e0640956f0215ac0756701958c0cc6f03319c0cc5f03315c0bb6f02ed9c0bb5f02ed5c0bb470169bc05a6e0169ac06a6a01699c05a6601698c0426201697c03a5e01696c0225a01695c05a5601694c03a5201692c0ca4a01691c05a460168ec04a3a0168dc04a360164b80586f0161ac0586701618c0585f01616c0585701614c0584b032128058470161180583b0160dc05819ac517eae45ba9915e9e453a54d7e93357a44d3e873479ec97e782579d493e692478d48de2915f89855e2314f85c51de313764849d7105f5b416d6a05759414d6204f57012d3a0474d810d2903b23c0dc5102b12009c0a01b00405c0003f 16 65535 6 63 11 2047 22 4194303
def cc_28_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xf50bd40ee1fb80e71f027bd0ef40ba0ee80ba02cc7b302cc0ac1e02c8001f04751dcc2700db43536944248252004608d9004c81000010000 0x1e561f8aa0ac7c176f81e9f1e8be07970190f8261c0562a0bb540f4a81e561d8aa09858190a9015bdf2b5bc56774ac62edbc5db38bb5f176ae1e8d83cb7a616e0f2d61e59c3cb1879620f2be1e56c3cad079572a2ac1e54c3ca28793b092741e4dc249b05925130de261ac4c3389863130be2616c4c2b898530b08a260ec4c1b87825156d8501b03c300ab540f0b0dc1502e3e35470156f82e9f03cbe3407c0f0e0c91602e2a0ab54174a81e5503c2c3105470aded95ad9ab3b05630b8de171ac2e3385c630b8be1716c2e2b85c531b6dc36d582da70ba6f174ce2e97c5d2b85a4f0b49c1691c2d21079260f0de8c1b83c35878670f0c61e1883c2f8785b0f0b41e15c882b078530b09e161383c268782b090541e09c2413058155caf80f5b046341f46407af87d17046280ba7c0f2f8161f04c380886c250c0129b03cb60886c254d81e5b02c3603d6d0fad20f5943eb09f46e118da2317846290ab6d156caac9b8253684a6c094caa89883cb707926110dc161b42c36088690b0caa41884c30a703a4806c129b0643607d6e0fada5d1753a2a84a5d094aa1e4984c2a858354a6c0125b03eb707d6d288ba911542db485b610b6b216d446d370da460b47c1257424aa8593e0b2641e0583eb787d6e0fada231bc363586c67118c6b517cf22e88c5b078b2b115d422a88c53078a236dbc35b38db5f156ba36d5c55aa88b4f1b68e2e9bc35338ba5f094ba2e95c252a88a4f1748e2e8dc3c930686b130d21619c4c31898610b0ae161542c278984b0b08e2210c4c1da603a0b06e8c0d84c158582711af0715c036b221464 14 16383 6 63 11 2047 19 524287
def cc_28_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xd6c0d642d409d400d400d382cf90c332c1c5c085be49bc09b16ba3f698ec8dec7ff871f86bd85fb15a164df140b5356d3150262d219213790ed200b900020000 0x79440c8445e56e5d56204c5e04c5d0795d07955049250985d058355a348078445b56e5956204c5e04c5d05b5905b5105b4905b410da6e0da4605a3e0785d078550583e05832048156756f6556e08d6b06d6a08d6706d66645635f56208c6f03c6b08c6703c6304c5f04c5e04c5d0db6f08b670db5f0ab5d0db570ab5503b4f0db470b96f089670b95f0795d0b957079550394f0b9470b937049250586f0886b05867098630385f0385d0384f0984b0984903843098410983b5c03a05837580360981b058170ac6c08c6808c6415c600ab6c03c5c15c580ac5403c500ab540ac7c06c7806c7415c700ab7c04a7c0b97c0587c0987003c5c15c580ac5403c500ab5404a540b95409858058545656f5556b54567535630ac6f0ac6e0ac6b06c6a0ac6706c660ac6315c620ac5f03c5e0ac5b15c5a0ac570ac560ac5303c520ab6e0ab5604b4e0b96f0b9670b95f0b9570a94f0794d0a94707945049250586f0986b05867098630585f0985b0585709853098390981b058178e56f8c56b8a567885630dc6f0dc670dc5f0dc570ba6f0ba670ba5f0ba570ba4704a350596f0996b05967099630595f0995b05957099530994b8014a0594776146049350992b059270486f6906e0486b0486a048670686604863048620485f0385e0485b0485a048575705604853038520484b0484a0484752046048350482b0482a048270782603e7e03e7d06d7a03d7906d7603d7106d6606d650cc6d08c6504b7e06b7a04b7608b7204b6e04b6d04b6c08b6a04b6908b6804b6604b6504b6408b6204b610fb6003b5e08b5a04b5603b520cb4a04b4604a3e0796d079650793d049350586d0586905865058610c84a058460482906e7e03e7d03e7503e7206d7603d7503d6e03d6d03c5d0cc5504b7e06b7a04b7606b7203b6e03b6a03b6603b6203b5e03b5d03b5c03b5a04b590fb5803b5604b5504b5403b5203b5103b500cb4a04b4604a3e0395d079550793d049350385d0585905855038510c84a058460482903e7e03e7d06d7e08d7d06d6e03d6906d6203d6106c7e0cc7d18c7c06c7506c7204b7e04b7d04b7c06b7a04b7906b7804b7604b7504b7406b7204b710fb7004b6e06b6a04b6606b6203b5e08b5a04b5603b520cb4a04b4604a7e04a7c04a3e0697e0797d0b97c06975069720793d049350587e0587d0587c058790587506872058710f8700c84a058460482903e7d03e7a06e7603e7508d7e03d7d03d6e03d6d03c5d03c5a03c560cc5518c5404b7e06b7a04b7608b7203b6e03b6a03b6603b6203b5e03b5d03b5c03b5a04b590fb5803b5604b5504b5403b5203b5103b500cb4a04b4603a5604a5404a3e0395d0395a03956079550b9540793d049350385d0385a058590f858038560585505854038510c84a058460482904d6e03d6a03d6604d6208c6e08c620fc5e08c5d0ab5d0ab5508b4d0cb4504a5e0795d079550585e0585d05859058550885205851068500c83a0583608d6f06d6b06d6708d630cc6f06c6708c5f0cc5704a6f04a6e04a6d08a5f03a5e0fa5b0fa5a0fa574c25608a5303a520ca4b0aa4a0ca470aa460b96f069670895f0b9570b9470b92f0792d0b927079250586f0586d0586b05867058650585f0585b05857058530584b0c84a05847058460582b058290581b0581708d6e0fd6d08c6d08c6504c5d03c5904c5503c510ab5d0ab5504a560795d079550585d0885a03859038580585605855038510c83a0583608d6f03d6b08d6703d630cc6f08c6703c5f0cc570fa6f4a26e08a6b06a6a08a6706a660fa630fa6204a5704a5604a550ca4b0aa4a0ca470aa460b96f089670395f0b9570b9470b92f0792d0b927079250586f0586b05867058630385f0585d0585705855038530584b0c84a05847058460382b038290581b058175056f4f56b4e5674d5630cc6f0cc670cc5f0cc5704b6f04b6e04b6b06b6a04b6704b6604b634b36204b5f03b5e04b5b4935a04b5704b5604b5303b5204b4b0cb4a04b4704b4604a3e0b96f0b9670b95f0b9570b9470493f0793d04937049350586f0586b05867058630585f0585b05857058530584b0c84a0584705846048290581b0581703e7e03e7d06d7a03d7906d7603d7106d6606d650dc6d08c6504b6d04b6507a360596d0896905965099614014a38146059250887e0687a06876078720886e0786d1e06c0786a07869078680886607865088640786207861078600385e0785a08856038520784a0f0460483a048360582506c6e06c6a06c6606c6203c5e03c5a03c5603c520ab4d0ab4504a4d04a45079260384d3f03a3703606e7e03e7d03e7503e7206d7603d7503d6e03d6d03c5d0dc5503b5d04b5507a360395d0995905955039513e14a36146059250687e0687a06876068720386e0386a03866038620385e0385d0385c0385a07859078580385607855460540385203851038500784a0e0460483a048360582503d6d06d6903d6506d6108c6d03c6907c6503c610ab6d0ab6504a6d04a650596e07926058653d03a340360581503e7e03e7d06d7e08d7d06d6e03d6906d6203d6106c7e0dc7d0dc7c06c7506c7206b7e04b7d0bb7c04b7506b7206a7e07a7c07a360697e0597d0597c06979059750697209971099703c14a33146059250687e0787d4407c0687a06879068780687606875068740687207871078700686e0686a06866068620385e0785a08856038520784a0d0460483a048360582508c6e06c6a06c6607c6203c5e03c5a03c5603c520ab4d0ab4504a4d04a4505946079260384d3b03a310360581503e7d03e7a06e7603e7508d7e03d7d03d6e03d6d03c5d03c5a03c560dc550dc5403b5d03b5a03b5604b550bb5403a5607a5407a360395d0395a0995909958039560595505954039513a14a30146059250887e0687a06876078720386e0386a03866038620385e0385d0385c0385a07859078580385607855420540385203851038500784a0c0460483a04836058251716c07960 16 65535 6 63 11 2047 20 1048575
def cc_28_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xf203bc3ef03bc0e81fa00e803847b5b2d40b112a87a80a943a20e21a8609f497d01ec26b40e723900d443500a4c221c8801f0c7421a0c01a 0x55aa04858fc0a8171f3e2380ab7c094f82e5f3d83e04870f28b01715055aa04a54172a812163c02a7f56ffaad7e959fbab185c6f0b8d61719c2e3185c5f0b8b61715c2e298db6e1b6ac16d385cb78b967172be2e55c2ca78594e0b28e1650824928486fd40dc121ac243384863090c41217c242d8485a090af6015824298484f0b09c1213424128481b090341205c3c0b7557c07ad8231a3323203d7ccc8b823140253e0b97c0b0f8261c044360f860094d81e5b0443604a6c1f2d8161b01eb684d6907aca13587323708c6d118bc2314855b68ab65094ddc85b83cb68796c0f2cbc458824928886e0b0da161b0443485865e00c426187701d6b0360f2d8321b026b704d6dbc8bbb91543cae879550924a261542c1aec3600f0d8135b826b6db45dd68aa16da42db085b590b6a2369b86d2305a3e0f0ba1e1542c1f058320902a135bc26b704d6d118de1b1ac363388c63e88bf95174462d83c59e68afbd154462983c511b6de1ad9c6daf8ab5d1b6ae2ad5445a78db47172de1a59c5caf8795d172ae1e55444a78b9471726e124943435898690b0ce2618c4c30858570b0aa1613c4c258584711086260ef681d05837d406c2606c2c0b88d78c6ae01b593423208d6ec6adb99158462a8ab5d156aa1e5743caa849250b0ab780ead81b6367c11ce81b1b025220b944130900e110252207944110883e0e0441a04a441f2880e11046b688d65118dd8d1b41e2f04c5a098ac0f14855a68ab450948c1e53710a5611460f28a1e51024928384dc0094261244423038450708822106e81d59036 14 16383 6 63 11 2047 19 524287
def cc_28_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xa2c351602831141809ec44f6027b013d809ec04c4662a71061e751c36e757f709e4343d69fe40d25a601221dc8ea483c721d020e8007008380018870c400541c034e0003 0x4b4c4f9a4012d112e68004a4c03ca6012d713a4b805a5802d2a2609400f2b80982802c12012d71364b805a5802d2a25c9400f2b80982802c1203b1b81d8ac04b6e025ab2649b80d4d406a664c13100e9792e4b49625601d2901e5b80f2ac0586e07c3103e1680b0ac058490241c8120e0090540482902c0c81e0600bafc06d7a02ebb2815c807adc9e56a02eb300f5881d8fc0ec6602e2f012df80d6f404b764e1b900edb9346d404b6601db1012d78096ba04b5c02dad012d640b6b004b56025aa812d500b6a404b514a9a80129f8094cc04a5e0252e01e5f80f2cc0595e03cae0161f81f0e40f86a02c330161240b07a0483a0241c8120e00906c048350241a0160c4090520482802c0c81e0600badc05d6204637023188138bc08c5d035b5016d98076bc05b59045a9016d44116a003b4e02da480ed080b68208a6e06d2f0229181b48805a3e024ae8125540b27c0593203c2e81e1540b07c05832046b781b5ac0dace08d6302e378171ac0d8d405c6702e3301717c078bc05c5b02e2b81714c078a40db6e06dab016d38254de06a670452f84a95c0b49e05a4e02d238169081f2de06967044af83e55c0b29e0594e02ca38165081f24e0586f02c370161b4110be0985b06c2d03615d260ac0885302c278161381b09a0983904c158120a81b04e0482604c0d81e0681b02e07816046b70275b4118da08c6502e2e8171540d6d405b6902db3016d84116b405b59045ac016d580b6a203b4e01da10229b81b4ac08a4602d1f012574092aa0593e02c9901e1740f0aa0583e02c190235bc07ad608d6701eb18171bc0b8d606c6a02e338171980b8c603c5f01e2f01715c078a603c5206db7036d580b69c12a6f0453380e97c254ae05a4f02d2701691c0b4840f96f044b380e57c1f2ae0594f02ca701651c0b2840f92706c37a441b8110d60886704c318361880b0ae0585602c2a81613c0b09c0d84d04c1c8260ac090540d8270241302606c0f0340d81703c0b4a15be4cad71a567872b18171bc0b8dc05c6b0363501719c0b8cc05c637ca3101717c078bc05c5b7022d01715c0b8ac05c5301e29374db9b46ac05b4e68937b3c99d9a4bec325702d278169380949abe24c02d238129140b484b516f598b3ac457d4e2ae0594f02ca701e535442980594702ca28165092824e0586f02c370161ac0b0ce058634903101617c0b0b69005a02c2b8161580b0a60583902c159d80a80b04e0582602c0d8bc0680b02e0581601f3f00f9f40daf403d79036bb00f5c40dacc06d6506e368231940f4da07a650251a8165b4112d20596504cb0a1c528fe28c049350443f0121e80d0ec04872044370121b4ca0d80486a024348121a0110cc0486504432012188090c20486001c2f012168110ac03852024251581180906a0482a03c130131b8098d406c660263100f178078b403c5601e2902ad341568a0794d03ca28124940709a8603a3f01b01b9f807cfa03e7501f3901b5d807aea03d6e01eb680f1741b8aa03a5d03d2a8128d4072ba0995902caa80e5450a2947d1460249a81a1f8090f4068760243900e1b8070d40386601c3100e178070ba0385c01c2d012164090b0038560242aa34150070a40385101c28012128aa08c048350241501e09807ada04d6901eb2813584118da03c690263280f184156da0ab650253701e5b40f2ca0492502c32a100e8f606c0482501f3f00f9f40dafc08d7d036b700f5a40dac403d610363f0371f41b8f806c7503639012df8096f806a7e03d3e82e9f00d4ea06a720251a81a5f80b2fa0597c034bc8165d40d2e40997104cb820c528f428c049350343f0121f5160f80487a0243c8121e00d0ec048750343a0121c8090e204870034370121a80d0cc0486201c2f012168110ac03852024251501180906a0482a03c130231b8098d404c660263100f178078b403c5601e2902ad341568a04a4603ca681e5140924a0384d4101d1e00d80904a03e7d01f3d01b9d807cea08d7e01ebe80f5b807ada03c5d01e2d00f1581b8aa0dc5401dab012d50074ba03a5a01d2b01e954174a804a3501cae80e568132b20995801cab0165540b2a803951408a51dc5180926a0887e0243d01a1d8090e40386e01c3500e198070c40385e01c2e80e170070b4048590242c00e158090aa8905401c2900e144070a00484a298230120d409054078262f0b6012580092b0861540563e012df0174f88417c024b80321f0130e00ac54025aa02e950092b08215404c2c0321510eade8556b41ab3a0558c174de0ba6705d2f82e95c0946a0496f368b70125ac092ce04963024b101257c092b60495a024ab970558092a6049450249a8124ac092540492703c930261bc130d60986704c3182617c130b60985704c298161140906a0982b04c1382adb0b60d804860 17 131071 7 127 11 2047 21 2097151
def cc_28_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xe639cb07844f002df83aa57520ea40d20b6ddec45cab88f96e7e1cc0b6cb6d02da01a63b4c06902bd5576121373924604882f889f033806000030000 0xc245fc145bc0457bf45304a5f04a5b04a5704a5304a4f04a4b04a4704a430b95f0b9570b94f0b9470492f049270585f0585b05857058530584f0584b05847058430581b058170793c05c7cb847805c74bd4700ba4c0697c0794c0587c0987005b6c0793405d6810c6e10c5605b6603b5eb835aba35603b5204a3d04a35069660795e0693e079260586e0f8620f85a058560783a058390b82a058260693407b6cb8368b736407b600793407d6d03d69bc56503d6105c7e06c7a05c76bb47205c6e05c6d05c6c07c6a05c69b946805c6605c6505c6407c6205c6107c6003c5eb645a05c5603c5210b7e10b5605b4e04a6d04a6505a4e04a4d0ba4c04a4505a4206976069660795e0594e0794c079260587e0f8720586e0586d0586c05869058650786205861078600f85a05856058390b82a0582605b6e03b5e08b5a08b5603b5204a3d04a350696e079560793e0583908d7d03d7906d7503d7105c7e05c7d05c7c06c7a05c7906c7805c7605c7505c7406c7205c71b447005c6e06c6a05c6606c6203c5e08c5a05c5603c5206b7e0ab7c06b6e08b5605b4e04a7d04a7505a4e04a4d0ba4c04a4505a420697e0696e079560594e0794c0587e0587d0587c058790587506872058710d8700586e068620885a05856058390b82a0582608b6e06b6a06b6608b6203b5604a3d04a350796e039560793e0383908d7e03d7a06d7603d7205c7e06c7a05c7608c7203c6e03c6a03c6603c6203c5e03c5d03c5c03c5a05c59b245803c5605c5505c5403c5203c5103c5008b7e03b6603b560ab5405b4e03a5d04a5505a4e04a4d0ba4c04a4505a420797e03966039560594e0794c0587e088720386a038660385d0385a058590d85803856058550585403851058390b82a058260793c06c78ae47005c5cb045805c54aa4500ba4c039540794c098580585405b5406e78ae670ad36c07b6807b64aa360079340393410c6e10c56ab36e06b6a06b66aa36203b5e04a3d04a35079660395e0393e079260586e0f8620f85a058560783a058390b82a0582605b640793407e7e06e7a06e76af67205c7e06c7a05c76ac47205c6e05c6d05c6c07c6a05c6907c6805c6605c6505c6407c6205c61a946003c5ea845a05c5603c5210b7e10b5605b4e04a6d04a6505a4e04a4d0ba4c04a4505a42079760396e0395e0594e0794c079260587e0f8720586d0786a0586907868058660586505864058610f85a05856058390b82a0582603d6e03d6d06c6a03c6906c6603c6106c5606c5507a5d07a5907a5507a510495d049550585d05859058550585106d6e03d6d03d6503d6206c6603c6503c5e03c5d03a4d07a4907a4503a410394d049450384d05849058450384103d6e03d6d06c6e08c6d06c5e03c5906c5203c5106b6e0ab6c06a6e07a6d10a6c06a6906a6506a6207a6107a600696e0496d0b96c04965069620586e0586d0586c058690586506862058610d86003d6d03d6a06d6603d6508c6e03c6d03c5e03c5d03b460ab4403a4d03a4a07a4907a4803a4607a4510a4403a410394d0394a03946049450b9440384d0384a058490d84803846058450584403841a645fa545ba4457a345307a5f07a5b07a5707a5307a4f07a4b07a4707a430b95f0b9570b94f0b9470792f079270585f0585b05857058530584f0584b05847058430581b0581704b4ca134804b449834004a4c0794c 15 32767 6 63 11 2047 20 1048575
def cc_28_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x9d0e4454a2004fe246aa935205a012cf026740b10558702c3806082a96dd401684383f4598ae0c4025c8b2e0097000b10e58802c009365499043137140907c481f3e001f 0xac6e08c6d08c5e08c5205b6e05b69df36205b6106b5a05b5603b4e03b4205a3e05a320593e059320d86a0586905866058610585e088520884a058460d82a058260d81a0581608c6f06c6b06c6708c630ac5f0ac5d08c5b0ac57de45508c5305b6f05b6b06b6a05b6905b6705b6605b6305b6105b5f05b5b06b5a05b5906b5805b5705b5605b5305b5105b4f03b4e05b4b05b4705b4303b420ea6f06a670aa5f0aa5708a4f0ea4705a3f05a3e05a3705a321096f069670a95f0a9570894f109470593f0593e05937059320e9270586f0586e0586b05867058630d8620585f0585b0a85a05859058570585605853058510584f0584b0d84a0584705846058430582b0d82a05827058260581b0d81a058170581605b680d86008d6d08d6508c6e0ac6d06b6a05b6906b6805b6605b6103b5e05b5903b5205b51dc34a05b4905b4605b4105a3e05a320593e059320586e0586908862058610d8600885a058560584e058490d842058410d82a058260d81a058160ad6f0ad6e08d6b08d670ad63db56208c6f03c6b08c6703c6305b6f05b6b06b6a05b6705b6605b6303b5f03b5e05b5b05b5905b5705b5303b5205b5103b5003b4f03b4e05b4b05b4905b4703b4303b4205b410ea6f08a670aa5f0aa5703a4f0ea4705a3f05a3e05a3705a321096f089670a95f0a9570394f109470593f0593e05937059320e9270586f0586e0586b05867058630d8620585f0585e0585b0585905857058530a852058510384f0584b0d84a0584705846038430582b0d82a05827058260581b0d81a058170581604a3c05c7cd447805c74d947004a7c04a4c0b94c0587c0987004b6c04a3405d680ec6e0ec5605b6603b5ed435ad635603b5204a6604a5e04a3e0793d07935049250586e128621285a058560483a048390b81a0581604a3404b6cd4368d336404b6004a3404d6d03d69d856503d6105c7e06c7a05c76d747204c6e04c6d04c6c04c6a05c69d546804c6605c6505c6404c6204c6104c6003c5ed245a05c5603c520eb7e0eb5605b4e04a7604a6604a5e04a4e04a4c0496d079650594e0794d0b94c0594505942049250587e128720486e0486d0486c05869058650486204861048601285a05856058390b81a0581605b6e03b5e08b5a08b5603b5204a6e04a5604a3e0793d079350483908d7d03d7904d7503d7104c7e05c7d05c7c04c7a04c7904c7804c7604c7504c7404c7205c71d047005c6e06c6a05c6606c6203c5e08c5a05c5603c5204b7e0ab7c06b6e08b5605b4e04a7e04a6e04a5604a4e04a4c0797d049750594e0794d0b94c05945059420487e0587d0587c048790487504872058710d8700586e068620885a05856058390b81a0581608b6e06b6a06b6608b6203b5604a6e03a5604a3e0793d079350383908d7e03d7a06d7603d7205c7e06c7a05c7608c7203c6e03c6a03c6603c6203c5e03c5d03c5c03c5a05c59ce45803c5605c5505c5403c5203c5103c5008b7e03b6603b560ab5405b4e04a7e03a6603a5604a4e04a4c0395d079550594e0794d0b94c05945059420587e088720386a038660385d0385a058590d85803856058550585403851058390b81a0581604a3c06c78ca47005c5ccc45805c54c645003a5404a4c0b94c098580585404b5406e78ca670c936c04b6804b64c636004a3403a340ec6e0ec56c736e06b6a06b66c636203b5e04a6603a5e03a3e0793d07935049250586e128621285a058560483a048390b81a0581604b6404a3404e7e06e7a04e76cb67205c7e06c7a05c76c847204c6e05c6d05c6c04c6a04c6904c6804c6604c6504c6404c6205c61c546003c5ec445a05c5603c520eb7e0eb5605b4e04a7603a6e03a5e04a4e04a4c0796d049650594e0794d0b94c0594505942049250587e128720586d0486a0486904868048660486504864058611285a05856058390b81a0581603d6e03d6d06c6a03c6906c6603c6106c5606c5504a5d04a5904a5504a510795d079550585d05859058550585106d6e03d6d03d6503d6206c6603c6503c5e03c5d03a4d04a4904a4503a410394d079450384d05849058450384103d6e03d6d06c6e08c6d06c5e03c5906c5203c5106b6e0ab6c06a6e04a6d0ea6c04a6904a6504a6204a6104a600696e0796d0b96c06965069620586e0586d0586c058690586506862058610d86003d6d03d6a06d6603d6508c6e03c6d03c5e03c5d03b460ab4403a4d03a4a04a4904a4803a4604a450ea4403a410394d0394a03946079450b9440384d0384a058490d84803846058450584403841 17 131071 7 127 11 2047 20 1048575
def cc_28_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xd67f502d307442d0067f192364417e4df807e01f80732dcc06e15ac36b01985630d25a48051c142150804200dcb3508d013208c4100c4000 0x5d6e01eb500f5a407acc05d6202eb0817580118dc03c690463100f185cc8bc08c5d821af40c978094ba04a5c0252ac0894a022bc0795d03cae01e555fe2a40585e02c2e8161640b0aa0885202c2881a1401d6f804a440251e042df00f2880793c046b781b5ae18ad206d67046b1c2d5840b6de05b6e02db6822d7c076bd0935b729ad414d5dfc6ac08b5301da935c9bc0d4ce08a5f6412bbf48fc0947afc2370251aaec5bc0d2ce0895f560abbec4fc0f27afa13703c9aa8049c0b0de0586d02c3581619c0b0ca0585f02c2d81615c0b0a60583b02c1c8160ac0b04e0581b02c0b80f5b807adaf536d035b501ad98116ca05b5d035ad016d580b6aa05b5402c2e8161540bac008d6e01eb680f158158a806b6a045b481ad99d46c203b567b9aa80e968074ac0395a01cab00e174070b40385602c2a816151eaaf805d6c01eb002b190116f0e7370035b23d0991e62c80386802c32012951dc2b00f9540442c016150252900b944044243b8960254a8079540442c0161501f2900b944044240235b9ceada08c6d04632817174078b205c5501e28bc4d58094baf025a7792b012954094a80795d768ad3b05580f2aa0795402c2e822168070b20385802c2b016154070a205b6402eb03a99c1ce8f808c74749b201ad3007ad203d61045b739cdb4116ace63550251e8128d40f27a0793502c1c83ad900948804a3c085b201e5100f27808d6f7c2b700f5ac11ace03d637b2b13c8dbdd66dc08b6b035b5022d9c0d6cce8363729b1016d5c0b6ac05b556913782299c074bec42577211f8128f5c646e04a355b0b782259c072bea81577109f81e4f5c226e079354f0938161bc0b0d60586702c3180e17c0b0ba0585702c2a80e14c070760383902c1581609c0b03605817 14 16383 6 63 11 2047 21 2097151
def cc_28_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xc201b1a1b101a0a17dc67d807c827b037a027a007883691f6881582157814721204e20001c081214120010041000100010000a8b0a0108040506030403000006 0x482a025b7012da80b6d31e368025b3012d88096c204b6002daf01ad680b6ac06b5201da7022d280b68c03b420352f0229180b47c0593e03c9e82e4f00b26a05932024370121880b0bc06852044250161180b0520b81a02c0b01e0a80b6dc07b6a02db4c70da00b6cc07b6202db081ed800b6bc06b5a02dab01ad480769c08b4a02da300ed080d4bc08a4602d1f0164f80927a0b93c0249a8164c80b0dc0786202c2f01a148110940584602c1482e0680b02c03e7e01f3e81b5f811afa06d6e01eb481b58807ac205c7e02e3e8171f00d8f405c790363c0171d80b8ea05c74036390171c63e8e005c6e036350171980d8c403c5e0462d017158078a406b7e055be01adb8116ac05b4e0353f0129f63a4f804a75035390169380949ac024c025228169080d2fc0797d8d8be01a5d40d2e40594e03ca6a905300b28a0594202c3f0161f40b0f80587902c3a81a1c80b0e20d87002c3701a188110b40585602c1c9e80a80b04c3301a02c0b02e4f02526004a3c07c9e4544c0172780f9300951e4548c00f27808c6e01e2b016db80b6d405b66045b100ed78076b403b5601da9464d263047c04a3d0251e0128d62e4651613e03c9e81e4f00f26b1413202c37022188070b40385602c2480e0e4f2054058261900d0160580905405b6e035b5016d98116c403b5e01dad00ed58076a404b4e025a5012d240969004b46025a1016d062468008a6e01d2b0168f80b27c0793d05c9e0164d40b2640586e0443100e168070ac0484a024230160a4170340581603c15016db80d6d405b66045b100ed78076b403b5601da9016d380f69405b4903da4016d180f68405b41881a00229b8074ac05a3e02c9f0124f4172780493502c990161b8110c40385a01c2b01e1280b08c0582905c0d01605807cfa03e7a0373b00f9d411afc03d7d01eb700f5b40b8fc06c7a02e3c81b1e00b8ec08c7202e38c2d1c0078dc03c6a02e34bd91a0078cc03c6201e3080f180078bc03c5d01e2e00f1680b8b31345801e2b0171540b8a803c5201e2880f140116fc03b6601dab02ad500b69c03a5d01d2d00e958094ab1125402d270129357e49804a4502d2100e574072b40395603caac3c5500b29c0794d518a60165140b2840587e0443900e1a8070cc0385d01c2d0161641b0b00385602c2a816150070a2058393b815016098600340581601eb700f5b4076d403b6601dab434d54070ba0585501eb700f5b4078ac03b6d01db500ed9a106ca03b5d01dad00ed580b6aa05b5401d2d00e958072b40395601c2e80e168070ac0585504636399192146f803b4c01f3c0179c210ae00ac6c01db6398d60116a10726c830b60161b00d0c005d6002eb002e570252a00885002eb00129701f2b90015002c2e0221400bac00b95c07ca80221400bac012a5c8012801e5700b0b808850 16 65535 7 127 11 2047 21 2097151
def cc_28_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x8de2237018c432133c7c909d5b9700ad9f425f70d62b651ed928be426f8ff15396ccdc1330accb913284c097931fec0623b10110388f05b10168005608140304c0813000460c0023 0x12db0094d804a68025320269800f2d80982802c120221100badd3d56202e2f0271740d0d40686602c2f0261740709c0384204c1d02a0d80bcfc06e7a02f3b5159c80badc0fd6d06636817194096fc06b7a025bb508dc8096dc04b6d025b6016da8096d205b68025b3012d94096c805b62025b0cfcd80076bd3e35a025ab00ed481969404b460253f0129b8094d804a560252301e5f80b2dc0796c03cab01e518110f40587601c3700e1b4070bc0585901c2901614419094058460241f0160f40b078048390241a8120c80b0633c030024148160640bade05d6e02eb581b5a80bace05d6602eb1d45588118de03c6b0463380f18c0b8be05c5e9ba2e832dbc116ce05b5f065ae816d5c0b6aa03b4f065a3d389bc114ce05a5f0252e81695c094aa03a4fa61238328de922de0896702caf81e5740b2ae0595501ca7d1c51c1926f3b12702c378161ac110d40586702c3301618c070be0385e01c2e80e13c0709c0584b02c2480e10c070840584102c1d8320e80b06e0583602c1581609c0b0360581701eb780f5ac07ace03d63046378231b8118d606c6a0463381b198118c608c6201e2f80f178116dc08b6601daf00ed580769c08a6f0453380e97c074ae0aa4f0252682a91c0948a0aa35044b782259c072be03957054a781e5341528e079450549a83a49c0b0de0886e0443581619c110c60886201c2f80e16c070b40385701c2b02612c130920983902c1a8260ac0b04e0981b02c0b80f17c078b603c5701e29822d7c116b608b57045a980ed3c0768e03b430452f82295c0749e03a470751f82a8dc112be0895701ca780e51c1f27e0a93707c9381617c110bc0885b02c2b82214c110a40384f01c2580e1280708e0384601c218260ec0b06e0983304c1581609c130360581701eb780f5ac07ace03d630463782319c078be03c57045b7822d9c076be03b57065a38229bc114ce03a5f01d2b83291c1f46e0596f02cb58225a80b2ce0596602cb180e57c072bc0395d01cab816554072a60395202ca58265280b28e0594602c9d8164dc0b25605927044378221b8110d60686a0443381a198110c60886201c2b80e1580b0aa0984b04c2502611c1508c0983b0241d0260dc0906c0982b03c1502609c0f04c0381f01c0f00e07407ade03d6b01eb380f58c118de08c6701e2f80f15c116de08b6701daf80ed5c1b68e08a6f0453380e97c074ae0da4707d1b8165bc112dc0896b02cb382258c112c40395f01cae80e56c072b40395701cab016554132960594704c9d8164dc132560592701c378221b8070d60386a01c3381a198070c60386201c2f80e178070ba0384d01c2580e1280708f3904601c22ce0110070760383a01c1b8120d8070560382a01c1381e0980703f3701e01c0e80f9f807cfa06d7a01ebc81b5d807ae206d66036b2812db4096ca07a6d03d328225f8112e40896e02cb68165b0112d205965044b1026584132c00895a044ab0165150e2740c93620095032498110fc0687a0343b0221c8110dc0c86d064360221a8110d20886804433022194110c80886204c30826180070bc0885a0442b00e1480b08a0483a0241b01e0a80f04c06e7e01f3e80f9d407ce406d7601eba80f5b807ada03b5d025aa80e9740f4aa0697e034b900e5a8072cc0395d01cad026564132b00395602caa816550072a2059454289d0324d87c2540c9260343f01a1e80d0ec0687201c3700e1a8070cc0386201c2f00e174070b80385a04c2c826160070ac0c8550642a00e148070a20385002c228120e80906c0782a03c1300f9f807cfa06d7e046be81b5b807ad206d6201eb081b1f8158f806b7e025be84adf0096ea06b720353f01e9f41f4f806a750353901a5f80b2fa0597c034bc8165d40d2e40997104cb801a5b80d2c40895a044ab016515062740c9361e0950324980d0fc0c87d0643e01a1e80d0f2068780343b01a1d40d0e80687204c388261c00d0dc0686a0343301a188070bc0885a0442b00e1480b08a0483a0241b01e0a80f04c03e7d01f3d01b9d807cea08d7e01ebe80f5b807ada03c560562a00ed74076b403b56025aa84ad50074ba03a5a01d2b01e9541f4a80897e044b900e5a8072cc0395d01cad026564132b00395602caa816550072a2059454089d0324d8742540c9260443f01a1e80d0ec0887201c3700e1a8070cc0386201c2f00e174070b80385a04c2c826160070ac0c8550642a00e148070a20385002c228120e80906c0782a03c130175b80bac408c6e04631027178118ba04a5d0252a81e5740f2aa0686a03433032178130ba088550442900e1381309203842044208160d411ade06d6b036b382358c1f6de06b67045af83ed5c1f4de06a670452f83e95c1f46e0996f04cb681a5ac0d2d406967034b3026594112be0395e04cad82655c112a60395202ca28264ec1326e0992b04c938161bc0b0dc0586d0442f82616c130b4098579882b02214c1308a0983b0241d0260dc0906c0982b03c1502609c0f04c0681f0340e8235b813ada08c6d046328171740b8aa04a5d0252a81e5740f2aa0686a03433022174110b40c85604c2a80e1380708405835046b780f5ac11ace03d6307db7822d9c076be0fb5707d3782299c074be0fa5707d1b8265bc112d60696a044b381a598132c60395f01caf026574132ae0995501ca980e5480b28a0993b04c9b8264ac1324e0986f978370221ac110ce0986304c3101615c0b0ac0585504c228260ec09074098370241b0260ac0f0540982703c1300e07c0703a08d6e01eb500f59811ac408c6e04631027178118ba04a5d0252a81e5740f2aa0385d04c2c80e154110a209849044208160d411ade06d6b036b382358c1d6de06b67045af83ad5c1f4de06a670452f83e95c1d46e0596f034b581659c0b2be0995b02cab82254c0b28a0993b02c9b8264ac0b24e0986f064370261b4110be0385e04c2d826168130af2d0560442980e1481308a0983b0241d0260dc0906c0982b03c1502609c0f04c0981f04c0f02607411adc09d6d04636823194118ba03c590462a80f144094ba04a5503cae81e554110d20986102c2e8221640b0aa0985102c1a8235bc07ad608d6701eb183adbc116ce03b5f075ab83e9bc114ce03a5f07d2b83a8dc0b2de0896b02cb382658c072be0595701ca9816514132760593704c9581649c130df2b06e0443581a1a8110ce0686604c31826188130ae0c85604c2a826114130760483a04c1b8120d8130560782a04c1381e0981303e0981e04c0ecd55be68ad733567992b184adbc256ce12b5f095ab83e9bc1f4ce0fa5f07d2b83e8dc0b2de0c96e04cb581659c132c73016202caf82656e5c2b405957064ab02654c0b28a0993b4009d0164dc1926c0992b1c89501649c1924c0c86f064370261ac0d0d40c8670343302618e580c40c85f01c2f02616e540b40c8570642b02614c070a40584504c1d8120e81906e0483604c1581e0a81904e0782601f3f00f9f40daf403d79036bb00f5c40dacc06d6502e3f01b1e80b8ec08c7202e370171b40b8d808c6a02e348231a00b8cc05c6502e320231880b8c2e546001e2f0231680b8b2f845802e2b00f1480b8a203c50045bf022db8156d808b5602da70129b4094ca05a4e02526b089300948a05a4203cb681e5940b29c0794d530a60165140b2840587e044390161b80b0da0586c02c34816194110c40586106c300221680b0ac058393f8150160987003405816036b700f5880b6dc06b6a02db3016d88076bc03b5a01dab00ed480947a04a3503c9e81e4d40707206e7e01f3e80f9d407ce406d7601eba80f5b807ada05c7e0363d0171e40d8f005c76036390171c6188e003c6e01e3500f198078c403c5e01e2e80f170078b405c5993a2c00f1580b8aa05c5401e2900f144078a006b7e01db300ed58156a805b4e01d2e8129540b49c04a4d609260129140b4840395d03caa8165380f29aa514c02ca28165080b0fc0687201c3500e198070ba0385a02c2c836160070ac0585502c2a00e1440b0727d02a02c130d80680b02c0b93c094980128f01f2792113005c9e03e4c0254792123003c9e01b5b807ad206d6201eb081b1b8118ac05b6e01db500ed980b6c403b5e045ad016d58076a5253499211f0128f40947804a35919194884f80f27a0793c03c9ac804c80b0dc068620442d0161580b092058393e0150160986a03405816 18 262143 7 127 11 2047 21 2097151
def cc_28_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x85853ccc1a484d20068c0b42099b0ccc826640330059604c806638128335331c928e3bdb1c238b558538e26470c6d8551c14ac0a4003c2c1d020e8004c50260012020012 0x1eb480f584116dc0ab6d045ab0128f40946a0793d03c9a8220e411ade03d6b046b380f58c158de0ac6e0463581b1a8118ce06c6605631d791880b8ae05c56055b702ad581369c0ea6f0453380e97c1d4ae0aa4f0252682a91c0948a0f96f044b380e57c1f2ae0a94f03ca682a51c0f28a0e92702c378221ac0b0ce0986301c2f81615c070a60384b01c248260e4130560582704c0d81605c11ade03d6b046b380f58c1b8de08c6701e2f83715c256de08b6701daf84ad5c1b68e0fa6f0453380e97c1f4ae0da4707d1b8165bc112d60896a02cb3822598132c60395f01caf0165740b2ae0595501ca980e548132972e14a02ca3a40518132760593704c9581649ec20df6006e0443581a1a8110ce0686604c31d7c1880b0ae0585602c2a82612e540940d847ae8230260ec090740f8370241b0260ac0f0540f82703c1300e07c0703c0381d02c22012910070895b47c0252a5685100b0a95904801c220129300b0880583403ca200e112ac8f95524403caa016152a80900384403ca601611011ade08d6d01eb581b59c11aca03d6302e378171b80b8da03c5f01e2f02316c118b408c570462b00f14c078a408b6f035b380ed7c116ae0cb4f055a6832d1c1568a08a6f0353380e97c114af5824f02526d5c91c0948a0ca37044b781a59c072be08957a98a781e536a428e079450649bd1449c0b0de0586d02c3581a1a80b0ce0586602c3281618c070be0385e02c2d81615c070a60385201c2780e1340b0960684a02c2481611c0b08c0384501c2201610c0b0820583b0641d0160dc0b06c0582b02c1381606c0b02e05c6601e2f023168098ac03c52055a682ad140f29a079450249280e1340909203845024208175b811ac405c5e0462e81e5740b2aa0492502c33016178130ba0384e01c210260e81506c05d7e036bd0175d811ae404d6e026b68135b009ad405d69a82b40135980baca05d64026b101358409ac004c6d01e34823194078c205c5e0462e812db4196ca0cb5d02daa8129d8094cc04a5e0252e00e938092da0796503cae8165540924a0687a02c3b0121b4090d405869a78340121980b0ca058640243080e178070ba0384e02c2480e1080b0820c83a02c1b0175b811ac405c5e01e2e81e5740b2aa049250343501a1980b0bc0985d01c270260e81506c04e7e0373d0139d811ce405d7e036bd0175d811ae404d6a026b48135a00b8bc03c5d065b6812d94196ba05b550253b00e9b8094bc04a5c01d2701e5b4092ca0795d02caa812494110f405876024370161b40b0d804869024310161869a0c00385e01c2e80e1380b0920384201c208320e80b06c05c6601e2f0231680f8ac03c52055a682ad140949a04a4503c9300e1340b0920384502c208175b811ac405c5e0462e812974094aa0792602c33016178130ba0384e01c210260e81506c05d7e036bd0175d811ae405d6e02eb68175b00fad405d69a5ab40175980baca05d6403eb10175840fac007c6d01e34823194078c205c5e0462e81edb4196ca0cb5d02daa8129b4094ca04a5d0252a81a5d80d2cc0595e03cae00e5380f24c0687a02c3b0161b40f0d405869a50340161980b0ca0586402c3080e178070ba0384e02c2480e1080b0820c83a02c1b0175b811ac405c5e01e2e812974094aa079260343501a1980b0bc0985d01c270260e81506c07e7e0373d01b9d811ce405d7e036bd0175d811ae407d6a02eb481f5a00b8bc03c5d065b681ed94196ba05b5502536812994094ba04a5503cbb00e5b80b2bc0795c01ca701e498110f40587602c370161b40b0d80586903c31016186900c00385e01c2e80e1380b0920384201c208320e80b06c06b78a21b8012d728c6b004b54a01a80129700f2b80385402c1e4f40c0094a806e78a2338012db2864d805a6802d325009800f2d80982802c1200e090096dc04b56a093701a9a80d4cd4026201d2f026968094ac03a520552502a9180f2dc0795601c168120a40704a04821 17 131071 7 127 11 2047 21 2097151
def cc_28_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x94c3a38368e00233898be222f8089a4a2601898022208886061b8c7f6f1dcc2700e5aaab62709684357c4944364910108383833cdc88312c0a3c226a487fb617f0044b607934003c 0x46b70175b40b8ba08c550252e8129540f24c0686a03433016158130aa0384e04c1d02a0d811cfc05e7d03ebf01b5e80daec08d7202eb70175b40bad805d6a03eb4dfd5a00bacc07d6503eb20175880bac205d6002e3680f1a4118ca03c6102db6832d94196ba07b5502536812994094ba04a55034bb0165980f2c80395e01ca701e4980d0f40587902c3b0161c40b0cc0586502c2f0161740b0b80585902c2a81e1480b0a37e05001c2700e1081907405836025be5dcde0096e97c3700253a01e5d00b0f80583cba018012d90094d809a68025320129800f2c80982802c12012db8096ac04a6e02535012998134c403a5ebb92d5e4958074a40aa4a0552301e5b80f2ac0582d024148120940904205824025b20169b2ee4d17626402d3001e5901305005824044360275b80bada05c5dba22a81a1a80d0cc0585604c2a80e138070840983a0541b03f9f80bcfa05d6d01eb4ded59407ac205c6d06632812df80d6f404b76bd1b9012db8096da04b6c02db5012da6f06d004b66025b2812d900b6c404b6102db000ed7aea6b404b5601da9032d280968c04a7e02533012990094ac04a4603cbf0165980f2c80795603ca301a1e80b0f20587602c388161980b0ca0585e044290321280b08c0483e02c1e8160f00907204835024190160c6e60600482902c0c8175bedcadc05d6d0463781b1ac0d8ce08c6302e2f8171740b8b603c5902e2be1d1540b8a603c51065b781ad9c0b6be05b5d02dab832d541169e0cb47c293781a99c0b4be04a5d02d2b8129541149f822470651be005bc0d2ce0595f02cae81655c0f2aa0894fbe8a38324dee424e0586b034350161a40b0ce0586602c318161840b0ae0585602c2a81613c0b09c0584b02c2381610c110840583b0641d0160dc0b06c0582b02c1381606c0b02e06d6f036b581b59c0dac605c6702e3302317c078bc08c5b0462d02315c118ac08c5301e2901adb80d6cc08b5e045ab01ad380d4de06a670452f82295c1549e04a4d055238129141546a0696f034b382257c112ae0a94f03ca682a51c0f28a0a935074938161bc0d0dc058670343181a1880b0be0885b0442d01615c110ac0885304c25826124130720583504c1581609c13036058170362f81b16c0d8ae06c53035af81ad6c0b6ae08b4f045a5822d1c1168606a5f0352b82293c1148e0ea3f0551b81a57c0d2ae0894f044a383e4fc1526e0f92702c2f81a1780d0b6058570342981a1480b09e0884b0442501611c1108c0884304c1d8160dc130660982b02c1382606c0b02e06d6f036b581b59c0dac606c6f0363382317c118ae06b6f035b3822d7c116ae0cb470353781a99c114be08a570652383e8dc0b2de0596d02cb581a5a80b2ce0596602cb281657c0b2bc0595b02cab81654c112a40594b04ca501651c0b28c0593b02c9b8164ac0b24e0586f02c370161b4110be0385e0442d822168110ae088560442980e148130960984a04c2382a118130760483a04c1b8120d8130560782a04c1381e0980b03e0581e0340e81b5bc0dad606d67036b181b1bc0d8ce08c5f0462b81adbc0d6ce08b5f045ab836d1c0d4de06a670452f82295c1b48e0fa3702cb781a5b80b2da0596702cb281a58c0d2c40595f044ad8225680b2ae08956044a982652c0b28e0993b02c9b8264ac0b24e0586702c330161940d0be0385e0342d81a1680d0ae088560342980e1480d09a0684b0342501a11ee008c06845b782201a0ec09074068370241b01a0ac0d0540682703c1301a07edc03c0681d0253701a9a8094cc04a6201d2f022968114ac03a520552502a9180b0dc068620442d0161580b05a04829024128120840bcfc06e7d046be80f5e40baea03d710663e8171d4096fc04b7d025be016de8096f205b78025bb012dd4096e805b72025b8db0dc0096dc06b6a025b301ad88076bc08b5a025ab00ed481969404b460253f0129f0094dc04a56025230165f80f2f80696e03cab01e5180b0fc0587d02c370161a40d0c4058610442d0161580b07a048390241a8160c4090520581902eb78175b80dada05c6f046368171ac078d205c6702e3281718c078c206c5f0362d81b15c0d8a605b6f065b6816d9c0b6ca06b5f035ab822d3c1168e05a6f0253681699c094ca06a5f0352b82293c1148e0ca3702cb781e5b40b2ce05965034af81a55c1129e089470649bdac49c0b0de0586e02c3681617c0b0bc0585b02c2c81614c0d0a40585102c2781612c110940584702c2301610c0b0760583702c1581609c0b0360581702f3f00f9e80dcec05e72046bf0235c813adc08d6d06e36837194118ba0dc55025b6812d940f4da07a6502cbe81a5e80d2ec0597501cb700e5b4072d80696902cb28225880d2c20696001caf026564072a408951044a80265281b28c0587e02c3e80e1b8070da0386c01c2f022168130b20985801c29022144110a00984a06c230260e81f06c0982a07c1301a0780d03a0681c02eb78175b807ad603d6a036b380f59811ac605d62046378231b8078d606c6701e31823188118be09c5e0462e822dbc0d6ce0db5f055ae836d5c156aa03b4f045a6822d1c1b68a08a6f0353384a97c094ba12a570252a80e93c1148e0da37044b781a59c1f2be0795d07cab81e5540729e0894706c9b83e49c0b0de0686b0343501619c0d0cc0886301c2f80e178070ba0685b0342c81615c070aa088530442901a1440d0a00384f01c2702212c130920584701c2180e108110820983b9881d0160dd2606c0982b02c1382606c0b02e08b6e045ab02ad540947a04a3503c9e81e4d41107208d6f036b581b59c11ac605c6f02e3702317c078bc0ac5bb3a2d02b15c158ac08c5301e2902adb8156ac09b4e0753781a99c114be0ea57055278129341548e04a4507cb781a59c112be0f957054a781e5341528e07945074938161bc0d0d60586702c2f82616c0b0ae088530342581a124130720982b02c1382606c0b02e08d6f036b581b59c11ac60dc6f0363382317c1b8ae12b6f035b3822d7c256ae0db4707d3781a99c114be0fa5706d2383e8dc0b2de0596d034b581a5a80b2ce0696602cb281657c112bc0995b02cab82254c112a40994b980a501651d2428c0993b02c9b8264ac0b24e0586f02c370161b4110be0385e04c2dd7c16ad20af680560442980e148130972c04a06c23d98118130760483a07c1b8120d8130560782a07c1381e0980d03e0681e0340e8229b80d4d406a660453100e978074b403a5601d2902a9281548c0586e0443100e168070ac0582d024148120940904208d7e01ebd01b5d807ae403d6e01eb680f174198aa04b7e035bd012dd8116e403b6e01db500ed98076c403b5e01dae80ed70076b404b59b21ac00ed58096aa04b5401da900ed44076a00cb4a025a30129f8074cc03a560252a0129180f2fc0396601cab01e5500f28c0587e0443900e1a80b0d20386601c3080e1580b0aa0583d0241c8120d40b0620482902c0c80f5bc07ad603d6701eb180f1bc118dc03c6b01e3500f19c0d8cc03c6301e3100f17c078bc03c5d045b7822d9c076be03b5701da780ed340768e0cb450453782299c074be03a5701d2780e9340748e04a450651b8225bc112ce0395f01cab80e53c0729a0394703ca28324dec624e0586f02c370161ac0b0ce058630443100e16c070b40585901c2b80e158070a60385101c2380e1180b08a0583b02c1b8160ac0b04e0581b02c0b8239f813cfa08d7d046ba8175b407ad205d6501eb08371b41b8ca04b6d025b281e9b40f4ca0697a044bc8225e00d2ec0997102cb68225a8072d203968034b30165940b2c80396101caf0165740b2aa0395204ca50365180d0f4088790443c01a1d8110e40987104c3801a1980d0ca0686402c2b016154130940d84604c1d03e0d8130540f82601c0f00e0740703808d6f046b70275b4118de08c6d01e3581b19c118ca03c6302e2f817174078b603c590462b817154078a603c51045b781ad9c1b6be0ab5d06dab82ad540769e08b470453781a99c254be04a5d0952b8129540749e08a4706d1b8225bc0d2ce0f95f03cae83e55c0f2aa0394f044a38364dc1f24e0586f0343581a1a8110d2058670343302218c130c20585f02c2e82216c110b40385901c2c01615c0d0ac0585501c2980e1440709e0384e0442581611c070860384204c1dcbc0e80b06e9103604c1581609c1303605817046b780f5ac0dace03d630463781b19c078be08c57045b781ad9c076be08b5706da38229bc0d4ce03a5f0452b83691c1f46e0596f034b581a5a80b2ce06966044b180e57c072bc0895b02cab80e54c072a40994b04ca501651c1b28c0993b02c9b8264ac0b24e0886f044370261b4110ae0885604c2a82612c1309409847054230260ec09074098370241b0260ac0f0540982703c1302207c1103c0881d 18 262143 7 127 11 2047 21 2097151
def cc_28_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xea81e50be481e009df81df01de81d690d680d601cf0eb8ad9db69c829c809c019b029806970297009681958292866c4d650e4e2e470e400e25361e0e072e000e 0x90d80dc7c025be01e9f00b2f809970cf03e01a1e00d0e809870cc83601a190070880dc54025aa01e950132b00595401c2e026163380a80385001eb20261800b0d809d6e04eb6e691b7328cb9645d01e2ce61154078a20ab5d055aa8261a4130c20485d0242c816154090a203844cb2b701b5a80dacd9556204e2f027174156ba0ab5501c2e812164070aa0485104c2482610742adf9f56bceab3e6d58c1b8de0dc6706e2f83715c0b2df7316e04cb581659c132c60996202caf82656c132b4059579e0ab02654c132960594704c37e5c1b8130d60686a04c3381a198130c60986204c2f80e178130b60985a04c2be50158130a60385204c258261281308e0a8460240f8120780903be256ff02b5f7159fb0ac7d346fe8a33f3d17f948ae04b6f025b7012dac0d6d404b67025b3012d8f766c404b5f01daf012d6f4e6b404b57025ab012d4c076a404b4bd11a5012d1c0968c04a6e0252b0129180f2dc0795603ca35c81bc1f0d76b06707c31d8c17c1f0b73b05707c2983e12d2808e0483f02c1e8120ec09072048370241a8120cf260620482903c0c8129d00b0f80585c025360161b3208f804a6cc78be0161f31c0e00586c03cba0161f00b0d80796c02c3662d1f3144f80796c02c3e6241c00b0d803d6f01eb68235ac11ad206d6701eb282358c11ac205c6f02e370171b4118be08c5e01e2d81b15c078a608c52065b782adb4196ce0ab65045af81ad5c0769e08b47c89378129b71a4ce04a650452f81a95c0749e08a470651be305bc0f2db8816703cb282257c0d2ae0394f044a38324def624e0586f02c370161b40b0d80586b01c3481619c0b0ca0386301c3100e1840b0be0585b0342d01615c0b0ac0585301c2780e1380b09a0584b02c23816114070860384202c1d8320e80b06e0583602c1581609c0b03605817036b70175b40b8ba08c5502cae81e5540924a0586602c2b0261540709c0384204c1d02a0d80dcfc05e7d026b50135a409ad008c7d0363a8171b4078d208c6501e30813174078b208c5501e28816db4196ca04b5d065aa8129d8094cc04a640252b0129380b2da07965024ae81e5540924a0687a02c3c8161d80b0e20586602c328121680b0b3860580242b0161540b0a80485102c270221081907405836026370131a8098cc08c6201e2f02ad341568a0794d03ca28124940b09a048490242281210411adc05d6d02e2e8231540b2ba079550249281a1a80d0cc0585604c2a80e138130740a8360473f0179f409afc06d7a026bb0235c809adc04d6d026b60175a809ad384568026b301359409ac805d62026b08175800b8da03c690463280f1840b6da0cb65065ae812d54094ec04a660253200e9780749c0596d03cb281e574092aa049250343d0161e40b0ec0587102c33016194090bc0585d02c2e012164090aa0485202c28e0c1400709c038420641d0160d80dadc05d6d02e2e823154094ba04a5503c930161980b0ac0985501c2700e108130740a8360373f0179f40bad407d6903eb40231f40d8ea05c6d01e34823194078c207c5d01e2c823154078a205b6d065b281ed74196aa04a6d02532812974094aa0697602cb301e5900d2ac0794e03c9301a1e80b0f20587602c388161980b0ca0785a02c2ce041600b0ac0585502c2a0161440b09c088420641d0160d80f8dc06c6a03633023188078bc0ab4d055a28129340948a0792602c268161240b08a05841 16 65535 7 127 11 2047 21 2097151
def cc_28_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x8002fc11f21b4296296c5016e72d035a00af155a12b40529095412a02444488091010e5214242028010fa194ab268a48147e48d89075006200c00006 0xaa4807d3e0268f01f0700583404d1e0160b01f04008d6f036b581b59c11ac7c946f0363382317f8a8ae04a6f025370129b4114be03a5ee192deb096b844afc02560452980e94b7e4960aa4adf12382a91af40de0686b0343383e18c110be0f85ba102b82214c1f0969c047de8178160b41f05609829de0138160941f0460982101eb700f5b7664da06a6a03533022994094ba06a5a0252b012954094a808d6e01eb680f168078ac03b56025aa01a9a80d4cc03a56dc92a80e5580f2a80385a01c2b01a9101305005824055366dc9a36c4c80aa600552201299015489b357c026b600f580096c808a78d713801a9900f2c808d6ed72b68231b4118ca04c5d01e2c813154078a20ab5d055aa8129580f2ac0585d04c2c816154130a3ae37c045ba6c09900d47808a6ed713682295b5a4aa0aa4a055230160b4130520582504c1082ad50294c80aa4807d320268f01f0700583404d1e0160b01f04008d6fdd2b700f5ac11ace03d63dc2b16d51bc118ce03c5fda22bec89bf624dc08a6b0353502299c0d4cdaf263d613101295c094ac04a55d592582a92b5448e0aa46ba8378221ac110ce0f86301c2f83e16e7c0ae0385307c25a6811f5205e0582d07c158260a75004e0582507c11826084158d814a6c04534022990154c00ac5401d2e02a960294a803a500563e012df0294f806a780353a02a9c00f2f80c87c06c3802b150096a803a5c0552c052950074a00795406c2c0321534cadfa556bd22b3e8d58c158dc0ac56055378529b8154d606a6a0553381a998154c60aa620552f80e978154b60aa5a0552b852958154a603a52025228321bc1b0d60c86706c3183217c1b0b60c85706c2982a1241505e0582d054158260a41504e05825054118260840b2d809960cd03e01a1d32c0d80886804432026180132b00595401c2e026163400a803850 15 32767 6 63 11 2047 21 2097151
def cc_28_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x81187b966cfb66d861565bd64c3f4c004a084a00464f3a70370d2bed288d1d6d1d401aca1ac0170f0b300a820a410a4009830749074006440505050000920002 0x36b701b588096dc04b56025a30129b8074d403a660253100e978114b404a5601d2902a9281548c0696e03cab01e518090720582d04c148160941304207819025370169a8094cc05a620252f01a968094ac06a5201d270229280948c03a420651d0128d8092cc0495e024a30124d80b0cc0685e03c2301e0d807cfc03e7d036bf0235f40dadc03d69036b100f5840d8fc0ec7defa3e01b1d40d8e404b7e025be812df00d6f404b79035bc012dd8096ea04b74035b9012dc7bc6e004b6e035b5012d980d6c403b5e045ad012d58076a5a434a025a30129f8094f804a6e0252b0129180d2fc0797c034b701e5580f28c0687e02c3ef741f00d0f2058750343903e1c41f0e00583d0241c8120d73a0620482903c0c812db80d6d404b66045b100ed78076b403b5601da9012d381569404b46075a10129b8074ac04a4603cb700e5580f28c0583d0241c8120d41b0620482903c0c812db8076ac04b46025370129a8094cc08a6201d2f00e968074ac03a520552502a9180f2dc0395603ca30120e40b05a0982902c128260840f03204a6e03535012998114c403a5e01d2d00e958074a404a4e02d250129180b4840ca3a0251b0125b8072ac0494e0249b01e1b8070ac0584e03c1b00f9f407cf406e7601f3a8235f807afa03d6e01eb680f174078b403c560762af6d150096fc06b7a025bb022dc8076dc03b6a025b4ee0da0076cc03b6201db080ed80076bc03b5d01dae00ed68096b3da35801dab012d54096a803b5201da880ed434669404b460253f00e998074ac04a540252301e5f8072cc0395603caa01e518070ba0385a07c2c83e160070ac05855ec82a00e1440b07a048390241ae6c0c409052078190363e012df36e6f004b74eb9b802ad20094f80797c025b7012d58094cc03a5edb92d754958074a40796e03cab0120e40b05a0982902c128260840f0320ed6d01eb4f5959407ac206c7603633023178096fc06b7a025bb724dc8096dc04b6d025b603ada8096d3d4368025b3012d94096c80ab62025b082ad80076bdb535a025ab00ed48096920ab480253f0129b8094d804a5603cbf01e5b80f2d80795602c3683e1a40b0ca0e861074228160f4090720483506c188120a40f03206c6e0462b0129b8074bc08a5a0452b00e948090720582d04c148160941304207819046be80f5e40daea03d710363f01b1b8118ac04b7e025be812df00d6f404b79035bc012dd8096ea04b74035b9012dc7a46e004b6e035b5012d980d6c403b5e045ad012d58076a404a7e0253e0129b8094ac0697e03cbe01a5b80f2ac0587d0343c8161d41f0e20583d0241c8120d41b0620482903c0c8231b8078ac08a6e0353501a998114c403a560241c8160b4130520582504c1081e06411afc03d7a036bb00f5c8118fc03c6601e2b012df80d6f404b76045b900edb8076d403b6601db100ed78076ba03b5c01dad012d67a06b003b56025aa812d50076a403b5101da80129f8074cc03a560252a01e5f8072cc0395603caa00e1741f0b20585501c288160f4090720483506c188120a40f03203c54035bc720dc0096b9ce358025aa718d401569004a5403caa012db8096adcc26e0353501a99b8c4c403a5e03cb701e558090720582d04c1481609413042078190773f01b9e80dcedcd6720463b00f1b8078bc04b7e035bd012ddb8a6e404b6e025b6812db0156d404b69055b4012d98096ca04b64075b1012d87966c003b5eda1ad012d58076a404b49055a40129f8094cc04a640252b01e5f80f2cc0796403cab0161b41d0d20586507c3083a1140b07a048390241a8360c409052078190253602a910094a803a4404c140160900dcf1c8670e393602a9a0154c9c626001d2e7049501548808b6cd69b27109f00747804b6c01d366b4960114a00796c026b700f5a807acc04d620463702318b5a8bc08c5d055ae82ad541169bc13450252f01e5780b0ba0985902c2a826144156a814a7c 16 65535 6 63 11 2047 21 2097151
def cc_28_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xd1819f133a16644cc8199032c1df98bf017a12f405e80b69b43aa7a34f019b0d3506584cac19113200a14b42418384f159877252f2e704c4031a0018 0x4a5401e5500f8587e8150128487e41100fa5804a9500795401615009c5c7e8521f91440235b9f456d0231b408c6501f17403c5901f15403c517f8d5804a5d7f4969fc25601295404a5401e55807926016175fb05a026164098587e015805855016150098517d11f008c747d8d9006b4c00f5a403d61022db9f436d022d59f33550128f404a3501e4980583d0260e4058350260c408d6f00f5ac08d6700f58dff36f7dcdb808b6b01ada808b6701ad99f53637c8d8807b5701ed5807b5502e9bc08a6700e97c0ba5702e8fc04a3d02e8dc04a3501e4980c86f0221ac0886703618c0385f03616c0c85700e14c0c83f0160f40d83b0260e40c8370160d40d8330260c40b82b02e09c08968016591e706c0221a0088640261800384000e5700395000e170098587bc150038500161b00ac7c02edf007a7c0165f0099707b41f00687801a1d00987000e1100ac5402ed5007a540265600595400e170098587ac1500385001e5b00586c0275b809d6d79d17403c597a515403c5101297404a5501e4980686a0261a4068660261840585d01e1680785901e16006856016154078510221380884201e1600794400e111e756e01b5a806d6679958809c5e02717404a5d012954079260221a80886600e1780385d01e1640385501e1480785101e1400384e02612403842026105f056f7b95adec5677a958c0bb6f02ed9c0bb5f02ed5c07a360165bc0996b0265a8059670325980996301657c0c95e02656c0595702654c099520264ec059370261bde806e0261ac0686a02619c0686602618c0986202617c0385e02616c0985a02615de505602614c038520260ec0483a0260dc0483601e07c0781e01e0761656f8515ae1256784158c07c6f01f1b807c6b01b1a807c6701b19807c6380118807c5f00f17807c5b7c516807c5701f15807c5300f1480ba6f02e99c0ba5f02e95c07a4f01293407a47012914079260321bc0d86b03219c0d86303217c0d85b03215c0d85301e13c0584d01e12c0784901e11c0584501e10de404102e0ac0b82700f9f803e7d01b5e803d7901b5d803d7101b59806d6503b1b408c65012df806b7a012dd808b72012db804b6d012db008b6a012da408b68012d9804b65012d9008b62012d85ac36000ed7808b5a012d65ba358012d5803b52012d4403b50698d2804b460129f804a6e0129b004a560129180797e01e5b80796c01e558079460161b4088690161940f8610160f4048390120d5a10310120a40781901b5b803d620129b806a6a01299804a6200e97803a5a00e95803a5202a9280aa460160b4098290160940982101b9f803e7d00f9d403e7201b5d803d7500f5b803d6d00f1740ec55012df806b7a012dd806b7200edb803b6a00ed9803b6200ed7803b5d00ed7003b5a012d65e135800ed5804b55012d5003b5200ed4403b50694d2804b460129f803a6600e95804a540129180697e00e5980395601e5500794600e1740f859016154038510160f4048390120d59f0310120a407819012db80eb6a012d980ab62012d7806b5a012d5806b5200ed3808b4a012d1803b420129b804a5e0129180796e01a578079460160f4048390120d40d8310120a407819 15 32767 6 63 11 2047 22 4194303
def cc_28_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x9db49b8890ac862a7da279516c745f3554e9510f45ed419134b430cf22f822c021071c921c801b841b8018cb188117c3168516801680158414450d1d022c0008 0x235bc08d6d00f5ac06d6702359407c6f01f1b807c6d00f17c03c5e022dbc06b6700ed7c08b57888d3c0ab4d884d1c0ab450229bc06a6700e97c08a5702e93c04a4d02e91c04a4502e8dc0696600e5780794600e510079260221bc0686b01a19c0886300e17c0885b02215c0385388013c0584d03e12c0984987c11c0584503e10c0984103e0ecaf03702e0ac0b82701b19803c5e01293404a45016134098490161140984101f5f806d7a01b5d808d7201f5b807d6d01f5b010d6a01f5a61d56801f59807d6501f5900ad6201f5840ad600231b403c6902319403c6101add806b6601ed780ab5c00ed3804a6d01299404a5d0129540697601e5980796400e5780394e01e4980586d03e1a40586503e1840585d01e16405855036144108350235bc03d6b02359c03d6302b1bc14c6e0231ac06c6a02319c06c6602b18c0ac6202adb80ab5601ed180ba6f02299c03a5f02e95c0aa4f0129340aa47012914079260321bc0886b02219c0d86300e17c0d85b03215c0385302a13c0584d02a12c0984902a11c0584502a10c0984102e0ac0b8270239f806e7a01b9d808e7201f5f806d7a01b5d808d7200f1e808c76022dd803b6e01ed780ab5c00ed3804a6d01299404a5d0129540797601e5b80796c00e5780394e01e4980586d03e1a40586503e1840585d01e16405855036144108350235b809d6d02317403c5902315403c5102ad740ab5501297404a5501e498088690261840585d01e1640585501e14408d6f00f5ac08d6700f58c0dc6f02319c03c5f03715c0bb6f022d9c03b5f02ed5c0bb4701e8d80596f5f85b80896b01659c099630265880395f02656c0995a01655d4815602652c059470264ec0993a0164dc0b9360261be1906e0221ac0686a02219c0686602618c0986200e17c0385e02612c0984a02611c0a8460260ec0483a0260dc0483601e07c0781e01e07407d6f01f5b807d6b01b5a807d6701b59807d6387958808c6f00f1ac08c6700f18e1c36f022d9c07b5f86cd7407b5701ed5403b4f868d1c0ba6f02299c07a5f01297407a5701295403a4f02e91c0ba3701e5980395e00e538079265f41bc0886b02219c0f86301e17c0585d01e16c0785901e15c0585501e14e1805100e13c0f84b51c11c0384303e0eca703702e0ac0b82700f9f803e7d01b5e803d7901b5d803d7101b59806d6501f1f806c7a01b1d808c7201f1b807c6d01f1b008c6a01f1a408c6801f19807c6501f19008c6201f185f246000f17808c5a01f15803c520129b404a6501293404a4501e4980586d0221a4058650361840584d01e124058457c010406b6e01ada806b6601ad8803b5e00ed6803b5600ed4804a3d0128d4079260160f4098390160d40983101b9f803e7d00f9d403e7201b5d803d7500f5b803d6d01b1f806c7a01b1e406c7801b1d806c7201f1c60e47000f1b803c6a00f19803c6200f17803c5d00f17003c5a01f1661545800f15807c5501f15003c5200f14403c5000e97404a5501293404a4501e4980385d0361640585500e1440584d01e124058457b810403d6900f58406b6e00eda803b6601ad8803b5e022d6807b5600ed4804a3d0128d4079260160f4098390160d40983100f9f803e7d01b5f808d7d01b5b803d6901b58803d6101b1f807c7d01f1f006c7a01b1e406c7801b1d806c7501b1d006c7201f1c61347001b1b806c6a01b19806c6200f17808c5a01f15803c5201adf80ab7c01a9f804a7d02e9f004a7501a9c804a4d0129140697e01e5f00792601a1f80587d0321f0068790161d4068720361c40d87001613407849016115ec04101edb806b6a01ad9808b6200ed7803b5a00ed5803b520128f404a3501e4980583d0260e4058350260c403e7d00f9e806e7600f9d408d7e00f5f403d6e00f5b407c7e01b1e807c7901b1e006c760231c807c718351c003c6e00f1a803c6600f18803c5e00f17403c5c00f16807c5984516003c5601f15407c5400f14803c5100f14003b5602ad5003a5d00e96803a560129540ba5401293404a4500e5580795401e4980385d00e1680d859036160038560161540c85400e1440584d01e124058457a810403d6e00f5b403b6a00ed9803b5683cd540792600f5b803d6d00f15803b6d00eda803b66828d9403b5d00ed6803b5601ed5407b5400e96803a5600e5580792600e168038560231b1f3464830df003b4c00f9e007e708295c00ac6c00edb1f3358022d400ba6c01e5b00c86c03618007d6001f5820505c04a14007d600129700795c8101700f85001f58009c5c8145720415001f58012a5c03e9400795c01617007d6e00f5a803d6900f59807d6201f58407d600231b803c6902318803c617cd17808c5d820d7a0725e01297404a5c0129560625201e5780792680c1780585d0161700985901615602052026144098500235bc06d6b8395a406d6702358e0d56101edbc07b6e01edb408b5f00ed7a0b35b7c8d6a09357804d5808b5300ed480ba6f01a99c08a5f02e95c0ba3f0128f40ba370128d4079260321bc0686b01a19c0d86302217c0d85b03215c088530320fc0583d0360ec098390320dc058350360cc0983102e0ac0b82702b19008b787d0dc006b6402e990079640361a00c864 16 65535 6 63 11 2047 22 4194303
def cc_28_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xc289c241c009bf82ba16b9c1b942b3d6a86e9caf9c029b049a0498478b7482e2786a76486b6c67115a344cf5426a35b328b41e2a11730474034402c201070004 0xac7c012df00ba7c0165f0099708fc1f00687801a1d00987000e1100ac54012d500ba540265600595400e170098588f4150038500129b00586c0275b809d6d8e517403c598ed15403c5101e574079550124940686a0261a4068660261840485d0121680485901216006856016154048510221380884201216004a4400e1123956e01b5a806d668e158809c5e0271740795d01e554049250221a80886600e1780385d01216403855012148048510121400384e026124038420261064256f9015ae3e5678f158c0ba6f02e99c0ba5f02e95c04a350165bc0996b0265a8059670325980996301657c0c95e02656c0595702654c099520264ac059270261be3a06e0261ac0686a02619c0686602618c0986202617c0385e02616c0985a02615e3705602614c038520260ac0782a02609c0782601207c0481e0120766856f9995ae6456798958c04c6f0131b804c6b01b1a804c6701319804c6394918804c5f00f17804c5b90d16804c5701315804c5300f1480b96f02e59c0b95f02e55c0494f01e53404947012514049250321bc0d86b03219c0d86303217c0d85b03215c0d85301213c0584d01212c0484901211c0484501210e3604102e06c0b81702add00797c0531f00ab6c01a5f00796c0279f00797c03e1e0058740279f00fc7c02e9f00697c01e5b00586c03e18003d6f00f5b407c6f01f1b807c6d02317c08c5e00f16c03c5302314a3436f02adb63336702ad9408b5f01ad5c03b4f022d1c0ba6f0129b40ba6701299408a5f01a95c03a4f02291c0ba3701e5b80696c01a5580394e01e49a3206f0161b40f86b0261a6310670161940f8630261840885f01a16c0685702214c0384f02212c0884700e10c0f83b2f00dc0b82b02e09c08c7d01b1d407c6d00f1a408c6500f18408c5d00f16408c5500f14406b7601ed980ab6401ad5808b4e0129b404a6501297404a5501a5d80696601e5580795401e538079260161b40d869016194078610161740f8590161540f8510420d40ac6f0531b408c6b00f1a40ac6702b19408c6300f18408c5f01b16c06c5702314c07b6e02ad780ab4602a9bc04a6d02a99c04a6502e97c06a5702293c0ba4701e4980a86f0161b40a86b0261a40a8670161940a8630261840c85f01a16c0685703614c0884f03612c0c84702210c0b82b02e09c06c6600f17804a4d0129140584d0261240584502610408d7e01b5e806d760235c807d6e01f5b407d6c01f5a810d698b55a007d6602b5940ad6401f58807d6101f58007c6d00f1a408c6500f18406b7601ed980ab6400ed7803b4e0129b404a6501297404a5501a5d80696601e5780795c00e538079260161b40d869016194078610161740f8590161540f8510420d408d6e0175a805d6602358809c5e0231740ab5d02ad5404a5d0129540792600e1740785900e15407851026124088410235bc06d6b01b59c08d630371bc06c6702317c0dc5702edbc06b67022d7c0bb5702ed1c07a360165bd8116e01659c099630265880595f02656c0995a01655d4a15602254c0994b01651c0993b0264e80593702e4d8058670161980885f00e1780985b026168098578ac1580885300e1480984b0261280984702a1180983b0120e8098370120d80781f01e0780781d0231bc06c6b01b19c08c6301f17c07c5d01f16c03c5901f15e3045501f14c03c518bcdbc06b6701ed7c07b5d01ed5e2e355022d3e2c34702e9bc06a6701e97c04a5d01e95c04a5502293c0ba4702e8dc0696601a5580794e01e4998006f01a1ac0686703e18c0785f0161740785b8a8164078570161540785301e1440884f03e12d4904702210c0f83b2d40dc0b82b02e09c06c6f01b1ac06c6701b18c08c5f02317408c5b00f16408c5702315408c5300f14406b6601ad5808b4e01a9bc06a6702a97c04a5d02a95c04a5502293c08a4701a1bc0686b01a19c0686302a17c0585d02a16c0985902a15c0585502a14c0985102213c0884b02211c0884302a0d40b82b02e09c06d6f01b5ac06d6701b58c06c6f01b19c08c5f02315c06b6f01ad9c08b5f022d5c0bb470165bc0696b01a5a80596701a5980595f0225780895b01655c089530225480994b026528059470365180993b0164dc0586f0161b80885f00e1780885b022168088570221580885300e1480984b0261280984702a1180983b0120e8098370120d80681f01a0780681d01b1bc08c6d01b1ac03c6901b19c06c6501b18c03c6101b17c06c5b01b15c06c5301adbe2836d01ad9c06b6501ad7c06b57022d3c08b4701a9bc04a6d01a99c04a6501a97c06a5702293c08a4702e8dc0696e01a5780794601a1bc0586d01a1ac0686901a19c0586501a18e2706101a17c0685b01a15c0685302213c0884b02211c0884303e0ecb303702e0ac0b8270235bc08d6e0235ac06d6a02359c06d6602358c08d6200f1bc03c6b00f19c03c63022d9803b5e00ed3808a6f02299c0aa5f0129740aa5701295403a4f00e91c0886f0221ac0886702218c0a85f0161740a85b0261640a8570161540a8530261440384f00e12c0384700e10c0a83502e0ac0b82700f5bc03d6b00f59c03d630231bc08c6700f17c03c57022dbc08b6700ed7c03b5702ed1c0596f0225ac0896a01659c0896602258c0395f00e5780395700e54c0395202652c0994a01651c0d9460264ec059370221bc0886e0221ac0686a02219c0686602218c0886200e15c0385602612c0984a02611c0a8460260ec0483a0260dc0483600e07c0381e00e07403d6f00f5ac03d6700f58c03c6f0231b803c6b00f1a803c6701b19803c6300f18808b6f022d9c03b5f00ed5c03b4f00ed3403b47894d1408a6f02299c03a5f00e95c03a4f00e93403a470129140ba3701e5b80395600e5180886f0221ac0886702218c0385f00e16c0385700e14c0384f00e1340384b890124038470161140384300e1040f83b2c40dc0b82b02e09c14c7c02ad500795400e5100ab4c01e5100fc7c0271700ba4401e5500394403e16005854027170079440161300f840 16 65535 6 63 11 2047 22 4194303
def cc_28_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xe003704dc0344bd007343c817200c803104bf1689d76b1b886e01a8468099046401900610d2584901144450114038343aa08181c10118001 0x231b245464978df003b4c00f9e004e709715c00ac6c00edb245358022d4004a6c02e5b00c86c03618004d600135825705c03e14004d600129700795c9581701285001358009c5c95c1725605001358004a5c03e5701295001617004d6e00f5a803d6900f59804d6201358404d600231b803c6902318803c6191517808c5d968d7804a5e9645780795d01e57007955960548049259541780585d0161700985901615654052026144098500235bc06d6b9815a406d6702358e5f561012dbc04b6e012db408b5f00ed7a5d35b910d6a5b35794cd5808b5300ed480b96f01a59c0895f02e55c0b93f01e4f40b93701e4d4049250321bc0686b01a19c0d86302217c0d85b03215c088530320fc0583d0360ec098390320dc058350360cc0983102e06c0b81702b19008b78918dc006b640129900b9640361a00c8640129500795404a1624c05403e1224b0440129501295803e550058540271724c04892c11008d6e9195b408c6d02319404c5d00f16404c5500f146503560129580795d93c56a4e15601e554079540124940585d934168098590261624a056016154058540261464647c0231d24836401ad3003d6900f58408b6e918db408b56914d540793d01e4d4049250160f4098390160d4098310235bc03d6b02359c03d63944dbe4936e022dac06b6a022d9c06b6691cd8e44362012d5c04b56012d540b96f02259c0395f02e55c0b93f01e4f40b93701e4d4049250321bc0886b02219c0d86300e17c0d85b03215c038530320fc0583d0360ec098390320dc058350360cc0983102e06c0b8170225a0059648e41b0088680221900986000e1000395c00e5400385c0261624105400e1400486c 14 16383 6 63 11 2047 22 4194303
def cc_28_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xf96cf511e834daf5d06ac3b3b6b4ac2a9f739274914490c28f078e0481347f08742c69aa61225cd14ff442b53869348f296d25111834144f0678064004870012 0x8d7e01b5e806d760235c804d6e0135b404d6c0135a80ed699fd5a004d6602b5940ad6401358804d6101358004c6d00f1a408c6500f18406b76012d980ab6400ed7803b4e0129d804a6601297804a5c00e9380496d01e5940795d01e554049250121b40d869016194048610161740e8590161540f85103a0d408d6e0175a805d6602358809c5e0231740ab5d02ad540795d01e5540492500e1740485900e15404851026124088410235bc06d6b01b59c08d630371bc06c6702317c0dc5702e9bc06a6702297c0ba5702e91c04a350165bd8616e01659c099630265880595f02656c0995a01655d4f15602254c0994b01651c0992b0264a80592702e498058670161980885f00e1780985b026168098579f41580885300e1480984b0261280984702a1180982b01e0a80982701e0980481f0120780481d0231bc06c6b01b19c08c6301317c04c5d01316c03c5901315e8245501314c03c51a04dbc06b67012d7c04b5d012d5e80355022d3e7e34701299804a560129380b96f01a59c0495f0125740495701e5540894f02e51c0b9370124958506f01a1ac0686704a18c0485f0121740485b9f016404857016154048530121440884f04a12d4e04702210c1283b3440dc0b81b02e05c06c6f01b1ac06c6701b18c08c5f02317408c5b00f16408c5702315408c5300f14406b66012d5808b4e01a5bc0696702a57c0795d02a55c0795502253c0894701a1bc0686b01a19c0686302a17c0585d02a16c0985902a15c0585502a14c0985102213c0884b02211c0884302a0d40b81b02e05c06d6f01b5ac06d6701b58c06c6f01b19c08c5f02315c06a6f01a99c08a5f02295c0ba470165bc0696b01a5a80596701a5980595f0225780895b01655c089530225480994b026528059470365180992b01649c0586f0161b80885f00e1780885b022168088570221580885300e1480984b0261280984702a1180982b01e0a80982701e0980481f0120780481d0131bc08c6d0131ac03c6901319c04c6501318c03c6101b17c06c5b01b15c06c53012dbe7a36d012d9c04b6501ad7c06b57022d3c08b470129b804a5e0129180496f01e5b4049670125940695f01a55c0894f02251c0b9370121bc0586d0121ac0486901219c0486501218e7906101a17c0685b01a15c0685302213c0884b02211c0884304a0eccf03702e06c0b8170235bc08d6e0235ac06d6a02359c06d6602358c08d6200f1bc03c6b00f19c03c63022d9803b5e00ed380896f02259c0a95f01e5740a95701e5540394f00e51c0886f0221ac0886702218c0a85f0161740a85b0261640a8570161540a8530261440384f00e12c0384700e10c0a83502e06c0b81700f5bc03d6b00f59c03d630231bc08c6700f17c03c570229bc08a6700e97c03a5702e91c0596f0225ac0896a01659c0896602258c0395f00e5780395700e54c0395202652c0994a01651c0d9460264ac059270221bc0886e0221ac0686a02219c0686602218c0886200e15c0385602612c0984a02611c0a8460260ac0782a02609c0782600e07c0381e00e07403d6f00f5ac03d6700f58c03c6f0231b803c6b00f1a803c6701b19803c6300f18808b6f022d9c03b5f00ed5c03b4f00ed3403b479dcd1404a6e00e95803a460225bc0896700e57c0395700e53c0394d00e51c0794502e4dc0886f0221ac0886702218c0385f00e16c0385700e14c0384f00e1340384b9d8124038470161140384300e1041283b3340dc0b81b02e05c15c7c02ad5004a5400e9100ab4c01291012c7c02717004a5400e9100b94404a1600585402717004a44016130128400235bc08d6d00f5ac06d6702359404c6f0131b804c6d00f17c03c5e022dbc06b6700ed7c08b579d0d3c0ab4d9ccd1c0ab4501299803a5e01291803a440225bc0696700e57c0895702e53c0794d02e51c0794502e4dc049250221bc0686b01a19c0886300e17c0885b02215c038539c813c0584d04a12c098499c411c0584504a10c0984104a0eccb03702e06c0b81701319803c5e01e5340794501613409849016114098410135f806d7a0135d808d720135b804d6d0135b00ed6a0135a66f56801359804d650135900ad620135840ad600231b403c6902319403c6101add806b66012d780ab5c00ed3804a7601299804a6400e97803a4e01e5b40796501e574049550124940586d03e1a40586503a1840585d012164048550361440e8350235bc03d6b02359c03d6302b1bc15c6e0231ac06c6a02319c06c6602b18c0ac6202adb80ab56012d180b96f02259c0395f02e55c0a94f01e5340a94701e514049250321bc0886b02219c0d86300e17c0d85b03215c0385302a13c0584d02a12c0984902a11c0584502a10c0984102e06c0b8170239f806e7a01b9d808e720135f806d7a0135d808d7200f1e808c76022dd803b6e012d780ab5c00ed3804a760129b804a6c00e97803a4e01e5b40796501e574049550124940586d03a1a40586503e1840585d012164048550361440e8350235b809d6d02317403c5902315403c5102ad740ab5501e57407955012494088690261840485d0121640585501214408d6f00f5ac08d6700f58c0dc6f02319c03c5f03715c0ba6f02299c03a5f02e95c0ba470128d40596f60c5b80896b01659c099630265880395f02656c0995a01655d4d15602652c059470264ac0992a01649c0b9260261be6b06e0221ac0686a02219c0686602618c0986200e17c0385e02612c0984a02611c0a8460260ac0782a02609c0782601207c0481e01207404d6f0135b804d6b01b5a804d6701359804d639c158808c6f00f1ac08c6700f18e6e36f022d9c04b5f9b4d7404b57012d5403b4f9b0d1c04a6600e97803a4e02e5bc0896701257c0795d01255c0495500e53c0b94702e4dc049256081bc0886b02219c1286301217c0585d01216c0485901215c0485501214e6a05100e13c1284b53011c0384304a0ecc303702e06c0b81700f9f803e7d01b5e803d7901b5d803d7101b59806d650131f806c7a0131d808c720131b804c6d0131b008c6a0131a408c6801319804c6501319008c620131864446000f17808c5a01315803c5201e5b40796501e534049450124940586d0221a4058650361840584d0121240484590810404b6e01ada804b66012d8803b5e00ed6803b5600ed480793d01e4d4049250160f4098390160d40983101b9f803e7d00f9d403e7201b5d803d7500f5b803d6d0131f806c7a0131e406c780131d806c720131c66047000f1b803c6a00f19803c6200f17803c5d00f17003c5a0131666745800f15804c5501315003c5200f14403c5000e5740795501e534049450124940385d0361640585500e1440584d0121240484590010403d6900f58404b6e00eda803b66012d8803b5e022d6804b5600ed480793d01e4d4049250160f4098390160d40983100f9f803e7d01b5f808d7d01b5b803d6901b58803d610131f804c7d0131f006c7a0131e406c780131d804c750131d006c720131c6654700131b806c6a01319806c6200f17808c5a01315803c5201adf80ab7c0129f804a7c01a5f80797d02e5f00697501a5c80794d0125140492501a1f80587d0321f0068790161d4068720361c40d870016134048490121163e041012db804b6a012d9808b6200ed7803b5a00ed5803b5201e4f4079350124940583d0260e4058350260c403e7d00f9e806e7600f9d408d7e00f5f403d6e00f5b404c7e01b1e804c7901b1e004c760231c804c7197d1c003c6e00f1a803c6600f18803c5e00f17403c5c00f16804c5998d16003c5601315404c5400f14803c5100f14003b5602ad5003a560129500395d00e5680395601e5540b95401e534049450124940385d00e1680d859036160038560161540c85400e1440584d012124048458f010403d6e00f5b403b6a00ed9803b56984d540492500f5b803d6d00f15803b6d00eda803b66970d9403b5d00ed6803b56012d5404b5400e9580395a00e5580492500e16803856 16 65535 6 63 11 2047 22 4194303
def cc_28_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xd765e6c9f34059804cb8165412f6697193abda4f4d649630ab47918b60d17e64aaa9544229e094b08a48244db20444ce684cb525c1126108f084407151a0648808540008 0xf5bc03d6d00f5ac03d6a00f59c06d6600f59403c6f0231b803c6d00f17c03c5e00f17408b6f01ad9c03b5f00ed5c03b4f00ed3403b4a00ed1c03b46a94d16a43440229bc06a6700e97c03a5700e93c03a4d00e92803a4700e91804a45a8c912622370225bc0696700e57c0395700e53c0394d00e5280394700e51807945a885121013776049c0886f01a1ac0686702218c0385f00e16c0385700e14c0384f00e1340384b00e12aa1049a801200384700e11805845a7c1100384300e1053203b4380dc8802b13409c4101b01805c03e7d00f5f803d7d00f5f00ac7e0231f408c6e0231880ac5e0231740ac5c00f16408c5200f14408c50022df806b7c01ad9806b5601ad5003b4e022d3004a7d0129d40aa5d03a9540797d01e5d40a95d0425540587d0361e4058750361c40a85d0361640c85502a1440a835022df004a7403b1f006b7c022db004a6c022df0079740431f006b7c022db00796c00f5bc03d6d0231bc0ac6e0231b408c5f02317803c5b00f14c08c52022db806b6c01ad5803b4ea709bc04a6da6c99c04a6502297c06a5700e93c08a47a685bc0796da6459c0796502257c0695700e53c0894775849c0c86f0161b40d86b0261a40c8670161940d8630261840885f01a16c0685702214c0384f02212c0884700e10cde0350360ac0c82703606c0c8170235b805d6a01759808d6201b1a806c6602717808c5d01297404a5501e5740795500e1740985900e15408851026124088410160d408d6f01b5ac06d6702358c0fb6f01ad9c08b5f03ed5c0fa6f01a99c08a5f03e95c0fa370165bc0c96e01659c099630265880595f02656c0995a01655c0c95602254c059450264ec059370264ac0592701619c0586602217c0385e02616c0985a02615e9705602214c03852026114068440260ec0483a0260dc048360260ac0782a02609c0782602607c0981e02607408c6f01b1ac06c6702318c0ac5fa4117408c5b00f1669d457a6115408c5300f14406b6601ad5808b4ea049bc06a6702a97c04a5d03a95c04a5502293e6e2478bc5bc0696702a57c0795d04255c0795502253e1c14774c49c0c86f01a1ac0686703618c0a85f0161740d85ba581640c8570161540a8534b01440884f03612c0c84702210cdd0350360ac0c82703606c0c81701b5bc06d6b01b59c06d6301adbc06b67022d7c08b5701a9bc06a6702297c08a5703e8dc0596f01a5ac0696a01659c0696601657c0895e02256c0595702254c089520264ec059370264ac059270161bc0586e02217c0385e02216c0885a02215c0885602214c038520260ec0483a0260dc048360260ac0782a02609c0782601a07c0681e01a07406c6f0231b406c6b00f1a406c6701b19406c6300f18406c5f01b16c06c5701b14c06b6e01ad7808b4601a9bc04a6d01a99c04a6501a97c06a5702293c08a4701a5bc0796d01a59c0696501a57c0695702253c0894774449c0686f0161b40686b01a1a40686701619406863a501840685f01a16c0685701a14c0884f02212c0884702210c0d82b03209c0d81b03205c03d6f00f5ac03d6700f58c08b6f022d9c03b5f00ed5c08a6f02299c03a5f00e95c0fa370165bc0896b0225a8059670225980896300e57c0395e00e55c0395300e5480993b0164dc0992b01649c0886f0221b80886b01a1a80886701a198088630221880385700e1580983b0120e8098370120d80982b01e0a80982701e0980381f00e0780381d00f5bc03d6b00f59c03d6300f1bc08c6e00f1ac03c6a00f19c06c6600f18c03c62022db803b5600ed1808a6f02299c03a5f00e95c03a4f00e93403a470129140896f02259c0395f00e55c0394f00e5340394701e515cf1270221bc0886b02219c0886300e17c0385b00e15c0385300e13c0384d00e12e9204900e11c0584500e10c038410360ac0c82703606c0c8170235bc08d6e02b5b403c6b01b19c03c6302315c0ac5602315406b66022d5803b4e0229bc06a6702a97c04a5d02a95c04a5500e93c08a470225bc0696702a57c0795d02a55c0795500e53c0894703a49c0886f01a1ac0686702218c0a85f0161740a85b0261640a8570161540a8530261440384f02212c0884700e10c0a8350360ac0c82703606c0c8170239f80ae7d02b9f006e7a01b9d808e750239d008d7d0235d408c7e02b1f406c6e01b1b406c6c00f17806b76022dd003b6e00edb003b5e022d1803b4403a9b40aa6501293404a450425b40a96501e534079450221e40d8710321b40a86902a1940d8610161340d8490161140d84102a0d40ec7c022d5003b4401295008b4401293010c7c022d5003b4401e55008b4401e53008d6f0235b403d6b01b59c08d650231bc08c6e02b1b403c5f00f17806b6600ed7808b4600ed1008a6f01a99c03a5f02295e8e24f0129368d2470129140896f01a59c0395f02255e8c14f01e5368b14701e515cd1270221bc0686b0221a40686702218c0d86100e17c0885b02215c0385303213c0584d03612c0984903211c0584503610c0984136c0d40d82b03209c0d81b03205c08d6e0275b408c5d00f16408c5500f14404a5d0129540795d01e554088690261840585d02216405855026144058350235bc03d6b02359c03d6303edbc08b6700ed7c0fb5703e9bc08a6700e97c0fa5703e8dc0596f0325b80896b01659c099630265880395f02656c0995a01655c0c9560165140993b0164dc0992b01649c0986fa241b80886b01a1a80886701a198098630261880385f00e1780984500e1100983b0120e8098370120d80982b01e0a80982701e0980981f0260780981d02b5be9056e0235ac06d6a02359c06d66a3d58e8a5620231bc03c6b02319c03c63022d9803b5e00ed3a7e26f02299c0ea5f0129740aa5701295403a4f9b091e2c16f02259c1095f01e5740a95701e5540394f86851dca1270321bc0886b02219c0d86303217c0585d02a16d2a05902a15c0585503614e8805100e13c0d84b03211c038433680d40d82b03209c0d81b03205c0ab740129f015c7c02adb004a7c0129b009e7c0129f0128780161d009e7c04b1f004a7c0129b00b97c0161b01286000f5bc03d6d0131bc04c6e0131b408c5f02317803c5b00f14c08c52a18dbc0ab6da14d9c0ab65022d7c06b5700ed3c08b470129b804a6c01295803a4e02e5bc0796d02e59c0796502257c0695700e53c0894702e4dc04925a101bc0586d04a1ac09869a0c19c0586504a18c0986102217c0685b01a15c0885300e13c0884b02211c0384304a0ecd803702e06c0b8170231f406c750131b403c6902319403c6102317403c5902315403c5101add804b6602ad9006b56022d3804a7601299804a5601295004a4e0125b40796501e574079550124940486d0361a4058650121840585d03e1640585503a1440e83502b1bc15c6d0231ac03c6902b19c0ac6502318c03c6102317c06c5b01b15c08c53012db80ab5e02ad180a96f01e5b40a96701e5940b95f01a55c0894f02e51c0492502a1bc0586d02a1ac0986902a19c0586502a18c0986103217c0685b01a15c0d85302213c0d84b03211c0884302e06c0b81701b19803c5e01e534079450161340984901611409841 17 131071 7 127 11 2047 22 4194303
def cc_28_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x6e6fb43617ec6afdf514d6634f1e278553be885a69cc2a14ea5a0ad4de4e5ba724138853821420021 0x3d6f00f5b803d6d00f1ac06c6a00f1a406c6701b19803c6300f18406c5701b15806c55022dbc06b67022d7e9035d022d5c08b5500ed3c08b470229bc06a6702297c04a5d02295c04a5500e93c08a479a08dc0896f01a59c0895f01e5740895701e5540394f02251e1613778849c0886f01a1ac0686702218c0885f0161740885b022164088570161540885357c1440384f02212c0884700e10d3503b4a00dc8e02b14009c4701b02405c03d6f00f59c03d6301b19c06c6600f17c03c5e01ad9803b5e00ed3806a6f01a99c03a5f00e95c0aa4f0129340aa470129140696f01a59c0395f00e55c0a94f01e5340a94701e5140e92701a1bc0686b01a19c0686300e17c0385b00e15c0385302a13c0584d02a12c0984902a11c0584502a10c0984102a0d40d82b03209c0d81b03205c03d6f00f5ac03d6700f58c06c6f01b19c03c5f00f15c06b6f01ad9c03b5f00ed5c0db4701a9bc06a6700e97c03a5703691c0fa370165bc0696b01a5a80596701a5980696300e57c0395e00e56c0395700e54c0395202652c0994a01651c0d9460264ec059370264ac059270161bc0586e01a1ac0686a01a19c0686601a18c0586200e17c0385e00e16c0385a00e15c0385600e14c0385202612c0984a02611c0a8460260ec0483a0260dc048360260ac0782a02609c0782600e07c0381e00e07403d6f01b5b803d6d00f59c03d6500f58c03d6200f19c06c6600f19403c5f00f17803c5d01adbc06b6700ed7c03b5700ed3c03b4d00ed1eb034501a9bc06a6700e97c03a5700e93c03a4d00e91c04a459988dc0696f01a59c0395f00e55c0394f00e5340394701e5161413778049c0686f01a1ac0686701a18c0385f00e16c0385700e14c0384f00e1340384babc124038470161140384300e1053403b4980dc8c02b13c09c4501b02005c03d6f00f5b408c6f0231b406c5f00f16c03c5301ad9806b5e01ad5803b4e022d180aa6f0129b40aa6701299406a5f01a95c03a4f02291c0aa3502a5bc0796d02a59c0796501a57c0695700e53c0894702a4d40e92702a1bc0586d02a1ac0986902a19c0586502a18c0986101a17c0685b01a15c0685300e13c0884b02211c0384302a0e40a8350360ac0c82703606c0c81700f17c06c5701b14c08b5f022d5c03b5301ad3c03b4b01ad1c03b4302a97c0ea5701a93c06a4700e8fc08a3702a57c1095701a53c0694700e4fc0893777c49c0a85f03616c0d85702a14c0684f01a12c0684701a10c0383f0220ec0883700e0cc0d82b06209c0d81b06605c03c5f01315c04c53012d7c04b5700ed4c06b4f00ed2c06b4700ed0c04a5f01295c06a4f01a91c03a3f0228dc0495f01255c0694f01a51c0393f0224dc0b92701217c0485b01215c0485301a13c0684b01a11c0684300e0fc0883b0220dc0383304a0ad1d02702e06c0b81700f17c06c5701b14c07b5f01ed5c03b5301ad3c03b4b01ad1c03b4301e97c07a5701a93c06a4700e8fc08a3701e57c0795701a53c0694700e4fc0893702e49c0785f01e16c0785701e14c0684f01a12c0684701a10c0383f0220ec0883700e0cc0f82b46c09c0b81b02e05c03c5f01716c05c5701714c05b5f00ed6c05b5700ed4c06b4f00ed2c06b4700ed0c05a5f01695c06a4f01a91c03a3f0228dc0595f01655c0694f01a51c0393f0224dc0c92701617c0585701a13c0684700e0fc0883703209ddd01701b5bc03d6b01b59c03d6301b1bc06c6700f17c08c5701adbc06b6700ed7c08b57036d1c06a6f01a99c03a5f02295c0da4703e8dc0596f01a5b80696b01a5a80596701a5980696301a5880395f00e5780895b022568059570225580395300e5480994b026528059470365180993b0264e80593703e4d80992b0264a80592703e4980586f0161b80386b00e1a80686700e198068630161880385f00e1780885b022168088570221580385300e1480984b0261280984702a1180983b0120e8098370120d80982b01e0a80982701e0980681f01a0780681d01b17c03c5b01b15c03c5301ad7c06b5700ed3c08b4701a97c06a5700e93c08a470368dc0695f01a55c0394f02251c0d93703e49c0685f00e16c0685701a14c0384f02212c0884700e10c0983b0360dc0982b03e09c0981b03e05c03d6f00f5b803d6d01b1bc06c6e0231b406c5f01b17803c5b00f16403c5301b14803c5101adbc06b6eab4db6ac36c01ad9c06b6501ad8806b5f01ad5c03b4f022d1c06a6f01a9b804a6daac9b006a6701299406a6201a97c06a5700e93c08a479908dc0696f01a5b80796daa85b00696701a5940696201a57c0695700e53c089478484dddc12701a1bc0686e0161b6a906c01a1ac0686901a19c0586501a18c06862aa0186a706001a17c0685b01a15c0685300e13c0884b02211c038434cc0ed1a0372280ac4e02710c06c0701700f5bc03d6b00f59c08c6f0231b803c5f00f17808b6e01ad9803b5e00ed5803b4e0229bc06a6700e97c03a5702a93c04a4d02a91c04a4502a8d40896f01a59c0395f00e55c0a94f01e5340a94701e5140a93503a49c0886f01a1ac0686702218c0385f00e16c0385700e14c0a84f0161340a84b0261240a8470161140a8430261040a83902a0d40d82b03209c0d81b03205c03c5f00f16c03c5700f14c08b5f01ad5c08b5300ed3c03b4700ed0c08a5f01a95c03a4f00e91c0ea3f02a8dc0895f01a55c0394f00e51c1093f02a4dddb12702217c0685b01a15c0885300e13c0384b00e11c038430360fc0a83b02a0dc0d8330360ac1882703606c1981700f17c03c5b00f15c03c53012d7c04b57012d4c03b4f00ed1c03b4302297c06a5700e93c03a470128fc04a3702257c0695700e53c039470124fc0493702e49c0885f01a16c0685702214c0384f00e12c0384700e10c0483f0120ec048370120cc1282b44409c0b81b02e05c03c5f00f16c03c5700f14c07b5f01ad5c07b5300ed3c03b4700ed0c08a5f01a95c03a4f00e91c07a3f01e8dc0895f01a55c0394f00e51c0793f01e4dc0b92702217c0685b01a15c0885300e13c0384b00e11c0384301e0fc0783b01e0dc0783303e0ad0f02702e06c0b81700f5bc03d6b00f59c03d630231bc06c6700f17c03c57022dbc06b6700ed7c03b57036d1c08a6f01a99c03a5f00e95c0da4703e8dc0596f0225b80696b01a5a80596701a598089630225880395f00e5780395b00e5680395700e5580395300e5480994b026528059470365180993b0264e80593703e4d80992b0264a80592703e4980886f0221b80686b0161a805867016198088630221880385f00e1780385b00e1680385700e1580385300e1480984b0261280984702a1180983b0120e8098370120d80982b01e0a80982701e0980381f00e0780381d00f17c03c5b00f15c03c53022d7c06b5700ed3c03b4702297c06a5700e93c03a470368dc0895f01a55c0394f00e51c0d93703e49c0885f01a16c0685702214c0384f00e12c0384700e10c0983b0360dc0982b03e09c0981b03e05c03c5f00f16c03c5700f14c05b5f016d6c05b57016d4c03b4f00ed2c03b4700ed0c08a5f01a95c03a4f00e91c05a3f0168dc0895f01a55c0394f00e51c0593f0164dc0c92702217c0685700e13c038470160fc0583703209dd9017 17 131071 7 127 11 2047 22 4194303
def cur_28 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_28_21 (Nat.sub p 672)) (cc_28_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_28_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_28_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_28_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_28_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_28_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_28_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_28_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_28_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_28_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_28_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_28_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_28_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_28_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_28_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_28_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_28_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_28_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_28_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_28_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_28_0 p) (Nat.blt p 32)
def f_28 : Nat → Nat × Nat := unpackForestF 0x18bf57b45abc2480316ea76db53b6ca9d3654e5b2a70d953861a9c3000315e9f68b4fb44a7d2253e5129f0934f848a7c2200314e968af4ca6fa6533d325be992cf4b455a5c2b52c164016bf4a061005abd241240169f4456ea22b1d1693e8b48f4594fa2ca3d1158a890dd44051005a3d06dbe836cf4186fa0c33cf91567c6df3e3559feb44f8d1e7d0ad3e0590052fcf2db6790c200a579d9a2cec1240149f38b4f9c5a3ce213e7108f355629beb44d4dbe6a6bb353479ac374d41440148f1b56f99e2c46d5ae658e11b56798e2c46d58e616ab29d6994eb0cbcdf2536b72e57094dabca8d7a542bd2a1529582e4ac142540bd2a05294dab46d18a446df25356928ad49455a4a0b52584892c2249415a446dd24364911b1c8adb6456ab223628da2d46f5be410a91bd6b8fc3e46f59e3d0a91bd638ee2ac6e1ba38add1c5628dc2b46c1040146f18b6f8c5b3c621be310cf154558a9b7c54d562dad1153478ac2b454164012bf13b6d89c3080255e2468b12049004a7c3ed3e1f68f0f84f87c23c3158a1dad10c36f861aec30d1e190dd0c051004a3bc95be158b0f256b84e383c959e118b0f256383daac035a601ac30637c805adc155c2016af0135e8092f40494a042b9021508082f40414a016acf24627c9b7bf0d59f84b4fc2567e02d3f2521f9288fc0567c9b73ecd91f26c6f9b6d7cdaabe4d89e48b4f2d6f7bc2a3cb5aded0f8f2d677ac2a3cb58de98aaf286e79ab73cd589e50acf20410049bb275bde16b0c9d6b7763e3badc1dd0f8c9d677662a3b2d61d90a8c9d6375db83a9595d54acea36864e37ba4dc1938cee835864e2fb9cd61cbce4e626e72db032715dbc8dee36707193638c981bc8aee227c6f12db7895dc168ade2566f125b7891dbc05ede02764db13515b9b94aad45626d93436c991a88ded44576cebe3509bda84dcd82646a131b5a9b5ad4aad42626a125b5091da805ed402764dad3475bda3ad6d1d6768eb1b26d2994aded0054652b5b3c1f194acece054652b1b311b5988cacc4556503732b5b995ac4ca05664c1880249d884dec747c638be31c1c1884cec416f6263e3129f1890e0c41675ca2ab0c161724dec1d6860c282e491d810b0b916f5fab42fc1417228ebe3705ceb2ae6dc9794acb9b685d9342ec991736b4ba4555cc182e449c010beb70465b8222dc078010b6b63705ac9380215d660aeb305659e2d2cc118010a6b235858c9380213d5d0deae86e574312bd1895d08c0084b5663e2b251159090a924f54923aa91f154488aa048548a7aa451d3bac4a7d6853c342769bd4d0c09da4752ab42941a13b2dea40604eca3a8cd613cce4a1e7050d36278dc9404dca02624f1b0278d693dac49e0304ec9380211d3708c9b8444dc0f00210d2aade9556b4aab3a5558d310ac951624bc372545692d0ac950624ac37254168010764856f49e2c1215ad206929023e481192404f9214609013246e3823cda11b4f88e36846cbe12159d146928a23e451192284f9154608a13243e2c224d010f4a88834043caa12158d0d6aa7d5693eab0a14df0fa6b6835704193620c5b0fa6ae7fb5e3fd2f1fe948ff2bc802503fca91f4d58fa47e7d2373e89f9f44dc908c470d6e3ddaa9c3588f3af879a643ccb21c2dbcec6ac7625a3b12b1dc960ec2b476156385b71d39c0e96c870b63399b69ccd54e16c470a3f3851b9c24fce126e4845a37db11bd154906dc6e34a36eb1120d58d98e06956534a391acd58d28d069b6834db21a5168904de684702413399d160904be66458313391939c0c96d862472319b718cd88c48c06245a2412b97f17cbf8b65fc572fe29920930bd8e05b5652da39174d58b68d05bb682ddb216d168902de5a470240b3965160902be584582a33915b9c0ad6d8544722a9b7154d88a88c05445a240ab94717ca38b651c5728e29920530a16904ad7227da412b5a89d4b84ab7226d2e12ada8964dc4b2622592d12c958956a04812724c2b120188910dc4805a0041b8a55bc8d0a82956b22c3e0a559c890a829563206b790c55081ad64217c206b390455081ac62914a1deb78fc15077ad63dc701ec3e0ef59c788b03c0541deb18a451875af83545f1aa2b8e05b8702c4380621aa2a8dd1546a074363601ae2a8d40d8520dc34464162b78cd15858adc2c563182368c05286028c3004a162b10bb5b85dac42c03a166b70b4d2059ac42c0361482b0a75bc53ad629d6714eb18a41180105624d6f126b589359c49ac626256125b10949b8496b40082702eb788c1500bad62207c02eb38841500bac61d56f0fcaa0755ac3d2f81d5670ecaa07558c0b2941856f0dc2a0615ac348e01a07c0c2b3863160310a81856302ca305d5f0238be11c570a537052988290c411c5509e2a8460e8256c01245508c1b0161b8218c808d6f07e2b0235b811ac60cc6d065250329181909408d6205ab702d588110740956e04da40255881106c05856032b78195ac0cace0656302c2300206c02ade0156b00ab380558c052ac0126200cb70049680102e0003f 10 11
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 fullMask g_28 ep_28 690 bds_28 (dagTraceF fullMask rootStock 10 f_28) (cur_28 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_21 : treeBlockF 672 690 (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) = true := by decide +kernel
theorem nj_28_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_28_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_28_1 h1 h2)
theorem nj_28_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) i = true := block_join nj_28_1 (fun _ h1 h2 => treeBlockF_at nb_28_2 h1 h2)
theorem nj_28_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) i = true := block_join nj_28_2 (fun _ h1 h2 => treeBlockF_at nb_28_3 h1 h2)
theorem nj_28_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) i = true := block_join nj_28_3 (fun _ h1 h2 => treeBlockF_at nb_28_4 h1 h2)
theorem nj_28_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) i = true := block_join nj_28_4 (fun _ h1 h2 => treeBlockF_at nb_28_5 h1 h2)
theorem nj_28_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) i = true := block_join nj_28_5 (fun _ h1 h2 => treeBlockF_at nb_28_6 h1 h2)
theorem nj_28_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) i = true := block_join nj_28_6 (fun _ h1 h2 => treeBlockF_at nb_28_7 h1 h2)
theorem nj_28_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) i = true := block_join nj_28_7 (fun _ h1 h2 => treeBlockF_at nb_28_8 h1 h2)
theorem nj_28_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) i = true := block_join nj_28_8 (fun _ h1 h2 => treeBlockF_at nb_28_9 h1 h2)
theorem nj_28_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) i = true := block_join nj_28_9 (fun _ h1 h2 => treeBlockF_at nb_28_10 h1 h2)
theorem nj_28_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) i = true := block_join nj_28_10 (fun _ h1 h2 => treeBlockF_at nb_28_11 h1 h2)
theorem nj_28_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) i = true := block_join nj_28_11 (fun _ h1 h2 => treeBlockF_at nb_28_12 h1 h2)
theorem nj_28_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) i = true := block_join nj_28_12 (fun _ h1 h2 => treeBlockF_at nb_28_13 h1 h2)
theorem nj_28_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) i = true := block_join nj_28_13 (fun _ h1 h2 => treeBlockF_at nb_28_14 h1 h2)
theorem nj_28_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) i = true := block_join nj_28_14 (fun _ h1 h2 => treeBlockF_at nb_28_15 h1 h2)
theorem nj_28_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) i = true := block_join nj_28_15 (fun _ h1 h2 => treeBlockF_at nb_28_16 h1 h2)
theorem nj_28_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) i = true := block_join nj_28_16 (fun _ h1 h2 => treeBlockF_at nb_28_17 h1 h2)
theorem nj_28_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) i = true := block_join nj_28_17 (fun _ h1 h2 => treeBlockF_at nb_28_18 h1 h2)
theorem nj_28_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) i = true := block_join nj_28_18 (fun _ h1 h2 => treeBlockF_at nb_28_19 h1 h2)
theorem nj_28_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) i = true := block_join nj_28_19 (fun _ h1 h2 => treeBlockF_at nb_28_20 h1 h2)
theorem nj_28_21 : ∀ i, 0 ≤ i → i < 690 → (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) i = true := block_join nj_28_20 (fun _ h1 h2 => treeBlockF_at nb_28_21 h1 h2)
theorem nc_28 : ∀ i, 0 ≤ i → i < 690 → (dagCheckNodeV4 fullMask g_28 ep_28 bds_28 690 (dagTraceF fullMask rootStock 10 f_28) cur_28) i = true := nj_28_21
theorem lb_28 : LowerBin fullMask rootStock g_28 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def wg : List Gate := [⟨GateOp.and, [4, 3]⟩, ⟨GateOp.and, [5, 2]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.and, [6, 5]⟩, ⟨GateOp.or, [3, 8]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.or, [11, 1]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.and, [10, 2]⟩, ⟨GateOp.or, [9, 14]⟩, ⟨GateOp.and, [15, 1]⟩, ⟨GateOp.or, [13, 16]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4008241384 * 2 ^ 32 + 3939027080) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4008241384 * 2 ^ 32 + 3939027080)) (12 - 1) := by
  rw [show canon fullMask (4008241384 * 2 ^ 32 + 3939027080) = g_28 by decide]
  exact lb_28

end PEqualNP.Outside.L_meta_88205

theorem PEqualNP.Outside.L_meta_88205 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241384 * 2 ^ 32 + 3939027080) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241384 * 2 ^ 32 + 3939027080) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_88205.table2_from_lowerBin (4008241384 * 2 ^ 32 + 3939027080) 12 PEqualNP.Outside.L_meta_88205.root_lb PEqualNP.Outside.L_meta_88205.wg 17 rfl PEqualNP.Outside.L_meta_88205.wfits PEqualNP.Outside.L_meta_88205.weval
