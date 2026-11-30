import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88097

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

def m_0 : Nat := 0x888800008888
def s_0 : List Nat := [0x80800000808, 0x8800000088, 0x8888]
def g_0 : Nat := 0x800000888
def ep_0 : Nat := 0x88000000000000000000000000800000080000000080000080000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x888800008888 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x888800008888 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xaa000000aa00
def s_1 : List Nat := [0x220000002200, 0xa0000000a00, 0xaa00]
def g_1 : Nat := 0x20000002a00
def ep_1 : Nat := 0x280000000000000000000000000000000000000002000000080000000200000020000000000000000000
theorem epk_1 : ep_1 = edgePack 0xaa000000aa00 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xaa000000aa00 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xcc000000cc00
def s_2 : List Nat := [0x440000004400, 0xc0000000c00, 0xcc00]
def g_2 : Nat := 0x40000004c00
def ep_2 : Nat := 0x480000000000000000000000000000000000000004000000080000000000000000000000040000004000
theorem epk_2 : ep_2 = edgePack 0xcc000000cc00 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xcc000000cc00 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xf0000000f000
def s_3 : List Nat := [0x500000005000, 0x300000003000, 0xf000]
def g_3 : Nat := 0x100000007000
def ep_3 : Nat := 0x600000000000000000000000000000000000000000000000000000001000000020000000100000004000
theorem epk_3 : ep_3 = edgePack 0xf0000000f000 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xf0000000f000 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0x88888888
def s_4 : List Nat := [0x8080808, 0x880088, 0x8888]
def g_4 : Nat := 0x80888
def ep_4 : Nat := 0x8800000000000080080000000000008080000000000000000000000000000000000
theorem epk_4 : ep_4 = edgePack 0x88888888 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0x88888888 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xc0c0c0c0
def s_5 : List Nat := [0x40404040, 0xc000c0, 0xc0c0]
def g_5 : Nat := 0x4040c0
def ep_5 : Nat := 0x40800000000000400080000000000000000000000000000000000000000000404000
theorem epk_5 : ep_5 = edgePack 0xc0c0c0c0 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xc0c0c0c0 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_7 : Nat := 0xf000f0000000000
def s_7 : List Nat := [0x500050000000000, 0x300030000000000, 0xf0000000000]
def g_7 : Nat := 0x100070000000000
def ep_7 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040000000000
theorem epk_7 : ep_7 = edgePack 0xf000f0000000000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xf000f0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_9 : Nat := 0x8888888888888888
def s_9 : List Nat := [0x808080808080808, 0x88008800880088, 0x888800008888, 0x88888888]
def g_9 : Nat := 0x8000800080888
def ep_9 : Nat := 0x88000000000000008800008000800080080000800080008080000000000000000000000000000000000
theorem epk_9 : ep_9 = edgePack 0x8888888888888888 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_4, s_4, 4, g_4)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_4
theorem sub_9 : ∀ b ∈ bds_9, 0x8888888888888888 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := fun _ => []
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xc0c0c0c0c0c0c0c0
def s_10 : List Nat := [0x4040404040404040, 0xc000c000c000c0, 0xc0c00000c0c0, 0xc0c0c0c0]
def g_10 : Nat := 0x4040c0
def ep_10 : Nat := 0x4040c000000000000040800000000000400080000000000000000000000000000000000000000000404000
theorem epk_10 : ep_10 = edgePack 0xc0c0c0c0c0c0c0c0 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_10 : ∀ b ∈ bds_10, 0xc0c0c0c0c0c0c0c0 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xaa00aa00aa00aa00
def s_11 : List Nat := [0x2200220022002200, 0xa000a000a000a00, 0xaa000000aa00, 0xaa00aa00]
def g_11 : Nat := 0x20000002a00
def ep_11 : Nat := 0x28000000020000002a000000000000000000000002000000080000000200000020000000000000000000
theorem epk_11 : ep_11 = edgePack 0xaa00aa00aa00aa00 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_11 : ∀ b ∈ bds_11, 0xaa00aa00aa00aa00 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := fun _ => []
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xcc00cc00cc00cc00
def s_12 : List Nat := [0x4400440044004400, 0xc000c000c000c00, 0xcc000000cc00, 0xcc00cc00]
def g_12 : Nat := 0x40000004c00
def ep_12 : Nat := 0x48000000040000004c000000000000000000000004000000080000000000000000000000040000004000
theorem epk_12 : ep_12 = edgePack 0xcc00cc00cc00cc00 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_12 : ∀ b ∈ bds_12, 0xcc00cc00cc00cc00 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xf000f000f000f00
def s_13 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_13 : Nat := 0x100070001000f00
def ep_13 : Nat := 0x8000000060000000e000000000000000000000000000000000001000200010000000100040001000000
theorem epk_13 : ep_13 = edgePack 0xf000f000f000f00 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_13 : ∀ b ∈ bds_13, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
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
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_6, s_6, 4, g_6)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
  · exact lb_6
theorem sub_14 : ∀ b ∈ bds_14, 0xf000f000f000f000 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xaaaa0000aaaa
def s_15 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_15 : Nat := 0x20a00002aaa
def ep_15 : Nat := 0x28a0000000000000000000000008000000800000020a0000080000000200000020000000000000000000
theorem epk_15 : ep_15 = edgePack 0xaaaa0000aaaa g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_1
theorem sub_15 : ∀ b ∈ bds_15, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xcccc0000cccc
def s_16 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_16 : Nat := 0x40c00004ccc
def ep_16 : Nat := 0x48c0000000000000000000000008000000800000040c0000080000000000000000000000040000004000
theorem epk_16 : ep_16 = edgePack 0xcccc0000cccc g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_2, s_2, 4, g_2)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_2
theorem sub_16 : ∀ b ∈ bds_16, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xf0f00000f0f0
def s_17 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_17 : Nat := 0x1010000070f0
def ep_17 : Nat := 0x60e000000000000000000000000000000080000000000000000000001010000020000000101000004000
theorem epk_17 : ep_17 = edgePack 0xf0f00000f0f0 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_17 : ∀ b ∈ bds_17, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xff000000ff00
def s_18 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_18 : Nat := 0x170000007f00
def ep_18 : Nat := 0x680000000000000000000000000000000000000006000000080000001200000020000000140000004000
theorem epk_18 : ep_18 = edgePack 0xff000000ff00 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3), (m_8, s_8, 4, g_8)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_1
  · exact lb_2
  · exact lb_3
  · exact lb_8
theorem sub_18 : ∀ b ∈ bds_18, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_18_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x943282054007c4f81e130c600c0178ad25a0ac9582a13d8780f01d13a0740e09a2304600b89702c22b00c801 0x3e4d236950b4681233c519d07a1c39201a870c5104a30150e2020090388028140fa736935448ad23564a696515826a1c390e151e0983834201654a60710100681c300c0a204d16694a3464d23078f9227a4135449287128f08c1c290e0d04058c4984b480e200a0d038601824141a06090d4945a46291d108d8728c31360e9707128408c1c3a081b07066846f21377093870ed706e1c2b38138706c102e000f 11 2047 4 15 10 1023 17 131071
def cc_18_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0601d4e068b407430180480200 0xa8a6c2516626b0125a42687125408a1c41681aa6095f2493a4d8522cc8d5e24d284d0e24961143882c0351c0ac41303880f934 9 511 4 15 10 1023 17 131071
def cur_18 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_18_1 (Nat.sub p 32)) (cc_18_0 p) (Nat.blt p 32)
def f_18 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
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

def m_19 : Nat := 0xaaaaaaaa
def s_19 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_19 : Nat := 0xa2aaa
def ep_19 : Nat := 0x2aa000000000000a008000000000000a080000000000000020000000000000000000
theorem epk_19 : ep_19 = edgePack 0xaaaaaaaa g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_19 : ∀ b ∈ bds_19, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := fun _ => []
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xcccccccc
def s_20 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_20 : Nat := 0x4c4ccc
def ep_20 : Nat := 0x4c8000000000004c0080000000000008080000000000000000000000000000404000
theorem epk_20 : ep_20 = edgePack 0xcccccccc g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_5, s_5, 4, g_5)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_4
  · exact lb_5
theorem sub_20 : ∀ b ∈ bds_20, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xf0f0f0f0
def s_21 : List Nat := [0x50505050, 0x30303030, 0xf000f0, 0xf0f0]
def g_21 : Nat := 0x105070f0
def ep_21 : Nat := 0x60a00000000000400080000000000000000000000000100020000000000010504000
theorem epk_21 : ep_21 = edgePack 0xf0f0f0f0 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5), (m_6, s_6, 4, g_6)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_5
  · exact lb_6
theorem sub_21 : ∀ b ∈ bds_21, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := fun _ => []
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xf0f0f0f00000000
def s_22 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_22 : Nat := 0x10f070f00000000
def ep_22 : Nat := 0x60000000000000e000800000000000000000000000001000200000000000100040000000000
theorem epk_22 : ep_22 = edgePack 0xf0f0f0f00000000 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_22 : ∀ b ∈ bds_22, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xff00ff00
def s_23 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_23 : Nat := 0x11007f00
def ep_23 : Nat := 0x6e000000000000000000000000000000080000000000110020000000000011004000
theorem epk_23 : ep_23 = edgePack 0xff00ff00 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_23 : ∀ b ∈ bds_23, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := fun _ => []
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xff00ff0000000000
def s_24 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_24 : Nat := 0x1100170000000000
def ep_24 : Nat := 0x600000000000000000000000000000006000000000011001200000000001100140000000000
theorem epk_24 : ep_24 = edgePack 0xff00ff0000000000 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7), (m_8, s_8, 4, g_8)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_7
  · exact lb_8
theorem sub_24 : ∀ b ∈ bds_24, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := fun _ => []
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 4 f_24) (cur_24 0) s_24 4 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 4 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xffff00000000
def s_25 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_25 : Nat := 0x171f00000000
def ep_25 : Nat := 0x8000000000000060e0000000000001210000000000000141000000000
theorem epk_25 : ep_25 = edgePack 0xffff00000000 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_25 : ∀ b ∈ bds_25, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := fun _ => []
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 4 f_25) (cur_25 0) s_25 4 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 4 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xaaaaaaaaaaaaaaaa
def s_26 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_26 : Nat := 0xa020a000a2aaa
def ep_26 : Nat := 0x28a00000020000002aa0000a0008000a0080000a020a000a080000000200000020000000000000000000
theorem epk_26 : ep_26 = edgePack 0xaaaaaaaaaaaaaaaa g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_11, s_11, 5, g_11), (m_15, s_15, 5, g_15), (m_19, s_19, 5, g_19)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_9
  · exact lb_11
  · exact lb_15
  · exact lb_19
theorem sub_26 : ∀ b ∈ bds_26, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xc1 0x1fffdfdfe61f 4 15 3 7 6 63 9 511
def f_26 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 1 bds_26 (dagTraceF m_26 s_26 6 f_26) (cur_26 0) s_26 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26 : treeBlockF 0 1 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1 (dagTraceF m_26 s_26 6 f_26) cur_26) = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 1 (dagTraceF m_26 s_26 6 f_26) cur_26) i = true := fun _ h1 h2 => treeBlockF_at nb_26 h1 h2
theorem lb_26 : LowerBin m_26 s_26 g_26 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xcccccccccccccccc
def s_27 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_27 : Nat := 0xc040c004c4ccc
def ep_27 : Nat := 0x4048c00000040000004c80000c0008004c0080000c040c0008080000000000000000000000040000404000
theorem epk_27 : ep_27 = edgePack 0xcccccccccccccccc g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_10, s_10, 5, g_10), (m_12, s_12, 5, g_12), (m_16, s_16, 5, g_16), (m_20, s_20, 5, g_20), (m_2, s_2, 4, g_2), (m_5, s_5, 4, g_5), (m_4, s_4, 4, g_4), (m_0, s_0, 4, g_0)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_9
  · exact lb_10
  · exact lb_12
  · exact lb_16
  · exact lb_20
  · exact lb_2
  · exact lb_5
  · exact lb_4
  · exact lb_0
theorem sub_27 : ∀ b ∈ bds_27, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xd00b4eb40b4098e9809809809047ca64c4cc292033001 0xd25d5255a245395d8959395589518949485d68594855685148454835b35d5355a345395d59593955595139453925485d7859485578517849395c7150485c6050845a5456394d594939455941484d6849484568413a455a3a3a36895a89563945593a5936481d681948156811694a49464935785a7856684a68464835582e382a382658225a3a3a36694a4946492d392a39263925785a7856684a6846583a5836382e482d381e381dc34792474237894b3947313b3937592b3927784b4847683b4837202b4827481f381b38171013001f 12 4095 5 31 11 2047 16 65535
def f_27 : Nat → Nat × Nat := unpackForestF 0x352e8b47a6bb4d14523ac5a62a0c14162b0a37127620ac409801f 4 11
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 14 bds_27 (dagTraceF m_27 s_27 7 f_27) (cur_27 0) s_27 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27 : treeBlockF 0 14 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 14 (dagTraceF m_27 s_27 7 f_27) cur_27) = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 14 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 14 (dagTraceF m_27 s_27 7 f_27) cur_27) i = true := fun _ h1 h2 => treeBlockF_at nb_27 h1 h2
theorem lb_27 : LowerBin m_27 s_27 g_27 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xf0f0f0f0f0f0f0f
def s_28 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_28 : Nat := 0x10f070f010f0f0f
def ep_28 : Nat := 0x8000000060000000e00000e0008000e0000000000000000000001000200010000000100040001000000
theorem epk_28 : ep_28 = edgePack 0xf0f0f0f0f0f0f0f g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 5, g_13), (m_22, s_22, 5, g_22), (m_7, s_7, 4, g_7)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_13
  · exact lb_22
  · exact lb_7
theorem sub_28 : ∀ b ∈ bds_28, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := fun _ => []
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 5 f_28) (cur_28 0) s_28 5 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 5 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xf0f0f0f0f0f0f0f0
def s_29 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_29 : Nat := 0x10101010105070f0
def ep_29 : Nat := 0x4060e000000000000060a00000000000400080000000000000000010101010100020001010101010504000
theorem epk_29 : ep_29 = edgePack 0xf0f0f0f0f0f0f0f0 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_14, s_14, 5, g_14), (m_17, s_17, 5, g_17), (m_21, s_21, 5, g_21)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_10
  · exact lb_14
  · exact lb_17
  · exact lb_21
theorem sub_29 : ∀ b ∈ bds_29, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xe1 0x3cff2fc7f0fa9e441f 4 15 3 7 7 127 10 1023
def f_29 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 1 bds_29 (dagTraceF m_29 s_29 6 f_29) (cur_29 0) s_29 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29 : treeBlockF 0 1 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 1 (dagTraceF m_29 s_29 6 f_29) cur_29) = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 1 (dagTraceF m_29 s_29 6 f_29) cur_29) i = true := fun _ h1 h2 => treeBlockF_at nb_29 h1 h2
theorem lb_29 : LowerBin m_29 s_29 g_29 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xff00ff00ff00ff00
def s_30 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_30 : Nat := 0x1100170011007f00
def ep_30 : Nat := 0x68000000060000006e000000000000000000000006000000080011001200110020001100140011004000
theorem epk_30 : ep_30 = edgePack 0xff00ff00ff00ff00 g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 7, g_18), (m_12, s_12, 5, g_12), (m_13, s_13, 5, g_13)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_18
  · exact lb_12
  · exact lb_13
theorem sub_30 : ∀ b ∈ bds_30, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := fun _ => []
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 7 f_30) (cur_30 0) s_30 7 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 7 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xffff0000ffff
def s_31 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_31 : Nat := 0x171f00007fff
def ep_31 : Nat := 0x68e0000000000000000000000008000000800000060e0000080000001210000020000000141000004000
theorem epk_31 : ep_31 = edgePack 0xffff0000ffff g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 7, g_18), (m_16, s_16, 5, g_16), (m_17, s_17, 5, g_17)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_18
  · exact lb_16
  · exact lb_17
theorem sub_31 : ∀ b ∈ bds_31, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := fun _ => []
def f_31 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 0 bds_31 (dagTraceF m_31 s_31 7 f_31) (cur_31 0) s_31 7 = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_31 g_31 ep_31 bds_31 0 (dagTraceF m_31 s_31 7 f_31) cur_31 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_31 : LowerBin m_31 s_31 g_31 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xffffffff
def s_32 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_32 : Nat := 0x115f7fff
def ep_32 : Nat := 0x6ea000000000004e008000000000000a080000000000110020000000000011504000
theorem epk_32 : ep_32 = edgePack 0xffffffff g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_19, s_19, 5, g_19), (m_20, s_20, 5, g_20), (m_21, s_21, 5, g_21), (m_23, s_23, 5, g_23)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_19
  · exact lb_20
  · exact lb_21
  · exact lb_23
theorem sub_32 : ∀ b ∈ bds_32, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xd1 0xf35e1fe1be17e1301f 4 15 3 7 9 511 12 4095
def f_32 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 1 bds_32 (dagTraceF m_32 s_32 6 f_32) (cur_32 0) s_32 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32 : treeBlockF 0 1 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1 (dagTraceF m_32 s_32 6 f_32) cur_32) = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 1 (dagTraceF m_32 s_32 6 f_32) cur_32) i = true := fun _ h1 h2 => treeBlockF_at nb_32 h1 h2
theorem lb_32 : LowerBin m_32 s_32 g_32 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xffffffff00000000
def s_33 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_33 : Nat := 0x111f171f00000000
def ep_33 : Nat := 0x60000000000000e000800000000000e060e0000000011101210000000001110141000000000
theorem epk_33 : ep_33 = edgePack 0xffffffff00000000 g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_22, s_22, 5, g_22), (m_24, s_24, 5, g_24), (m_25, s_25, 5, g_25)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_22
  · exact lb_24
  · exact lb_25
theorem sub_33 : ∀ b ∈ bds_33, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := fun _ => []
def f_33 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 0 bds_33 (dagTraceF m_33 s_33 5 f_33) (cur_33 0) s_33 5 = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_33 g_33 ep_33 bds_33 0 (dagTraceF m_33 s_33 5 f_33) cur_33 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_33 : LowerBin m_33 s_33 g_33 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def g_34 : Nat := 0x111f171f115f7fff
def ep_34 : Nat := 0x4068e00000060000006ea0000e0008004e0080000e060e000a080011101210110020001110141011504000
theorem epk_34 : ep_34 = edgePack fullMask g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_27, s_27, 8, g_27), (m_31, s_31, 8, g_31), (m_30, s_30, 8, g_30), (m_26, s_26, 7, g_26), (m_29, s_29, 7, g_29), (m_32, s_32, 7, g_32), (m_18, s_18, 7, g_18), (m_28, s_28, 6, g_28), (m_33, s_33, 6, g_33), (m_22, s_22, 5, g_22), (m_19, s_19, 5, g_19), (m_4, s_4, 4, g_4), (m_21, s_21, 5, g_21), (m_0, s_0, 4, g_0), (m_9, s_9, 5, g_9), (m_25, s_25, 5, g_25), (m_11, s_11, 5, g_11), (m_24, s_24, 5, g_24), (m_13, s_13, 5, g_13), (m_20, s_20, 5, g_20), (m_10, s_10, 5, g_10), (m_12, s_12, 5, g_12), (m_7, s_7, 4, g_7), (m_5, s_5, 4, g_5), (m_15, s_15, 5, g_15), (m_23, s_23, 5, g_23), (m_16, s_16, 5, g_16), (m_6, s_6, 4, g_6), (m_17, s_17, 5, g_17), (m_14, s_14, 5, g_14), (m_2, s_2, 4, g_2), (m_1, s_1, 4, g_1)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_27
  · exact lb_31
  · exact lb_30
  · exact lb_26
  · exact lb_29
  · exact lb_32
  · exact lb_18
  · exact lb_28
  · exact lb_33
  · exact lb_22
  · exact lb_19
  · exact lb_4
  · exact lb_21
  · exact lb_0
  · exact lb_9
  · exact lb_25
  · exact lb_11
  · exact lb_24
  · exact lb_13
  · exact lb_20
  · exact lb_10
  · exact lb_12
  · exact lb_7
  · exact lb_5
  · exact lb_15
  · exact lb_23
  · exact lb_16
  · exact lb_6
  · exact lb_17
  · exact lb_14
  · exact lb_2
  · exact lb_1
theorem sub_34 : ∀ b ∈ bds_34, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_34_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb68d661eb65d6c0ad815b02b605099a1014202820cd0d80e70101f243c877900dd55b80b7006d82cb41709ae005b82aa3554026122ef622ec0308001 0xe1f00d03a00386c00f0d007c19001c3000b87c00f0f00541d003c3800386c0320c805015002e2f006a4500926401a4a803c3501806600b0bc01e17403c1b00783500f03a01f5b803eb681b46d02a8ca0691740ca2a807b6d0076d201ed9401db0807b5d00f6aa01a9b403532806a5d00d4aa01a4a801c368088690070ca0221840442c80885101109406011801e30003d6e02cad405559801eb101446600f8bc01ed5403da2806a5d00d4aa01a9140442c80884903cade07559c03e37804c6b00f8ce01318c0262d807c5700d6de01ad9c035ab804b4f00d68e0129080351d00596f0112d601659c044b180895b0112b401655c0e0ab00494f00b28e01250c0349d80593700f0de00e1b803c3580786a00f0ce05c19803c3180386200f0b601e16803c2b81305600f08e01e11803c2280683b00d07401a0dc0341b00782d00f03e02207803c0e803c6c0228d001f19001e3000c4580096d001ed9002ca0007c7c0168f001f1d005e38004b7800f6e801650003e36807c6500e8b401f15803db3007b650166b4038d5801da7007b4a00f68c00ed080351e806a3500d2540261680202b00483d0110720120d404418807b5400f8d80315b80be35007c6600f8aa00edb8059b500a3660076c401ed5403da5006a3d00d46a0120f40441c80483501106200f1b801e31017c5a00f8ac01ed98025b2804b5a02f6ac01ed38025a6804a3d00d46a0125080349500985a0190ac0121340441c8048310110c001d1a803e33004b6a00c6cc012d5403da7004b4d00947a01a8d4024a100692a0110720120c402e2f00436a00f6cc016d7802da900ca6a00f4cc01697802d29007a3e00f47a01a5140349680692500b0640160c00241100681a020ade03d59c03e37803c6e00f8d60351a803e33807c6600f8c600f18803e2d80945a00f8ae01f15803db7804b6b0106d401ed9c03db3004b630096b6014d6803dab807b5600f69e01ed3803da6806a6f00d4ce01a95c03527806a4d00d48e01a9140251f806a3d00d46e01a8d403ca100594000926401a4a802c3780886b00b0ce02218c0442d80985a00b0ae00c1580242780484d00907e01e0ec03c1c80483301106201a0ac02c1387656f0eaace0271bc39a35809c670e28c61b116c04e2b806b6f00d6ce01ad5c035a7806b470d648401a8e802cb786916e0112d601659c044b18671620112b619856802cab86515600b29e02252c300a50059470ba28c02250c0349d80593700b25a1701bc01c3700886b0b00d414819c1c0330088630070c402216c1b02d02f0570400ac02613c0242700884b02409402611c0102300884300908401a0ec0341d00683700d06c0160b610a2fc064578026befd8d6ded1abbd3353788696ed8d1dd512fb7f25760e48ebdc8fd6b91baba15b5362a6a0052d3589da5913300d25693c17d1d82da1d0574080a67d412ce48239bd03f3060764580dc5281988802b10604e1e407c0080980003f 15 32767 6 63 11 2047 23 8388607
def cc_34_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe017c02f805f00b1b3418a09ebc1461dabf11781ad475a80b4055a3a264420a792cf201cc639807204c6798c027a84f009c09380201c2d4c0168000 0x11adc235b5fa36a44657c8baf515425b484b610f6ba1ed54353686a650d4ba1a95434953c06e110da0e1783c2c838520f0a222129d823058360b06a235b846b68bc6d178ca2b1745e2a83b6e0b6d236d882db08db60076bc16d641da905b511769416d18253484a610f4ba2a9684d2b07a55134a8168f8451e8696d0d2ca1a57434aa8593e0b264160c8340d08d6f11adc235b68a37d046d9e8cea11941e2fcd45d178af2d1544db787b6d946d612da44db387b65926c612d841daf89b5d906b626d5c4daa83b538669626d1c353786a6d0d4ce1a9941d2f86a5d0d4ae1a954352386a3f0d46e1a4a81c378386e070da0e17c1c2f0885b110b20e14c1c290885111097081282c23c00460b07e220edd01d058377206c220cc34158582711adc235b43db684b690f6ca12d844dae89b550d4da1a994352e86a55070da221a41c3288861110b222144441d09836138de271ac4e3389c630d6de1ad9c35a786b470b2de225ac2cb3889630b29e2252c44a5059471328c2250c349d85937110de0e1b844358886a110cedc198443183862110aa2213c24270884b0f0942211c3c2308843090841a0ec341d068370d06c220b4440f8881e1103a225605c3e32074070b0169c02cbe0b87c07ae02e9c044b808878110e02e1b1883203c6007af8c95a01eb02c47c628c822180442403e7e6acf4d19d81f393357611adc271b4263489c65098c22715435b686b650d6aa26908351d0d97e112e42256444ac0894a1328c164b45c3f0887a600ec221c8442c888581309c221284c23088420d0741a0d82c168be7c54ce89d5d01e3608c58178cca91943da684b490f68a12d04352686a4511092940e85c1b03d7c54ad02f581623e059700b0f82e58152b70bd6d528dc1edb425b487b65096c21a9b435328b9620b2c02e1b82c36a403a1706c0f1b8463483c62118c20f1801e2f27459078a42f1444db689b650d4da1a9945cb10b86e110d22e1884430a303a1706c165812ab524566468cc2317825ac84b510f68a1a974352a86a45110ba1e1242c1b0583517ad42f5985e3308c5e0b6b216d245d3509a66094b2129443d2285a3e1147a1a57434aa869450b27c164c82c190bd6f07adcb95ad6ab52b56750acc2f58c1eb126466118bc26dbcbdb589b67176c626d7c3dae97b5b096b226d5c3daa97b53096a226d14353786a670d4be1a974352b86a550d48a1a8fc351b8586f110d61619c4431888490b07e220ed101d058374206c220cc341585827 15 32767 6 63 11 2047 19 524287
def cc_34_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xd32f6cea7b7cbce8bb1083da5b33456488c3198602f4645e48518e691bc437805f40be013d0250a42207050dc11b8036046a08a4c0ba4170000b8000 0x3c6e078c42f1682e2b07b66096ca16d3825a685a4e0b4841250834950986a150cc261685c2b0584e1309a120f824190682a0d04c1607456b78bd670b8de0f1b82e3585c670b8c60f1882e2ddf45a0b8ae171583db784b6bbc6d41ed9c4db304b63096b61ed5c2da785b4e1169a1a9bc353386a570b49e169382d2385a420947e1a8dc2ca1049320d254261bc44358986a130cee419844318885b130b42615d082b0584f0b09c26134241f8483e0f076120cc24190682b0d0541a09c34130581d07cfc0f9f41ebe8bd7507ada2f5941e3e89c75078da131a44e3283c61076fa1add41db686b65134841a8e844bc83972072e20e5c02cb28895a152ac225284ca30592d070f4221e4443c03876070e40e1c41c3803866110cb68190442d0b8561309c221284c23088420d0741a0d82c1683d6e07ac4171784dae85b550d48a1a4a85433088650b0bc221743c1d078361103a2f1b45e3283c5d178aa1edb425b487b65096c20ed744daa86a6d0d4ca0e974352a8692a070dc0e1b41c2f03852070a22212854230883a1306c2f5985e3308c5e0f6ba12d643daa84b511368a1a974352a86a45110b222124441d0983607ade2f59c1e3789c6b138ce0f18c4e2d89c57076de1ad9c35ab86b4f0d68e1a8e81cb78396e0b2ce0e58c1cb10895b112b41655ed8ab0594f11296225282ca389946112861a4ec2c9b88867b40cc22194442d8885a110af6415844278484e110961e1284423878461108612108341d8683a0d06e1a0d844168881f1103c220741cb608960a82a80e1b1602a03960070f8221a01c300ba70112e0221e044380386c620a80f5f06eb803d60a88f8221a0443008e7e11cfb5d5f5a2bad656daaaca271f4263c89c75098e2271b44e3286b7d0d6ea1adb435b289a420d4740e5f81cbe8397c072dc225a41cb108961112c02256a98ab0894a1328c164b41c3f0387d070f80e1b8443508869110d00e188443088860110b4c01584c270884a1308c22108341d068360b05a235a14a3a4c464070b822142082208d6a178cca51583dae84b590f6aa12d4639a486a5d0d4aa1a9141c2e88859070aa221442c22bf03a1706cc95f14a36059700b0f9395b81eb683c56076ba26d541d2e86a550d48a1a4a81c370385e110b20e1481c28be03a1506c235a41e374c45e136da26d94353686a65172c41a4a85c3708869170c4221841c2f3d03a1706c271f0263807b74136c8160d0263c09c74138c81edf01db608b64110700e0d03e3e04c700f6f812de03dba04b70136c82a110441c058340f6a81f1b026b04757c098f01f1d04e324637c096f114dd025b803b6c886c8220e02c1a08d6e11ada1edb43db289b5d136aa1a974352a8692a170dc221b41c2f08859070a4221442c228883a1306c235b846b683c6e0b8d2371882e308dc60078bc171641e2905c51826dc16d383d3687a65134ba269544d2685a450d2ba1a554349a8681a 15 32767 6 63 11 2047 19 524287
def cc_34_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xf64bf7c6f8e61b2a9cc99df2e6f7057390ad19cfcda692b153f844cbb6d9db00e80b7400386358f68a2ca4e46214bceb3e5bb423550c2b061002e05154388c3c0f6e000f 0x3c6e03c620bc5a07c5603b6e03b6a03b6603b620bb5a07b5603b4e03b4d06a3d06a350386a038660584d058450583d0583905835058310581d03c5f03c5703b5f03b5b03b5703b530bb4b07b4703a5f03a5706a4706a3f06a370385b0385a0385703856038530584b058470583f0583b05837058330582b058270581d03d6f03d6703c6f03c6b03c6703c630bc5b09c5703b6f03b6706b5706b4f06b470396b0396a0396703966039630595b059570594f0594b05947059430593b059370592d0386f0386e0386d0385b0385a038570b8560384f0384d0384b0384a038477e046038457d044038430383b0383703817058160381509c6f0bc6b09c670ac6306b6f06b6706b4f06b470596f0596b0596a059670b966059630594f0594b0594a0594709946059430593b059370592d0a86f0386e0886b0b8670886303862058550984f0884b0f84a098470b846088430683b0683705817058160b8150ad6f0bd6707c6f04c6b07c6704c6304c5b07c5706b6f06b6706b5704b4f06b470596f0596b0596a059670f966059630595b0595a059570f9560494f0494e0594b04943049420593b0593a05937069360592d0a86f0386e0786b0c86707863038620785b0f85a0c8570c8560584705846058450683b0683705817058160c8150ad6f0bd670ac6f0cc6b824670ac630cc5b17c5706b6f06b6706b5706b4f06b470596f0396e0596b0596a059678116605963039620595b0595a05957801560594f0494e0594b0594a059477f14605943049420593b0593a05937069360592d0586f0586e0586b05867058637c0620585b7b05a05857058560584f0584b7a04a0584705846058430583b05837058210396c0386c03d6a03c6607b5d04b5907b5504b5106a5d06a5506a450692a0386e038620385e0385d6403a0a83603d7603d6603c6d04c6909c6503c6103b6d06b6506b5517a4206a3a0397e039720396e0396d0396c08969059650396203961039606314a0a9460592d0387e0387d0387c0387a03876560754d074038720386e0386d0386c0386a08869088680386678065770640386203861038600484e1e04a10046048420683a068360582d03d7e03d6e09c7d04c7909c7504c7106b7d06b750ba720ba7017a4206a3a0b97e0597d0597c08979059750b97208971089700396e039626214a0b9460592d0b87e0b87d0b87c0b87a08879088780b87634075280740b87208871088700386e0b86d0386c0b86a0b866550654b0640386233055260540484e1d04a0f046048420683a068360582d04c6d04c6504c5a09c5603b6e07b6a07b6603b6217b5a17b5603b4e04b4a04b4603b4206a3d06a35049420692a0985a0c8560483d03d7e04d7d04d7503d7204d6a09d6609c7604c7504c6a17c6603c5e03c5d04b4d06b4504a5206a3a0397e039720996a0c9660495d0495a04956059555e1540494d0494a0894908948049460594505944049410592d0387e0987a48076038720986a178660485e0485d0485c0485a048560985508054048520484e0484d0484c0484a08849088480484609845740440484204841048400683a068360582d03c6d03c6a03c6604c6503b6e03b6a03b6603b620bb5a0bb5604b4e04b4a04b4604b4206a3d06a35049420692a0386e038620985a0a8560484a048460383d03d7d03d7a03d7604d7503c7e03c7d03c6a0bc6604c5e03c5d03b4d06b4504a5206a3a0397e039720996a0a9660495a049560394d0394a0894908948039460594505944039410592d0387e0387a03876038720986a0b8660485e0485a04856048520384e0384d0384c0384a08849088480384609845720440384203841038400683a068360582d0597c089700c96c7007c0887845074088700386c440640484c0604404c6a09c6604c5503b6e6e36a4536603b6204b4a06a3d06a35049420692a0483d04d7a09d7604d6503c7e04c7a6f47603c7204c6504b4d06b4504a5206a3a0c97e099720495a049560494d0494a0894908948049460594505944049410592d0387e0987a43076038720485e0485d0485c0485a048560985505054048520484e0484d0484c0484a088490884804846098456d0440484204841048400683a068360582d17d6f17d6704c6f04c6b04c6704c6304c5b04c5706b6f06b6706b5704b4f04b4704a6f04a6b04a6704a6304a5b04a5704a3b04a3a04a3706a360596f0c96e0896b0596708963099620895b0995a059570c9560494f0494b0494a0494704946049430693b059370492f0492d0492b0492a049270492605925049230986f0886b09867088630885b098570484f0484d0484b0484a048470484609845048430683b068370482f0482d0482b0482a04827048260582505824048230dc5d0dc5507b5d07b55099320692a038620884a0d8460883a098360581d03d6f03d6e03d6d03c6f03c6703c5f03c5d03c570dc5503b6f03b6b03b6703b6303b5f03b5d03b5b03b5709b5503b530cb4b09b4703a6f03a6703a5f03a5706a4706a3f06a370c9320692a0386b0386a03867038660386303857038566a0550884b0d8470983f0883b09837088330682b068270581d03c5f03c5703b5f03b5b03b5703b5309b4b07b4703a5f03a5706a4706a3f06a37099320692a0385f0385d0385b0385a0385703856088550884b088470883f0783b07837088330682b068270581d03d6f03d6703c6f03c6b03c6703c6309c5b09c5703b6f03b6706b5706b4f06b4709a4206a3a0396f0396e0396d0395b0395a039570d9560394f0394d0394b0394a03947099460394568144039430393b039370392d0386f0386d0386b0386a0386703866088650885b088570884f0884b08847088430683b068370582d0381b0381a09c6f09c6b09c6709c6306b6f06b6706b4f06b4709a4206a3a0896f0396e0896b089670896303962059550894f0894b0894a0894709946089430693b069370892d0886f0886b0886a088674206608863088550884f0884b0884a0884709846088430683b068370582d05d6f03d6e05d6b05d6705d6303d6205c5e09b6f0cb6b09b670ab6305b5f09b5d05b5b05b5705b5505b5306a6f06a6705a5f05a5706a4506a3f06a370c9320692a0a86f0886b5b06a5306740066088630585f0585e0d85d0983f0883b1c03a0983703036088330682b068270581d0396c039603e07408868640640ba700b97c0797008878240743d0642305403d6e03d6207c5e05b5507b4506a45049320692a0886a3b0660885d088550883d088350581d6356f6256707c6f04c6b07c6704c6304c5b07c5706b6f06b6706b5704b4f06b4704a4206a3a0896f0396e0796b0896707963039620795b0895a08957611560594705946059450693b069370892d0886f0886b0886a088673a066088630885b0885a08857220560484f0484e0884d078470884504843048420683b0683a06837068360582d0481b0481a0ad6e0bc6a09c6607c5503b6e03b6205b5507b4a049420692a0986a0b866098550983d0581d 17 131071 7 127 11 2047 20 1048575
def cc_34_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4f5e10fd4f1d052c431bf14b36fb08ba5eba4c4a3c497f097c095c8940794008f928f418f408f018a927cb86f3662f1586a4c31406f3335247b16f60c6a0031 0xad6f0bd6705c6f05c6b05c6705c6305c5b05c5707b6f04b6b1bb6a07b6709b6604b6304b5b07b5705b4f05b4e08b4d05a4e04a3e0696b069630695b0594e0594b05943059420693b049330986f0886b0986a0986719866088630885b0985a09857198560584f0584e0984d0483f0483e0783b0483304832058250681f0681e06813068120bd660bc6608c5e07b5d04b5907b5504b5109b4506959069510694908859088490883a0983603d6f0bd6703c6f09c6b09c6703c6309c5b09c5706a6b03a6306a5b06a4b06a430396f05967039630895b059570594f0894b0894a0594709946089430592f069230886719866088650885b0885a088579d0560884f0484e0884b0784a08847078460884304842088350682f0682e06823068220881f0881e0881d08d6a0bc6619c5607b5d04b5907b5504b511bb490695906951069490385d088590385508851058451b83a0b83608d6f08d6e08d6d19c6f9b46d19c6719c6503c5f0bc5709b6f07b6d19b6b04b6909b6707b6519b6304b6103b5f1bb5b09b5703b531bb4b09b470696b0696906963069610695b039530694b0693b069330386f0386d0385f0885b0885903853088510884b058470583f0883b1b83a0583719836088330581f0681308d6e08d6d07b6d04b6907b6504b6109b5d09b55069690696106959069510386d08869038650886108859088510883a0983609c6f09c6b09c6709c6309b4e06a6b06a6306a4b06a430596f0896b0596708963059550594f0894b0894a0594709946089430592f069230886f0386e0886b0886a08867990660886303862088550884f0484e0884b0784a08847078460884304842088350682f0682e06823068220881f0881e0881d0bc6619c6507b4d04b4907b4504b410694906941088491b83a0b8360bd6f03d6e19d6b9756a19d6719d660bd6303d6208c5e09b6f17b6b09b670bb6309b5f07b5d17b5b04b5909b5707b5517b5304b5117a3e0696b069630695b0695906953069510693b069330586f0886b0586708863088490583f0883b1b83a0583719836088330581f068130386c078681b864038600b87c078781b874078709556f9456707c6f04c6b07c6704c6304c5b07c5704b4e06a6b06a6306a5b06a4b04a430596f0896b05967089630895b059570494f05947049430592f069230786f0386e0786b0786a078671b86607863038620785b0785a078571b856078470784607845078350682f0682e06823068220781f0881e0781d03c6c9246807c6403c608d45804b6807b6405a4c07c7c8c47807c740bc7004b7807b7405a4c07c6d07c651bc5a07c5607b6607b658c35a8f35603b4e07b4a07b4603b4206939069310483d08839048350883107b5407c6c8d56e17c6a07c6607c5503b6e8c36a8b36603b6207b5507b4a04a4e0693906931058550483d0883904835088319156f9056707c6f03c6e07c6b8e46a07c6707c6607c6303c6207c5b8a45a07c5707c5607b6f04b6b1bb6a07b6707b6604b6304b5b1bb5a07b5707b5607b4f07b4e07b4d07a4e05a4c04a3e0696b069630695b0694b0694906943069410693b0693904933069310586f0886b05867088630885b058570484f0484d0483f0783b0783904833088310581f06813a456fa356709c6f1bc6b09c671bc631bc5b09c57a234e06a6b06a6306a5b06a4b06a430596f0896b05967089630895b059570594f0894b9f14a059479e14608943059350592f069231986f0386e0886b9c06a198679a06608863038620885b9805a19857960560984f0484e0884b9304a09847890460884304842058350682f0682e068230682203d6f0ad6703c6f0ac6b0ac6703c630bc5b0bc5705a6705a6605a650aa5b0ba5a0aa570aa560aa4f04a4e0aa4b07a4a0aa4707a460aa4304a420696b039630695b0694b069430692b0692906923069210386f0586d0586705865038630585b058570584f0584b1184a0584705846058430382b038290581f058130ac6f0bc6b0bc670ac630aa6f03a6e0ba6b0ba6a0ba670ba660aa6303a6205a550ba4f04a4e0ba4b07a4a0ba4707a460ba4304a420696b069630694b069430692b0692906923069210586f0586b0586705863058550584f0584b1184a0584705846058430581f058130ad6f0bd6707c6f04c6b07c6704c6304c5b07c5707a6f03a6e07a6b07a6a07a670ca6607a6303a6207a5b07a5a07a570ca5605a4705a4605a450696b069630695b0694b0694904943069410692b0692906923069210586f0586b05867058630585b058570484f0584d0584705845048430482b048290581f058130ad6f0bd6707c6f04c6b07c6704c6304c5b07c5705b6f05b6b11b6a05b6705b6605b6305b5b11b5a05b5705b5604b4f04b4e05b4704b4304b4205a3e0696b069630695b0694b049430593b0593905933069310a86f0786b0c867078630785b0c8570584705846058450583f0583e0c83d0681f068130ad6f0bd670ac6f0cc6b16c670ac630cc5b16c5705b6f03b6e05b6b8736a05b6705b6605b6303b6205b5b8635a05b5705b5605b4f04b4e05b4b8534a05b4705b4605b4304b4205a3e0696b069630695b0694b069430593b0593905933069310586f0586b05867058630585b058570584f0584b8404a058470584605843058290581f0581304e7e04e7d0bd7d09d7503c7e03c7d03c6e04c6903c6204c610bc5a09c5606b7d06b7506b6d06b650997e0597d0f97c0597a05979059780797605975079740597205971059700396e0596a0a966039620595a0b9560494e0594a07946049420593a069360592d0587e0587d0587c058790587509872058710f8700386e038620985a058560584d0784a0584605845058440582105d6f05d6e05d6d0ac6f0ac6d0ac670bc6503c5f0ac570ab6f07b6d0ab6b04b690ab6707b650ab6304b6103b5f0ab5b0ab5703b530bb4b0bb4706a6f06a6d06a6706a6503a5f06a5706a4706a3f06a370386303862038610385f0385e0585d058570585503853038520584b0b84a05847058460583f0583b0f83a0583705836058330582b058270ad6f03d6e0bd6b0bd6a0bd670bd660ad6303d6205c5e0ab6f0bb6b0bb670ab630bb5f07b5d0bb5b04b590bb5707b550bb5304b5106a6f06a6706a5f06a5d06a5706a5506a3f06a370586f0586b0586705863058450583f0583b0f83a0583705836058330582b058270ad6f0bd6707c6f03c6e07c6b0cc6a07c6707c6607c6303c6207c5b0cc5a07c5707c5607b6f04b6b07b6704b6304b5b07b5705b4f05b4e05b4d06a6f06a6706a5706a4f06a4d06a4706a4504a3f06a370586f0586b05867058630585b0985a058570585604843048410483f0583d0583705835048330582b05827 16 65535 6 63 11 2047 20 1048575
def cc_34_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x8580422160d09068083403f845fb02fd807e01bee05e328d9316c8035a15a908d4806a40350059624ca816540328058126a7b24263196f8a3503e270da30680832040032 0x76d811b685f1b200ed816a6a80bb7c08dbc2d8dd0176e011d6e08eb6aed1b56c8ca04b6d025b4812d94096c2ba26e034b481a5840b0da0786902c3281e184090740483608e2a012d816e2c00786008e2c00f5b970ad4b656601eb12d51b8238bc04b5d025ac812d54096a214a5e0251f01a5640d2a20585d03c2c8161540f0a20483a0241b2f55bd78ace04c6f0263581319c098c604c5b0262b846dbc076dc11b6b08db5046d9d726cc11b6301db1046d6c236b411b575a1ab012d3c0969c04a4e0251f01a5ac0d2c60695b024a581250c0d276069390349981a4c40b0de0886b02c3382218c110b6058570242781212c0909404847024230220ec0f0720882902c0f81a04c072d8b216807cb200e581562b00b97c550bc03e5d0172e0ae1340351d03e5981f2caaa15a578ab0125380929404946024a101a4e80d26cad12d024250121180b03a0781902c0a81e0441f2a80fc6c55ab700e5b9542d4a916601cb103e5540929c0494a024a30125080d274069360a4968121280908c0581d03c0c8160540f022b156f582b38131bc098d604c670263181316c098ae06b6f035b381ad5c0969e04b470252101a8e81f2de0396e07cb5ab05a81f2ce0f96607cb180e5881f2b6a815a07cab83e55809286049420349d81a4e80d26e06936024968161bc110d6058670443182216c0b0ae0484f024258121280908e048460341d8160dc110420881303c0882b5bc17ace04c6f0263581319c098c604c5b0262b82adbc236ce11b57025a7812d1c1f4d60aa6307d2d81292c0948606a3b02cb78165ac112d40596702cb301658c0b2b60895a02cab8165580929e0494e024a681251c0b28a04943024a10164ec112740593702c9b0164bc0b25c059230449101e1bc070dc0786b03c3501e19c190cc0786301c3101e16c0f0b4078570642b01211c0908c0584503c1d81e0e80f06e0c83603c178320b80f046078220240f8120780903b0f56f872b38131bc098d604c670263181316c098af0c36f841b3bfcd5c0969e04b477d935bdc98de04b604a4b0252181a8ec0b2de0896b02cb382258c112b605957024a7812534092960494a024a38125180b28a0893b02c9b8164bc112460486f01c370121ac090d4048676683301218c070c40485b0242d01215d7e0ac0484f02427012134090760483a0241bacc0d80905ea702e024118120880903ea601e0240e80f5d807acc03c6d02634827194078c217b4e0353480e9840d4b20396d044b4816594072c2a114a054a30164d4070fc0387a01c3b00e1c8070dc0386d01c3600e1a8110d20886801c33066194330c80386201c3080e1800909c9504a488230121080b06a0682e0341100f5f807adc09c7d0263c8271d4098e217b4e0353c81a9c40b2fa0897902cba8225c5402940b94602c9a82e1f8170fa0b87c05c3d0221e4110f00b8760cc3a8661d0170e4088710443800e1b8170d40b86601c310121392809490046024210160d40d05c068220beb785f59c098de04c6b0263381318c098b604c57025b7812dac096ce04b63025ad812d5c0d4d606a630352d81292c0948604a3b025198165bc112d605967044b182256c0b2ae0494f024a58125280928e04946024a18124fc0927a0493b0249d0124dc0926c05935024998164bc0d2460986f0443582619c110c60885b04c2d02615c2f0ac0484f0242681212c090940484702423026114090860483f0241e8120ec09074048370241b0160d40b068048330341781a08c112d019964044bc0665d142adea056703e378131ac0f8ce04c630262d81f15c0969c06a6b0353181a96c0d49604a43044b78225ac112d4089670dcb302258c112b60895a044ab86e5580929e0494e044a681e51c1128a04943024a10164d40d25e0692e0349181a488110de0786b0443381e18c0f0b60885702c238161180b08a088350341781a08c0903e0481d 17 131071 7 127 11 2047 21 2097151
def cc_34_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xf201d423a017381e505ca03900f083cd299a03300e502ca0194032016381c00eed29d803b007600ea058c931804e2a9a051c32380391c7004cc28033 0xe157c15d78b657415d70e056803d60df47cde264ad2700f964ae168ad278db134ae12cd515a0483a04836d426a0496ad015ad91560494e0394a03946049420693d0693a06936d8135d7134ad12d0484a048460381d088190381508811d5134d42700497004964d113404d60d257c0d97caa1780d974d01700396ccf16404d6f04d6e04d6def46fec46deb467c846503c5f0bc5703b6f03b6d04b6b04b6904b6703b6504b6304b6103b5f04b5b04b5904b5703b5304b5104b4b04b47ea26fe826de7267b926503a5fe625de4257e2255dd24704a3f04a37dc16bac169da163d6161d315b03953ce14b0493b049330692b0386f0386d0886b07869058670386508863088610385f0885b088590585703853088510884b058470483f0483d0483b0483a048370483605835048330882b058270581f08813ca13414d6e0bd6dcc46e03c5e04b6d04b6904b6504b61cb26db6265aa169c91610586d0786905865078610483a0483603c6a14c6903c6603c6103c5a04c5904c5803c5603c5104b5903b5103a5dc725514a4db5245ab1491494108859038510483a0483604c5810d7c14d78b657410d70c547cc324403d6e03d6203c6e03c6204c5904b5904b51c326614a4e04a3e08859088510483a0483604c500d96caa1680d96414960c11540bd6f03d6e14d6b14d6a14d67c85660bd6303d62c646e04c5e04b6f04b6b04b6704b6304b5b04b5904b490ba6fc426714a5f14a5d14a57b4255c224504a3f04a37c016b0b9631495ba815914953149510493b049330692b0586f0886b05867088630885b07859088490483f0483b0483a04837048360882b058270581f08813 15 32767 7 127 11 2047 20 1048575
def cc_34_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x85010516041b5ac6b00c34d648a16d41848300fe21fc03c8c760c99512c125804b007098d82198633004488802099a13002018400011c01040008000 0xfe06c048680d86404860c10540f974d413c0492c03b72f536a06b4af426afd26604a5e04a5a04a5604a5206a4a06a4603a3d0495d0495a04956059550592d0892905925089210387e0487ad3076038720486ac00660485e0485d0484a06846fc02e0482dac02c0482a04829048280d826048250d8240482204821048200f81e0481d03a6a0494d0494a04946059450386e0386a03866038620485a0b8560484e0484d1083e0483afa036048320a81e0481d0396a0b95a0b9560494e0394a03946039420693a069360484d0484a04846058450381d07819038150381103b7a03a6a0ba6604a5e03a5a04a5603a5203a4d03a4a06a4603a45f924403a3d0495d0495a04956059550392d0892905925039210387e0387a03876038720486a0b8660485e0485d0484a068460382e0382d0382c0382a04829048280382604825f80240382203821038200a81e0481dab02c0d824aa02c048280d82404820f307c048780d874048700386ccf0640f9641493c0492cf667ef537a03a7ef427af227603a7204a5e04a5a04a5604a5206a4a06a460495d0495a04956059550592d0892905925089210387e0487ace076038720485e0485d0484a06846f102e0482da802c0482a04829048280d826048250d8240482204821048200f81e0481dcc47404d6a0bc66cc45603b5d04b5903b5504b51e125dee255df245ed159d0151d21490385d0885903855088510483a0483614d7ccc46c04d68ba274e326404d6ae145de945503b5d04b5903b5504b51e5266ba25606959069510385d0885903855088510483a0483611d7cba26c11d6e03d6d03b6d03b6504b5903b5103a5608859038510483d0483a048360583504e78e526c03a5c04d6904b6904b6103b5d03b5503a6ee325ede24608869088610483d0483a048360583504d6404c6c 15 32767 6 63 11 2047 20 1048575
def cc_34_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c40ce202563716a97a623b835be3cc23a4da7262152d0896804b4025609192475ae305516044806040001ec28f00c4762238010430820039101c800d420640c2f06002f 0x23e2a803b6e941b5498d98076c52535a919ab01ed282369207b48035a301ad06444cd212568e91f4805aa3c2cc0794a034a34744a42d0b40585602c1f0160f40b0780583503419016044158be0bc5703daf812d6c0f6ae04b53025a581ed1c154bf46257a11238128fc0f46e0a95fa00adcdc55c152a73514b988a381e4ec0f26e0493394895c7049c0b0be0585b02c2b81614c0b0971804a02c238161180907e0583b02c1b8120cc0b056058270240f81605c0b02603d6f056b380f1bc078dc05c6b02e3380f18c078c405c5b05e2d01715c0b8ac03b6f025b582ada80f6ce09b6601db1812d6c0f6ae05b4f02da7022d34074de0aa6705d2b81693c0b49c05a4702d210128fc0f46e0a96b01cb182e56c0b29c0594b02ca18165080f276049330349581619c0b0cc058650442d826168130ae0a85602c278161381309a0483f0241f01e0ec1107207837024198120c8110620882b04c1502609c1504c0981f0540f02204c130240ba6a0553101e9280948406a3a05cb502e5980f2940592d02c2a8260b4110420981d03daf812d6c0f6ae04b530552f82e95c0947e07a37054af82e56c172ae0a95303c9d81e4dc092661692b0b49382617c110b609857044298161140907e0783b024198220ac1304e0981f04c0b82204c0b8de05c6b05e3501719c0b8cc05c6303db7812dac176d407b6704db3012d8c0b69e05b4e045a682a9bc174ce05a4f02d2701691c0b48404a3f03d1b82e5ac152c60594e02ca58165240b286059428c8a0c605000f27604933034958261bc110d60986a04c3382e198110c60585502c278161381309a0483f0241f01e0ec0906604832044158260a81304e0b82604c0f82e0781102609812056b782f59c0b8de03c6e02e35e091a80b8ce05c6602e3180f1880b8b78145a02e2b8171580f6de04b6bc01b501ed9efe6cc04b63025ad81ed5c0b69e05b4e531a682a9befa4cf7b25702d2781693aec49b6d24c02d238169140b48404a3f03d1bd905ac152c75c15b02ca701652c0b2920594302ca1528506362800793b0249981a4ac0b0de0586b8d03501619c0b0cc0586302c2dc5c1680b0ae05856024278121380909a0483f0241f0160ec0b07204833024190160c40b0569e02a02c138160980b03e0581e02c09974048210d8048685f0320121818e0a8b202c0241403609009040049648909a00f5a8076ba04b5901daa80ed46264babe25581922ac8566222a20385d03c2c80e154070a20483d0241d0120d80b06a03d7601eb300f1b4098d204c6501e3080edb62a6cb023558a13480e985ec4b20396d044b4816594072c20494d024a50125180b28a0387e01c3d00e1d8070e40386e01c3680e1b0070d4048690243400e198090cb1006401c3100e184070c0048556302a0121380909a0483a5e81b2c40b8090440a81e0240e80f5f807adc04c7d0263c8131d4098e20bb7d821babd09e4174e20597d044bc8165d4112e20494d024a50125180b28a0b87e0243e82e1f0090f4048790243c02e1d8090eac8074024390121c4090e00386e0243502e198070c40484e024268120e97806cb002e0241102e0780903a03d6a05e2e82f154076ba04b5901daa80ed440d2b20695101c2e81e164070aa038510241e8120e80906c0583501eb682f594078fa04c7501e368131a4098ca03c6101dbb00ed980d4d203a6101cb68225a40b2ca03961024a68125280928c0594501c3f00e1f4070f80387a01c3b0121d5cc0e80387201c3700e1b4070d80386a024348121a0070cc048658683200e188070c2038600242d02e1580909c0484d034170120881503c0481d084360121a2160c8048606282a0139f023af8e527c852bec115d4098fa04c790263a8131c4098da04c6501dbf00edba026ac06a79035388165f4112f205975044b8812534092940494602ca28421f8090fa1087c0243d0121e4090f1090760243aae41d0090e4048710243800e1b8090da0386c02435390198090cae206401c31012169880ac0484e0242681a0b8090441181e0240e80e1f1c00e81585c0242c41c150090a007c7c026380165f0112e10507c0243c2d81d0090e00386c818320561716a0a80386c6f03230c11009ad811c6c0a53600f9fa0ccf50467601f394095f8098da04c6902632813184098ab01376025a701a9a40d4c20596d044b4816594112c205955024a68125280928c0594501c3f0121e9ba0ec038720ac370121b42b0d80486a024348121a2000cc048655a032012188090c2048600242ab081500909c0484d034170120882303c0481d 17 131071 7 127 11 2047 21 2097151
def cc_34_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xe60710b881c01e007003687360922364db00d806c026413009804c026011868c04600c5c60030012187083800c40210004000000 0x1613a7c0851f1249ca3602f1800b0d93a56e056b6cfd1b8178db3d46c05e3282f188158ba0bc5503db681ed96784db262650552ecec954072dc0396d01caf4e8564072a40a95105ca502e51a5e2551e12602c370161b40b0d8058659c03102e1280b08c07b48025a00160f0110600ad6e05d3502e99a644aa0396e05cb502e598072c532155024a701e5280f28c049429589d4d84d80903a058190240a81604407adc0bd6a05eb300f588178cd3245e03dae81ed56684bb232559992282e5a8172cd3214902c2e8161565a8d80586c034304c09aa5e4cc07a4a035234748d4072dd2e16a960b300e58a562b52a156024a701e5280d28c049428e89a85a1680b0ac058210240e8160640902a0581193a3601edb00b0d80582c044104915a007ac007b5c02c2e00e9823e2a805844 13 8191 6 63 11 2047 21 2097151
def cc_34_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xae8158163fcc09d77a6eb11aea35c06b80ce259c033416680b65d681289251009f0d3e024cc2e6e5c00b8015861f303e007c00e0610301c1004d0002 0xd95c02caa578190170580581c0573f00f5f817af405d7601eb902f1e8178ec05c5e07e2e816d780d6bb6135c02daa816d48174f405a52ad12800e5f8172f40b97601cb90165781b2ba0d95c02cad0165640b2b00595602caa8165500b2a55f151a78a80125380f29407946024a101a4e80d26c0b87a02c3b012178090ba0484e02c248121080b0820683a02c1b0160780b03a0581c02c0c816056ba0240581104c0802e968174ac04a4e03d2501e9180948406a3a0351b00e5b8152db5616501cb102e568172ac0693a0349b0164b4072540392901c93016494072480592105c2d0161580b05a0582902c1281608415adc03a6e05d3502e998074c404a4e03d2501e9180948406a3a0351b02e5a8172cd4e15502c968160b40b0520582502c1082a9f2a84e80a93c01c9600e988174b406a3a054b3550594172b40b956024a701e5280f28c049420349d01a4d81525a0b85a02c2b0120740b0320481502c08d5d5f00b4f005a70ab13402a980072f954168054b00161f00b2c15456e056b6d4d1b8178db5246c05e3282f188158ba0bc5503db681a9b40d4ca06a5d0352a8165880b2c00395205ca501a4a80b0dc0586d05c2501611a984c80b93c056b702e9a8072dc0b96a05cb300e58a982aa0494e03ca501e518092840693a0349b02e4b40903a058190240a8160440b4d14e258a60ac00f5b817ad40bd6601eb102f19a988bc07b5d0352e81a9540d48a0b96a02c2e82b5bc17ace07c6f0263581f19c098c604c5b03e2b81adbc0d6ce06b57025a781ad1eb64d40aa62ad12d01e9280948406a3a054b780e5bab22d75816aaa8b3d44598152c603962a80add3c56a9a2af4b15603ca581e5280d2760693a0349b81a4d80b25a0586f02c3581619c0b0c60585b8c82d01615c0b0ac0484f02c2581210c0b0760583702c168160840903e0481da40aa0125300f288039340440c012050178da0bc6503db6812da40f6ca04b6103dae81ed54074dc03a5e05d235245b65c2d326165a38b082a576762ab2212502c368161a40b0ca0586105c25016118072d944164024a601e510110300481401eb702f5a817acc03d620563701ed74096b207b55025a881ed14174cc04a3ea28aecac566462ab43151998a2c844940b0ba0585902c2a8161440b08a0584403da4012d000b0780883001d3702a9b6744ca03a6205d2d02e95a6047520236054b34e8594172b40b956024a701e5280f28c049429709d5044d80725c0392d05c2d0161580903a058190240a8160440b0d939060 15 32767 6 63 11 2047 21 2097151
def cc_34_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xf689aeff561db3faca7445652dc5156feadf018ec31c058acb101600ac004ea6769cea09c4438805f48be016c42d80561433e85440a8003480600003 0x5b74095b200e9f0154680bd7d05eba8171f80b8fa05c7cbf23d0171e6f48f005c7602e3a8171d0218e405c710863800f1b8158d405c6601e3102f1680b8ac07b7d025bc81edd4096e207b6d055b502ad980f6ca12b6402da7046d34074fc03a6e05d2b01693af049806979034b88165380b29205942034a0d185000b0fa1687a02c3c8261e00b0ec0587502c3a0161c4150d40586605c2d0161580909c0484d0241f0160e4090640583102c0f01a0480b6c812b5405d1a00f9f817cf40be7601f3902b5f8078fc0bc7a02e3b00f1c80b8dc05c6d02e365f11a80b8d37946802e330171940b8c815c6202e308571800b8aa05c5405dbd02edd80f6da04b6903db2812d840f6aa05b4e08da682e9d80b49d7724c0251f01a5a40d2c20594e02ca48165080d2834214005c3d0161d80b0da1686a02c348261a00b0cc0586502c320161840b0aa05854024270121340907c05839024190160c40b03c0681203e3681f194156cc12b6505dad02ed580969c07b4a03da3012d08074dc0ba560551b01a4e40d2620483d02c1c8120d40b0620ad6e03e2a80edb8176d40bb6601db104ad540969c07b4a03da3012d08174cc04a4e05d1b01a4e40d262058550241e8160e40906a0583105e3682f1940f6da04b6903db2812d840f6ba07b5501d370169b4074d805a6902d3280e988074c203a5e0552e84a954074a40ba4a05d2301a5a40d2c20586d02c348161940b0c203d6e05eb502f59807ac40ac6e03dae812d640f6aa04b5103da282e9a8174cc05a550952281a5640d2a20585d02c2c8161540b0a205845056b782f59c0f8de04c6b03e3381318c098b607c57055b780edb8256d77a36a095b384ad98156c603b62095adde4d68256ae12b5603da581ed28154dd78266bb92b0129380f48c05a36034b581a58c0d2b60694b024a181a4ec0d272069330349881a4a40b0de0586b02c3381618c0b0b6058570242781612c090860483f0241e8160a40b04a0581f02c0981f1b40f8ca03b6e055b684ad94076c40bb5a05dab02a998254ca0ba5a05d2b0129380f49407a460252100e8f80747b75129b50908120b40b0520482502c1082b5b80f8aa0bb6a05db304ad540968403a6e05d3502e998074c412a550252701e9280f48c04a42b9894d884840b0aa0482d02c148120940b0437146cb613501e928254740396eb50b55c0598072c56215ab78ab0125380f29406946024a104a4b40b0420481d02c0c8120540b0220ac5f05e2b81ed7c096b607b57025a9812d2c0f68e0aa5fba12d84a95c154a77224b0952381e8ec0f46e04a33b48ad82a54ec22960793b0249984a4aedc2460585f02c2d81615c0b0a60584b02c238120fc0b07605837024198120bc0b04e0582302c0f81604c0724804a4c03d220220a00904803a6205d2d5b08c8172b40b956024a701e5280f28c04942b589f04a4e82526d6a13201c968160740b0320581502c0880e8f2d02e80a93c02c960365700b2a9660740541601607007afc0ad7a02ebb00f5c817ad405d660563d02b1d80b8bc0fc5d02daf01ad76d26b805b5502da900e9c8174d405a52ad92801a8e8172d40b96602caf0365741b2b80595a02cac8165600b2ac0595502caa01654ace2a358150024a701e5280f28c049420349d01a4d80725a0a87a02c3b02e1a80b0cc0485e0242e8121380b0920484202c2081a0e80b06c0581e02c0e8160700b03205815b28090160441302004a4c03d220220a0090480ad6e05d3500e5b8172d40b96601cb10125380f29407946024a158c4f82527412936b10990160740b0320581502c08d80590172780592c 15 32767 6 63 11 2047 21 2097151
def cc_34_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xd55ae825341019e05cf00676072d1d7cb4bbc55c436a8754a93a5405260a4b910c3386004104208010008800040001f516f48c6d5a30ac1546287463223124d84e88004e 0xf8de04c6b03e3381318c176de11b67025a781ed1c1f4d60ba6303d2581290c0d4760896f03cb58225a8112ce1796603cb18225540b28e0594602ca281e4ec1126e0892f07c9701e48c112440886f044358221a8110ce17866044318161540909e0484e0442681e11c1108a04843024210220ec110740883708c1b0220bc1f05c088230441101206c0903405c6602e32812da4096c204b49025a082a9b4374ca1ba4d05522e705a4152c20a949cd0a082a1b4190ca0c84d054228160d80b06b9c67802cb4668580190380781002cb002a9880948406a3acd0b56645980929c049420349d01a4d80b25a0584602c228320b41903a05d6f02eb5e755a80bace05d6602eb18171780f6de04b6b03db3812d8c096b604b5902dab812d4c096a20aa6f0dd3381697c374ba05a5702d2a86e9140947e07a37cd8b582a58c0b2b60595902ca9e605440f276049330349582a1bc0f0d79606a064338321980f0c60585f02c2f0321740b06e0583602c1a81e0ac1904e0c81f0640f01e04c3802405c5e08d2282a1980f0ca0585e03c2e81e0d80f06a0f81e03c0902f598178cc07c5e03daa81ed14234ba11a5508d2283e5641f2a20f9490442c82212407ade0bd6701e378131ac0f8ce03c630262d81f15c076de11b6708dab812d3c0f68e0fa6b01d3183e96c0f49604a430351d80e5bc112d60596701cb182256c112b405957cb0ab01253c0b29a0794b02ca3816514092860893b02c9b8164bc11246078670643301e1940f0b60785a03c2be541580f08e0784603c2281e0ec0f0740783708c1b01e0bc1f05c0782303c1101e07c1103c0781dc91350129080d4740796a0bcad05e5580729c0794a03ca300e5080d274069360649683e168190ac0381d0440c80e054110239227003cb801f5bc0fadc07d6d0663785f1b4198ce0cc6501e2f82f15c0f6de05b6d025b580eda40b6ce05b6501db180ed84076be07b5d025ad81ed5c0f6aa03b53025a581ed1c194de1ba6d06533832994074be1ba570bd238128fc0f46e0c96b064b483258f262c39115b01ca985e52c0f276049330349580e1bc070da0486b0243481619c070ca088630243080e17c110b60885902c2b80e14c110a20884b0bc2501611c1908c0483f02c1e81e0ec0b06e05835024198220ac0b04e0581f0440981f1bc098d607c670263182edbc236ce04b4f03da383e9ac174c607a4b0252181a8ec0b2de0896b044b501659c2f2cc08963024a781651c092860893b02c9b8164bc1f25c089230449101e1bc070dc0786b03c3501e19c2f0cc0786301c3101e1540f08e0784603c2281e0ec0f0740783708c1b01e0bc1f05c0782303c1101e07c1103c0781d05e33033194096d204b6103da282e9b4374ca1ba4d0dd22e305a4172c38e149c50a08161b40b0ca08849c633c00f9c01b2d80c968064b26285800b038088100252101a8e8072dd8a16ac48b300e5880f28c0693a0349b0324b41103203d6e01eb101f1780b6aa07b4508d228161980b0ca0885d0442a82e078110240bd6f01eb70335af1aad40cd67066b302f58c07ac407c5e03db7812dac0f6ce04b6302dab816d540f68a0ba6f0dd3383297c374ba0ca570652a86e9140947e07a37c58b582e58c192b60c959064a9e205440f27604933034958161bc110d78706a02c33832198110c60485b0242c8221240907e05837024198220ac0b04e0581f0640f02204cc202417d6f0beb381f1bc098d607c670263181316c0f8ae0cb6f01db7032dac236d40cb67065b3032d8c076c40cb5b08dad032d5c196ac05b4702da305e9580f48c07a3e034b581a58c0d2b60694b024a181a4ec0d27206933034988161bc110d6058670443182216c0b0ae0484f02c2381210c09076048390441481607c0d02617d6f0beb381f1bc098d607c670263181316c0f8ae06b6f035b381ad5c0969e06b4703d250325bc072dc0c96b064b503259c1f2cc0c96301cb103256c192b40c95707cab01652c0b2940693b0349d01a4dc0d26c0792d02c378221ac0b0ce088630442d83e1680b0ae0c8560242781611c090860683b02c1b8220840902604811dd2b7ee559c0f8de04c6b03e3381318c098b607c57dc1b7ed8d9f626ae04b4f03da3eb49af544c7a525b03d2581290c0d4760596f044b5e8c5a80b2cf9f166044b182256f3c2b405957cb8ab01253c0929c0594d02ca381651409286049420449da7c4e80b26e8413602c979e84b811246601220643780e1b80f0d79406a06433e401980f0c60386203c2de3c168190af8605602c238161180b08a0783b4981d0320df0a06c0c82fc201701e08c240440481f0240f01207407ade0ad6701e3781f1b4098d607c6703e3280f18c098b607c5702db3816d980b6ca0ab5b05dad02ad5c156ac03b4f01da701ed2c0f69407b4703da3012d0c0768403a6f0553382e95c0949e07a470551fde88f41546e0aa35054b580e58c172b60794b024a182a4ec152720a933ac09881a4ac070de0586d02c3581619c0b0ca0386302c2d82e1680b0ae058560242781612c0b08e048430241f8120f4070760383902c1b8120d40b0660383102c1581609c0b03e05813056b701f1bc098d60bc6a03e3382f198098c607c55055b780edb8176d60bb6a05db382ed98156c603b6202daa81ed2c0f6940aa6f05d3381293c0f48e0ba3fbc91e82e8dc1746a0b96b054b181e52c092860b93b05c9c82e4ce9e2620692b02c378161ac170d40586702c3301618c0b0aa0484f02c2581210c0907e0483d02c1581609c0b03e0581e02c0997c04807ade0ad6701e3780f1b80b8d605c6701e3180f1880b8b60bc5a02e2b817158096ce07b66025b2812d6c096ae04b4f02da7012d34074de0aa6705d2b81693c0b49c05a4702d210128fc0946e0a96b01cb182e56c0b29c0594b02ca181650809276049330349580e1bc0b0d60a86a02c33816198070c60585b05c2d01615c0b0ac0484f024270121340907e0483e0241d8160e40906e04833024190120c40b0561b82a02c138160980b03e0581e02c0997804809ade04d6e026b681f1bc0f8ce03c5f0562b80edbc076dc05b6b02db4816d9c0b6c603b6202db080ed80076be03b5e02dad816d640b6ae03b5301da9016d440b6960bb4a02da3816d180f4de07a6701d2f82a974154ae12a5505d238168fc0b47c05a3702d1901e5ac0f2c60a95b01ca982e52c0b27c0593b02c998164c80d2560586f02c370161ac0b0d20586702c3181e1880b0c20385f02c2d8261680b0ae0585601c2981612c130940584702c230120fc0907c0483d02c158260a80b04e0582602c0f8160780b02609812 17 131071 7 127 11 2047 21 2097151
def cc_34_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd9956d02b00d55069d1b480d20a6d0206735bb8e19bf10dd846dc22fae9770cb9055bc1a72d9390090193a5b9d200e90071863743156c89a222a461049880043c08003c 0x56b782f59c098de04c6b0263381318c098b604c57035b781ad9c0d6ae04b4f025a38129080d4740996f01cb70265ac132d4099670e4b302658c072c40995b04cad02655c392ac04943024a101a4ec0d274069370349b0124b40b0de0586b02c3381618c0b0b605857024258121280908e04846024218160ec0b06e0582d02c0f81607415ade0bd67026378131ac098d404c67e423301318c098b604c57025b780edb8096d604b6a025b3f1cd98096c603b62025ad812d68096afc6356025a7812d380969a0aa6fe2933f1095c0949e04a470251f8128f40946fc3235e08b582a58f7e2b60494b024a18124ef7c272049330249881a4ac0b0de0586b02c3381618c0b0b605857024258121280b092048470242301210c09082048370241b0160d40b0560582702c0f81604c112d0059640643601e1a0190c80786002c9602248019058078280641201e08007aec03d6601e368131a40f8ca03c6101db6ef0d97666abbb26901d30ea4964072f40397601cb680e5a8112d20896801cb30165940b2c803961024a70165340b28a049425089d02a4d81525c6312201c3f00e1e8070ec0387201c3700e1b4070d80386a03c3481e1a0070cc0c8650643200e188070c20386002c230161152a074178360bc170780880903c0481d01ebf00f5b80f8fa04c7903e3a8131c4176fbb4375d393c82e9c40b2fa0b97a044bc8225e0172ec0597502cba0225c4172d40b966024a70165340b28a049425009d02e4d81725c6212205c3f02e1f4170f80b87a03c3c81e1e0170ec0c8750643a02e1c80f0e20787001c3702e1a8170cc0386202c2301611528074178360bc170740880903c0481d01eb682f594078fa07c7501e368131a40f8ca03c6101dbb00ed980d4d203a6101cbd00e5d8072da0396a044b48225a0072cc0596502cb200e584172b40a956024a70165340b28a049420349701a488070fc0387a01c3b00e1c8070dc0386d01c3600e1a80f0d20786801c33032194190c80386201c3080e180170b40b85602c230161140d05c068220240f012074112d0059640643601e1a0190c807860dbabeed15d40f8fa04c7903e3a8131c40f8da07c6501dbf00edbb646ac06a79035388165f4232f408979044bc06e5d80b2ea05974044b88465a8372cc1195a0dcab0125380b29a05945024a101a4b80d2441087e0643e8321f0230f40787903c3c06e1d8190ea0c8740843901e1c40f0e00386e08c3506e198070c41185a0dc2b0161180b08a0682e034110120780903a0895802caa0321700f0b00c85403c2801f1f0098e00897802cba0321f00f0f00c87403c38016590070d80c8640bc1a06e510190f80c8740dc2200f9fb6acf5b467601f396cd5f80f8da04c6903e328131840f8abb2376025a701a9a40d4c21197a0bcbb0165b4232d408969044b405e5980b2ca05964044b0816554372a80494e02ca6816514092840692e0349100e1f8230f41787601c390561b8190da0c86c08c3501e1a40f0d01786606432832190230c40786103c30032154370a80584602c228320d42f0680682e034110120780903a0596c044b00321b00f0d00c86403c3003e5d3422780892c06c140320901f2e99213c03c9600edcb506d406b4ad39356c0998094bc07a5a03d2b0129480d49406a4601d1e83e5eb402ec0f96acd8b30125780b2ba05955024a901a5280d28daf12e02c968164b0112520592507c91022484112400387e07c3d6441d8070e40f86ac58330161580b0aa0684a034236b80b81905a0c82c06c1501e0a40f0500d826064128320901f0440782103c100120780903a03a6a01cb500e598172b40a956024a70165340b28a0494207c9d02a4d8070dc0386a01c3300e188170b40b85602c230161142107c0f83ad601b03e0c80903c0481d01dbd00e9a8174cc04a5e01d2d01e958074a403a4d01d2501a9180748bab24401d1e80e5e8072ec0b96a054b30125780b2ba05955024a901a5280d28c0392d01c950224a4112500392602c92816490072420387e01c3d00e1d8070e40b86a05c330161580b0aa0684a0342300e0b80705a0382c01c1501e0a40f0500382606412832090070440382101c100120780903a0592c044900320b00f0500c82403c100165f0112e00c87c03c3c0321d00f0e1a967ed41bd00e9fb4e4f5a627601d390129780f4b407a560252901a9280d48c0f97a0bcbb0125780b2ba05955024a901a5280d28c1792e02c968164b0112520592507c91022484112400387e07c3d05e1d8070e40585602c2a81a1280d08c1782e064168320b01b0540782903c140360981904a0c82407c1101e0840f0400481e0240e817598158cc08c5e025ac812d440f68a11a5d0552a846914152b20f95107ca4822174110aa0784902c1b0160d407ade0bd6701e378131ac0f8ce03c630262d81f15c076de11b6708dab812d3c0f68e0fa6b01d3183e96c0f49604a430351d80e5bc072dc0896d03cb582259c112ca0396301cb101e56c112b408957c38ab01651c0b28c0594503c9d8224dc1125e0792302c338161980b0ca0885b0442d02215f480ac0484f024270221340f096078470442281210c090840883b0441d0220dc2306c0882f07c1702208c110440381f01c0e81206c09034088170240b00e0540702807813d09350129080d4740896a0bcad05e5580929c049420349d01a4d80b25a0386e01c3103e168190ac0584602c228320b41903a0c824d09380225c00f0300c81402eb78175b811ada05c6f0be3681719c0b8ca03c5f05e2b816dbc096d604b6902db3812d8c096c203b5f025ad81ed5c076a604b4b03da38169bc374da05a6702d3280e97c374ae17a470251f81e8dc0b2d60596902cb1e88587402b6039530bca581e4ec092660692b02c378161b8190da0385f01c2f01e16c190ae0385301c2901e12c2f0940c847064230160dc0b06c0583503c1583209c1903e07813 17 131071 7 127 11 2047 21 2097151
def cc_34_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xb5425962ac7095c8eae405641eb2015881abc15384e980949859996cc01a5f032f019740ca826265d0a127918354e9727095483d9a184d091623031174185eb82c06002c 0x4964044aa00e513be269e1270f00be01e5e00f2e9de17001cb6758590092980794402c2202a9f3b04e80a93c01c9600e9880d4740a966ec0b28125380f29407946024a101a4e80d26c0a92dcd0250161180b033da57c02d3802a980072f9d8168054b00161f00b2c004d6002c1a7615b815adbd746e03db6812da40f6ca04b61055aef58d540d4da06a6502cb1016580072a40692a02c370161b732074058360652e01e950192780492c02d28032900092b807948064a002b1bc198d7dd4670563181adbc0d6ce06b4f035a382a9881948406a3a054b780e5bbb82d7db16aec8b3f54598152c603962064a781253ba82960794ae98a381e51819286049420349d81a4e80d26e0693602c968161bc0b0d60586702c3181613c0b0979804a02c238161180b0860583b02c1b8160b4072f9cf1740e4ae01e560152a80795001da40171b0118b005d7c0e6bc0175d3a0ae1cf56801eb07391f00b0f80887001f3f7459e80bcec03e7202eb701f1b4098d205c650263081adb40b6ca06b550252101a8e8072fc0997ae68bb00e5c80b2dc0996d0e4b60165a80b2d20596802cb30165940b2c80596203cb081e5800d27406936024968261e80b0ec0585903c250161180b03c0581d02c0e0160640b02a0781202c08870040078dc03c6202e2c826d340b68a0aa6602d270328f80b0cc058650542f0461480b09c0a84d08c1d02a0d80d03c0681201eb780f5b80bace03d6301eb1017178076de0ab6b04db380ed8c0b6be09b5d02dad816d5c0b6aa05b5301d3782a99c0b4be05a57e59228328fc1346e0a96b01cb181656c0b2a60993b0649981a4ac0b0ce0586602c3281617c0b0bc0a85d04c1f8220ef2c074098370541b0220cc110560a8270540f82a078110265b01202eb780f5b80bad7f456a02eb38175980bac603d6202e2f02adbc196d7ee367055b1816d7fda6ba05b5b025ac816d5c0b6aa05b53025a882a9bfd44ce05a5ff412e81695c0b4abe52450651f86e8dfc42d60a96302cad8165640b2a7d2151e609d8324cc0d2560586f02c35f281a80b0ce0586602c318161240b07e0583bcb81d0160dc0b06c0583302c1581609c0b03e0581e02c0999404809ade04d6e026b68271bc0f8ce03c5f0562b812dbc136dc04b6d01daf80ed78096b604b5701da980ed480969604b4a025a3826d18134de07a6701d2f82a974154ae16a5505d238128fc0946e0796b04cb182a56c072a60b94b0249d8124cc0d2560586f02c358161a40b0ce0586302c3080e17c0b0b60585701c2981612c0b08e048370241b0160d40b0560582702c0f81604c09ade04d6e026b68271bc158da09c6704e3280f17c158ae03b6f01db6812dac096d204b6701db2812d8c096c203b5f025ad812d64096ae03b53025a8812d2c0968e09a6f0553682699c134ca03a5f0552e82a95c2d4aa0ba470251f8128dc132d60996904cb182a584152b60395305ca58124ec092660692b02c378161b40b0d60386902c33816194070c60386101c2f8161740b0b60585702c2a80e14c0b096058470241f8120ec09074048370241b0120cc0b0560582702c0f81604c13ade03d6e04eb582f5a813ace09d6604eb180f588098bc04b6f025b5812da8096ce09b66025b1812d6c096b204b490553782e99c134be0ba5d04d2b8269542d48a04a3f0251b82e5ac152c60995b04cac82654c172a20493b0249981a4ac0b0de0586b02c3381618c0b0ae0585502c228120ec09074048370241b0120cc0b0560582702c0f81604c17afa0bd750263e8131e4098ea04c71026368131a8158cc04c650b632042df8096fa09b7c025bd012de4096f016b76025ba826dd0096e404b71025b800edb8096da03b6c025b502ad98096ca16b6401db1012d68176ac04b4e025a680e9f8074dc0ba56034bc81a5c40d2720493102c3e8161e40b0ea05871024250161240908c048410241b0160d407cfc0be7a05f3b00f9c815afc04c7a05e3b0131b4098d204c6502630813154076fc04b7a05dbb00edc82b6dc04b6d04db6012da8096d204b680b5b3012d94136c804b62025b0812d80096aa16b54025a7012d34174ec04a4e034b481a5840d2720493102c368161a40b0ca0586102c2a8121280b09204846024208120d80b06a0ad6f05eb38271bc078dc09c6b0ce3502719c138cc09c6301e3102716c338b409c5704e2b012dbc096d604b67025b1812d6c096ae04b4b025a48129380947c0696b034b181a56c0d29606949034a181a504092760493302c378161ac0b0ce0586302c2d81615c0b08e058450241d8120e80906e04836024198160940b03e058130e4ba02a4f00925804d7a056bb00f1f8098f40ac7601e390131a8178cc04c5e0262e812d340d68a03a7205d3501a8e8172d40b966024af012568092ac04952024a7012534092980494ae10a48265200928c0d94504ca201250809282049400349d01a4d80725a0485a02c2c812158090a20484602c228160740b0320581502c08872590172780492c0573f0135e817aec03c7e0263d02f1d8078e404c5e0262e812d340d68a0ba7a01cbf02e5e8172ec03972024af012568092ac04952024a7012534092980494ae00a48265200928c0d94504ca201250809282049400349d01a4d8090b4058590242b0121440908c0584502c0e8160640b02a05811 17 131071 7 127 11 2047 21 2097151
def cc_34_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xccb1c812c44fb7b3b01eac4f9e7893ab892a7af96d376d00655f6540650162c9537e46744583424d3631330c286b26872059117c0e4c0cc60072000100000000 0x3c6f0271ac09c6700f18c03b6f02ed9c09b4f026d1c0ba6b00e98c09a4b02690c06a3b00e5bc0596700e58c0594f02252c0894a01651c0994602250c0893b0164dc0592f02248c0886702e198088650221540884f0121380884b01e1280884701e118088430121080883b0220e80883702e0d80882f02e0b8088230220880881f0220780881d0235a809b6d026d9407b5d012d6407b55012d440ba6602e95816a3e01a5640695100e1740885900e154088510460e80b83602e9a80896a0125380794a01e5180494201a4e80693602e4b40f84a02e1180381d0220640381502204408d6f0235b808d6d026dbc07b6d02edac04b69026d9c07b6502ed8c04b6100ed7c09b5d02ed6c09b57026d5403b5302e9bdfd26d02e99c0ba6500e97c0ba5705a8fc09a3702e5ac0b96902e58dfc16102e56c039530264ec1793301a4ac0386f00e1b40385f02216c0885900e14c088510160fc0883b05e0e80583702e0d8088330220ac0582701607c0881301ed7c04b5b01ed5c04b5302e97c0ba5b02e95c0ba5301e8ec07a370128cc0b95b02e54c0793b0124cc1292b04a48c0585f02216c0585702214c0483f01e0ec048330120bc0882b01609c0882301607c0881302e9a807a4a00e5b80b96a02e5980396201e5280693a01a4d80792d0220840481d0220640481502204407c6f00f1b807c6b02f1a807c6701f19807c6300f18807b6f012dac0bb6a01ed9c07b66012d8c07b4f01ed3807b4d02e9bc0ba6701e93c07a4e04a935fa24c01e91c07a4501e90804a3f01e8dc0b96b02e58c0794b01e524079437e45040793b0124cc0692b0161bc0886b0261a80586702e1980886301213c0484d0120fc0783b01e0e4048330220c40882b01609c0581f02e0780881302604809c6f02f1ac09c6702f18c0bb6f00edb80bb6b02eda80bb6702ed980bb6300ed880bb4f012d3809b4b01ed2809b4701ed180bb43012d0808a3e01a5ac0696301a52c0694301a4ec0693901a4cc069310161bc0886b01619c088630161540584f02212c1184a01611c0b84602210c0882901607c068130271bc0bc6b02719c0bc6301adbc06b6701ad3c06b4702e5bc0396e02e5ac0b96a02e59c0b96602e58c0396202e53c0494e02652c0794a02651c0794602e50c0494201a4ec0693a01a4dc069360224b40586f0221ac0586702218c0584f02212c0f84a01611c0b84602210c0683b0160dc088210271bc17c6b02719c0bc6302edbe0336705ad3c09b478089ac0ba6302692c17a4301a8ec0596f0225ae0116a01659dff16602258c0595501653c0894b6785280594745c518089430224ec059370164bc7b12e02248c6612202e1bc0386e0221adfe06a02e19dfb06602218c038620161540984f0121380884b63c128098477e0118088430121080883b2600e80b8377dc0d80b82f7d80b8088230d808805c6701719805c6500edbc0ab6b032da40ab6700ed8c0ab6102ad3c07b4d02ad2c04b4902ad1c07b4502ad0c04b4100e9bc0aa6d02a99deb26502a93de924d02a91c0aa450328fc1ba3702a5ade416900e58c0a96102a52c0a94902a50ddb1417444ec0c93301a4ac0386f0161b4058670161940386300e12c038490160fc0583b6740e8058370160d8058330160ac0582701607c0581300f1b804c6a01319803c62012da404b6100ed3405b4a012d2405b4600ed1403b44012d040aa6d05a99416a5505a93416a457cc525de1410261a8058660161640784a0161240583d01e0e8058360160d40581e02604808c50784981f116c0165a005964778581f01540260800881801605004e7e0139f405d7e0175f405d7c01f5e805d7901f5e005d760175d405d740275c805d717c95c003d6e02b5a805d6600f58805c5e00edf803b7d00edb804b6900ed8804b6101ed7405b5a012d6404b58016d5805b55016d5004b5105a9f409a7502a9b416a6505a97405a5505a914099797bc5c4059597745440587d01e1e8058796581e0058760161d4058740161c40986a016198058490160f40783a0160d8058350160d00581e02604807c6f00f1b807c6b01f1a807c6703319807c6300f18807b6f012dac07b67012d8c05b47016d1805b4502a9bc12a6704a95407a4f01e93407a4703291404a3f01e8dde316b02a58c0794b0325240794301e5040793b0124cc0692b0161bc0586b0261a8058670161980586301212c048490120fc0583d0160dc058350120cc0582b01609c0581f0160780581302604805c740671900aa4401719404b69012d8407b4d01ed1403a6e02a9180696901a5840586d0161941b83a0160d805d7e0175f405d7c7b15e805d797a55e005d760175d405d740435c805d710435c003d6e02b5a805d697ad5a005d6600f58805d6100f58005c5e026df404b79026dd404b7102adb416b6504ad7404b59016d5404b5100e9f803a6e7989100697901a5c40595901a5440587d0161e4058750161c40a86a0161980584906e0e8058360160780681202b19819c6501ed3404b4901ed1404b4102a9180694901a5040584906e0e80583602b1bc03c6e0671ade946a06719c19c6602b18c03c6202adbc0cb6b05ad9c0ab6305ad3c07b4d032d2c04b4905ad1c07b45032d0c04b410169180ca3e01a5ac0696301a52c0694901a50c0694101a4ec069330161bc0586b01619c058630160fc0583b06e0e8058370160d8058330160940581f01604c0ad600171f010c7000f1800ba7c0161f0118700571640ac51016db805b69042d8805b6100ed7805b5900ed4805b5100ed4004a690129840aa5d05a95412a3d0168d40a85a0161580584e0561081b82a0160980581e01a0480ad6f0575ade756702b58c05c6f00f1b805c6b01719c05c6300f18805c5b0171640ab6f032dac16b6702ad8c15b5f032d6c16b57032d4c05b4f04ad3405b4b016d1c05b45016d0de62660169380ca3e01a5ac0696301a56c0695301652c0594301a4ec069330161bc0586b72c1a8058670161980586301617c0585e01616c0585901614c158520161440583f0160ec1b83a0160dc058360160cc0581f0160780581301a0480aa5a01a8e80595a0125380494201a4e80693600e4b59c04a0161180581d0160540795c0325600c95401e5400581c02604003e7e02b9e805e797919e005e7600f9c805e7100f9c005d6e78d1b404c6901719404c6101adb405b6501ad5403a7201a8e80596e0365b40d96c0165a8059690165a005966016594059640165880d96176c5800494e026528099460125080693a01a4d80392d02a1e8058760161659b04a0161180581e0160740581c016064058150360480581116c04005924 16 65535 6 63 11 2047 22 4194303
def cc_34_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x892be03c27e455e03277a0dc3376e849a23066a3d80b45dc4d66a1570555195524453f9345b490c944045cf79339494dc9135c2cbf3029ac485c218f104dac0dcb41eb105e38002f 0x179f809e7d05f5f405d7501f1f404c790171d404c7101adf405b7501290806a3a0165f80997d0725f00597a0165e4059780165d8059750165d00597201e5c40797000e5b80996a87c598039620265681795601a4e8069360124b40387e00e1f40386e0161a4038620161840985a0161580784a0161180581d0160640581501604405d6f0175ba0556d0171be3a46d01719c05c6500f17c0bc57016dbe3936d016dac04b69016d9c05b65016d8c04b6100ed7c0cb5b8d8d5c03b53032d2c17b470169be3526d01699c05a6500e97e332578bc91c0ca3f06e8dc0596b0165a40596389c5862415b00e54e2014b8784ec0c93301a4ac0386f00e1b80386d00e17c0385e01616c0585900e14c038520161440584b7fc128058470161180583f0160ed9f03a0160dc058360160cc0582b01609c0581f01604c03c6a00f19803b6e00eda803b6600ed8803b4a05a8f416a350364e40d93100e1b40386a00e198058650120f4088390120d40483102e0780981200f5e803d7601359403c7e00f1e803c7600f1c804c65012d3416b4503692404a4100e5f40397a00e5d805975012534089490165140494102e4b80992200e1f80387d0121780385d0121700385a01215803855844150038520121380384d0121300384a00e12403848012118038458701100384200e1040384000e0e8168360360b8038220260780381d00f5b010c6c02e9b003e7e00f9e803e7600f9c803d7e0271b404c6902719404c6102715403b7605ad3806a6901a9840397d00e5e8039760165d40596d0225a4059650225840595501a4b80692200e1f80387d0561b80386d0561b00386a00e1a403868868198038658241900386200e1840386000e156160540121380384d8501300384a04a118038458301100384200e0d60803401a0b80382202e0780381d00e5b80396a00e598039620365680d95600e5280693a01a4d80386d00e1a803866016194088210120740881901205404811012d6803a7e00e9e803a7600e9c804a6a03699804a4a01a91804a3d00e5f40397a00e5d8059750224c4099300124b4089290164940492100e1f80387d00e1a80d8660121780385d0121700385a0121580385583c1500385200e128068460120b80382d0120b00382a00e0a403828012098038258600900382200e084038200260780381d00f5b803d6200f1b803c5901ed3407b4500e9980ba4e05a8f80386a00e198088590221440681e01a04803d6f00f5b803c6e00f17803b6f00edac03b6700ed8c09b5f01ed740bb5b012d6409b5701ed540bb53012d4403a6f00e99c0ba5f02e9740ba578249561624505a8fc09a3700e5ac0396302e56c0d95902e54c0b9510264ec0d93301a4ac0386f00e1ac0386a00e19c0386602216c088590221240583f0220ec058370220cc0882b01609c0581f02e0780881303604803d6e00f5a803d6600f58803c6e012d7404b59012d5404b51012d1403a660128f80695901a5440585d022164058550221440584500f17c03c5700ed7c03b5b00ed5c03b53012d2c04b4700e97c03a5785091c04a3f0128dc0395b00e54c0d94b0124ec0493301a4ac0385f00e16c0385700e14c0884b01611c0483f0120ec048370120cc0882b01609c0581f02204c03c6a00f19807c5500edb803b6a00ed9803b6201ed5403b4a04a8f412a350364e40d93100e1a8038660120f4088390120d40883102e0780981200f1a803c6600edb803b6a00ed9803b62012d5407b4e012d3404a3d04a8d40d9390124c40386a00e1980483d0220e4058350120c40b81e02604803a6a01e9280396e00e5a80396600e5880d95a0365580394a01a4e80693601e4b408821012074088190120540881100e5b80396a00e598039620125680d95601e5380494d0124e8069360124b40386a00e198088210260800481d0220640581501204403d6f00f59c03c6f00f1b803c6b00f1a803c6700f19803c6300f18807c5b84916807c5701f15803b6f00edb803b6b00eda803b6700ed9803b6300ed8804b5b844d6807b5701ed5803b4f00ed3803b4d00e9bc03a6704a95c07a4f04a93407a4701e91404a3f04a8f407a3701e8d40396b00e58c0d95b01e52c0794901e50e1014101e4ec079390124ce0f13101a4ac0386f00e1ac0386a00e19c0386600e18c0885b01615c0484f0121340784b01e12405847012114078430221040483f0160f40783b01e0e4058370160d4048330220c40882b01609c0581f1f80780881302604803c6a00f19807c5500edb803b6a00ed9803b6201ed5412a3d04a8d40d9390364c40386a00e1980483d0220e4058350220c40b81e02604803d6e00f5a803d6600f58803c6e01ed7412b5901ed5412b5101ed1403a6604a8f80695901a5440386a00e1980585d022164058550221440584501a0780681200e9a807a4a00e5b80396a00e598039620365680d95601a4e80693601e4b40386a00e198088210260800481d0220640581502204403c5f00f15c03b5f00ed6c03b5700ed4e0d34b01ed1c03a5f00e95e0c24704a8fc07a3700e56c0395303652c0793b82c4cc0692b00e17c0385b00e1680385700e1580385302212c058470160fc0783b0160dc088330220ac0582701607c7d01e02204c6801200f5b803d6a00f59803d6200f1b810c5e01ed7404b5901ed5404b5102e9780695901a5440585d0221640585502214403d6e00f58803c6e026d1403a5904292404a3e0128c8088590221440584500f5bc03d6700f1bc03c6b00f19c03c6305b16c09c5700edbc03b6e042d6c10b5a042d5e09356042d3c04b4e026d2c07b4a026d1c07b46042d0c04b4200e9ba0825600e8f80396b00e58c0695b01a52c0694301a4ec0693901a4cc0693100e1bc0386b00e19c0885b01615c0584f02212c0584702210c0883b0220e40882901607c0681300f5bc03d6700f1bc03c6b00f19c03c6303716c09c5700edbc03b6701ad5c06b4f01ad1c03a6203696806a3a00e58c0396203656c0d95a03655c0d95603653c0494e02652c0794a02651c0794603650c0494201a4ec0693a01a4dc0693600e4b40386f00e1ac0386702216c0585701613c0884b01611c0884301a0ec058370220840881302204403d6f00f59c03c6f00f1ac03c6700f18c09c5b02715c03b6f00ed9c0bb57026d3c09b4700e9ac03a6302e96c09a4b02690c06a3b00e5bc0396e00e5b4039670165940396300e5880595b022568059570165580594f01652c0894a01651c0594601650c0593b0164dc0592f01648c0386700e1980586502216c0885a02215c0a85602213c0484e02212c0784a02211c0784602210c048420220ec0883a0220dc0a8360220bc0a82e02208c0882200e07c0381e00e07403d6f00f59c03c6f00f1ac03c6700f18e1b45b02715c03b6f00ed9e1935705ad3c09b4700e9ac03a6303696c09a4b85c90c06a3b00e5bc0396d00e5ac0396a00e59c039660165940895b01655c0594f02252c0594702250c0893b0164dc0592f1f04b80892319c4880386f00e1b80386d00e16c0385a00e15e1505600e13c0484e00e1361304c00e12c0384a00e11e0e04600e1160a04400e10c0384200e0ec0383a00e0de0703600e0be0602e00e08c0382200e07e0501e00e07409c7d0131e409c750131c409c6d02719403b7e00edb806a7901a9c40597d0225e4059750225c40b96a02e598059550465280b94601a4b80692202e1f80b87d02e1f01187a0221e40887802e1d80b87502e1d0108720221c40887000e1b80b86a02e198038620161540484e0461280b8460121080682e01a08803b7201ad2804a5e02696809a5601294806a4a01a91803a3d02e5e80b9760165940f95a02e5580b92e0164b40592c0224a405925036488089210224800387e02e1e80b87600e1c8058650121780f85a02e1580485201a1280684602e0b80b82d02e0b00d82a0220a40882802e0980b82502e0900d8220220840882000f1bc09c6b02719c03c6300edbc0bb67026d3c09b4702e9ac03a6302692c09a4301a8ec0396f00e5b80896d02259c0896500e58c039620165540894f02252c0894a02251c0994602250c0893b0224dc0892f02248c05867016198058650221540884f02212c0884a02211c0984602210c0883b0220dc0882f02e0b8088230220880381f00e0740ba6a03290806a3a0225a80794a01e5180592d00e1b8038620161540f84a02e1180b82d02e07405d6f0175b808d6d016dbc09b6d016dac05b67016d9405b6300ed7c0bb5b026d5c03b530169bc05a6700e97c0ba570328fc09a370165ac0596901658e0016102e56c039530264ec0c93301a4ac0586f0161b80b86d00e17c0385e02216c0385300e148058450260fc0883b05e0e80983702e0d8088330220ac0b82702e07c08813 18 262143 7 127 11 2047 22 4194303
def cc_34_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xcba35fac6c86b4342949a4191a070afb116ce1b02c97616a4ad5181a6255202277323b409ca20e304710135469a210cc0a4ab72442100445458238d11c00684c065c0006 0xf5bc0ad6700f1bc03c6e01f1ac05c6a01719c05c6600f18c03c6201f16c0bc5a01f15c07c5600edbc04b6b02ada807b6701ed9803b63012d6c07b5701ed3c07b4e01ed3403a6f02a99c0ba5701e93c12a4d01e91c07a450128fc07a3702a5ac0396302e56c0794b01e524079438fc5040793b0124cc0692b00e1bc0886b01619c0386302216c0985a01615c0a85601213c0484d00e12c0384901611c0484501e10c038410120fc0783b01e0e4058370120cc088310220ac0582701607c0881300f5bc0ad6700f1bc0ac6b02719c03c6302f16c09c57016d9c05b6602ad6c0bb5a02ad5c0ab5602ad3c04b4e026d2c07b4a026d1c07b4602ad0c04b4202a99808a3e01a5ac0396301a56c0694b01a50c0693b01a4e40693301a4c40386f01619c0386302216c0585701613c0884b0461280584702a1180884300e0ec038390220a40581f01a04c03d6f02b59c03c6f02b1ac09c6700f18c0bc5b02715c03b6f01ad9c06b5701ad3c06b4702a9a80596b0165a80a95b02a5680a95702e5580a94f0125380994b01e5280994701e5180a9430125080693b01a4e80693701a4d80892d00e1bc0386e01619c0386300e1880885b02e1680585702a1580584f02212c0f84a01611c0a84602210c0683b0160dc0882100e04c0381100f5bc0bd6700f1be4d46b02719c03c6392d16c09c5700edbe4a367924d5c16b4f026d1e4826b00e98e4725b02692e4524301a8ec0396f00e5b80596d01659c0596500e58c0396202256e0115a01655dca15601653c0894b68c52805947468518089430224ec059370164bc0892301619c058660161940885b7f81680a8579001580984f0121380884b650128098478f8118088430121080883b2700e80a8378f40d80a82f8f00b8088231600880381f00e0780381d02f5ac08d6a02f19805c5600edbc0bb6b02ed9c03b6302ed7c07b5d02ed6c04b5902ed5c07b5502ed4c04b51032d2403a6f02e99c0ba5f8c49740ba5702e956302450328fc17a3702e5ac0396302e56c0b95902e54e2115188c5241793b0324cc0692b00e1bc0586b00e18c0385f00e174058450160fc0583b05e0e8058370160d8058330160ac0582701607c0581300f5bc03d6e01f5ac07d6a01f59c0cd6600f58c03d6200f1bc0bc6701f17c07c5d01f15c0cc5500edbc04b6b032da807b6701ed9803b63016d5c05b56016d5404b4b01ed1c03a6f04a99c07a5f01e97407a5703295412a470128fc07a378985ac0396301e56c0c95901e54c0795105e52c0793b0124cc0692b00e1bc0586b01619c0386300e17c0385d01216c0485901615c0385501614c0485101612c0984a01611c058460120fc0583d0160ec058370160d4048330160ac0582701607c058138b89c00f97c0125e00597403e5c005d6e00f5b407b6d016d940596903e5840586e0221b40385e00e1480884a02e1180583d00e0e80383600e0d4038340139f804e7d0139f007e7a0179e407e780179d805e750179d004e720179c404e700135f803d7d0175b803d6d02f1f409c7502f1b405c6500edf803b7d016db807b6d01edb004b69016d9405b62012d8404b6000ed7804b5900ed4803b5102ed2809b4605a9f409a7505a9b405a6500e97416a550265e6381710165a62d1610161f80587d0161f0058790161d4098720161c63707000e1b80386d00e1780585900e14803851026128058460160f40783a0160d8058350160d011d6b0235a803c6f02f19c19c5f8c517419c5706715403b6f032dac16b6700ed8c16b5f01ed740cb5b012d6416b5701ed540cb53012d440cb4b05ad1e342660169580ca3e01a5ac0396301a56c0695901a54c0695101a52c0693b01a4cc0386f0161ac0386300e17c0385d01612c058470160fc0583b06e0e8058370160d8058330160940581f01604c0bb4d02ed1404a6901298403a5d05a9540586e0161b41086206e0a8058260439e805e790239e005d6e00f5b40bc7d02f1d40bc6d01719409b7d012de409b75012dc412b6d012da405b65012d8403b5d05ad5403a7e0169ba3426c00e9780ba4601a5e4069710165a4069610161f80587d0161f0058790421c8058710421c00386e00e1b40385e0161640385200e1440b84a0161181b83a0160d805d640671900ba6400f5b808d6a02359803d6206715807b5d012d6407b55012d440ba6602e9580ca3e01a5640695100e1740585900e154058510161141783a0160d80bc6a02f19805c5601ed7407b55012d2404b4102e9980ba560328f80694901a5040385d0161340584505e0e8058360179f80be7d0175fa3257d8c55f005d7a0175e405d780175d805d750175d005d720575c415d7000f5b80bd6a02f59803d620171fa3047c00f1b812b7d012de405b75012dc409b5d012d6409b55012d4416b4502e9980ca3e0165e40697101a5640695100e1f80387d00e1b80586900e1880586101617405859016154058510161140584405e0e8058360164922e2700725f00797801e5d00f9700161f00f8700161122226402e4f22215802f5aa2245e01ed7404b5901ed5404b5105ed1406a5d01a9540b96a0161741783a0160d80ca5c01e9500c93c0124b005a500329000495c01e5200c94000f5bc0bd6700f1bc0cc6b8b519c03c6303316c17c5700edbc06b6701ad5c06b4f01ad1e2526a03290806a3a03e5ac0896a8b056e2115a8ac55e2a15603253c0494e8a452c0794a8a051c0794603250c0494201a4ec0693a01a4dc069360164b40386f00e1b80586b00e18c0386201616e0005a01615c0585601613c0584b68812805847016118058430160ec058370160b40381f00e0740796c0325a00c96401e58004a4e01290806a3a01a8d80b95a02e5580693a01a4d80386e00e1880b85a016159a104a0161180d82a016098058250179f803e7d02f5f405d758991f404c790171d404c7101adf405b750169ca2527000e9880ba5a01a8e8059720365c40897002e5680b9560125380994a0265180494201a4e80693600e4b40387e00e1f40386e0161a40386200e1840b85a016159a004a0161180d81a0160640d818016058058150160500581102e9a80ba5a02e5a80b9660165680494e0125080693a01a4d81784a0161180581d0160540ba6a00e5b80896a022598039628885540494e01e528079460125080693a01a4d80b92d05e1280584600e0740581900e054058110179f80be7d0175fa2357c00f5b817c7d0131e405c750131c406b7d016dd40ba6a0165f80d97d0365f00597a0165e4059780165d8059750165d0059720365c62117000e5b80b96a02e598039620125380994a0265180494201a4e80693600e1f80387d00e1b80586900e1880586105e1280584601607405819016054058110179f008e780179d007e700161f008870 17 131071 7 127 11 2047 22 4194303
def cc_34_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x87602188a8443dfbab784d5c7346b6cd88ca5c0c56e835944d5e8d514cd2c3245aacf6c03d210d44134810b93228ab489b21ceb05cae1641c3fb30e63031900ac34248d02ad00015 0x14d6e0375b65e46e012db406a6d01a9940586d0221a40586502218403c6e0131a403c6201318403c6000f17814c5900f1480dc51012da404b6101a9b406a650161b4058650375bc03d6e0535ac14d6a05359e5d56603758c03d6297119804c5e012dbc04b6b012d9c04b63012d2406a6f01a99c06a5f01a97406a5701a95406a450128fc04a370321bc1786b03219c0d86303217c0585d05216c0885903215c0585505214c088510321140483f0120ec048370120cc0682b01a09c17d6f05f59c04c6f0131ac04c6701318c04c5b01315c06b6f01ad9c06b57012d3c04b470165bc0896b0225a8059670325980896302256c0895a01655c0c95601253c0494e01251c049430125080693b01a4e80593701a4d80886f00e1b80886b0221a8088670321980886300e1880885b02216808857032158048470121180683b01a0e80683701a0d80481f0120780481d9a55be685670131bc04c6b01319c04c6301316c04c5701adbc06b6701ad5c04b4f012d1c04a4a0125bc0396e0125ac0496a01259e5f16601258c0396201256c0495a01255e5b1560124ec0493a0124dc069360124b40c86f9141ac0c86785c18c1785b03215c0484f01212c0484701210c0683b01a0dc6b02101207c0481d01206e5a01901205c0581501204c0481100f5ac03d6900f1b803c5e02edbc07b6d02edac04b6902ed9c07b6502ed8c04b6100ed7c03b5b00ed5c03b5302e9bc0ba6d02e99e5426500e97c03a570328fc17a3702e5ac0d96902e58c0b96100e56c039530364ec0c93301a4ac058670161940385b00e1680385700e158038530161140583f0160ec058370160cc0582b01609c0581f0160780581303604803d6f00f5b403d6b00f5a403d6700f59403d6300f58407c6f0331b407c6701f19403c5f00f15c03b6f00edb803b6d00ed7c03b5e00ed6c03b5700ed4c03b52012d2c0cb4a01ed1c07b4601e9bc0ca6d01e99c07a6500e97c03a5704a91c04a3f01e8dc0796b01e5a4079630325840395b00e54c0d94b01e4ec0493301a4ac0586f0161b40586b0121a405867016194048630121840385f00e16c0385a00e15c0385600e14c0584b01611c0483f0160f40583b0160dc058350120cc0582b01609c0581f0160780581302604803d6b00f5a410c6f0431b410c6795119403c5f00f15c10b6f01edb40cb6b012da410b6701ed940cb63012d8403b5f00ed6c03b5700ed4c0cb4b05ad1c03a6e00e97a532460328f80696b01a5a40696301a5840395b00e54c0694b01a4ec0693301619c0586500e16c0385700e14c0584b01611c0583f0160ec058370160cc0582501607c0581300f5f010c7c02e9f003d6d00f5a403d6500f58410c6e00f17807b6d012da407b65012d840ba6e0328f80696901a5840586d0161a4058650161840584500f1b803c5e00f14810b6e00ed7804a6901298404a4901290416a35016134058450160d403e7e00f9f403d7e00f5e803d7600f5c803d6e00f5b403d6c00f5a815d690575a003d669555965456400f58803d6100f58003c7e00f1b803c6c00edb404b6904ad9403b61026d7404b59026d5404b5105ad1403a7600e99a532640328f80696900e5840695901a5440387a0161e40387600e1c4038660161940585d01616405855016144058450160780681200f5bc03d6700f1bc03c6b00f19c03c6303316c0dc5700edbc03b6701ad5c06b4f01ad1c03a620369680ca4201a8e80396300e5880d95b0365680d9570365580c94f0125380d94b01e5280d94701e5180c9430125080693b01a4e80693701a4d80392d00e1ac0386700e18c0585b01615c0584f01612c0584701610c0583b0160dc0582d01607c0581d00f9f803e7d00f5b40dd6500f1b404c6901f19403c6100edb406b6501290806a3a00e5f80397a00e5d80397200e5b80396d00e5b00396a01e5a40796800e598099650725900396200e584039600265680d95601a4e8069360124b40387a0161e40387600e1c4038660161940581d0160640581501604403d6f00f5b803d6d00f1bc03c6700f17c03c5d00f15e5845500edbc03b6b00ed9c03b6300ed7c03b5d00ed6c04b5900ed5e5735500ed4c03b51032d2c17b4700e9bc03a6700e97c03a5d00e95e5625594891c0ca3f06e8dc0396b00e58c0395b9445640395300e5440d94b9404ec0c93301a4ac0386b00e1a80586900e19c0386600e18c0386100e15c038560161540584b01611c0583f0160ec058370160cc0582b01609c0581f016078058131a40480a82c0220a00a82401e08003d7e00f5f404d7500f5c804d6a02759803c760131d404c6a02f19803c5e00f17404b4d05ad164e2490129040397e00e5f40597500e5c80996a02a5980495d012568049560165540a9540125340494a02252408948012518059450165100494100e1d8058750261a80a8660121780485d0121700485a0121580985502a150048520121380484d0121300484a022124078480121180584501611004842012104048400260e80a83602a0b80982200e0780381d02a0b00882802a090088200135e809d7601359403c7e0131e80bc7600f1c804c65012d3416b4593092404a4100e5f80597d0165d403972012568049560125340494a0225240894801251805945016510049410161d8058750121780485a012158048520121380484d0121300484a022124088480121180984502a11004842012104048400260e80b83602e0b80982200e0780381d02f5f40bd750271f404c790271d404c7100f1b409c6500edf803b6e02ed5806a7901a9c40a97e0165f40597c0165d4109720225c40897000e5b80396d0165940396202e5680a9560465280a9460161d8058750161d0038660161940b85a02a1580484e0461280a8460121080a83502a0d00682e01a0880381e00e07403e7e02f9e80be7600f9c803d7e0271b404c6902719404c610271540bb7605ad3806a6901a9840397e0165f40597500e5c80596d0225a4059650225840595572c5501194a02e518058760161d40b86e02a1b40a86c0461a8088690221a00b86602a1940a864046188088610221800a85590c1500484e0461280b8460121080682e01a0880381e00e07403b7202eda806b4a02e9a80ba6601297809a5a02695804a5201a92806a4600e8f40397e00e5f40597500e5c80b96a02a5980f95a02a5580592d0364a8089290224a00a9260164940592400e1d80587502e1a80a8660121780f85a02a1580485201a1280684602a0f40a83c0160b80582d0160b00381e00e07403e7e02ede803a7e02e9e80ba7600e9c804a5e02696809a5601294806a4a01a9180397e0165f40597500e5c80f95a02e5580592d0224a405925022484058760161d40a8659041900485e03e1680b8560121480684a01a1180b82e02a0b40a82c0360a8088290220a00b82602a0940a824036088088210220800381e00e0740597c0225c00487c0121e0058740121c005864012d6803a7e0129ea4627600e9c804a6a05e99804a4a01a91804a3d00e5f80597d0165d4039720265a80c966012568049560224c40492d0124a8089290224a00492601649405924012484058760161d40986a05e1980485e012168048560121480684a01a1180482e0120b40482c0120a8088290220a0048260260940a824012088048210120800381e00e0740ac66026d5407b4d012d2407b45012d040aa4601a524069410221241183a02a0d80ad6a02b59808c59026d7409b5501ed3407b4502a9980aa4e05a8f80695901a544088590221441183a02a0d803a6201a8e80a9660125380794a01e5180494201a4e80693602a4b40f84a02a1180881902a9a80aa5202a5a80a9660225480994a0265180693a01a4d80f84a02a1180881902204405d670175980ac6602317803b6f02adac09b6700ed8c09b5f01ed740ab5b012d6409b5701ed540ab53012d4409b4500e9bc0aa6702a97e4425d02a95c0aa5590c91416a3f0268dc0a96b00e58c0a95b02a5640a953908546411490264ec1793301a4ac0386f01619c0386300e16c038590221240583f0220eda403a0160dc0a8360220cc0882b01609c0581f02204c03a6202e96807a4a01a8e80396e02a5a80a96600e5880b95a02e5580794a01a4e80693601e4b40985a02a158088210120740881901205408811 18 262143 7 127 11 2047 22 4194303
def cc_34_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x91e58e8d82b07e9072b06e12636b61095728570055c554c454c050134fc14fc04f814b513f3132342f8a252a1a6b198315901502128a128010490f440d480035 0xf5f803d6e01f1f404c7901f1d404c7101adf406b7501290806a3a02e5f80d97d02e5f00d97a01e5e4079780365d81c9750725d00b97201e5c40797000e5b80d96a0365980396201a4e8069360124b40587d0261e4058750261c40581d9cc064058150740440dd6603719807c5e01ed5407b4501a97406a5501a9140585d022164058550221440984900f5bc0dd6700f1bc04c6b00f18c04c5b01f15c03b6f01ad9c06b57012d3c06b4701a8e8079670725980796501e56c0795a01e55e7d15601e51c0794601e5140693b01a4e80693701a4d80792d00e1bc0986b02619c0386302616c0985701213c0784b01e11c0484301a0ec0683701e07c0581d01e06c0881901e05c0581501e04c0781101f5a80dc6607315807b5d00ed6407b5500ed4404b4901a97406a5501a9140585d02216405855022145ce04501f5bc07d6e01f5b41cc6f9ed1b41cc6707319403c5f03715c03b6300ed8403b5f01ed7407b5701ed5403b53012d2c07b4701a9bc06a6d01a99c06a6500e97c06a5701a91c04a3f01a8dc0692a0721bc0586d0261ac0886907219c0586502618c0886100e17c0985b87c15c0385302612dcd0470120fc0783b01e0dc0483301a0ac0682701f5b807d6d01edb403b6901ed9403b6101ed7407b5501a9b406a6501a97406a550161b408869016194088610261640985101f1bc04c6b01f19c04c6301adbc06b67012d3c06b4701e5bc0396e01e5ac0796a01e59e7916601e58c0396201e5540794701e5180794501a4ec0693a01a4dc0693601e4b40986f0261ac0986702618c0484f01e12c0784701210c0683b01a0dc0781f0160740781b022064078170160540781301e0440dc6607319407b4501a93406a4501613408849016114088410375bc03d6e0735ae7756a07359c1cd6603758c03d6201f17807b6f012dac07b67012d8c07b4501a9bc06a6701a97c06a5d01a95c06a550128fc06a370361bc0986b05e19c0986305e17c0585d02616c0885905e15c0585502614c088510120fc0783b01e0dc0483301a0ac0682700e1b0088689d4190038609b81500b87c0221e26f0740221c008d6e0235b67246d9bd19407b6d012da407b65012d8406a6d01a9940692a00e1b40786900e194078610221640885101e0e80783602315008c5800f5ba7056a9bd59803d629b91b808c5e01ed7404b5901ed5404b5101a97406a5501a914078590221240783a01e0da7456f9cd59c07c6f0131ac07c6701318c04c5b01f15c06b6f01ad9c06b57012d3c06b4701290806a3a0165bc0896b01659c0896302256c0595701253c0794b01e5280594701e5180693b0164dc0886f00e1b80886b0221a8088679c41980886300e1880885b022168088579b41580484f0121380683b01a0e80683701a0d80781f01e0780781d9fd5be7e56701f1bc04c6b01f19c04c6301316c07c5701adbc06b6701ad5c04b4f01ad1c04a4201a8e81c96f00e5b80796b9f05a81c9679e85980796300e5880795b9e05681c9579d85580693b01a4e80693701a4d80492d9401bc0986b87819c0986302616dcc05701213c0784b01e11c0484301a0ec0683701e07c0581d02606e6c01902605c0581501e04c1201100f5a803c6600ed7406a5d01a95406a45016174088590161540885100f5d803d6600f1b404c6901319403c6100edb406b6501ad5404a4a00e5f80397d00e5f00397a00e5d8049759905d00397200e5b80396d00e5b00396a0125a40496800e598049659a85900396200e584039600124e8069360124b40386d0261a40586500e18417821012074178190160540481100f5f803d6e0131f404c790131d404c7101adf406b750129280b97e0125f40b97c0125e8049790125e00d9760125d65d1740125c8049710125c00396e0125b40396c0125a80d9660125966216400e588049559705500493a01a4d80492d0161f4098790161d40987105e0840481d05e0640581501204404d689791d2634640135a80dc6697915803b5d012d6403b55012d4404b4501a97406a5501a9140585d02216405855022144178490535f25e46c0535b803d6d00f15804b5900ed4403a5d01a95406a4500e174058550135a403c6e98d17804b69012d8406a6d01a9940586d0161940c97c0225c005874032190089780325d00c9640161f00386c0121900484c00e11004d6f0135b804d6d99d1be6646d99519e5d46500f17e6445d03715e6245500edbc03b6d00ed7c04b5b012d6403b53012d4404b4b012d1c06a6f01a9b406a6701a99403a5f01a97406a5701a95406a470128fc04a370321bc0586d9841ac0886903219c0586598018c0886100e17c0c85d91816c0c8570321540385305e12c0c8470120fc0483b0120dc0483301a0ac06827 16 65535 6 63 11 2047 22 4194303
def cc_34_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xd5d4ce9dc1f3b476a7b3a4cba091952e9482948091cb9181918091808d51817074b369ac5eac55264ae947cc45c83c6638ce2ee824a9210e1f8615a809b00026 0x2a034e042d0803a6a03e5280a94602a4f80593d0164d40f93200e1980b85a02e1580484e03e12a9f046012108058360160d40a81e03e07403c5f00f15c03b5f00ed6c03b5700ed4eae34bab0d1c10a4baa491ea623f0428eea12370428cc0395a00e17c0385b00e15c0385302e12c0a84702a0fdab03b02a0dcf903302a0be9e02b02a09c1082300f5bc03d6700f1bc03c6b00f19c03c6302716c09c5700edbc03b6701ad5c06b4f01ad1c0396f00e5b80396700e58c0396202256c0895a01655c0a95601653c0894b022528059470265180894301a4ec0593700e19c0386602216c0885a02215c0a85602213c0484e02212c0784a02211c0784602210c0484201a0ec0683a01a0dc0683600e07c0381e00e07403d6f00f59c03c6f00f1ac03c6700f18eb745bad915c03b6f00ed9c06b5701ad3c06b4700e9a80395b00e56803957ad05580394f0125380394b00e52803947ac45180394300e5080393d00e4ec0393a00e4dc0693600e4d69d13400e4b40386f00e1ac0386700e18c0b85b02a15c0a84f6a812c0a8473dc10c0683b01a0dc0381f00e0740381ba70064038170160540381300e04403c6f00f1ac03c6700f18c03c5f00f16c03c5700f14c03b6f00ed9c03b5f00ed5c06b4f01ad1c03a6a00e9680396f00e5b40396b00e5a80396700e5980d96500e56c0395a03653c0d94b03651c0d94301a4ec0693a01a4dc0693600e1bc0386b00e19c0386300e17c0385b00e15c0385302a13da904b02a11cf604301a0ec0683702a07c0d81b02a05c0d8130369a814a520365a80d9660125480494e0125080693a01a4d80581d0160540da6a00e5b80796a01e598039620725540394e0125280494600e5080693a01a4d81492d016074088190160540881100f9f803d7e0135f404d7500f5c80dc760131d404c65a6519003c5e00f17404b4d01ad140da7a00e5f80d97a0365d8039720125780495a012558049520125380494d0125300494a036526981480125180d945036510049420125040494001a4e8069360121740b8550121340f84901611404841016074098190160540981101e5e0079740369aa9525a0365a80d96601e5680794a01e5180693a01a4d8098190260440d97c0369a80396e0125a80496600e58a921550125380394a00e5180494201a4e806936a444b40581d0220640581502204404e7e0139f69657ea515f003d6e00f1f803c7d00f1b804c6900f18804c6101adf406b7501adb406b650369a80d97e0365f40d97c01e5e80d97901e5e0079760365d407974a4c5c80d971a405c00396e0365a80d96600e5880494e01e528079460125080693a01a4d80587d03e1e40587503e1c40b84d02e1140581d0260640581502604403d6e00f1bc0dc6b03719c03c6300edbc06b6701ad3c06b4700e9bc03a6e0369b40da6703699403a6300e9880da4f03692c0da4703690c06a3b01a8e806a3701a8d80d95503653c0d94b03651c0d94301a4ec0693700e4bc0392d00e1bc0b86b02e19c0386302e13da804b02e11cf504301a0ec0683702e0bc0d82b02e09c0d82302e07c0d81b02e05c0d81300f5b803c6f0371ac0dc6700f18c03b6f01ad9c06b4f01ad1c0d9670365980d9650365540d94f0125380d94b01e5280d94701e5180d9430125080693b01a4e80693701a4d80b92d00e1bc0b86b02e19c0386302e13da704b02e11cf404301a0ec0683702e07c0581d03606c0881902e05c0581503604c088110375bc0dd6e0375b403c5e036dbc07b6d036dac04b69036d9c07b65036d8c04b6100ed7c0db5b036d5c03b5301a9bc06a6d01a99c06a6500e97c06a5d01a95c06a5501a8fc06a3702e1bc0586d0361ac0886902e19c0586503618c0886100e17c0b85b02e15c0385302e0fda603b02e0dcf203301a0ac068270379f80db7a0369f80da7a0369d80da720129780da5d03697007a5603695407a5401294806a4a01a9180397e0365e80d97600e5c81c9650725900d9560365540694a01a5181493d0524f00492e0124b40492c05e0b409829036094098210160740f8190160540f81101f1bc03c6e01f1ac0dc6a01f19c07c6601f18c03c6201edbc04b6b01ed9c04b6301ed3c07b4e01ed3406a6f01a99c06a4f01a93406a4701a91404a3f01a8dc0986f0261ac0986702618c0784f0161340784b01e12407847016114078430221040483f01e0ec078370120cc0682b01a09c03d6e00f5880da6a0365a80d9660125380494d0365140693a01a4d80c81d0320540dd6e0369a80da660125380494d0365140693a01a4d80de7e036de80da7e0369e80da760369c804a5e01297404a5c01296804a560369540da5401a92806a4600e5f80497a0365d803972012596891640125780495d012528069460124f68813c0364b80492d01e4b00c82d0360a40c82505e0840481d03e064058150120440ad6e02a9b80aa620329380ca4201a8e806a3602e5a80b96605e128058460360a8058260160940ae7e02ede80aa7e02e9e80ba7602a9c80ca5e05e9680da5603294806a4a01a9180397e0165e80b97600e5c80596503e5900495e016568179560125480594a01a5180593da184f00d92e0164b40892c05e168058560360a8058290360a005826016094058240160840581601605409c6f0271ac09c6702718c06b6f01ad9c06b4f01ad1c0596f0225ac0596702258c0594f02252c0594702250c0693b0164dc0886f00e1b80886b0221a8088670361980886300e1880884f0121380884b01e1280884701e118088430121080683b01a0e80683701a0d80881f0220780881d00f5b803d620369a80d96a0365980994a0265180693a01a4d80f84a5781180d81a0220640d8160125700595801e5500b95001e520179400379f80db7a02e9f80da7a0369d80ba7203697809a5a02695817a5201a92806a4603e5695d1560164b40d92a0224a408928036498059250364900387e0361e80d87600e1c80f865a0c1900485e03e16a820560121480684a01a1180b83d02e0f00582e0160b40582c0360780d81da695b80dc6fa5d1ae8f46703718c06b6f01ad9c06b4f01ad1e8e26a0365bc0396e0365ae8d16a03659e8c16603658c0396203653c0494ea2c52e7814a03651e8a146a1c50c0494201a4ec0693a01a4dc069360361be4706b88019c0d8636fc13da504b57011cf004301a0ec06837a1407c0581d03606e8401903605c05815a0404c3601100f5d803d6600f1b404c6901f19403c6100edb406b6501ad5404a4201a8e80397e00e5e80397600e5c80396e00e5b40396c00e5a80796901e5a0039660725941c96400e5880396100e5800693a01a4d80492d00e1b40986901619403861016076740190160541e011 16 65535 6 63 11 2047 22 4194303
def cc_34_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xe325c603803656bb06b5432964c6b17560d8495b5a80d4c1065ccca01940282a50007c90f801e822a4c5400a800b2816002c00580090802400208001 0xafc9880da5a01a8e80d95a0365580994a0265180693a01a4d80392d00e1b80d85a0361580f84a5981180d81a0220640d8160125700595801e5500a95001e522bd14000edc80db6a01ad280da6a0369980da5e02696809a56b0094806a4a01a91803a3d00e5f8039720365a80d96603e569651560164b40d92a0224a408928036498059250364900d87603e1d6be0740361a80d8660121780f85aaf01580485201a1280684602a0f40a83c0160b80582d0160b00d81e03607403d6f03759c03c6fb591aed446700f18ecf45bb3915c03b6f01ad9c06b5701ad3c06b4700e98a8e25a01a8e80d95ba345680d957b345580d94f01253aca14b9f05280d947b2451ac51430125080693b01a4e80693701a4d80392d00e1be4806b89019c0386380816de205770413dad04b59011cfb04301a0ec06837b0807c0581d03606ec101903605c05815aec04c580110725b80396d0125380394200e4f40393a01a4d803935ac04d00392d00e0740581501315403b6a00ed2806a3d01a8d40583d0220e4058350220c403d7a00f5d804d6500f1f803c7d00f1f003c7a00f1d804c75ae51d003c7201319404b4d01ad1403a7a0125780395d0125700395a01255803955ac8550039520125380394d0125300394a00e5240394801251803945ae05100394200e5040394000e4f40393a01a4d803935ab84d00392d0121340b8490161140484100e074098190160540381100f9f803e7a00f9d803e720135b803c7a00f1d804c5901adb406b6501ad5403a7a0525b80396d0525b00396a00e5a40396801e5980396501e5900396200e5840396000e556b51540125380394d0125300394a01e5180394501e5100394200e4f40393a01a4d803935ab04d00392d0161b40b8690161940b86100e074098190160540381100f5b803d6201317803c5900f14803c5100f14003b6a00ed980bb4e012d240bb42012d0406a4d01a9140396a0161740585500f1b803c5e00edbc03b6b00ed9c03b6302ed7c07b5d02ed6c04b5902ed5c07b5502ed4c04b51ad4d1403a6f00e99c06a5f01a97406a5701a95406a3f01a8dc0396a00e1bc0386b00e19c0386302a17c0585d02e16c0885902a15c0585502e14c0885102a1140a83f02e0ec0a83702e0cc0682b01a09c07c5500edb803b6a00ed9803b6201ed5403b4a01a8f406a350160f4088390160d40883100f1a803b6e00ed8804b5501ed3804b4d0120f40583500f5bc03d6700f1ac03c6a01f16eb345a01f15c07c5600edbc03b6e00edac03b6300ed8804b5bac8d6807b5701ed5803b4f00ed3803b4d00e9bc03a6701a95c06a4f01a93406a4701a91404a3f01a8dc0386f00e1ac0386700e18c0985b02615c0784f0161340784b01e12407847016114078430221040483f0260f40783b01e0dc078350120cc0682b01a09c03c6a00f19804c5500edb803b6d00edb003b6a00ed9804b65ac0d9003b62012d5404a3d0428e6af2350128c40396a0120f40b8390160d40483100f5b803d6a00f59803d6201317803b6a00ed9804b49ab497410a59a8895410a51aa89140396a0161740b8590161540b85101314003d6a07b5a41ed6800f1b810c5eaacd7404b59a88d5404b51aa8d1410a49a9c8f810a3200e5a80585d02e1640585502e1440a84500ed9804b5aaa0d5804b4e012d3410a5aa9c95804a4a04292404a4601290404a360428d40396a0120f40f8390160d404831a800a410821a915a2a31500161700f85000f1aaa545aa8915810b4e042d3404a4e01293404a3e0428e404a320428c40396a0161340f8490161140f84102a0d00aa4c 15 32767 6 63 11 2047 22 4194303
def cc_34_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x9dd29d819d809d029cc197d48b727eb373ac734167ee67c0654a6540628b57eb4de843a94284404937252b302b0027cd25891c651a4818c60e2b023000080000 0x8d6e0235b6df46db6d19407b6d012da407b65012d840696901a5840386d01e1a40386501e184088590221440783a01e0d808c54b705800786002316003d6eb755aadb56600f58ada46e02317807b5d012d6407b55012d4404b490128f80695901a544078590221240783a01e0d80681e01a04ae156fb8159c07c6f0131ac07c6701318c04c5b01f15c04b4e01a9ac06a6301a96c06a4b01290c0596f0225ac0596702258c0895b01655c0494f01e52c0794a01651c079460164bc0692e01a48c069220221bc0386e0221ac0886a02219ede06602218c0386202216c0885a02215ed905601213c0484e01a0bc0682e01a08c0682201e07c0781e01e076f656fbbd59c07c6f00f1b81bc6bbad1a807c67b9d1981bc6300f1881bc5bb9516807c57b8d15807b6f012dac07b67012d8c04b5b01ed5c04a4e0128f80696b01a58c0695b01a52c0694901a50c0694101a4ec0493306e1bc0986b06e19c0986302616c1b85702613c0584d01e12c9304901e11c0584502610ed80410120fc0783b01e0dc0483301a07c0681300f5f803d7d0135d403d720135a80dd6600f1d804c750131a80dc6600f17803c5d012d3406b4500e9c80da6a01292ac624801a8e80d96a0365980495e0125740495c012568049560365540d9540125280d94901e5200693a01a4d80392d0121740a8550121340f84901611404841016074098190160540981101e91004e7e00f9f40dd7d0375d403c7e00f1f403c6e0131a403c6200f1840dc5a03715806b7d01add403b6d01ad96d5272b2c9c003a6203696806a3a0125c8049710125c00d95a0365580494e0365340494c01e5180d94501e5100494201a4e80693600e4b40587d03e1e40587503e1c40a84d02a1140581d02606405815026046d326201a8e8049620125380494201a4e80693600e4b40581d01605406a3a0365981c9650125180693a01a4dad112d01607408819016054088110135e80dd7601359403c7e0131f403c7c0131e80dc760131d6d247400f1c804c65012d3406b4500e9c806a3a0125780495a012558049520125380494d0125300494a036526d01480125180d945036510049420125040494001a4e80693600e4b40484d03e124058450121040581d0260640581502604403e7e0379e80de7600f9c804d6e0371e80dc7601316406b6d01ad9406b5500e9c806a3a0365b80d96d0365b00796a0365a40796801e5980d96501e59014962036584149600125380794a01e5180494201a4e80693600e4b40586d03e1a40586503e1840581d026064058150260440dc6603717803b6f036dac0db6700ed8c0db5f01ed740db5b012d640db5701ed540db53012d4403a6f01a99c06a5f01a97406a5701a95406a4501a8fc06a3700e1bc0b86b02e19c0386302e17c0585d03616c0885902e15c0585503614c0885102e0fdb003b02e0dcfd03301a0ac06827036d7007b540729d00da5403693407a460369140d95a0365580693a01a4d80982902608403b72036da806b4a0369a80da660129780da5d03697007a5603695407a5401294806a4a01a91803a3d0365d81c9750725d00d96a0365980d9560365540694a01a51acc13db2c4f00492e0124b40492cb100b409829036094098210160740f8190160540f81100f5bc0dd6700f18c03c6201f16c0dc5a01f15c07c56012dac0db6a01ed9c07b6600ed8c04b5b01ed5c07b4f01ed3807b4d00e9bc06a6701a95c06a4f01a93406a4701a91404a3f01a8dc0692a00e1bc0986b02619c0386302616c0985701e13c0584d01e12c0784901e11c0584501e10c088410120fc0783b01e0dc0483301a0ac06827b209880da5a01a8e80d95a0365580494e0125340d94501a4e80693600e4b40c81d0320540da5a03695806a3a01a8d80494e0125340d94501a4e80693600edc80db6a01ad280da6a03699804a5e01297404a5c01296804a560369540da5401a92806a4600e8f40d9760125d6c71740125a80d9660125780495d012528069460124f6c613c0364b80492d01e4b00c82d0360a40c825b000840481d03e0640581501204404a5c01e9500492c01e4a00f9240164800f8180160500495c01e560079540325400794803250003b7202eda806b4a02e9a80ba6603297ac425a0369580ca5201a92806a4600e8f40a9760165d40f9740165a80b9660125780595ab0c55804952016528069460164f62513c0364b80592d0224b00387e00e1c80b86a016199af05a0161580d82a0160a40d82801609805825016090058210160580581500f5bc0bd6700f1bc09c6b02719c03c6302716c09c5700edbc06b6701ad5c06b4f01ad1c06a3a00e5bc0896b0225a8059670365980895b01655c0594f02252c0594702250c0693b0164dc0386f00e1b80885b022168088570361580884f0121380884b01e1280884701e118088430121080683b01a0e80683701a0d80881f0220780881d0224a005924012172bd0540120b00782802a09004820 16 65535 6 63 11 2047 22 4194303
def cc_34_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x8440830581867dcf7b4a6db76075533549e549c0490349004900490047863ea43e023e003a102e6f2b0d2b002a821eef1c8912690dd202ec02c0018500060000 0x2fe464012da012b640129a012a6405758010c7c04adf004b7002e9f004a700571a403c6100ed7404b55056d3804b4200e9a803a6600e97403a5a00e95804a5504a9500385d01615404d6e0135b40bc6902f18412b6e00ed7804a5901294404a350320d6fd56f0575aefc56705758efb46e012dbc04b6b012d9c04b63012d7c15b5e012d7404b57012d5404b53012d4804b450129bc04a6b0129a804a67be899804a6301295c04a550129140696b01a58c0695b01a54c0493b0124cc0492b01248c0c86f05a1ac0c86705a18c0c85f05a16c0985903215c158530261440c8450120fc0483b0120dc048330120bc0482b01209c0482301a07c0681305f5bc17d670131bc04c6b01319c04c6301316c04c5701a9ac06a6301a96c04a4b01290c0596f0225ac0896a01659c0c96602258c0895b022568059570325580494f0125380494701250c049420164bc0692e01a48c069220221bc0386e0221ac0886a02219c0c86602218c0386202216c0885a02215c0c85601211c0484601a0bc0682e01a08c0682201207c0481e0120770656fc1159c04c6f0131ac04c6701318c04c5b01315c04b6f00edb804b6b012da804b67c00d9804b6300ed8804b5b012d6804b57bfcd5af925601291804a3601a5ac0696301a56c0494b01250c0493b01a4e4049330124c40c86f05a1ac0c86705a18c1685b03215c0484f01212c0484701210c0483f0120f40483bbe00e4048370160d4048330120c4a202901a07c0681300f5d803d6600f1f803c7a00f1d803c7200f1b803c6d00f1b003c6a06f1a41bc6800f19807c6501f19003c6200f18403c6000edb404b6901ed9403b6101293804a3e01a5a40396101a5640694901a5040386d0261a40586500e1840584d25412405845b8410407b74bd4d92ed35406f9f2f357cba51f2f21700161f2f107000f5f803d6e02f1f807c7d01f1f2f447a06f1e41bc78bc11d807c7501f1d00bc7206f1c40bc7000f1baee46aba119803c6201edf404b7901edd404b7101293804a3e01a5e40697101a524069410161f4098790161d40987101613494049016116e004101edd2ed35401f59aed46606f17807b5d00ed6407b5500ed4404b4901a5640695101a5240585d022164058550221441b84500f5beee56700f1bc07c6d01f19c07c6500f18c04c5b01f15c07b6701ed9807b6506ed6c1bb5a06ed5eec35600ed3c03b4e01a5ac0396301a56c0694b01250c0693b01a4e40693301a4c40386f0261ac1b86700e18c0985b06e15c0484f01e12c0784701210c1b83f0160f40983b0220e41b8370160d4098330220c40681f01a04c1bd6aba519807c5601ed7407b4501a5640695101a5240585d022164058550221440984906f9e2e946c01f5bc07d6e06f5b407c6fba91b407c6701f19403c5fba115c07b6f01edb807b6d00ed7c04b5b00ed4c04b4b01ed1c07a6e01a5ac0696901a58c0696101a56c0395301a52c0693b0124cc0786f0161b40786b01e1a407867016194078630221840385f02616c0985700e14c0984b02611c0483f01e0ec078370120cc0681f01a04c1bd6e06f5b407b6d01a5a4069610161b4088690161940886101f1bc04c6b01f19c04c6301f1541bb6f00edb81bb6b06eda81bb67b98d981bb6300ed8807b550129380696b01a58c0694b01250c0693b01a4e40693301a4c41786f0261ac1786702618c0484f01e12c0784701210c1783f0160f40983b0220e4178370160d4098330220c40681f01a04c07c6601f19407b6d01ed9407b4d00ed2407b4500ed040696901a5840694901a504098690261840584d0221240584502210407d6f00f5b807d6bb915a807d6701f59807d6300f58807c5e01edbc04b6b01ed9c04b6301ed7c07b5e01ed7407a5e0128f80696b01a58c0695b01a5640695301a5440693b0124cc0986f0261ac0986702618c0785f0161740785b01e16407857016154078530221440483f01e0ec078370120cc0681f01a04c0386c0221a2e206400e182da0540165f00897002e1f008878b6c1d008870 16 65535 6 63 11 2047 22 4194303
def cc_34_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x8054804080407ec67ec07d857d0278147800774369b767886645650564c164c064c0624a57ab544d49ea464e3b2d2e7324a723c31aa51690168016020a300028 0x4d6e04b1b812c6904b18815c6105718003c5e04adb810b5e00e9b803a6d04297804a5904294804a5101e8d412a3405a0d40b82d02e09415d6000e9f31d27400e9b31c26404a91014d7800f5c31a56800f5801bb5c04318007a540431b812c6904318812c6104318003c5e00f14815b59056d4404a6901298407a5dc6096812a5601e95412a5404a8f815a32016134058450661900a854c5811003c6f00f1b803c5f00f17815c5b05716403c5300f14815c51042db803b5e0429bf2826b0129a72626704298c04a6100e97f2525dc8896f1f257c7895403a5305693f1b24bc6491c15a43c5c8d40696b01a58c0695b00e54c0694b01a50c0692b01a48c0b86fc541ac0b86704218c0385f02e16c0b85700e14c0b84fc4412c0b84705610de603502e0bdb202b02e09d0102301a07c068130165f00897002e1f0088780161d00387000e1b31006400e1f30f07400e1b01986402e0d00387c02e1d00386cc38190198440221800bd7c02f5e005d7400f5c00bd6cc4159019c7cc3d1b00ba74c389900be7e0579eb1367602f9cb1257e0271b416c6902719415c610271571137605ad3806a6901a9841596e0165b41596c01659411962022584089600165541194a05a5180387e0461eb0d07600e1c80586601619405864046154198540121381184a04a1180484202e0d40b83401a0b8068220460781181d02b1b80bb6a02ed980ca5903294416a450128e404a310161780585d0561481782a01609803e7e02f9e805e7600f9c80ad7e02f5e80bd7602b5c805d6e0475b408d6c02b1f805c6e0471b012b6d012da405b65012d8415b5d032d6416b55032d4416b4502e9d805a6ec2c9b00ca3e0165a40696101a564069510161b80586d0161780585d01617005859056148058510561401783a0160d808d6e0235b407b6d012da407b65012d840696901a5840386d0221a4038650221840885902214409c6f0271ac09c6702718c09b4e01a9ac06a6301a92c06a430165bc0896b01659c089630165540594f02252c0594702250c0592f01a4b80692301a4880886f00e1b80886b0221a808867c241980886300e1880884f0121380884b01e1280884701e118088430121080682f01a0b80682301a0880881f0220780881ddf15bc03d6e0575af7a56ade559f6556605758c03d62d911bb6036fd60daf4a367d0cd8c15b5fd04d773735b012d672f357b8cd5415b53012d472a345c5099af923e01a5ac0696301a56c0695901a54c0695101a4ec069339481be4906b8bc19e1906305617c0585dc3016c98059c2815c0585505614f08051794115c403f6c40ed7b0373fc0cc0681f01a04c03d7600f59803c6d0131a404c6500f18403b7e00ede803b7600edc803b6e00edb403b6c00eda804b69012da003b66012d9412b6400ed8803b6100ed82fb25401291804a3601a5a40396101a564069390124c40386d0261a40586500e1840483d05e0e4058350120c4178290139f014d7cc091f003d7e00f5b804c7d0131e404c750131c40bb7e012df40bb7c012de804b79012de305376012dd412b74012dc804b71012dc003b6e012dab0136600ed8804a460128d80697901a5c4069390124c40587d0261e4058750261c40483d05e0e4058350120c4178290135ab0246604b15803b5d012d6403b55012d4404b4501a5640695101a5240585d02216405855022144168490139e30246c0135bc04d6e0135b412c6fc0d1b412c6704b19403c5fc0515c03b6f00edb403b5f012d6c04b5900ed4c04b51012d2c04b47be89180696b01a5a40696301a5840695b00e54c0694b0124ec049330321bc0586d04a1ac0886903219c0586504a18c0886100e17c1685b03215c0385305a12c0c8470120fc0483b0120dc0483301a07c0681304b5bc03d6e04b5ac14d6a04b59c12d6604b58c03d6201317804b6f012dac04b67012d8c04b4901a5ac0696301a56c0695901a54c069510124ec049330321bc1686b03219c1686303217c0585d04a16c0885903215c0585504a14c088510120fc0483b0120dc0483301a07c06813 16 65535 6 63 11 2047 22 4194303
def cc_34_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc17f00fb07ec0f12bc40e923068b72adc0af22bc0a7229c0a119e687901cc66d197ce27e09c022148801e1044d1100401091c2400900009 0x3b7ccecdd003b6c04ad9339234012d8012d7c02f5e007d7400f5c33d56ccf159012c7cced1b31d274c709933946e056d7804b52012d4404b4506e9ab1d2660321174067e0579eb3f6760579cb3e57e0571b804c6d0571b004c6501318804c6101318004c5500edf804b7ace8dd803b7204ad9804b6501ed9004b5504ad5004b4e012d371b2760128db3823401a5a40696101a4e4049310321b416869032194158610321540483d0460e4058350120c73567cccd9d33157c00f1b004c680531900bc6006f1531a2740529333557800f5c003d6c0535a007d6400f58004b6801ed9003d7c0135e007d7402f5c33356800f58007b7c012dc33157800f5c01bd6800f58015b4005297003e7ecd99e812e7600f9cb3457e0575eb325760575c804d6e0135b404d6ccc11f812c6e06f1b012b6e04adb412b5e01ed7407b5c012d6415b52012d4415b50c649d812a6e0529b004a3e01a5a40696101a564069510161b411869016194118610561740985905a1540985105a11404d6801f59004b6801ed9015b40cb899007d7c0135c015c6001edf004b7002e9f003d6e00f58804c5e01ed9804b6502ed7804b5d056d3804b42c6099812a5e0128f80585d01615407d6f00f5b812d6b01f59c12d6300f58b2d46f0571af2c46705718c04c5f01317807b6f012daf2b36a01ed9c12b66012d8c07b4f04ad3804b4b012d2404b43056d0804b41c5c99812a5e0128f80696b01a58c0695b01a54c0694b01a50c0693b0124cc1686f0261ac1686702618c0985f0161740785b01e15c0585502614c1584f02612c1684702610c0483f01e0ec078370120cc0681f01a04c10c7c012dc012a64c90953292440139f01bd7cc851f32737c0435b803d6d00f1b815c5900f14410b6e00ed7804a6901298403a5604a95407a3502a0d410c6000f58004b70c60d1012a6405697324254c8c91004e7cc851f015c7000f1732037c00ed7004a6000e97012a34 14 16383 6 63 11 2047 22 4194303
def cc_34_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xd30fa30f209e400c783813a9ba5340a5074a027094bc9939127024e049c08c1f1802300428e6aead20d8092ccd5398944cfea92b51e1c10b01040008 0x7c7c0131c007b7c012de007b74012dc35a3540135b01bc6c0529b003d6e01f5a807d6600f5881bc5e012d7403b59012d5403b51c9099814a5e0128f80695901a5440585d022164058550221440c845012d835b46ad6919804c5e012d2404b41c8c99814a5e0128f80694901a5040585d0161540584d01611403e7ed7d9eb5e67600f9c803d7e00f1f804c7d0131d403c720131b404c6901319404c610131572b45404add804b75056db804b6d056db004b6a012da404b68d74d9804b65d70d9004b62012d8404b60012d575935400ed3803b4dc889d804a4e0128f804a3c01a5a40696101a4e4049310161b409869016194098610321540484d02e1140483d0460e4058350120c407d6404b1935726400f5b804d6a01359803d6204b15803b5d012d6403b55012d4407b45c8499b5525601a564069510161740885901615408851d455f004c7c01f1e007c740131c003b60012d2007b44d349f007e7c0139e007e740139c35046c01edf004b70d309b35146ad4119807c5600ed7407b4d01ed1720266d3c95804a3e01a5240694101617405855026124098410135b407c66d3516b4c45604ad9803b5e01e93407a4501e8d40694901a50409849026104168350139f804e7d04b5fb5657dd515f007d7a04b5e407d7801f5d812d7501f5d012d720575c415d7000f5bb5356ad4959803d6204b1fb4e47c00f1b803b7e00edf403b6e012da403b62012d8407b5d012d6407b55012d4407b4504ad1012a7ed2c9f31f266c7899004a3e01a5e40697101a564069510161f4118790161d411871016174098590161540985105a1140b83d02e0d403d6c0431b00ba6c00f5b803d6a00f59803d6200f1b810c5e012d7404b59012d5404b5102e97804a3e01a56406951016174088590161540885100f5b803c6e00f18803c5e00eda803b66012d2404b4100e9980ba5e0128f80585d01615403d6e00f58803c6e00edb404b65012d6404b51012d1403a5904292404a3e02a11403d6e00f5a803d6600f58803c6e012d7404b59012d5404b51012d1403a660128f80695901a5440a85d0221640a8550221440a84500f5b803d6a00f59803d6200f1b803b6a00ed9804b5d012d6404b55012d4404b4501697405a5901695405a51016914039660124f80685901a14403e7e00f9e803e7600f9c803d7e00f1f403c7a00f1d804c750131b404c6901319404c6101315403b7e00edf415b6e00edb415b6c00eda803b6900eda34936600ed974836400ed8803b6100ed8003b55d1cd5004b4e00ed3403a7601293803a36d188d00696901a5840693900e4c40586d0261a4058650261840a85500e0f40383a02e0e74503800e0d805835d100d00383101f5b807d6d01edb403b6901ed9403b6101ed7407b5501a5a4069610161b4088690161940886101f1bc03c6e01f1ac07c6a01f19f4246601f18c03c6201edbc04b6b01ed9c04b6301ed1c07b4601ed1404a3e01a5ac0696301a52c0694901a50c0694101a4ec069390124cc069310261bc0986b02619c0986301e13c0584d01e12c0884901e11c0584501e10c078410120fc0783b01e0dc0483301a07c068130131a012c6400edf33d37400edb004b6804ad9003b6004b1f004c7002edf004b7801edd003b7000edb33c364 15 32767 6 63 11 2047 22 4194303
def cc_34_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc15711e9344f0d8858e8a1ca1b9017182e205b8337006e00da09b0133c96780cf019e033036600c7158c0b0065e8691b0b3c15832224392c0f90007 0x5716403c5200f14403c5001edb407b6500e95afe23e0161b4058650571a403c6200f18404a590129472e23502a0d403e7e00f9f403d7a0575e415d7800f5d803d7200f5c403d7000f59815d65ded59003c66df919003b6d012da412b6500ed8415b5dd00d6734355056d472d34500e9d803a66df4992fd23e01a5a40396101a5640695100e1b40b8690161940386102a1740b85902a1540b85102a11410c6e00f17807b6d012da407b65012d840ba6e01a5a4069610161b4088690161940886100f5b815c67ded19815c6500edbf5f36bd4cd9c03b63056d3c07b4d056d2c04b49056d1c07b45056d0c04b4101a5ac0696900e58c0696101a52c0694901a50c0694101a4ec0693300e1bc0b86b02e19c0386302e13c0584d05612c0884902e11c0584505610c0884102e0fdb503b02e0dd0603301a07c068130579f815e7d00f5f803d7d00f5f003d6e0575a815d690575a003d6205758415d600431f810c7c00f1b812b7d012de412b75012dc415b5dcfcd6732355056d472c34502e9f80ba7cbf08f80697901a5c40695901a5440587d0461e4058750461c40b85dc4c1640b855056145e70450139f37737801edd36e364012d8004b60ddd1f004c7001edd33c364dd8d537523401edb36d36001edb36c3600139f33357cdcd1f007b6cdacd837227cdc45c00b87cdc01c36e36cdb45836c0600131e36b47401edf36a03802e0d00886002e5f0089700161d310064da01500b8340225e00b9740161f015d6f0575b815d6d0431b803c5ede0dbc07b6ddd0dac04b69dbcd9c07b65da4d8c04b6100ed7f5e35bd48d5c03b5302e9b80696b01a5a40696301a5840695b00e54c0693b01a4cc0b86f0161b76706b0221a40b867016197660630221840385f02e16c0b85700e14c0b83f6d00ec0b8374100cc0681f01a04c03c6b00f1a815c6900f19c03c6600f18c03c6100f15c03c5600edbc03b6b00ed9c03b6300ed7c03b5d00ed6c03b5704ad5403b53056d3f3e34bcc0d1c15b4300e99803a56bec8f80396b00e58c0395b00e54c0694b01a5240694301a5040693b01a4cc0386f00e1ac0386700e18c0385f00e1740385b00e15c0585500e14c0a84fc4812c0a84705610c0a83f6cc0ec0a8374080cc0681f01a04c03d7c0431f00ba7c00f5b403d6900f59403d610431b803c5e01edb404b6901ed9404b6101ed140ba6e01a5a4069610161b4088690161940886100f1b803c6200f17803b6e042d7807a4d01e91407a350261240984102a0d403e7e00f9f403d7e00f5e803d7600f5c803d6e00f5b403d6c00f5a815d690575a003d66d8d5976256400f58803d6100f58003c7e00f1b803c6c00ede804b7900edd803b7100ed9812b6501ed7404b5901ed5404b5101ed1403a76c949d003a66d8499004a3e01a5a40396101a5640695100e1b40b86901619403861016174098590161540985102a11404c5801f1535b36401ed7004b5801ed5004b50 15 32767 6 63 11 2047 22 4194303
def cc_34_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x84ea83078147766c74877402710c63b662455670554452ca520352004f8a4f804ec34ec04c4a412d404340403fc23ec4346a3344324428681e6819d20db10036 0x3d6f0435b803d6d0431bc10c6700f17c03c57012dac04b6901ed9c04b63012d8403b5700ed5812b55012d2c07b4700e9bb2524601a5ac0696300e56c0395301a52c0693b0124cc0a86f0261ac0a86702618c0385f00e16c0385700e14c0984b02a11c0483f01e0ec078370120cc0681f01a04c10d7c04b5e007d740435c35a474c9095323244042db804b62012d8403b5d012d541ba4ac9091810d7dd795d410c7e0131f410c7c0131d404c720131c404c7000f1b803c6d01319403c6201316b87456042dd804b7501edd003b66012d9412b64012d6b9d35600ed3803b4d00e9f803a6ec8895804a36e708d00697901a5c4069390124c40587d0261e4058750261c40484d02a1140483d0460e4058350120c410d7c0135e01bd740435c350474c849732024401edf00ba7cc84db412b65042d774c35504297807a5d04294803a4d01a56406951026164098510139f804e7d0139f004d7e00f5f79a47d04b1d410c6dd4919403c5de6515403b7e00edf410b6e01edb407b6c012da410b62012d8404b6000ed7803b5d00ed7004b5900ed4803b51e50d2812b4604a9fb9827c00e9b803a5e00e9731f24601a5e40697101a5a40696101a564039510161f4118790161d4118710161b4098690161940986100e1740985905a1540385102a0f40a83501f9f004e7001edf004b7002e9f004d6f0135b812c6f01f19c10c5fe5915c03b6f00edb803b6d01ed7c10b5e012d6c04b59012d4c10b52012d4404b4be4cd2807b4704ad1812a6e00e97b1e24601a5ac0696301a56c0695301a52c0693b0124cc0986f01e1ac0786702618c1085f02616c1685702614c0984b05a11c0483f05a0f40783b01e0dc128350120cc0681f01a04c10b6c012d8003b5c00e97004d6e02edb804b6d042d7804b52012d1412a6e00e9780483d0160d404e7c06f5f38f27c06f5b81bd6d012db79126e01a5a4069610161b408869016194088610139f38f27c00e97004d6e00edb404b59012d478d26e00e9780695901a5440585d01615404c7d0131e404c750131c404c6d0131ab944660131979346401315410b7e012df410b7c012de804b79012de392376012dd790374012dc804b71012dc003b6e012db403b6c012dab8e366012d978c36400ed8804b5500e9f803a6e01a5e40697101a4e4049310161f4098790161d4098710120f4118390160d40483101f1d012c64e2491007c74e2491007d7c0435c007b64c6091010d7e01f5f407d7ce295e812d790535e012d7601f5d407d740435c812d710435c003d6ee215a812d6600f58804c5e01edf404b7901edd404b7101edb78736a04ad9807b6504ad9004b4900e9f803a6ec5c9100697901a5c40695901a5440587d0261e4058750261c40585d046164058550461440597c0225c005874da015005d74da11d00aa54c5891010d7de155d409c7d05b1e409c750431c409c6d02719403b7e00edbb1535601a9e406a710425f80597d0425f0059750425c8089710225c01194a05a518058760161d405874042198118650661901185ae101580484e046128128460121080a83502a0d00682e01a0881081e04207405e7e0439f408e7c0175f80ad7d0475f00bc7d0171d40bc6d02f19412b7d012de405b75012dc410b6d032da416b65032d840ab5d05ad5405a7e8d09f003a6e00e9780ba460165e40697101a5a4069610161f80587d0161b80586d0161b005869042188058610421801b83a0160d803d6e02f5a80bd6600f58803c6e02317807b5d012d6407b55012d440695901a5440886a02e198088590221240681e01a04803d6f02f59c03c6f0271ac09c6700f18c09c5b02715c06a6b00e98c06a5b01a92c06a4300e5bc0896b0225a8059670425980895b01655c0594f02252c0594702250c0592f01a4b80692301a4880386f00e1b80885b02216808857e041580884f0121380884b01e1280884701e118088430121080682f01a0b80682301a0880881f0220780881d0431bfa946dea119f6546500f17fa7457042dbfa536de88dac04b69e7cd9ee7365042d8c04b6100ed7f9e35de6cd6f97357e54d5403b53e2cd2f8634700e9b803a5ec509180696b01a5a40696301a5840695b00e54c0694b01a4ec069330421bc0586de0c1ac9c069e0819c0586504218f8006100e17e4a05b8cc15c0385380c12dea0477140fdb603b5f40dd0803301a07c06813 16 65535 6 63 11 2047 22 4194303
def cc_34_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xe3acd7b0cd69cd40ca4cc029bb92afefa27698298ced898d7c757a4877ca754a734867315bed4eb5417537292ee1275e23501731160415040ba60a8409450025 0xf5bc03d6e01f59c03d6300f58804c5e012d9c07b66012d9404b5f02ed7804b5d00e9bf8726704a97c07a57cac91404a3f0128dc0d96b00e58c0795b05254c0493b0124cc0692b00e1bc0986b02e19c0386302617c0585d01e16c07857016154098530120fc0483b0120dc048330260ac0b82702e07c098130135bc04d6e0135b403c6f00f1b803c5f00f17807c5b01f16403c5300f14807c5101edb804b4e01e9bc07a6700e97c12a5d04a95c12a5501e93c07a4704a8d40796b01e58c0d95b00e54c0794b01e50c0692b01e1bc0786b01e19c0786300e17c0985b02615c0385301e13c0584d01e12c07847016114078430260ac0982702607c0981304b5bc03d6e04b5ac14d6a04b59c12d6604b58c03d6201edbc04b6b01ed9c04b6301e95807a3601a5ac0696301a56c0695901a54c0695101a4ec0493305a1bc0986b05a19c0986304a17c0585d02616c0885904a15c0585502614c088510120fc0783b01e0dc048330260a40681f01a04c14d6e0375b7bb46e01edb406a6d01a9940586d0221a4058650221840d85d05e15407c6f0131ac07c6701318c06b6f01ad9c04b4f01ad1c07a4a0365bc0396e0525ac1496a05259fba16603658c0396201a4ec0693a01a4dc0693601e4b40d86f0261ac1786702618c0484f01e12c0784701210c0683b01a0dc0982105207c0581d02606c0881905205c0581502604c088110235b808d6d01edb404b6901ed9404b610469b411a6503e5a40f96100e1b40786900e194078610221640885101e0e80783601f1bc04c6b01f19c04c6302edbc11b67012d3c07b4703e9ac0ba6301e92c04a4301a8ec0596f0225ac0596702258c0494f01e52c0794a01651c079460224ec059370164bc089230221bc0386e0221ac0886a02219fb806602218c0386201213c0484e0220ec0883a0220dc118360220bc0f82e02208c0882201e07c0781e01e07407d6f00f5b814d6bf055a807d67efd59814d6300f58804c5e01edbc04b6bef8da807b67ef4d9804b63012d27ac26fe1899c12a5fef097407a57b8c9572a2450128fc07a37b385aeb616301e56e7815905254fb915101e4ec0493301a4ac1786f0261ac1786702618c0985f0161740785b63c1640785701615409853edc1440483f01e0ec078370120cc0982b05a09c1781f02604c03c6e00f1780bb6f01edb40bb6b012da40bb6701ed940bb63012d8403b5f00ed6c03b5700ed4c03a5601a5ac0696901a58c0696100e56c0395301a4ec0693302a1bc0586d02e1ac0886902a19c0586502e18c0886100e17c0385b00e15c0385302a0fc0b83b02a0dc0b83301a07c0681300f5bc12d6e00f5b412c6f01f19c03c5f00f15c03b6f00edb803b6d00ed7c03b5b012d6403b5300ed4404b4bec4d2807b4704ad1803a5601a5ac0696300e56c0395301a52c0693b0124cc0986f01e1ac0786702618c0385f00e16c0385700e14c0984b02a11c0483f02a0f40783b01e0dc0a8350120cc0681f01a04c03d6e00f5a803d6600f58807c5600ed7407b4501a56406951016174088590161540885100f5bc03d6d01f1bfb346d01f19c07c6500f17c03c5700edbc03b6e00edb403b5f00ed7803b5b00ed4c03b52012d2fb034a01ed1c07b4601a5ac0696901a58c0696100e56c0395301a52c0693b01a4e40493301a4c40786f0161b40786b01e1a407867016194078630221840385f00e16c0385700e14c0984b02611c0483f0260f40783b01e0dc078350120cc0681f01a04c12d6e00f5b40bb6e012db404b4500e9580483d0160d403d6d01edb804b6d00ed7803b52012d14069390124c40483d0160d41bd6e00f5b403b6d012d6403b5100e9580695900e5440385d01615403d6d00edb40696901a5840586d0221a40586502218403c7d00f1e803c760131d7b147400f1b403c6a0131a404c6800f19804c65ec119003c6101315403b7e00edf403b7c00ede803b76012dd7af37400edc803b6e00edb403b6c00eda804b69012da003b66012d97ae36400ed8803b6100ed8004b5500e9d803a6601a5a40396101a4e40493100e1b409869016194038610120f40b8390160d40483100f5f803d7a00f5d803d7200f5b803d6d00f5b003d6a04b5a414d6800f59807d6501f59003d6200f58403d6001317803b7d00ede803b7601edd412b7400edb403b6a012da404b6800ed9807b6501ed9003b61012d2403a7600e9980696900e5840695901a5440386d0261a40586500e1840585d02e1640585502e14403d6f00f59c03c6f00f1ac03c6700f18c09c5b02715c03a6b00e98c06a5b01a92c06a4300e5bc0396e00e59c0396300e5880895b0225680595702a5580594f02252c0894a01651c0994602250c0592f01a4b80692301a4880386700e1980885b0221680885702a1580884f0121380884b01e1280884701e118088430121080682f01a0b80682301a0880381f00e0780381d00f1bc03c6700f17c03c5d00f15fb545500edbc03b6d00edac03b67ed0d9403b6300ed7c03b5d00ed6c04b5900ed5fb235500ed4c03b51eb4d2fac34700e99803a5600e5ac0396300e56c0695900e54c0395101a52c0693b01a4cc0386f00e1ac0386700e18c0385f00e1740385beac164038570161540385300e1440b84b02a11c0a83f6e00ec0a8374300cc0681f01a04c10c6604315803b6f042dac10b6700ed8c10b5f01ed7410b5b012d6410b5701ed5410b53012d440696b00e58c0695b01a5640695301a5440694901a4ec0693300e1bc0b86b02e19c0386302e17c0585d04216c0885902e15c0585504214c0885102e0fdb703b02e0dd0a03301a07c068130575f810d7d0575f010c7e0431b810c6c00f17812b7d012de412b75012dc410b6de90da7a0365042d8410b5de58d540ba7e02e9f003a6e00e9780697901a5c40696901a5840587d0461e4058750461c40b86de141a40b86504218403c7e0431b810c6c00f1780bb7d012de412b75012dc410b6d012da6e8365012d8403b5de64d540ba7e02e9f003a6e00e9780697901a5c40696901a5840587d02e1e40587502e1c40586d02e1a40586502e18410d6d00f5a410d6500f58407c6e00f17807b65042d6807b5601ed140696901a5840586d0221a40586502218403d6f00f5b803c6f04319c07c5f01f17407c57e9915404b6b042da807b6701ed9803b6301ed5c07b5601ed5404b4b01ed1c0696b00e58c0695b01a5640695301a5440694b01a4ec069390124cc0693100e1bc0986b02619c0386301e17c0585d01e16c0885901e15c0585501e14c0785102612c098470120fc0783b01e0dc0483301a07c0681304b1f004c7001edd37635401f5d376474c90953292440435f7a45750431f804c7d0431f004c750131c804c710131c004c6d01319410b76012dd407b74042d9804b6504ad9004b5ae8cd5804b4e012d3403a7e00e9bb282560128db9c23401a5e40697101a4e4049310321f4168790321d4108710120f4118390160d4048310135e373474c84973272440139e37346c01edf004b70d309b004e7e0139f404e7c04b5f810d7d06f5f3a147d04b1d410c6de8119410b7e042df410b6e01edb407b6c012da410b62012d8410b6001ed7412a7ee609f003a6e00e97b2624601a5e40697101a5a4069610161f4118790161d4118710421b40986905a19409861 16 65535 6 63 11 2047 22 4194303
def cc_34_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x82c15f33079e5dc24b6811187325b8c955b14bb391e214328cebc23ae00d52d34e0ccd0d33008cb023260cc30d30410bd0828ad48e291e6a45f35112d43c900d8341db105e30002f 0x7a300224b0098300160700981000f5bc0dd6700f1bc04c6b00f18c04c5b01f15c03b6f01ad9c06b57012d3c06b47b2c9a807a4a0125ac0496af8856e9015af8455fe015600e52c0394a01a4ec0693a01a4dc0693601e4b40386f0261ae3806700e18c0985b7bc15c0484f01e12c0784701210c0683b01a0dc09821f7c07c0581d02606c08819f7805c0581502604c0881100f5b80bd6a02f59803d6200f1b808c5e01ed7404b5901ed5404b5104697411a550469140f95903e5440886a02e198078590221240783a01e0d80b81e02204803d6f02f59c03c6f0131ac07c6700f18c04c5b01f15c03b6f046d9c11b57012d3c07b4703e9ac03a6303e96c07a4b01290c06a3b00e5bc0896b0225a8059678dc5980396302256c0595701253c0594d01e52c0794a01651c07946016514049430224ec059370164bc0f92e02248c0892200e1bc0386e0121ac0486a02219c0486600e18c0386202216c0885a02215fdc05601213c0484e0161340384b00e1280784700e1180884500e110048430121080883b0220e8088370460d80882f03e0b8088230220880781f01e0780781d0135bc04d6e0135b7f446ffb51b407c67efd19403c5ffa915c03b6f00edb803b6d00ed7c03b5e012d6c04b5900ed4c03b52012d4404b4bf44d2807b47ef4d1812a6ffa09b407a67b9c99403a5fed097797257e549574a2470128fc07a3701e5ae7c169f9058fdd161b5056c03953a3c52c0793b0124cc0692b0261bc0586d01e1ad9406901e19c0586502618fdb06100e17c0985b8d815c0385302612dee0470120fdc803d01e0ec078375fc0d4048330260ac1682720807c0981300f5bc03d6e00f1b803c5e00edbc03b6b00eda803b6700ed9804b5b012d6404b4900e9bc03a6702e97c0ba5d02e95f48255d1c91404a3f0128dc0396b00e58c0b95b0365640b95302e5440493b0124cc0692b00e1bc0386b00e19c0386302a17c0585d02e16c0885902a15c0585502e14c088510120fc0483b0120dc0483302e0ac0a82702a07c0b81300f5bc03d6700f1bc03c6d00f1ac03c6701319404c5b01315c03b6f00edb810b5b042d6810b57d20d5804b4f012d3803a6ed1895804a4e00e8f80396b00e58c0695b01252c0494301a4ec0693901a4cc0693100e1bc0386b00e19c0386302e16c0a85701213c0484b01211c0484302a0fc0583d0420ec0883902a0dc058350420cc0883101a07c0681300f5bc03d6700f1bc03c6b00f19c04c5b01315c03b6f00ed9c06b57012d3c04b4700e9880da5a01290806a3a00e58c0396203656c0d95a03655c0d95601250c0494201a4ec0693a01a4dc0693600e4b40386f00e1ac0386700e18c0b85b02a15c0484f01212c0484701210c0683b01a0dc0a81f0160740d81b0220640a8170160540d81302204403d6f00f59c03c6f00f1ac03c6700f18c04c5b01315c03b6f00ed9c0bb57012d3c04b4700e9ac03a6302e96c04a4b01290c06a3b00e5bc0396e00e5ac0396a00e59c0396600e58c0396202256c0895a01655c0a95601253c0494e01252c0494a01251c0494601250c049420224ec0893a0164dc0a9360164bc0a92e02248c0892200e1bc0386e00e1ac0386a00e19c0386600e18c0386202216c0885a02215c0a85601213c0484e01212c0484a01211c0484601210c048420220ec0883a0220dc0a8360220bc0a82e02208c0882200e07c0381e00e07403c5f00f15c03b5f00ed6c03b5700ed4c04b4b012d1c03a5f00e95f452470128fc04a3700e56c0395303652c0493b0124cc0692b00e17c0385b00e15c0385302212c0a8470120fc0483b0120dc048330220ac0a82702a07c0881300f17c03c5700ed7c03b5b00ed6803b5700ed5803b53012d2c04b4700e97c03a5b00e95c03a5301692c05a470128fc04a3b0128dc04a3300e57c03957d1051c0493f0124dc0592f01649c0385b00e14c0d84b0120ec048330160ac0582301a06c03d6f00f59c03c6f00f1b403c6b00f1a803c6700f19804c6501316c04c5700edbc03b6e00edb403b5b00ed6803b57f64d5803b4f012d3803b4d00e9bc03a67d0c95c04a4f01291c03a3f00e8f403a37f608d40396b00e58c0d95b01252c0494300e4efd713900e4cc0393101a4ac0386f00e1ac0386700e18c0b85b02a15c0484f01212c0484701210c0383f00e0f40383b00e0ebd6039f540e00383700e0d805835f500d00383300e0c41b82b02a09c0a81f1c404c04d6f0135b804d6d012dbc0bb6e012db403b5f00ed7804b5b00ed4c03b52012d1412a6f01e99c03a5fec497794257e4c95404a3f0128dc0796bf4858c0d95b00e54c0493b0124cc0692b0261bc0786b01e19c0986300e17c0985b02e15c038530120fc0483d0120ec048370160d4048330260ac0b82702e07c098130135b391274e3495004d6d00edb404b6900ed9404b61e4499b8f25601a5a4069610161b4088690161940886106f5f39126cb449c01c964b449e2d32680125a00da6a0125a80494e00e528039460125080693a01a4dad112d016074088190160540881102e5f0089700161d00c8640225e00b9740325900587c00e1b004864012130038440135bc04d6e0135b403b6f00edb403b5f012d6c04b5900ed4c04b51f409bfcf26df3899f9026500e97faf25de3895f8c2550128fc04a37f345aed0169f3058fcb16103656ed215900e54eb91510124ec0493301a4ac0b86f0161b7ca06b0221a40b867016197c90630221840385f0321740b85b02e15c0c85500e14c0483f0120ec048370120cc1b82b02e09c0b81f1bc04c04c6f0131ac04c6701318c04c5506edbc03b6e06edac1bb6a06ed9f9036606ed8c03b6201293804a3e01a5ac0696301252c0494301a4ec0693901a4cc069310321bc1686b03219c1686301213c0484b01211c048430320fc0583d05a0ec088390320dc0583505a0cc0883101a07c068130131bc04c6b01319c04c6301adbc06b67012d3c04b4701290806a3a0365bc0396e0725aed016a07259c1c96603658c0396201a4ec0693a01a4dc069360124b40c86f9301ac0c86703618c0484f01212c0484701210c0683b01a0dc0c81f0160741c81b0220640c8170160541c81302204404c6f0131ac04c6701318c0bb6f046d9c04b4f012d1c0fa6b02e98c04a4b01290c06a3b0165bc0896b0225a8059670325980896301253c0494e01251c049430125080893b0224e8059370324d80592f0324b8089230224880886f00e1b80886b0221a8088670321980886300e188048470121180883b0220e8088370320d80882f0320b8088230220880481f0120780481d0131bc04c6b0131a804c67f4519804c6301315404b6f00edb804b6b012da804b67f20d9804b6300ed8804b55eb49bf8b26701293c04a470128fc04a3d0128dfc7235b3c5aeb716301252c049430124efc61390124cc0493101a4ac0c86f92c1ac0c86786c18c0484f01212c0484701210c0483f0120f40483bf140e4048370160d4048330120c41b82b03209c0c81f1b004c07c6601edb407b6501ed3403b4901ed1403b41e2499814a4e0128f80694901a5040584d022124058450221040da6a01e5a80394e01e5280794600e5080693a01a4d81492d016074088190160540881101f19c07c6601f19403b6f01edb407b6701ed9403b6300ed2c03b4900e9bf8826705293c14a4d05291fc32450128fc07a370365ac0396305252fc214905250c1494101e4ec0493301a4ac0386f0261ac0986902e19c038630261840b84f0161340984b0221240b847016114098430221040483f01e0ec078370120cc0982b02e09c0b81f02604c0da6a01e9280d96a01e5280693a01a4d80792d0260840581d0220640581502204407d6f01f5b814d6d01f1b807b6f01edb807b6d00ed7c04b5b00ed4c07a6f04a9b407a6701e99403a5f04a95c04a3f01e8dc0796b01e5a407963f005840d95b00e54c0793b0124cc0692b01e1bc0586d01e1ac0786901e19c0586501e18c0886100e17c0985b02615c038530120fc0783b01e0dc048330260ac0982702607c09813 18 262143 7 127 11 2047 22 4194303
def cc_34_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xa606ca9124b130cb285423c8c5b460b2cf48e12400cf7527a823c819d028e5066d8a364114ec8a6024e891cd50dc143c641d020e8007008124c0900040101e0404160004 0x3a6a00949403656806cab00394a00d27401a4d803c9680982100b03a02206402c0a808811007ade0135b801eb6807c6f7fe8da01f19c03e32803c5f0078ae00edbc01db7003b6d0076be00ed7801dad804b590076a600ed4801da8804b4b009694012d1c03da3007a6f0254da01e99c03d32803a5f0074ba00e95c0952a812a4700947e0128dc03cb580796900f2c6ff858401cad80395301b2960124ec0249980692b00f0de0161b403c3580786900f0ce01619403c318088610070be00e16c01c2b80385301309602611c0241f80483d0090760120dc03c1a80483301305602609c04c0f8098130176dc012d88025b080ba6d6b44ca0365a405cb080586d00b0ca05359c03eb33fc4660098bc00edbc025b3803b630076b600ed64025a4803a6f73a4ce05297c0a52e814a576b84aad649140251f804a3701b2d600e58c0a4ada981590292a60525454c8a480493b00926601a4ac01c3780b86b0170ce00e18c05c2f80585d0290b602216405c2b8058550290a60221440642280483f0090760120dc0241981782b01704e02e07c0bc0980bb7c0376f001edd005db8003d6f7f4ace00f1bc02636804c670098ca00f18c0262d804c570256ce01ed980ddad81bb5a0376aed70d5801da7803b4e7384cc0129380251f00696b0072c601a56c024a580494300d27601a4e4034998069310070de05a1ac0643380386302d0b603215c0242780484b00908e01210c0641f80583d02d0760220e40641b80583502d0660220c40340f806813007ade03759c01e37804c670078c601316c0262b803b6f00d6ce01ad5c025a7804b4758c4d40129080351d01c96b00f2d407256d4c0ad01c9570392ac00e50c01ca100693b00d27401a4dc0349b00492d0070de9381ac0643380386302f0b603215c0242780484b00908e01210c0341d80683701903e0160740e40d80881901902e0160540e409808811007ade02f59c01e37804c6b0098ce00f18c0262d804c570076de046d9c08dab804b4f00968e03e9ac01d3180fa5b00949601290c0351d80396f0112d60225a802cb380c9660072c602256c044ad0059570192ac01253c024a700494d00929601251c02ca28049430092840224ec0449d00593701926c0164bc0649700892301124400e1bc01c3700886b00f0d402219c064330038630070c402216c0442d0088570190ac01213c01c2700484d00709801212c0242500484700908c01611401c218038420110760220e80441b80c83601105e0320b80441180882200903e0120780240e803d6f800ace00f1bc01e37004c6d0098ce01319401e31803c620098b60131680262bbbe4560096ceff4d98025b2804b5b0096b4012d5dfd9ab003b4f00769c00ed3401d37b9b2676b04ae01293c02523804a3f00947a0128ddfc91aad616b0072c6a5c56c024a5804943009276fe04e40249980493100d25600e1bd2683580c8670070c605e16c0642b80484f00909a01212c024239800450090860120fc0241e80483b7ee0720120dc02c1a80483300906206e0ac0641380c81f0e6026f8c9c00e4b2007944009cfc0139f4026b5007c7600f8e8fb119803e2b003b7e0076fa00edb8025b4803b620096c200ed7801dae803b5c00f68a01ed100953e807a750254da04a9940952e812a5502548a01e5e5f38b8bf51595262a2a5852404c3e80787900f0ea0261c402c2e80985900b0aa02614404c2480983d00f06a04b151aa932007c646aa4b8d3c9100deb5007b5d00f68ad54978034ac80695100b0ba02216402c2a8088515224c0a5496003cac006a3a01b2cc01e5180349d00693652225a0160740440c805815011022a449a1f30aa004d6b009ad4fad19803e2b003b6f0096d600ed8c01daf803b5d00f68a00e9bdcd133bf325f6a84bafc895df892ab4e24500947e01e8dc06cb58039637e02b6fbc565f70a9a9015152829201e4ec0249980692b0070de0261ac05c338038630170be01617404c2d8088590170ae01615404c298088510130920120fc03c1d8078370090660260ac05c1380b81f01302601edf005db7007b6d0176c402e9b5a813280d9690172c20261a404c30804e7a009cf20139e0026b7003d6d0078fcfb11b9f5a36003c5e0176fc01edf403dbe004b790176e4012dc4025b8003b6e0076da00ed78025ac803b520076a202e9f5a913abe926d5d04ca00e975cc92a80d9790172e20365a406cb080587d0130f20161d404c3880586d0170d201619405c3080a83d01506a02f9f00273c012e74017ce0d309d0026b7804d6d0258ded511b409633812c650078befa515c01db7803b6d0076be012d6c01da9804b4b00f68e01e999cc12b34b24600f46c01a5ac034b480696300d2c201a56c01ca980694b00d2760124cc0349481286f00b0da0261ac0443481286700b0ca02618c0443080385f0130b605a15c01c2980984b02d08e0120fc03c1d8078370090660260a40340f8068137c64d0f985500a6b43e647c009cfc0139f5f3abe807d750078fc00f1f401e37004c690078c4013185e922d007c5600d6fa01add4035b6806b6500f4f401e9e16a935007a4a0092d4a4c569f28ab00394a00d27401a4d803c9680987d00f0f201e1d404c3880984d00f08a02608402c0e80981900b02a026045491323e313c5242b00375a94922f007b5d00d4ba01a95406cb500585d0110b2016154044289f00450132780224b004c14005824 17 131071 7 127 11 2047 23 8388607
def cc_34_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa05d4c0a83473f849f414b48e315317038b8045a06270d110580cfc06020301018080c04000e000100007e833c461b55ac2315459a40c4ef625eb21de306f000f50000f 0xf1ba0fa2f00bb6e0096c4012d8405d36c1526501b2d202e58405c3680b86500f6e8dd49d001ebf003d6e0178fc0131f405e3e004c750098e40131c40263800bb760096ea01edd005db3004b6583c6c8012d55fe1aa004b4e00969a02e9f60a13a804a3d83a46a0365e405cb880d93900926202e1f405c3c80b8750170e20120f405c1c8058350090620535f005dbe007b6c0176c00139f1b9132004e7e009cfa0139f00a6bf00bd7d029af906d1f9f5a3e003c6e0078bc02edf805dbe80bb6e00f6da01edb0025b480bb620096c202ed820d13eaf02750174db04c99406cbc80d97101b2d202e58402c3e80b87900b0ea02e1c405c368098690170ca02618401e2f00bb6f00f6da02edac025b480bb6700f6ca02ed8c025b0803b5f0176b602ed5c01da980ba660174ac01a5ac034b480696300d2c201a56c01ca980693b00d26602e1bc02c3680b86b0110d202e19c02c3280b8630110c200e17c05c2d80b8570070a602e0fc05c1d80b83701706601a07c03409804e7c82c6f001edd0025b041647c0098e001edd20a9b235a3546ea4680139f1a823e007b6c0096c0dc89f00aebf00bd7d02baf80431f80863e003c6e0078d800f17a0b9be804b795e06ea012dc405db6c143698266ca02ed8405d3f00ba6e0174d801a5e4034b880696900d2c20161f405c3c8058750170e202e1b405c3480b8650170c303c50005c2640e0400074d807a9900fd2a40c12881605002e09001e2f003b5f0176b602ed5c01da980ba5b82247f0408ee0691bc0a2330172b400e17c05c2d80b8570070a602e0fc05c1d80b83701706602e0bc05c1580b82701704602e04401eb7003c6f0178d602f19c01e31803b6f00d6ce01ad3c035a380ba6a01729e01253805ca580794a01728e01e51805ca180494200d27a01a4ec0349d00693700d26c02e4d60489a00b92d0070de02e1ac05c3380386301709e02e12c05c2380b84300d07601a0dc05c1080b81f00b03a02e06c0440c80b81700b02a02e04c04408803c6f0138d602719c01e31803b6f0176ce026d3c04da380ba6b0074c602692c04d21806a3b0072de0225ac044b50059670172cc01653c044a58059470112860224ec02c9b80592f01725c02248c0449100386f0070dc02213c0242700884b00f09402211c03c230088430090840220ec0441d00883702306c0220bc06c1700882301104402207c0440f00881d0078dc00f17805db7c2036d8386d6012da60c9b3bbf3650176c6012d8401dafc0035b7d46ae00ed4c05d37c1826d8244ced9499401d2fba725760847ebbc8dc06cb5a8d1690172c702058406cad8039534fc2769a04cc0349580b86f00b0da02e1acff03480b86700b0ca02e18e0383080385f0170b602e15c01c2980b83f37207602e0dc870198a302b01704e02e07c3a809803d6b007ad200f1b801e2f007b6700f6ca00ed6c01dad003b570076ac00ed4c03da280ba6f0174da02e99db1132803a5f0074ae0128fc03d1b80b96b01b2d202e58c05cb080395b0072a601e4ec0249980692b0150de0161b404c358088690150ce01619404c318088610070be00e16c01c2b80385300907e01e0ec03c1b80483301305602a09c0540f809813007ade00f5b801e37803c670218be0431740862bb624550076d600ed9c01db1807b5700f6aa012d2c03da3803a6e0074bcd8491803d1b00396b0072c601a56c034ac80695300d2a201a52c0349d8049330070de00e1ac01c338038630150be01617404c2d8088590150ae01615404c2980885101309602a11c0241f80783b00f06e0120cc04c1480681f00d02600f5bc01eb3803c6b0078ce00f18c0262d807c570076de00ed9c035ab804b4f00d68e00e98806d2d007a4a00d47400e58c01cb100d95b01b2b403655c06cab00794b00f29401a4ec0349d00693700d26c00e4b401c3780386b0070ce00e18c04c2d80a85700909e01e12c03c2380484300d07601a0dc04c1080a81f00b03a02606c0440c80a81700b02a02604c04408803d6f007ace00f1bc01e35803c670078c601316c03e2b803b6f0076ce02ed5c025a7807b470074d600e98c05d2d807a4b00948601a8ec01cb780396e0072d600e59c01cb18039620112b602256802cab80a95600929e01e52c03ca500594700f28c01250c0449d80593700b25e02248c01c3780386e0070d600e1a801c338038660070c600e1880442d80885a0110ae02a1580242780484e00f09601e12803c238078460090860121080441d80883a01106e02a0d80441780a82e01104602208801c0f80381e00703a00f5bc01eb7003d6d0078de00f19c01e2f803c5d0078af01515401db5803b6a0096d200ed9c01db3003b630076c200ed5c01dab3fd35500969601ed1c01d37803a6d0074cee7899401d2f803a5d0074af010955b0123804a3f00f46e00e5ac01cb180395b8062b200e54c01ca880d94b00f2760124cc0349580386f0070d600e19c01c3180385f0070ba00e16e0102c80385700b0aa00e14c01c2880984b01508e0120fc03c1d8078370090660260ac0541380a81f01302600f5f801eb700bc7e0098fa02f1f00263a804c720098e20131c001e37003c6d0098ca00f18805dbb004b7500f6e800ed98025b2804b557f86a800ed3801da680ba7d6bc4ea0128f5fd11a80d9790172e20364e40249880587d0130f20161d404c3880484d01508a0120f405c1c80583500906200f19803e2b003b5d00968a04a9740952a812a4501b2b203654406ca480585d0110b201615404428809849 17 131071 7 127 11 2047 23 8388607
def cc_34_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c1ee6c97d4256932622fd40178000 0xe9a803d2500396e0072d400e59801cb100394a00d27401a4d803c9680982100b03a02206402c0a808811007ad600f5a801db7803b6e0076d600ed8c01db1003b5f0076bc00ed7401d37803a6700f4be04a97403d2b807a5502548a0128fc03d1b80396b0072c601e56c03cac80795384c2a201e4ec0249980692b0070de00e1ac01c3380386300f0be01617403c2d80785900f0ae01615403c2980885100907e0260f403c1d80783700f06a0120cc04c1580982701303e02604c01db7803b6b0076ce00ed8c085af807b5d0216b6012d64085ab807b550216a6012d4401d37003a5e0072d600e58c034ad80695900d2a601a5440349d8069330070de00e1ac01c338038630150be0161740842d8088590150ae0161540842980885101507e6f00ec0541b91503300d03e01a04c01e37803c6b0078ce00f18c01db7803b6700d69e01ad1c01d31006a3a01b29e01253806ca580794a01b28e01e51806ca180494200d27601a4e80349b80693600725a00e1bc01c358038670070c602a13cdd82580a84722808601a0ec0341b80a81f00b03a03606c0440c80a81700b02a03604c04408803c6f0078d600f19c01e31803b6f0076ce026d3c04da3803a6b0074c602692c04d21806a3b0072de00e5b801cb38039630072c401653c044a580894a00b28e026518044a180893b00b26e0164bc044918038670070cc02213c0242700884b00f09402211c03c230088430090840220ec0441d00883701506c0220bc0541700882301104400e07c01c0f00381d0078cc00f15801db7803b6b0076ce00ed8c01daf803b5d0076b6012d6401dabc253550076a600ed4401d37803a670074be00e97401d2bc242556c848ac188fd7b11b80396b0072c600e56e118ac8039530072a2a685253f89da6913300d25600e1bc01c358038670070c600e17c01c2e80385b8440b200e15c02c2a8038530070a202a0fcdd01d80a83721e0662900ac0541380a81f0ec02600f5ac01eb4807b6700f6cc01ed94025ad80bb5a00f6ae01ed5801da9807a6f00f4da01e99c09532803a5f0174ae0128fc03d1b80796b01b2d201e58c03cb080b95b0072a601e4ec0249980692b00f0de0161b403c3580886900f0ce01619403c318078610070be02616c04c2b80385300907e01e0ec03c1b80483301305602609c04c0f809813 15 32767 6 63 11 2047 23 8388607
def cur_34 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_34_33 (Nat.sub p 1056)) (cc_34_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_34_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_34_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_34_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_34_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_34_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_34_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_34_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_34_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_34_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_34_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_34_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_34_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_34_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_34_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_34_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_34_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_34_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_34_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_34_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_34_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_34_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_34_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_34_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_34_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_34_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_34_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_34_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_34_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_34_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_34_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_34_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_34_0 p) (Nat.blt p 32)
def f_34 : Nat → Nat × Nat := unpackForestF 0x213151844d56112558445661105900317e03b6d83f17a0eb6483a8d603b6b8351fa0d27d80ed9e03a6d826df60ac7c82ad9209b69826d9603a678148fe0523b81c502070408148de059288160a2052338124d20396180e18400c578051560125580456601059002d7dfbd677fd1b5ff1617eed99fe4667eed59fd5677ee8d5fb9397ee0e400b5b7ea565edc6f7dc97df72577dc955f715b7dc565f71537b71b5f5c6e7d71b1edc577d315deda6d7cb5f5f347c7ca559ed9637c64f1ef15b7bc55def1567bc07def0177b6585ee0567b618400b577a8d59ea2357a84e5ea0397a80e1ea034002d4de916378b199e4a6f7929b5e4a677925ade4963792585e486b79218de2b6678a8d5e293978a0e400b4b784915e114976f5a9e016176f599dbb6a76ed99dba5d7771b9dd16676e545dc06676e14400b47757155d5b657671b5d5b5575d1d1d746475cdd1d7364756d2dd5b4775616400a5f7011b5c046770115dd3455700db5d1d75746d59c036b7411f5d0465700d9dc035d738d59ce234700d6dcc47d731155cc27c700d5dcb457700d55c6466719191c63767229b9c637471e9f1c636671a9b9c6364700d2dc3d7a712911c3d6a70eda9c03477095d5c20567001adc0067702159c006100295dbec646fa9918456f6f71998456a61159db336f6eb1f1bab546ea8d1b336b6e11f1b827c6e05c1b80706ccd9db636c6d8581b60606d51d1b50386ccd8db40546cc1adb30636115998446e6c3595b0d646c29918436f6b39e9ace766b2d99acb646b51a9ad4666b2d518436b6ae991a5d7d6aa959a5d7c6975a9a5d6669f1a9a7c6669e959a5c7c699169a64566969f184367688d99a2364688d51a22346880e1a2034610d8da1466610d759c67e6719d99c57e6775b19dd646771b19c3766731b99c234610d6d9867a66b5e19857e6675a1985766635e19847e610d5d972646571bd95c67656da9843456529118aa6b64edf18aa6762a97591a546469118aa5b6411f19037c62a95d8aa556389d18e26462a92d8d56862a91d8c25a62a8d58b04462a1ad8426661b9d986d7e61add98756461d1b18726461a1d98405b6169b1840576121998405100291d7c56f60add97c5676031b58146c60315d7c3665f0d597f4645f55bd7d5675f51b97d2665f09597c0390028fd6c56f5ead917847a5e35f1789705e21c1784765b159d765675db199763565b11a97446d5d31b1744575b1199733665b11697256a5b1159710645b35bd6cd675bf1b56c8665b55a96e1605b55996d46e5b21596c0410028dd5dc6b5aa9c95dc675a6989684745a24b56814857716d5dc575765596593d5964f15d94b5765196426258c5d16313c57650d61a5a5865595d81f5760655e25257e9895e07457a5015e05657604c0095b5711d15c14453916d4e45756ad154e1565651695935a53851957b6455e8d54f34b55a9754f347554d755534553c91d53b5654e9594f23f54516951d685465415145653c8dd4fb4e53e1194f02b5384d14e01900254d40d6e5311914c1485031ad4857e52a9694857c5205c9489555224b54817050319d40a6a5025a94096650252d409465105914413c50250d4313c50207d408195041914105650204c0094b4d95bd365674fa5593616a4f71b5361664f25993615a4ef5a9361564ea19136d6f4db59d3946d4da1993756a4dd5993746e4da159360190024ed351644b55bd2d5674c11bd3046d4c119d3045d4c7179304554c01ad300634b45992f46e4b95992e4664b45592d0190024cd284554a0d55282554a759529d644a6991282474a05652813b00217d272494791ad2624947916d1e367478d5d1e26b47896d2327647890d20a5d482915209514825251e05647e5051e0464780d91e02e00216d0f46d43cdb51b97146e1c10f35743c9b51a26c43c95d1857d4615f11847c43c91d1727045119d1415b45055d1415645052d1414743c58512c7d44a9c10f15b4435f1111554425c10f14b43e5990f13b00215d0e04440b16d0d06640ad5d0c02440a90d0b24540a1590a24740a13107c5a41ed690794141e4c502846416d2d05a474164cd02844410d590425640a0d90282e40a078008533ecd9cfb26b3ec5a9001613ec598fb06a3f89b4fe1613ec198fca4c3f2504fb0463ec0d8fb02e00212ce556a3e6524f7d703e05b0f81543de5c4e5367394d74f5d7a3d75a0e52673d31a8e525d3cd59cf3266394914f1e783c71b4e516b3bc9c0ef17c3be4d0ef1703a719ce996b3a65a8ed57c3a659ceb56e3ad1b8eb3553a6598e994b3a651ce515139b9e8e757039d5a0e747c39a5d8e513b396914e506a00211cdf46637cd98df35637c99cdf25737c8d4e114937c5ace014937c56cdf1390020fcddb653769a4c256f30959cc236f36f5f4c23673659e8d96763655f8d9376308d5cd726635c4b8d702e3089acd6036356910c226334d9f8d337a34c9e8d327630896cd20563085a8d01613429c0d015b308598c215a3315a8ce6783305accc96a332598cc151308558ca95632a158c206a322584c927032256cc2066308168c714930f5a8c667830e5acc496a312598c395130e1a8c20563080d8c202e0020ec8bc6a22f1688bb6a22ed98bf47a22e99cbe46a22e95cbbb6a2eed68bba662ee9588ba4d2ea4a4b725b2e64a4b724b2e31b0b79662de558b712322e930b52322d44f8b51322cad70b41742ca544b30742ca0488b96b2c44f8b11322bad70b01642ba544af0642ba0488b95b2969a8a5a5a2965aca596a2ad5f0ab26829659ca956e2a51b8a946c296598a595b296568a725829655ca645e2965588b94128e5b4a415428e5848e257286574a21642865448e2472824d88e15b2711b89f0422711b09c26d2709549c1592731b09c06223855c9b13623852c9925d2649149914923851c9526a2549989516a25b1b095166254568951562384ac8eb6a24f1b08eb6623ad689256823ad588ea6623a9588e96a23e5508e96623a4a48e12722e5008b86a2305048c14022e16800837220d9488269222974891342225448806414d5bc5356721a1905336f21619084d7d2121d85336720e1508067a20a1f0806762061908057e200dd88006614cd5c7f06c1f89987e02e14c9ac7d0361f09107c02414c98c78e7e1e2de878a7a1e61f078a761e20b85325b19d1bc76a551da5646746d19d19c6726f1d31546726d19c99c6725d1ca9b0672571c6978672551bd5f06f5681bd1f06f26419c91c6716b1b64d0671631ae5586b9351ae4d0671611aa4d06a27019c56c67d7c1a24d06797019e5906714b14c19864c6e1929b4651341925846056618e9546046e18b1f060267186998602451825506016b14c1585f3641695bc5a5671751b45d26e168d985ad6a16e5805ad6616b1b85a35614c0d8591681515bc5456715a5585713415a4b45416a1535b85496a1525985415a14c0b85301e0020cc44d6f11359c44b4e1415bc505671125284494613a1584486a1371b4448661321984485a12f5a8448561295bc4a567112128494681155bc4556711ed584546a1175b845b6a116d984545a1121180082b108da84235a108d284204a00209c3d4670f45983d1560f45183e8460fa1103d0620f41683d04a00207c3b8650ee1900156f00559c3a0440051ac3904400518c3807c0db1d83736a0da1100145b004908350550045b8341440045880115a004558320640c35bc30d670c25580114a0bd1682f36a0045180106f0b25582c8660b21580106a0a75f429d6d0a75942a47c0a6558010670731bc1cc6d07319c2756e0731742645e0731541cb6b072d8c1cb5b0895f02237c088dd022364072d2c1c84a082db81c8460771b41dc5d0771541d86e0761181c83a0720d80106606e1980105a0619e8186760615d818d680631901807600415c10d6b0435a81647c04359c14d6e0531b810d6604f16410c660475a811d660471981083a0420d80105603e19009d6f02759c099560311b40c45d0311540c0460261980a56a0295980a4660261580104a0231a001d6f00759c073560071a80556e014da80536600716801b6a00d1a803366006d680236a0061580104600204c0003f 11 11
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 fullMask g_34 ep_34 1063 bds_34 (dagTraceF fullMask rootStock 10 f_34) (cur_34 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_22 : treeBlockF 704 736 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_23 : treeBlockF 736 768 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_24 : treeBlockF 768 800 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_25 : treeBlockF 800 832 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_26 : treeBlockF 832 864 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_27 : treeBlockF 864 896 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_28 : treeBlockF 896 928 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_29 : treeBlockF 928 960 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_30 : treeBlockF 960 992 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_31 : treeBlockF 992 1024 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_32 : treeBlockF 1024 1056 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_33 : treeBlockF 1056 1063 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
theorem nj_34_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_34_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_34_1 h1 h2)
theorem nj_34_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_1 (fun _ h1 h2 => treeBlockF_at nb_34_2 h1 h2)
theorem nj_34_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_2 (fun _ h1 h2 => treeBlockF_at nb_34_3 h1 h2)
theorem nj_34_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_3 (fun _ h1 h2 => treeBlockF_at nb_34_4 h1 h2)
theorem nj_34_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_4 (fun _ h1 h2 => treeBlockF_at nb_34_5 h1 h2)
theorem nj_34_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_5 (fun _ h1 h2 => treeBlockF_at nb_34_6 h1 h2)
theorem nj_34_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_6 (fun _ h1 h2 => treeBlockF_at nb_34_7 h1 h2)
theorem nj_34_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_7 (fun _ h1 h2 => treeBlockF_at nb_34_8 h1 h2)
theorem nj_34_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_8 (fun _ h1 h2 => treeBlockF_at nb_34_9 h1 h2)
theorem nj_34_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_9 (fun _ h1 h2 => treeBlockF_at nb_34_10 h1 h2)
theorem nj_34_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_10 (fun _ h1 h2 => treeBlockF_at nb_34_11 h1 h2)
theorem nj_34_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_11 (fun _ h1 h2 => treeBlockF_at nb_34_12 h1 h2)
theorem nj_34_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_12 (fun _ h1 h2 => treeBlockF_at nb_34_13 h1 h2)
theorem nj_34_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_13 (fun _ h1 h2 => treeBlockF_at nb_34_14 h1 h2)
theorem nj_34_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_14 (fun _ h1 h2 => treeBlockF_at nb_34_15 h1 h2)
theorem nj_34_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_15 (fun _ h1 h2 => treeBlockF_at nb_34_16 h1 h2)
theorem nj_34_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_16 (fun _ h1 h2 => treeBlockF_at nb_34_17 h1 h2)
theorem nj_34_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_17 (fun _ h1 h2 => treeBlockF_at nb_34_18 h1 h2)
theorem nj_34_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_18 (fun _ h1 h2 => treeBlockF_at nb_34_19 h1 h2)
theorem nj_34_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_19 (fun _ h1 h2 => treeBlockF_at nb_34_20 h1 h2)
theorem nj_34_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_20 (fun _ h1 h2 => treeBlockF_at nb_34_21 h1 h2)
theorem nj_34_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_21 (fun _ h1 h2 => treeBlockF_at nb_34_22 h1 h2)
theorem nj_34_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_22 (fun _ h1 h2 => treeBlockF_at nb_34_23 h1 h2)
theorem nj_34_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_23 (fun _ h1 h2 => treeBlockF_at nb_34_24 h1 h2)
theorem nj_34_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_24 (fun _ h1 h2 => treeBlockF_at nb_34_25 h1 h2)
theorem nj_34_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_25 (fun _ h1 h2 => treeBlockF_at nb_34_26 h1 h2)
theorem nj_34_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_26 (fun _ h1 h2 => treeBlockF_at nb_34_27 h1 h2)
theorem nj_34_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_27 (fun _ h1 h2 => treeBlockF_at nb_34_28 h1 h2)
theorem nj_34_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_28 (fun _ h1 h2 => treeBlockF_at nb_34_29 h1 h2)
theorem nj_34_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_29 (fun _ h1 h2 => treeBlockF_at nb_34_30 h1 h2)
theorem nj_34_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_30 (fun _ h1 h2 => treeBlockF_at nb_34_31 h1 h2)
theorem nj_34_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_31 (fun _ h1 h2 => treeBlockF_at nb_34_32 h1 h2)
theorem nj_34_33 : ∀ i, 0 ≤ i → i < 1063 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_32 (fun _ h1 h2 => treeBlockF_at nb_34_33 h1 h2)
theorem nc_34 : ∀ i, 0 ≤ i → i < 1063 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 1063 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := nj_34_33
theorem lb_34 : LowerBin fullMask rootStock g_34 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def wg : List Gate := [⟨GateOp.and, [0, 4]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.and, [4, 3]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.or, [9, 10]⟩, ⟨GateOp.and, [0, 3]⟩, ⟨GateOp.and, [1, 12]⟩, ⟨GateOp.or, [7, 2]⟩, ⟨GateOp.and, [13, 14]⟩, ⟨GateOp.or, [15, 11]⟩, ⟨GateOp.and, [8, 16]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4007717088 * 2 ^ 32 + 4003495936) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4007717088 * 2 ^ 32 + 4003495936)) (12 - 1) := by
  rw [show canon fullMask (4007717088 * 2 ^ 32 + 4003495936) = g_34 by decide]
  exact lb_34

end PEqualNP.Outside.L_meta_88097

theorem PEqualNP.Outside.L_meta_88097 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007717088 * 2 ^ 32 + 4003495936) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007717088 * 2 ^ 32 + 4003495936) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_88097.table2_from_lowerBin (4007717088 * 2 ^ 32 + 4003495936) 12 PEqualNP.Outside.L_meta_88097.root_lb PEqualNP.Outside.L_meta_88097.wg 17 rfl PEqualNP.Outside.L_meta_88097.wfits PEqualNP.Outside.L_meta_88097.weval
