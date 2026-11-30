import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88253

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

def m_1 : Nat := 0xc0c00000c0c0000
def s_1 : List Nat := [0x404000004040000, 0xc0000000c0000, 0xc0c0000]
def g_1 : Nat := 0x40000040c0000
def ep_1 : Nat := 0x408000000000000000000000004000000080000000000000000000000000000000000000004000004000000
theorem epk_1 : ep_1 = edgePack 0xc0c00000c0c0000 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xc0c00000c0c0000 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xaa000000aa
def s_2 : List Nat := [0x2200000022, 0xa0000000a, 0xaa]
def g_2 : Nat := 0x20000002a
def ep_2 : Nat := 0x2800000000000000000000000000000000000000020000000800000002000000200000000000000000
theorem epk_2 : ep_2 = edgePack 0xaa000000aa g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xaa000000aa &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xaa000000aa0000
def s_3 : List Nat := [0x22000000220000, 0xa0000000a0000, 0xaa0000]
def g_3 : Nat := 0x20000002a0000
def ep_3 : Nat := 0x28000000000000000000000000000000000000000200000008000000020000002000000000000000000000
theorem epk_3 : ep_3 = edgePack 0xaa000000aa0000 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xaa000000aa0000 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0x4444444400000000
def s_4 : List Nat := [0x404040400000000, 0x44004400000000, 0x444400000000]
def g_4 : Nat := 0x4044400000000
def ep_4 : Nat := 0x440000000000004004000000000000404000000000000000000000000000000000000000000
theorem epk_4 : ep_4 = edgePack 0x4444444400000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0x4444444400000000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xf0f000000000000
def s_5 : List Nat := [0x505000000000000, 0x303000000000000, 0xf000000000000]
def g_5 : Nat := 0x107000000000000
def ep_5 : Nat := 0x6000000000000000000000000000001020000000000000104000000000000
theorem epk_5 : ep_5 = edgePack 0xf0f000000000000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xf0f000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_7 : Nat := 0x4444444444444444
def s_7 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_7 : Nat := 0x4044404044444
def ep_7 : Nat := 0x400400000000440000040400004004000000000000404000404000000000000000000000000000000000000
theorem epk_7 : ep_7 = edgePack 0x4444444444444444 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_4, s_4, 4, g_4)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_4
theorem sub_7 : ∀ b ∈ bds_7, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_7 : Nat → List (Nat × Nat) := fun _ => []
def f_7 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 0 bds_7 (dagTraceF m_7 s_7 4 f_7) (cur_7 0) s_7 4 = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_7 g_7 ep_7 bds_7 0 (dagTraceF m_7 s_7 4 f_7) cur_7 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_7 : LowerBin m_7 s_7 g_7 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xc0c0c0c0c0c0c0c
def s_8 : List Nat := [0x404040404040404, 0xc000c000c000c, 0xc0c00000c0c, 0xc0c0c0c]
def g_8 : Nat := 0x40404040c040c
def ep_8 : Nat := 0x408000800000400000000000004000000080008000000000000000000000000000000000004040404000400
theorem epk_8 : ep_8 = edgePack 0xc0c0c0c0c0c0c0c g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_8 : ∀ b ∈ bds_8, 0xc0c0c0c0c0c0c0c &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := fun _ => []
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
def cur_9 : Nat → List (Nat × Nat) := fun _ => []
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
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xaaaa0000aaaa
def s_11 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_11 : Nat := 0x20000002a
def ep_11 : Nat := 0x280000000000000000000000020000002a000000020000000800000002000000200000000000000000
theorem epk_11 : ep_11 = edgePack 0xaaaa0000aaaa g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_11 : ∀ b ∈ bds_11, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := fun _ => []
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xaaaa0000aaaa0000
def s_12 : List Nat := [0x2222000022220000, 0xa0a00000a0a0000, 0xaa000000aa0000, 0xaaaa0000]
def g_12 : Nat := 0x20000002a0000
def ep_12 : Nat := 0x280000000000000000000000020000002a0000000200000008000000020000002000000000000000000000
theorem epk_12 : ep_12 = edgePack 0xaaaa0000aaaa0000 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_12 : ∀ b ∈ bds_12, 0xaaaa0000aaaa0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := fun _ => []
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xcccc0000cccc
def s_13 : List Nat := [0x444400004444, 0xc0c00000c0c, 0xcc000000cc, 0xcccc]
def g_13 : Nat := 0x4440000444c
def ep_13 : Nat := 0x400800000000000000000000004000000008000004000000000800000000000000000000044400004440
theorem epk_13 : ep_13 = edgePack 0xcccc0000cccc g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_13 : KnownBin bds_13 := by intro b hb; simp [bds_13] at hb
theorem sub_13 : ∀ b ∈ bds_13, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp [bds_13] at hb
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_13] at hb
def cc_13_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_13_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_13_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_13 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_13_2 (Nat.sub p 64)) (cc_13_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_13_0 p) (Nat.blt p 32)
def f_13 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 64 bds_13 (dagTraceF m_13 s_13 5 f_13) (cur_13 0) s_13 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_0 : treeBlockF 0 32 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 64 (dagTraceF m_13 s_13 5 f_13) cur_13) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_13_1 : treeBlockF 32 64 (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 64 (dagTraceF m_13 s_13 5 f_13) cur_13) = true := by decide +kernel
theorem nj_13_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 64 (dagTraceF m_13 s_13 5 f_13) cur_13) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_13_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_13_1 h1 h2)
theorem nc_13 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_13 g_13 ep_13 bds_13 64 (dagTraceF m_13 s_13 5 f_13) cur_13) i = true := nj_13_1
theorem lb_13 : LowerBin m_13 s_13 g_13 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xcccc0000cccc0000
def s_14 : List Nat := [0x4444000044440000, 0xc0c00000c0c0000, 0xcc000000cc0000, 0xcccc0000]
def g_14 : Nat := 0x40000040c0000
def ep_14 : Nat := 0x40800000000000000000000000400000008000000040000040c000000000000000000000004000004000000
theorem epk_14 : ep_14 = edgePack 0xcccc0000cccc0000 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_14 : ∀ b ∈ bds_14, 0xcccc0000cccc0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xf0f00000f0f0
def s_15 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_15 : Nat := 0x105000005070
def ep_15 : Nat := 0x402000000000000000000000004000000020000000000000000000001000000000200000105000005040
theorem epk_15 : ep_15 = edgePack 0xf0f00000f0f0 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_15 : KnownBin bds_15 := by intro b hb; simp [bds_15] at hb
theorem sub_15 : ∀ b ∈ bds_15, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp [bds_15] at hb
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_15] at hb
def cc_15_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_15_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_15_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_15 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_15_2 (Nat.sub p 64)) (cc_15_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_15_0 p) (Nat.blt p 32)
def f_15 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 64 bds_15 (dagTraceF m_15 s_15 5 f_15) (cur_15 0) s_15 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_0 : treeBlockF 0 32 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 64 (dagTraceF m_15 s_15 5 f_15) cur_15) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_15_1 : treeBlockF 32 64 (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 64 (dagTraceF m_15 s_15 5 f_15) cur_15) = true := by decide +kernel
theorem nj_15_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 64 (dagTraceF m_15 s_15 5 f_15) cur_15) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_15_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_15_1 h1 h2)
theorem nc_15 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_15 g_15 ep_15 bds_15 64 (dagTraceF m_15 s_15 5 f_15) cur_15) i = true := nj_15_1
theorem lb_15 : LowerBin m_15 s_15 g_15 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xf0f00000f0f0000
def s_16 : List Nat := [0x505000005050000, 0x303000003030000, 0xf0000000f0000, 0xf0f0000]
def g_16 : Nat := 0x1070000050f0000
def ep_16 : Nat := 0x4080000000000000000000000060000000a0000000000000000000001020000000000000104000005000000
theorem epk_16 : ep_16 = edgePack 0xf0f00000f0f0000 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_5, s_5, 4, g_5)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_5
theorem sub_16 : ∀ b ∈ bds_16, 0xf0f00000f0f0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xff000000ff
def s_17 : List Nat := [0x5500000055, 0x3300000033, 0xf0000000f, 0xff]
def g_17 : Nat := 0x570000007f
def ep_17 : Nat := 0x2800000000000000000000000000000000000000020000000800000002000000200000005400000040
theorem epk_17 : ep_17 = edgePack 0xff000000ff g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_17 : ∀ b ∈ bds_17, 0xff000000ff &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xff000000ff0000
def s_18 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_18 : Nat := 0x170000003f0000
def ep_18 : Nat := 0x2800000000000000000000000000000000000000060000000c000000120000003000000014000000000000
theorem epk_18 : ep_18 = edgePack 0xff000000ff0000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_6, s_6, 4, g_6)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
  · exact lb_6
theorem sub_18 : ∀ b ∈ bds_18, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0x5555555500000000
def s_19 : List Nat := [0x1111111100000000, 0x505050500000000, 0x55005500000000, 0x555500000000]
def g_19 : Nat := 0x1115155500000000
def ep_19 : Nat := 0x440000000000004004000000000000404000000000011101000000000000000000000000000
theorem epk_19 : ep_19 = edgePack 0x5555555500000000 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_19 : ∀ b ∈ bds_19, 0x5555555500000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := fun _ => []
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xcccccccc00000000
def s_20 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_20 : Nat := 0x4044400000000
def ep_20 : Nat := 0x440000000000004004000000000000404000000000000000000000000000004044400000000
theorem epk_20 : ep_20 = edgePack 0xcccccccc00000000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_20 : ∀ b ∈ bds_20, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xf0f0f0f00000000
def s_21 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_21 : Nat := 0x107050700000000
def ep_21 : Nat := 0x400000000000006000200000000000000000000000001020002000000000104050400000000
theorem epk_21 : ep_21 = edgePack 0xf0f0f0f00000000 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_21 : ∀ b ∈ bds_21, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := fun _ => []
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xff00ff00000000
def s_22 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_22 : Nat := 0x17005700000000
def ep_22 : Nat := 0x40000000000000000000000000000600020000000000120002000000000014005400000000
theorem epk_22 : ep_22 = edgePack 0xff00ff00000000 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_22 : ∀ b ∈ bds_22, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xffff00000000
def s_23 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_23 : Nat := 0x155700000000
def ep_23 : Nat := 0x4200000000000004020000000000001002000000000000155400000000
theorem epk_23 : ep_23 = edgePack 0xffff00000000 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_23 : KnownBin bds_23 := by intro b hb; simp [bds_23] at hb
theorem sub_23 : ∀ b ∈ bds_23, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_23] at hb
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_23] at hb
def cc_23_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_23_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_23_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_23 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_23_2 (Nat.sub p 64)) (cc_23_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_23_0 p) (Nat.blt p 32)
def f_23 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 64 bds_23 (dagTraceF m_23 s_23 5 f_23) (cur_23 0) s_23 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_0 : treeBlockF 0 32 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 64 (dagTraceF m_23 s_23 5 f_23) cur_23) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_23_1 : treeBlockF 32 64 (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 64 (dagTraceF m_23 s_23 5 f_23) cur_23) = true := by decide +kernel
theorem nj_23_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 64 (dagTraceF m_23 s_23 5 f_23) cur_23) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_23_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_23_1 h1 h2)
theorem nc_23 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_23 g_23 ep_23 bds_23 64 (dagTraceF m_23 s_23 5 f_23) cur_23) i = true := nj_23_1
theorem lb_23 : LowerBin m_23 s_23 g_23 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xffff000000000000
def s_24 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_24 : Nat := 0x1117000000000000
def ep_24 : Nat := 0x6000000000000000600000000000011120000000000001114000000000000
theorem epk_24 : ep_24 = edgePack 0xffff000000000000 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5), (m_6, s_6, 4, g_6)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_5
  · exact lb_6
theorem sub_24 : ∀ b ∈ bds_24, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := fun _ => []
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 4 f_24) (cur_24 0) s_24 4 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 4 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0x5555555555555555
def s_25 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_25 : Nat := 0x1115155515155555
def ep_25 : Nat := 0x400400000000440000040400004004000000000000404000404000011101000101000000000000000000000
theorem epk_25 : ep_25 = edgePack 0x5555555555555555 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 5, g_7), (m_9, s_9, 5, g_9), (m_19, s_19, 5, g_19)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_7
  · exact lb_9
  · exact lb_19
theorem sub_25 : ∀ b ∈ bds_25, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := fun _ => []
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 5 f_25) (cur_25 0) s_25 5 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 5 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xcccccccccccccccc
def s_26 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_26 : Nat := 0x40444040c444c
def ep_26 : Nat := 0x40840080000044000004040000400400008000800040400040c000800000000000000000004044404004440
theorem epk_26 : ep_26 = edgePack 0xcccccccccccccccc g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 6, g_13), (m_8, s_8, 5, g_8), (m_10, s_10, 5, g_10), (m_7, s_7, 5, g_7), (m_0, s_0, 4, g_0), (m_20, s_20, 5, g_20), (m_14, s_14, 5, g_14), (m_4, s_4, 4, g_4), (m_1, s_1, 4, g_1)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_13
  · exact lb_8
  · exact lb_10
  · exact lb_7
  · exact lb_0
  · exact lb_20
  · exact lb_14
  · exact lb_4
  · exact lb_1
theorem sub_26 : ∀ b ∈ bds_26, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_26_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9301260240341d9838107020e041c07e94ec459cf32456480c805862b0815920b2016402c415880b0053c927804d869a052e199722a2223c40310001 0xe528039460744f81713201213804842012d3c04b4b012d1c04b4301293c04a4e01292c04a4701290c04a420c48fc3023b0b08dc272330125380494b01250c049420944ec2113307c4ac1e12300e1181603e0700b803a4a00e9180494e0125081a1390644c41812905c4840484e01210804b5e00ed6803b56012d4804a5e0125780495201a4e40693101217804852016124058410160e4058310160941602401317c04c5b01315c04c53012d7804a5e01296c04a530129483724b0cc90c0495f0125780495b01255c049530125480594f01652c0594701650c0593506c4d00592f01648c0485e00e1581504e01a0b80581e034570049580125500695002c4d00a034024510069380484d0058380440d00385001b17806c5d022d2408b410349340f24501a548069500165080693a01e1740785500e1240883e01e0c80581100e9200a024034d7803b5a00ed580c352022d3808b4202c9780925202292808a4601a8f806a3d01a5480694a0221380884201c0b40502501a8e00714401a4e00692001a900051340160c008c5f01f16c07c5702314c1335f01ed6c07b57040d4c08b4f022d2c08b47022d0c06a5201a9280695f0385780695b00e5680695700e5580695301a5480694f0225380694b01a51c0694301a5080693f01a4ec0693a01a4dc0813601a4cc0592d01e17c0585b01e15c0585302213c0884e01612c0884701610c088420180fc0583b0100dc0583301608407b5e00ed6803b5601ed4808b4e022d0807a5a01e95808a4e02290805a3e0168f406952022138058420160a40582101f17c07c5b01f15c07c5301ed7c07b5b01ed5c07b53022d3c08b4b022d1c08b4301a9480595f01656c0595701654c0594f0225380594b01651c059430165080593f0164ec059370164cc0592d01617c0785e01616c0385a01615c0385601614c0585201613c0884e01612c0584701610c058420160fc0583b0160e8058370080d8058330160b64d34f928d2e443478ecd0e3a24f8dc92e2d24786890dfd23f7e48edf42377c08cde914e79c52de2143750509ba13b66c4cd9612b65048d8504f5f412d660474dc10d0703f40c0ecf20373a00ccd802f3140ac3902705008c0301f00404c0001f 15 32767 6 63 11 2047 22 4194303
def cc_26_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xe607303981cc0b6c21e90027433809b04d805462a01404904441200900058a2c016009084801440a004042001000608108080001 0x7c5e07c5207b5e07b5207a5a07a563e24e3d24205a3e05a3d0795e0795206939069310385a038563c04e0584d3b03e0583d05829058210581d05815c045f04c5b04c57bb453ba35fb835e04b5b03b5a04b5703b56b7353b3352b234fab34ea834ba53479f3439434204a5f07a5a04a5707a569024f8924e862478324205a3f05a3e05a3d7e15e0495b77153621525c14b571435613b0693955133069315312b0785f0485b0485a0485704856058534f04f4304e0584b3f047058433a0420582b05829058211b0200401f0581326034251440683c380242213422134362442114405928351240682c34024320341a04c180242b2402a23004c582f450292302e1402d04c2b3402a13029344281281904c1702c26014232402413c2213420014 13 8191 6 63 11 2047 20 1048575
def cc_26_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8618607687607417216c35e75645225014844614604413863803423403403403403403403403403210b40a00a00a0005 0xb0618514035246014cbe289784d1281805818ba028900c1181803b58b26a088082da2806a40b42981a522c0a206940420601a900289a1f030a80281a920f018069300d480165002c0c54014a2689448c291a84234ca0488161402c14058200b24914142292803b5a076ac16d382da6ce25e9a4a53092659208795a0f2ad2853a48a14813a8e26c164b82c96c605e880a41a0a43410c235c8268100971e02e05820 12 4095 5 31 11 2047 19 524287
def cc_26_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8a6307103880c015d0ee0340ca004a1a3871c06c8b601a04d00680340178ab815812b05580a42500a4112008820308100002000 0x4c5e04a5e03a5a03a5604a528223e802320395a039567f13e049320592e0492d0385a038564603e0783205819048110481004840039287b3400393005a3006920058300693003c687d46006a4806a407c14c069487a14406940791340483005818780146f350763486e34004a50078500482005b4c03a4c048306b34e04b427324e6e24203a3d07a350493d661354504e078420583904831048300382a048260781a640167135c03b546f45003a586e250069286d124058386b2500583803a5803b5868340058306625005a300692005830643500683004c597545104b5e03b5a04b5903b5803b5604b5274351723507034e6c34203a5a03a566a24e04a4205a3e04a3d6913d0693967135069310492d651250385a038564404e078420582904821048200781a6301606928 13 8191 6 63 11 2047 20 1048575
def cc_26_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xb80b80b80b04ae1a83a42a40a40a027377017006e16456215e25e05e05e05c1335320320266241240050040040021001 0x9d34403a446f1509c0440694005a346e150069285134492044962500692c9e45e9b4529334d883459a25e03a5a03a56992524224e9824d05a3a05a368015e6c152611495b1419712a069290692895126069215204d410459204492240933504234c05b400584891044058286b1500583805a3c03b5a03b568f25e8e2528d2498c24105a3905a317f15e6a15206929069210485a048564a04e3e0428b03a05839058388a036058314235c05b50883408525c8705c058500583804c5e04c5204b5e04b5203a568524e8423e0495e0495206939069310485a048564904e3d042058298114405828 12 4095 5 31 11 2047 20 1048575
def cc_26_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa10a7449b0a34e861e1416e5d90a610d8015f04ea53514d013400cc13300c81320090e23048811b1c64217083c80e043800d042440804008 0x3b400693003b409d24005a300583003b409c24003b68b63609b350b034cbf348be3449934004a50bd244751600785005848bc0440482004b68b536003b5407a5405a3c04854048200693804c5eb545db9349b034103a5a03a5607a4604a458f23e04a320495e0495206949069410385a0385604846048454e03e07832058290482104820b546c04c6407b6405b4c03a4c05a347416004864048300382804b500785004830048307315004c59b645104b5d03b5a03b5604b558e34e04b4204a5eb525db424e9924203a3d04a3a04a3607a3505a340495e04959049527d1517215006929069210785d0385a03856048554d04e078420583904831048300382a038290482603821aa35898350502449104431020711505123c9224cb135e03b5a03b56b0352a934e9834daf236ae2358215e701520693906931ad036ac035a324406928aa45c8d35ca924c05a344c05c3003005828a43502f020a23402e02004d68a75604235ca13404025ca61508705c2c0202b0302a030a4450a324ca214029030280209845ca14548c35c05a38a01284b05c2703005820 14 16383 6 63 11 2047 20 1048575
def cc_26_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc02f00b812e00b802d04967a580901a4008b162c08b02185850614080160007c11ec16b41ac06b0155643483370b042c00a042800124001 0xde344dd25c4224c3c024db35cac25cda24c0584004c5f04c5b04c5704c5304b56e634e04a5e03a56e524e0495e0495b0495304952e214bdf143069290485f0485e0485b048570485304852dc04f0584bd90470584305839c60250601f0581305948d7144c905c4204c0584085034d515c05950ae05c05850c804c05928d31240683c05828d20240683cd02440682c05828cf0240582005928cd1240683c0682c05a3c03b5a03b5605b4e05b4d07a5e07a520795e079520785e05852cb036058353c026058250681e0581207c5e07c5207b5e03b5a03b5607b5205b4e05b4d07a5e07a52c924dc82454223dae2350795e07952069390693105849058410582d0582504b5e03b5a03b5604b524234ea934204a568524e05a3e0495e0495206939069310485a048563c04e058420582907c5f04c5b04c5707c5304b5f07b5e04b5707b52d634fd434707a5e04a5b07a5307a52d124bce243cc23b0595f0495b0495a0495704956059530594fca14e0594b0594705943059420593d05937059350592f059230585f0785e0485b0385a048570385605853058520584fc704e0584b05847058430584205837c6036058350582f0682e05823058220692805840c4358c33549e340c225404a4005858c1054078400482076150 14 16383 6 63 11 2047 20 1048575
def cc_26_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xee03b80eb0f946e503940e503940e407510d403386b46ad00ad1eb40a5224d29206480804982024f090018302100800200050c1400404004 0x78b0f724c7e89800f5a1feac0f635c7f12e0160a1f8048f70247d1af00ed68076acf93527c12f3d8949e82bc089520349c81a4c411252089212101eab00d5b605a4002503e2f00ed680f6a4f413d03c1e816084078b5014528012f81e96c0f4aefb2537a926bcc5780f2b608953044a901a504112560892303c2f81616c0f0ae05853768268160c5b205e0582b1f81381608c1103e0581302ca43c45107c2684204c02c203b00d01105808a381e8a20164e1de268eb04402c1c2a40d01105807b5e01dad00ed580f6a405b4d2111eab88d40f2bc079520349c81a4c40f0bc0585202c208160a87804c0881e02c090160e00f6bc03b5a01dab01ed488469ca934203d2d01e959d849ceb24202d1f0168f40f2bc079520349c81a4c40b0520582103da581ed0c0f49e07a4b03d2381e90c1147e08a33034a781e5380d29606947034a181a5080d27e069330349781a4ac0d24e0692302c2781612c0b08e0584302c1f8160cc0b05e0582b02c1381608c0b03e0581b03e2f01f16c0f8a607c5203daf81ed6c0f6ae07b53781a7bb8d0c0f4bc07a5b03d2981e9481148608a3b0451981657c0f2bc0595b02cab81654c0b2a40594f02ca68165140b27e0593b02c9d0164dc7426c0593302c978224b80b2460592202c2f81e1780b0b60385a02c2b80e1580b0a60585202c27bb41380b09a0583f02c1d8160e80b06eea03602c198160bc0d05c0582d748160160940b0460582201dad00ed58094bce7236024af0125480d2520485e024290160e40b062850250262f013148096bc03b5a01dab012d48092bc049520349c81a4c4090bc048526e826b681148407aac0350351c390511c6268068280349c3844d00b030e0014 14 16383 6 63 11 2047 21 2097151
def cc_26_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x87010d061a0430186010c01f493e807c82f901e82bd00729ee5019ac33015d24ba01720ae405c80b0253e89a372e9649506aa061d0a8603480018000 0x76911c0248fa2f00f168078ad1e45202da4816d063a4bd1b252579271089363447d19232898af4445480d292069416f0169400962e499163446e92e108930112511502403e2f01e978074b403a5603d290168f80b47a8212d8989281e1780f0a40583902c1881e0688c02c07c590462881ed78076b403b5603da9016d380b69a7023d8891a8225341128a0893d0349c8224d40d2620785e03c290161240b0820782a2201301a0780d02405a3c02e2f0171740f69407b468792e80e968074ac07a5501d2500e9180b47c05a3d270a681e5140f0bc078520342481a1040947003a4a01d230168f80b47b0b139850988124a40f09c0784201dad00ed580b69c05b4d03caf01e5480f0bc0585d8681b0160d40b05a0582a86013016096120480681e02c0901f16e6c8a73535f991af01ed6c076b407b5701dab4c0d4e586a405b4f02da7016d36564be07a5b03d2bc9c94e4c49f252439191faac8f642477202378c11ac508ce242bc0795b044a9c40548112860893b0349c8224cc0d2620892b0449181e17e1c0bc0585b03c2b81614e100a40584902c21816105b805e0582b6501513c09c8604c058230440f8220780b02608812025a10125380929604943024a101213c09096048470242181607c0b02607b5e01dad00ed580f6a407a5e03d2d01e9580f4a40795e03ca901a4e40d26208929044908160e40b0620582d02c148160940b04207a4f03d2581e91c0f4860794e03ca581e50c0f2840892b0449181613c0b0960584702c218160bc0b0560582702c1181607c0b02607c5203daf81ed6c0f6ae07b5303d2f01e96c0f4a607a520451d8228cc0b2be0595b02cab81654c0b29a0593f02c9d8164dc0b2660592f02c9181e178070ad0603c8281b4100d00d05c0581e01da001a4c00706007a597f928be48f60446a0795e03cac81e548112a2089500349c81a4c40f0ba0785502c2081e0f4070720783501c18813161f28a0f824c 15 32767 6 63 11 2047 21 2097151
def cc_26_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xcf019a0b3406680cb0596028d430435614a01940027813d247a00dc31b8037006e00a471088210042008008d06140c1a1c3400484080208100020000 0x160627c028038189d80a01ed3c0769603b4703da181e93c0749603a4703d21d248fe90477442379f91981e538072960794303ca14f44ee782673a12b9c89181613c070960384a01c2380e1180b0860583f8481f0160ec0b06e0583302c190120bc0905c0382b02c1381608c0b0440581f02c0981f17c078b603c5703e29812d7c076b603b57025a9d8cd3c096975f347025a181e978074b607a5303d2957092eb44875723b0251981657c0b2ba0395b01cad00e55c072ac0595502ca7c205380b2960594702ca18165080927e0493e02c9d8164dc092660493202c9781648c0b0be0785e02c2e81613eaa09c0584b02c2381610c0b0840483f02c1ed480f00b0760583a02c1bd2c0d80b06b38034024198160bc0d05c0582302c1100e07c0703c0381d9a23600f1900b8b803b4c02da400ed100f6800896002c1c4c40d00f6d12f36001daa016d321e0d80585001c2001f17a5e8ba07b599a1a8816d240b6831f24d9992281e5780f2a406949034a081e1740f0aa0384901c208160e40b0632f46c03e320171700f6b803b4c9881a01ed7a5e6ba07b4e03da6ac08f65c46a0795e03ca901a4e40d2620584902c20cb40d80f06b1f35c025ac012d51606a11d2342702e0161400f0511c2348d9a24a8932524880783802c144a00900b690423408d1220160e2480684a0248c9a21089300b488089282481a0160a22a0485235c911242bc9124806917234911a62b891090068058285791e4588c00b0b047024 15 32767 7 127 11 2047 21 2097151
def cc_26_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xf60fb03a0fd00dc36d07681987cc05642b0158084a4105f06f027803715a844e226011087063411808c0030c1800c00408200004 0x9f01a0164a2bc2495404c9e82201a0f00b0515d024a98264f01100d05805828ad8120160827606805928ac8925301100d05805828ac0120160800f8bc07c5203daf01ed480b69c05b4da891ed588d40f2bc079520349c81a4c40b0920584101c1c80e0c40969e03b4b01da3812d0c0929c0394b024a181250aa8277531330242780e12c0708e0484302c1f8160ec0b06e0583302c0f81604c070714e34402d1a01a4a00b0714a03401e2c0169029c4614504c02c200160627602804b5e025a9544d3aa068404a5e01d2d00e958094a54f24e025255349180948405a3e0251e812578092a40693903498d304a4092420385a01c2b4301380b084038390241900e0c4070600482d024160160a40b04a048210241000e0e2940690b04c02c14012092864814223001e2c51d1428246146140a282600e1028668142130a09a25004a21409805820 13 8191 6 63 11 2047 21 2097151
def cc_26_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xb42694408a147b1e7b007b007a02672656224b1638263800380038003800350634023400330233003300330031832c8a08c80801080004080400038103800007 0x769e03b4b01da380ed0c0749e03a4b01d2380e90c0947e04a3b0251b8128cc072960394701ca181a4fc0d27606937034998124bc09256049270249180e13c070960384701c218160fc0b0760583702c198120bc09056048270241181607c0b0360581301e2f80f16c078ae03c5301daf80ed6c076ae03b53025a7812d2c0968e04b4301d2f00e96c074a603a52c1925e0090c0947604a3301caf80e5780b2ba0395701caa80e54c072a40594f02ca581651c0b2860493f0249d8124e80926e04936024998164bc0b2460385701c2b00e1540709f7f04e01c2580e11c070860384201c1f80e0ec07074038370241b00e0cc0705e0682e01c16df80b00704a0382301c1100e07c0b03c0381d01d2780e92c0748e03a4301ca700e52c07286039420249581248c0709e0384b01c2380e10c0905e0482b0241381208c0f03e0581301e2f00f168078ac03c5201dad00ed580769c03b4d025268129240948a04a410251e8128d4072bc03952b98a4db85040d2720693101c2f00e1480f09a0584903c228161040f07a07835024150120980b0317901401da780ed2c0768e03b4301d2780e92c0748e03a430251f8128ec0946e04a3301ca700e52c0728603942bd09dde04cc092560492301c2780e138070960384701c2180e1080f07e0583b03c1b8160cc0905e0482b0241501209c0904c0482303c0f81604c0769e03b4b01da380ed0c0749e03a4b01d2380e90c0947e04a3b0251b8128cc0729c0394b01ca180e5080927604933b9095db448c0709e0384b01c2380e10c0907e0483b0241b8120cc0f05e0582b03c1381608c0f03e0581301da780ed2c0768e03b4301ca700e52c0728603942b889ddb04cc0709e0384e01c2580e11c070860384203c1f8160ec0f06e0583303c0f81604c0769e03b4b01da380ed0c0749e03a4b01d2380e90c0947e04a3b0251b8128cc072960394701ca181a4fc0d27606937034998124bc09256049270249180e13c070960384701c2181e0fc0b0760783702c198120bc09056048270241181a07c0d02e05813b9a305c8db2e26c006a60b80b600e5900b0316a01402c0c5a4052d46a169250034285b9182da6d96c360035305ac5b0072d003964034b0016062d002803c5f01e2f00f174076be03b5ebe1ae00ed6c076b203b5701da980ed4af66a37735001da780ed2c0768e03b4301d2f80e978094bb7625c01d2d80e95c074aa03a5301d295d49400749e03a4b01d2380e90c0947e04a3b0251b8128cc072bc0395b01cac80e54c072a406951ba0a800e538072960394301ca15bc4eece2660492b0249180e17c070bc0785d01c2780e138070960384901c2180e1080b0820783f02c1d81e0dc0b0660482f024158120a80904e048260241181e07c0b0274a02402ca4594510092795104c02c245901100b0814f034a281200f5a2c4ac16115c02ca85801700b0a14d034 16 65535 7 127 11 2047 21 2097151
def cc_26_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x91052106247ba697480da3db4032124e589030fa99f403e027420e801d0038087000e001ac535806710ce01981300c21fc42007830e821d002c38016 0xcf89a01a0500d02806a52c50af00e568072ad9e152ce89d1604db040b56805604427022109c007c350320340f01a074118b608c53dc9afedcd6f646afae353045a7822d0c0d4a40695fd48af01a56c072b40695701cab01a54c0d2a40693f0349d81a4e80d26fa013603499e2417f000b767057ad02982213c11086df03f6701d95c0dc660660681f0340e81a06c0b03206817ce00a81a04c0b02204c5e0362e822d241168204a5d0252a8228f80946404952034a801a4eb1009a05849cd0228161041169c08b420352901a92b102bc0395a01cab6605481129c08942c382f56414811094088466681d1500d80d03c0681d0462f81316c098ae08c53025af812d5c1169e08b4e045a3822d080d4a406a4a034afe64578092b60395a024ab80e5580d2a606952034a78225380d29606947034a181a50b0c0be0485b0242bd5c14c1109e0884b0442382210d98076530370340f81a0740d036058190340be5c0540d02605811045a7012948092bc0395a01cab0125481129c089420242d0121581109c088420262f81316c098ae04c53045a7012948092bc03956044a701217c090b6048570242982213c1109608847044218160672a02a03a48c99ae01ed600f6a8b03504792e0160e3240680482c03e2c6411431e09805840035286345700f2a805818c600a6285700d2b007954034a800e123102b80695803caa01a5400b0318701402e2f8171780b8ba07b5f01dad80ed5c0f6a607b4f03da581ed240f68e07b43961a081297c074b603a570252981e93d7049a04a4b03d2381e914094879123f0251de388dc094660795e01cad81e54c0f2a40794b034a481e50c0d2838b13bc4899e184ac092460385b01c2d016164070ae0385602c298161440708e0384601c2281e0fe1c07c0583b03c1b8160cc0f0640482f024170160ac0f04e048230241101e07c0b0260683c01c146100900d05805928c109201a0f00d05803828c081200e080078b403c5601dad00ed580769c03b4d025248129040947a04a3501caf00e5480d2720693101c2f00e1480b0920584102c1c8160c40905404826 15 32767 6 63 11 2047 21 2097151
def cc_26_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xbcdbc0bc0a6b7f47647606e46c16c06c06a15895805805805045004c24c04a132c3203202c32a12a02a0243221011000 0x710d78076b403b56e19a970897b804a406952df81e8160e4be06a05831720169780940d4a58d15e01cad00e55b7a2a5bc13a2f89b63017abc0a4d303a2e81b74cd7fa26b7cc357e41a981a9480d475c515e01cab6f84db160bf8305bb782bd7014dc407ed103b2e01b8dc0cc0d05a05819dd80aea0570092b004954034a801a8e34a28806938dc09a6904d346269b6460035306d45b0072d003964034b06884d3680d9b30600349c6c44d360071af034d682e0161435649806c5e0362e822d64116a3a824dd612281a5480d2a18a04d02c24ea81140b08206a3402c1469c0900d251a43500352868c1400d469a835e01dad00ed5b4c6a5a525ad112b0229381148406a3e0351e81a54b4207a058392c01a8160c5a005236021 12 4095 5 31 11 2047 21 2097151
def cc_26_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xb20ec41ae0e2658901cd673017955e0119820987041c006821a006801a00680141850014004c10e143410c0404b010004001000400004000 0x3c50025280128c00f6b803c5003c2801e0c00769e03b4e01da682293c0949204a4302520f7c8fc09477de2370251982253c1129a08945034a18224dc0d2660492f0349582249c092460884f03c2481e10c0f083dd03f03c1df700dc0f0660482f03c159d409c090460681f03c0d82205c0d02604c5904628812d78076b403b56025a9012978094a40894d044a28224f40d272089350349881a4a4092427003d02c1cf680d40b0620482d35012813164118a203b56045a7022d08094bc04a52025250229180d47c04a3d034a50225180d25204921ec01e8160e4ce06a05831024169940940f8b208c5101d2d00e9581149c08a42eb11d19c8d80d2940894602c970164b40f0bc0785203c250221180f074630360341701a0b40d03c05819034090160441169e03b4bf09a480ed1fc0687db3410252780e92c0748e04a43ec91f8128ec1146e04a330449f81a4ec1126e069330249781a4afae24e0492303c2780e12c0708e078438801f81e0ec1106e078330241781e0acc404e048230340f81e06faa02e0681303528710570092a9c21340351c7484d3a08c006a60e78b600e5939c0d9cd060e081a01a8e380289cb134e501c7240d0076a003b40e2126f1c9140d2a406950034a101a4ab1a09a05849e30228161040d03bc1024 14 16383 6 63 11 2047 21 2097151
def cc_26_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x86067aae77cb744e71ca6d526cc26891688064905f555b8f5694530e4c5b4a4846504640430d430041863b5931e625b12580211221001c920f360720005b0001 0x16521ff1443241704204c3b00d00882c01316e19453860d7e1535e012d6c03b5a012d5c03b5684cd4e0f35201297e0d25e01295e072527b05780495b02254dd915202250c0893b01a4e40893301a4c40892b0224a40892164417c0485b01215d6305349813cf00438180fcab03d8100ec0583980c0de010357f80cc058313980b4d602b24009c8902502207c08813012d080494e01252c049430125080484f01212c0484701210c0581f01604c04a5e00e96803a560129480495e0125480692901a4840485e012168048560121480881e0220480494f01252c0494701250c0484e01212c048430121080881b02204c04c5201297803a560125780495b01254c0495201a4a40485f01216c0485701214c058297f00a1fb0257e80900881f02204c03b4001a4c004a5d01295404a3d0128d40495e012564049520225440895001a4e406931012165620516400f4058397e00d4058317d917803c5a00f15990452108934ae2457ac5780895201a5240694163c179610523540a8870260220780881200f169f745201297c04a577cc935ea15e01256c08953022548069410224ad8e05f01216c0485757c14df504d016104d402b21809c0881f02204c04b5e00ed6803b56012d4804a5e0125780495201a4e4069310224a44203d0160e4ac0350160c485025012d2c04b4301253c0494e01252c0494701250c0494201a4fc0693301213c0484b01211c048430220fc0883301a07c0681b01a05c0681301297803a5a00e95804a52108938a92420125780495201a4a40692101216804856454138ef04201317804c5b01314c04c52012d7804a5e00e959f324e0125780495b01254c0495202250c0893901a4a5f212801217c0485b01215c0485349413cee04320c0d4058297c40940881f02204c03c5e00ed7803a5a0124d4049210160e40783501e08403c5e02317003b5a00ed5803a3e00e8f4049390124c40492d0124940783901e0c40782d0160a40782501608404c5e01297803a5a00e95804a52012578049522080b4058297b4094058210120747f01501317803b5a012d480493d7ac0f4058317a0d39ef24f00e92c03a477b890c0494f00e52c0394701250dec12f0124adea12701248c0784f00e12c0384701e10d1202f01e0acf302701e08c0481f01e06c7e01701204c03b4f00ed2c03b4900ed1c03b43022d0403a4f00e92c03a4700e90c04a3f0128ec04a370128cc0693f01a4ec0693701a4cc0492f0124ac0492701248c0384f00e12c0384700e10c0783f01e0ec0783701e0cc0482f0120ac0482701208c0681f01a06c0681701a04c03c5f00f16c03c5900f15c03c5302314403b5f00ed6c03b5700ed4c04b4f012d2c04b47012d0c03a5200e53c0894e00e52c0394700e50c0394200e4fc0393b00e4e8039370124d80393300e4b5e812c00e17c0385b00e15c0385301e13c0784b01e11c078430120fc0483b0120dc0483300e07c0381d00e06c0581900e05c0781500e04c03811022d3808b4201297804a5201292808a4601a8f804a3d0125480694a0124c8039307980f4058391e80d4058310120b47902501a94806a4a00e5680894e022509e413a1e84d80692100e4800785e01e1480784a0221180783a1e00d80582101a0780681d02317c03c5b02316403c5702314c08c51012d7c03b5b00ed5c04b53022d3c04b4b022d1c04b4300e96806a4a01a90806a3a0128c80694f0225380694b01a51c0694301a5080493f01a4ec0693a01a4dde51360124cc0392d01e17c0385b00e15c0785302213c0784b02211c078430120fc0783b1dc0dc0483301a0b40682101a07c0681d01a06c0581901a05de301501a04c0581100ed3c08b4e00ed3404a4f01290c03a3f00e8ec03a3700e8cc0894f01a50c0393700e4d8089350124bc0492b01249c0492301e13c0784300e0fc0383b00e0dc038330120bc0482b01209c0482301a07c0781b01e05c0681300f16803c5900f16003c5600ed3803b4d01297403a5900e95404a5101292404a410128f404a350225340894501a4c40785d00e1640385501e1440784901e1040783d0160e4078350160c404b5c 16 65535 6 63 11 2047 22 4194303
def cc_26_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xa6252869411d770f3519988cc06602c39600a6553029814c08ae4501ac0d406433201900a903eb1a28c8454822411000c0040001 0x824d32202440164e21f0180280d004b4f00ed2c03b47012d0c03a468208f80494f00e52c0394701250e2713f8984ee231378784cc079290121380384b01210c048427240edaf03387406e1c01301317c03c5b00f15c04c5300ed5a0734e01297a2b24e0125780395b01254c0495272052dae14301a4a40485f00e16c0385701214d2704f01e12cfb04701e10c078390160a62a0288a00961b02404007c0781385d1b003c6400ed3004b408508d008960012da21236000ed520e26c01317a1245d012d661735101297404a550125780495201a5240694164c13405849858114058418491b004c64012d7003b4c8508d004b5e848d7404b4e012d36112360128d40495e0125480693901a4c4b003d0160e6100350160c404b4a012d1a0e25d00e96803a5601295403a4a00e9180495e0125480494901a5048f04d0121140582901608407a380160e00583000e92803a468284e60913101e4a4059210121380484200ed6803b5601297a0c2360125780495201a4a4058390160c60b0258200909335c016d311a234814120ad0448000d20514c0165008b1342b011005b4c2b40f1ff0302280919335e00ed6803b56808d49ed15e7685480693901a4c59205e5941492404e3c4108ad03e1080f4d702a24409a0003c 13 8191 5 31 11 2047 22 4194303
def cc_26_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xf60dec03aabe778b46b584282bc95c8b1efa71f403e807c82db797af28da42bc47f88e00ecc13a8250818c82c1048408040e08085010002000010000 0xf14005b4c770580078504b40f00783000ed6803b5600ed3805b4900ed0807b4100ed023d23d2f88d40795e01e5480693901a4c40785e01e1493104e016124078420161052d03e01e0f40782a2f009803c5b00f16803c5600ed3c03b4e00ed3404a5f00e96c03a5701294e1924f01292404a430129064323f83c8f404a3b9088de402350128cdee15e00e56c0895902254de0152022545db15002250c0893b01a4e40893301a4c40892b01248c0785f00e16c0385701e14d3604f01e1240784301e1063f03f4b00f40783b0160e63e0378f00d4078330160c40482f01e0acbb02701208c0881f01e04c04b5f00ed6c03b57012d4c04b4f012d2c04b49012d1c04b4383cd0403a5a00e95c03a5600e91c03a4600e91404a3f8348f804a370128c80495e00e56c049530125480494b0125240494301a505d313b6e44cc0492b01217c0385b00e15c0485301213cb804d01212c0484901211c0484501210c058414ac0fc0783b4000dc078330120ac0782901209c0482104c07c0781300f16803c5600ed6803b5600e9780395e00e5480693901a4c40784901e1040783d0160e4078350160c40782500ed3c03b4b00ed1c03b4300e52c0394700e50c0693f01a4ec0693701a4cc0384f00e12c0384700e10c0783f01e0ec0783701e0cc0681f01a06c0681701a04c03c5f00f16c03c5700f14c03b5e00e95a3924e00e5780395b00e54c0395274452db714301a4a63812800e17c0385b00e15c0385301e13c0784b01e11c0784301e0d40582901e0940781f01e04c03a4f00e91c0394e00e52c0394300e5080492b00e13c0384b00e11c038430120ac0482701e07c0781300f17803c5a00f15803c5200ed3803b4d00e97803a5201293404a450128f404a3500e57803952740525b614101a4e40693101e1340784901e1140784101e0f40583901e0d4058310120b4078258cc4d003b4f00ed1c03b4300e93c03a4e00e91c03a420128fc04a3700e5380394b00e50c039428d04ee321330124ac0384f00e12c0384700e10c0783f01e0ec0783701e0cc0482d0120ac0482701e0940781f01e04c03b4f00ed2c03b4700ed0c03a4f00e91c04a3f0128dc0394700e50c0693f01a4ec0693701a4cc0492b01249c0384f00e12c0384700e10c0783f01e0ec0783701e0cc0482b01209c0681f01a06c0681701a04c03b4b00ed1c03b4301e93c07a4b01e91c07a4300e8fc03a3b00e8dc03a3301253c0494700e4fc039370124bc0492701e12c0784300e0f80383b00e0cc038327380adb402301206c03b4f00ed2c03b4700ed0c03a4f00e93803a4700e90804a3f0128dc0394e00e52c0394300e509cd13b6cc4cc0492b00e13c0384700e10c0583f0160ec058370160cc0482d0120ac048270160940581f01604c03b5f00ed7a3635c00ed6c03b5900ed5c03b5300ed4a353518c4d4003b4f00ed2c03b4700ed0c03a5f00e97804a5d00e93c03a4e00e90804a3f0128dc0395e00e56c0395900e54c0395201a5463015000e5380394b00e50c039427304edb21330124ac0385f00e1780785d8bc1700385b00e1640385700e1540385300e148058518b81400384f00e12c0384700e10c0783f01e0ec0783701e0cc0482d0120ac0482701e0940781f01e04c04c5e01314804b5e012d480495e0125480693901a4c52a03d0160e62c0350160c404b4f00ed2c03b47012d0c0494e00e52c04943012509ca13b6c04cc0484f00e12c0384701210c0583f0160ec058370160cc0581f01604c069283f411003b5682cd3804a5e00e96803a560129492a24e8a490805a390125780495201a4a4069210121780385a00e158048524a01380784a3f0118078420160e407838044078078124708d20a34c01e4d2221408844c003c58895140f724c8804c224040888d0221030 15 32767 6 63 11 2047 22 4194303
def cc_26_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x146026c84d8092250871ee8b65e516e8e510659b172c28435448f87c50d0a1a000ca0006 0x1317804c5201297804a520125780495201a524069410224a4049219441340584930c114058410120b4c202501f17803c5a00f15807c52016d0a4f24d30c9140795e01e5480694901a5040785e01e1480583101e0a8c10260220780781293117803b5a01297c03a5b00e95c04a5394091404a317bc5780395b02254c0895201a5240892b01248c0785f00e16c0385701e14c05849938114078310120bc0782b30009c0482302207c0781300f16803b4d01290404a3d0128d40395e00e564039520225440895001a4e40693101e1040783d0160e4078350160c403b4b00ed0c03a4f00e92c03a4700e90c04a3f0128cc0394700e50c0693f01a4cc0492f0124ac0492701248c0384f00e12c0384700e10c0783f01e0cc0482f0120ac0482701208c0681f01a06c0681701a04c03c5e00f14c03c5200ed3e4c34e00ed3403a5f00e96c03a5700e94c04a4f01290c03a3f00e8f403a3b00e8dc04a3500e8cc0395e00e56c0395900e54c03952022545e115002250c0393b00e4e80693992c4e00393600e4cc039310124ac0492300e17c0385b00e15c0385301e13c0784300e0fc0383d00e0ec0583900e0dc0783500e0cc038310120bc0482b01209c0482301e07c0781300ed3c03b4b00ed1c03b4301252c0494300e4f80393b00e4cc0393201213c0484b01211c0484300e0fc0383b00e0dc0383301e07c0781300ed080394e00e52c0394300e5080384f00e12c0384700e10c0781f01e04c03a4f00e92c03a4700e90c0394b00e51c039430124bc0492b01249c0492300e13c0384b00e11c038430120bc0482b01209c0482301a07c0681b01a05c0681300ed3c03b4b00ed1c03b4301253c0494b01251c0494300e4fc0393b00e4dc0393301e12c0784300e0f80383b00e0cc0383201206c0481300ed0803a4f00e92c03a4700e90c0394e00e52c0394300e5080492b01248c0384f00e12c0384700e10c0482f0120ac0482701208c0581f01604c03c5d00ed0804a5d9249724825000e93c03a4b00e91c03a4301a5464715000e5380394b00e50c039420124ac0492301e1764605c0161464505000e13c0384b00e11c038430120bc0482b01209c0482301e07c0781385cdb004b5c0129221124477c58003c500129421123c0128c1de16000ed3803b42012d0403b4001297804a5285093804a428448f804a3d0125780495201a4e4069319040f4058392f80d4058310120b4bd0254d0db007b5c016d31dd16001e1212d044 15 32767 6 63 11 2047 22 4194303
def cur_26 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_26_18 (Nat.sub p 576)) (cc_26_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_26_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_26_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_26_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_26_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_26_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_26_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_26_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_26_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_26_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_26_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_26_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_26_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_26_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_26_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_26_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_26_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_26_0 p) (Nat.blt p 32)
def f_26 : Nat → Nat × Nat := unpackForestF 0x25109b2724593d26c9c1140169f25b4e92c9c002d2e454b922a50914a848a172450a000b478f11fc788de4107b1e2358f01fc780de3d47b1e035005a180293e3849d1c12800525c5cd722e6a31913b8cc9a4644ce2e6a1171508b82e45c1400148f1603586d274360a2294850d8258709fc384ee248a1120408709bc42d02210610fa4487c0c4384ce1c0370e01386c1200290dfe8a6ff35f859a8c2c115fe6bd0a2347f9a9c20d761046d080357f9a941c975fe4bd0423682012c124e609263040247f9293fc0fe05298ff03b7f81bc04d49fe06b0003c7fca23fc0cc0147efd0287e812bf409001476fc0357d6293ed179f509a00a377c5273e24a1f104a00a337a927bd490ded04af512f7ac1ebd449c0129cf412c004a5bcc0f5e326cf213a78c0a80250dd5692eab437711fbb88dddc07eee037755a0bb40d5d547eec03d75493bac8e9d502e009426edafba44d1bb6b6e6c60734b639a1b1cd0c0ddb577249a3920e1c9068ddb5371922b8c115bb2bcdfb5e6fda937e979c1048dfa526fc1eb764d9bc2a4de13a6ec0a8024ed9c6bedc134671adb67181b32d8d986c6cc30338d5daf268d78386bc1a338d4dad0b8d52456ad263541159c2bcd0b5e69c12342d49a14b4d1b5068c28342959a107ace13667c9a33a5499d274ce01500499b34115972bccc15265c0a8024ad9502a00923649ae3240d18647ec7c5063c2630c8dd8c2b8c60146189db1457186266c395c61c0a30c4ac0109ec20245f925b0249181048bf2435f8272fc0b001096b3b5c59da8af04ed79028bc13359da82ce971674a0b39505c2302e0db1706c0b816c59c9dad1181686d8b43605a0b62d2d41694a0b401459c9980211d64288b20444e1a7ac1581602b8b005c4e1a3aba4915d0489c24b56c1227090d58248ac0244e11daac8d53809ca993b54c99a700f14c69ca63425312729c8c14c48ca61294e01b2940d13947e9ca3b5162828a501450989ca37509a02844c140688a01284e519a7c051392769c9334ec0a2724ad392469c03400421a1114d086be99b514cd22a10d7931068843534b5aea5a8d52d06c843524212fa50931284889402442129a1093d08486920344211fa44d3108476842374662f233149194bc8e024465292328f9194648423545d2622ad11150488423344c92a105791146a8415243d2ea101790906c848264289ca144c509048840520041fa080f10406c820340041da048d4f38a479a5f3f2b01f8970fd2607e0243cd299ecd78f66a47b25e3dc121ec948f349a7a13d3ccaf0020dcf128874b4f3bc9a1d2d0ce909c75a4e3ad211d20d8e90580083339d1b1b2d38d949c7194438c9a1b252ce026870014364a19bad10dd4b86c84f369ae1b4930d908e0082f35ca218cd3cd52b863347348921a4090c649667a4433c1218c90ccd2486323b32c1b18c538c849a642453182718c0d80105660b58305aa182950c10a81d45f2f1a4178d10bc4885e0440ea29874d7cb96921d35e0e9a9969144b44ba5a24e0e9a9074d3cac6bc563522b11b1588d4ac06c560350e9a7153170a94981d34b29ab014c5403a68e5145028926144500a08a8501280e9a192b1789c6884e0442562912a978954a44aa4d2549512c9409524c1d342245a8124900910881d24f2292f1149488a492452412281d1140d83a49c43b4021c2e07491c8449c4223e0e9210fe8f8812883fa321fc9f074578788c03c14c1eda00f0510782683c0140e8a98ecd20638a231b511cd270c6d40716b831b4e1b6280da9406d24831b421ad280c69386327a3434018c9a8cc9406324a3235018c0b0745485d8a02e94c174a20ba4d05d0281d14b162280b0530596a02c1440e8a18744ec3a2662a0140e8958a0d4051460282440e827888978444a42224911120888538442842213a1109b088178454a0220520e827080d70406802025c0e8238769383b4841d84e0ec1f0741080104e1c02405525868910342481a024055218640d01c47e0e23b0b62805a5002d0980e2370a9a00544c028688141280711984c0501c2761113c08d200444d01c266100140709583848c1d27c0e02e0549a02e4e4172620b92905c9082c0901509c00823011af8224d0110680235303d22808578096bc04b520252f014090094a40213601ca20080fc05268020370040f8040d8010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 594 bds_26 (dagTraceF m_26 s_26 8 f_26) (cur_26 0) s_26 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_0 : treeBlockF 0 32 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_1 : treeBlockF 32 64 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_2 : treeBlockF 64 96 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_3 : treeBlockF 96 128 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_4 : treeBlockF 128 160 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_5 : treeBlockF 160 192 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_6 : treeBlockF 192 224 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_7 : treeBlockF 224 256 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_8 : treeBlockF 256 288 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_9 : treeBlockF 288 320 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_10 : treeBlockF 320 352 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_11 : treeBlockF 352 384 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_12 : treeBlockF 384 416 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_13 : treeBlockF 416 448 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_14 : treeBlockF 448 480 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_15 : treeBlockF 480 512 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_16 : treeBlockF 512 544 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_17 : treeBlockF 544 576 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_26_18 : treeBlockF 576 594 (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) = true := by decide +kernel
theorem nj_26_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_26_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_26_1 h1 h2)
theorem nj_26_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_1 (fun _ h1 h2 => treeBlockF_at nb_26_2 h1 h2)
theorem nj_26_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_2 (fun _ h1 h2 => treeBlockF_at nb_26_3 h1 h2)
theorem nj_26_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_3 (fun _ h1 h2 => treeBlockF_at nb_26_4 h1 h2)
theorem nj_26_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_4 (fun _ h1 h2 => treeBlockF_at nb_26_5 h1 h2)
theorem nj_26_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_5 (fun _ h1 h2 => treeBlockF_at nb_26_6 h1 h2)
theorem nj_26_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_6 (fun _ h1 h2 => treeBlockF_at nb_26_7 h1 h2)
theorem nj_26_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_7 (fun _ h1 h2 => treeBlockF_at nb_26_8 h1 h2)
theorem nj_26_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_8 (fun _ h1 h2 => treeBlockF_at nb_26_9 h1 h2)
theorem nj_26_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_9 (fun _ h1 h2 => treeBlockF_at nb_26_10 h1 h2)
theorem nj_26_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_10 (fun _ h1 h2 => treeBlockF_at nb_26_11 h1 h2)
theorem nj_26_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_11 (fun _ h1 h2 => treeBlockF_at nb_26_12 h1 h2)
theorem nj_26_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_12 (fun _ h1 h2 => treeBlockF_at nb_26_13 h1 h2)
theorem nj_26_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_13 (fun _ h1 h2 => treeBlockF_at nb_26_14 h1 h2)
theorem nj_26_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_14 (fun _ h1 h2 => treeBlockF_at nb_26_15 h1 h2)
theorem nj_26_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_15 (fun _ h1 h2 => treeBlockF_at nb_26_16 h1 h2)
theorem nj_26_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_16 (fun _ h1 h2 => treeBlockF_at nb_26_17 h1 h2)
theorem nj_26_18 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := block_join nj_26_17 (fun _ h1 h2 => treeBlockF_at nb_26_18 h1 h2)
theorem nc_26 : ∀ i, 0 ≤ i → i < 594 → (dagCheckNodeV4 m_26 g_26 ep_26 bds_26 594 (dagTraceF m_26 s_26 8 f_26) cur_26) i = true := nj_26_18
theorem lb_26 : LowerBin m_26 s_26 g_26 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xf0f0f0f0f0f0f0f
def s_27 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_27 : Nat := 0x1070507050f050f
def ep_27 : Nat := 0x4080008000004000000000000060002000a000a000000000000000001020002000000000104050405000500
theorem epk_27 : ep_27 = edgePack 0xf0f0f0f0f0f0f0f g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_16, s_16, 5, g_16), (m_21, s_21, 5, g_21)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_8
  · exact lb_16
  · exact lb_21
theorem sub_27 : ∀ b ∈ bds_27, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := fun _ => []
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 5 f_27) (cur_27 0) s_27 5 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 5 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xf0f0f0f0f0f0f0f0
def s_28 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_28 : Nat := 0x1010105010305070
def ep_28 : Nat := 0x20402000000040000040400000004000200020000000000000000010101000103000201010105010005040
theorem epk_28 : ep_28 = edgePack 0xf0f0f0f0f0f0f0f0 g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 6, g_15)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_15
theorem sub_28 : ∀ b ∈ bds_28, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := fun _ => []
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 6 f_28) (cur_28 0) s_28 6 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 6 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xff00ff00ff00ff
def s_29 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_29 : Nat := 0x170057003f007f
def ep_29 : Nat := 0x2800280000004000000040000000000000000000060002000c000800120002003000200014005400000040
theorem epk_29 : ep_29 = edgePack 0xff00ff00ff00ff g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 5, g_17), (m_22, s_22, 5, g_22), (m_2, s_2, 4, g_2), (m_18, s_18, 5, g_18)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_17
  · exact lb_22
  · exact lb_2
  · exact lb_18
theorem sub_29 : ∀ b ∈ bds_29, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x9991907b6a686160593c0e01 0x3a7074a19181d488098a910c122a343468cd1112a1d28204948fe51dba37146674e8e95001f 8 255 3 7 10 1023 15 32767
def f_29 : Nat → Nat × Nat := unpackForestF 0x63f18ee04c18dcb4458d0a5438d082418cc01f 4 10
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 11 bds_29 (dagTraceF m_29 s_29 6 f_29) (cur_29 0) s_29 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29 : treeBlockF 0 11 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 11 (dagTraceF m_29 s_29 6 f_29) cur_29) = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 11 (dagTraceF m_29 s_29 6 f_29) cur_29) i = true := fun _ h1 h2 => treeBlockF_at nb_29 h1 h2
theorem lb_29 : LowerBin m_29 s_29 g_29 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xff00ff00ff00ff00
def s_30 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_30 : Nat := 0x1100150015005500
def ep_30 : Nat := 0x400400000000400000040000000000000000000000004000400000011001000100000001100150015005500
theorem epk_30 : ep_30 = edgePack 0xff00ff00ff00ff00 g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 5, g_9), (m_10, s_10, 5, g_10), (m_0, s_0, 4, g_0)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_9
  · exact lb_10
  · exact lb_0
theorem sub_30 : ∀ b ∈ bds_30, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := fun _ => []
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 5 f_30) (cur_30 0) s_30 5 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 5 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xffff0000ffff
def s_31 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_31 : Nat := 0x15570000557f
def ep_31 : Nat := 0x40280000000000000000000000420000002a000004020000000800001002000000200000155400005540
theorem epk_31 : ep_31 = edgePack 0xffff0000ffff g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 6, g_13), (m_15, s_15, 6, g_15), (m_23, s_23, 6, g_23), (m_17, s_17, 5, g_17), (m_11, s_11, 5, g_11), (m_2, s_2, 4, g_2)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_13
  · exact lb_15
  · exact lb_23
  · exact lb_17
  · exact lb_11
  · exact lb_2
theorem sub_31 : ∀ b ∈ bds_31, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_31_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9902640960e5809602541950254095025409502540940650094020535d917405d0170153254c0530114e450114044051003638522014c001 0x1e1400741301303806894013244012d7804b52088d282134607c9581c24606c568191560604f80393d00e4d4171320584a41505a0501581204a0441180383504009405c5f27515c05b5f264d5c9534700e97c05a5b25096803a5724895805a5324492c03a472408ec03a3701657c0495e23856c8a15a22055c8415601654c0495220052c6a14a1a451c5f14616c4ec4213a1044dc361360161782304603c0d80382600e0580514800e9700425800e9500d2500249200623800e5700c15002c17005c5e024d1405a5a00e95803a450125780595a0165580495200e5140413a0204d80585600e0b805014016d780634601696803a5600e8d40495e016568059560125480414a00c518039350161580382e01717c05c57016d7c05b57028d1c03a5f00e97803a5b01696803a5700e95803a5301294803a4b01c92803a4700e91803a3b0088e803a3700e8d80395f00e56c0595a00e55c0395600e54c0394b00e51c0393b00e4dc0585600e0b80381ef34d3fb6347ec493f97247d088df3114fcb852f0f147b9850eb113bab04de5c12b95c49e4b04f87811d7903728409c0e01f00405c0001f 14 16383 6 63 11 2047 22 4194303
def cc_31_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4148280d009c3382704e06d8d81a0b40680d0171ae05c0b05602c0580b01602c0580a855005308008410001 0x4a507625812d7a01ad3f356096a4f8d29e9a33c2567447ce4569c0ab371294808cd417190a03104c4c050b8d41311a04c5e098a4d0d599926a12456046abc56968ab2c14e0729a0e51558a12a139520b4a01581c22a70354a054900981c262005c 11 2047 5 31 11 2047 19 524287
def cc_31_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc1706e0544a4338a704a2941282314608c100e00400746e81c0b80700d09a03405c6b81702a212208c10001 0x1da3474912f154ba4f2e0144c0d25a4409492c15c944d2b144aa4b28144a44d22814a051279340a052392c9652a51468e911da3488092284c880b2d346b296aba560957aa15aa65582552a2536714a9a51a614592511d135904ba312d4a11a1816744e01c44200d01c5c 11 2047 5 31 10 1023 18 262143
def cc_31_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8590301600c0170ae05c0ac7582a0d40a8140a80500947282504624a278cf01c1342680c0980300600c000c 0xe646812493e8ae72124f6269e84b3b8a24f134da029bc4b398a572146ca489bc8d360126d03cd8059fcd17f12d7c256092bde456bc0ab04952c828bd84f6709d75136e826bc44d380976e12d2406dac05b20a4038544e0880e17025a86512c098bda116b3a2b04c52cc6ad90d3b1926bd245c42b58455b009c91026 11 2047 5 31 11 2047 19 524287
def cc_31_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xf41e67e41e21e01d27ce2c83c80b2b9309206d36636036005465405405403ad3812a72a02a02a00cf0c00a10a0024001 0x3854a016c79168671649f160661449e06c340442002404934038549c16c541683f1649b1603c1349a06c1f034320441e03403844310341d02403a5c982509715c4e1583d154961507f1485a13821054300441c03404a5e05a5d8925504a527e24a622465923a3923603956039550492d0485e2f0461b036038260581603c5e05c5d03b5e03b5203a5e03a520395e9315d0494e049427c13a611365712a381260385e0484e2d0361902603816602542a0548101437244160445c01405a6c872648f13c0492c038240581405956871557914a8d1465413a8c1360592e8b12d0485e2904615036038260581603824892580496c87158059500386c0585c038148745e05c5d8635d673558525d3f2550395d05949059410585e0385c0484e2803614026038166524464254831448213c8101413034 12 4095 5 31 11 2047 20 1048575
def cc_31_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00ce0a7013809814c02601300960cb025812819404a024832407a63d01d84ec0701b801c00d826c03601b00cc34878288082001 0xb1124580922f8141766a0b62545b8202d010162080b834a5b1a32d49296648cb214a580a32900e55e062130295681089806552022ad244530942a04c156078a40285491a2a04e14c280a504c5201c311169848acc03565f92d2f495978472ba1565c8a72b84d024092ac0415501c8940a54e042a3019b9a2fdc115eda6be04b5eb59add98d6ac06af4c356a29a9812d4a886973f34a9e1a3cc0d1a504ad1c2468b0afc5456e1e2af09153818a5bf451df627e0393d7a89d9084e5e426e0393577899b7c4c5a4252c50565102303c0786a06804944 13 8191 6 63 11 2047 21 2097151
def cc_31_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc190720640c4388310620c4180700600766e81d03a0740e05c0380700d0990b206023c4608a10c418011001 0x75336d285204404ebc09d4b79a56eb46dc4b5b495b651f01e3d03c6bb08cb5cad6b156d5295a85180e9ae3056a308c2c0bb4c0b02750ca6a1669500e9e6385cd16bb84d54132f0264ed04920990b3d20e723acd46d9857b2ca364936150b3901440e1681c25c60336a512d09a59934c30a182942d8aa59234 11 2047 5 31 10 1023 19 524287
def cc_31_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x800de5b83165e4bc1692c15629592825040a800f89a53045c4b81702e04d098112220440880f21e03c07080e 0x8135c01f5801f5480b50803487fa5c01d3c731307f05c7e2542424c7d14801d446c9380c01c7c944789247c93c239301d920221307d24c232407c15401d447b9347b0147034c7a24c01d3c781307984c7893c23248782446c23801d4c0b82c74238548342c1447624475a342a9247502474344540447235c2a950281447734676a5e74a5273a4a732460255e7295a71956025527114a709467012e2312d53846 11 2047 4 15 10 1023 20 1048575
def cc_31_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa554237c608c110a20440790ca9903205e6bc17824b444881089f23a45249890320034c6802b02204000800 0x2bc1103c0592745a92a2b48cd5a444b5202568f91cb545263c283071392d094bb8485920ad1d04e5701a07007a346b80395c01dae46cd62326a803b508c12a00e4f1da261170542c92400e911b84700594c2a0a4016511ca280d71380d816054071b6270039240d00e4511b2266d803b6801db2448d82224d85713801c9a3684a2200d81901c01c9e3b04c0aa2600392c7589000e4f1d426003a4c749204385521a29804948860a2012502162690a01401ca63a08c20c2781301c831a200e9115608908454839aa00e931ce4810514c270a4410511c4280d51385502a048070a06885024c 11 2047 4 15 11 2047 21 2097151
def cc_31_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1b8341e80d01a0340680bcb706e05c0b81701d8ba0740e81d03816c2d80a8921202308600820c210401000 0x4d0d227c4b93d05c9d1ae4e4970072b9381509b82e012d40098bd3b45a9b22b01314a6a6ad3434e9592b4cc9380729a4e14901ca2cc850610272dd1296682b4c41384203c04b5001d1e4bcd764a6aa04a5e025274b8924094852d2419611d4ac8d9ae2b32a15101c9680e496520bccb0465d01b07c07970088b7034930a82d80d2484a0b30545901a2c4092422a0b0024 11 2047 5 31 11 2047 21 2097151
def cc_31_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x8828808807e57e07a27a07a07437407407406a56a06626606606223d33c03a13a03a03a03a02a82432212202011e100f 0x2b02b9551509d1ae568972ae2b954150a782e568942a62a05545cac12e55c942aa6b954350a992e00e5729c0b9212365f01b53c9429c0a15f45ea422ed78d7aba6bb5c35c9b1aad6cd4ab24bd20236ab0af00e574072b85415901caad4854aa22a350150a682f2f40da964b804c6ca52324b4d92924a94824ca38945184919e0c9344548f9aa2f0152744893a35c280a250d17a586ac04a5ea112d504958094a534245800a2b784e40725b4012901c92b884859c0ac2201e 12 4095 5 31 11 2047 21 2097151
def cc_31_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xd816b07581a81b28b789b80dc0681b401a00b475a02a0d0928404201c14d82585261930098048110508004002001000800010000 0x5fcd40b015400e5317c05c012d7804b4e614d2404b42610d058325e6089198115d2f45558013d3344d57e1250a41657d05100e0f4038355ec0a61b45f01317a1945b85116a0e4577e9159f3453013149ed35679c97de425778c93ddd24d76891d302457388d5c815f71c56dc11576ec54db914f00e535b314b1a8525b014700e515ad143684505961396344ad861275e8158a202608c0793a34c00e53177140012d71783585d8d5004b5050cd21752545d015124344012910c10445c8db1423684d8d91713604d4d112526448c910c20643001116c368012d816a3545bc9516e05452c9516c46c57d1912e364012930d00644e8d700395c15454168144488d196a25657c9554224a5a49180392d59c4a403925394484bf0465951b004b6c57cd614a3505909b16316c5885816106c 13 8191 6 63 11 2047 22 4194303
def cc_31_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc190720640c81903206407e6e0dc0342680b8d702e05825aca0940280484901200120000000000000000000 0x678d40098bc04c52d01a6c20d173e4b59d256ce12700e9340748b9b242cd0ad6645580728b8e13acc09b5ec1595406c2a02ecb80b6508c3242782601cca1a22980d32448803a34528122900d1ba6a99534401d2e64c943222b84e158c80aa63c5431c290a30341280e13c8d09e47003b5cc61ac00ed53166a18a348c492e00e573102a18703c 11 2047 5 31 11 2047 21 2097151
def cc_31_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x845009f13596a0bd9692c1580a8948a364608c0f29e03a2614b11512a0540a8114220440790f01c203800000 0x1c9e6a84c007299a914001ca66a0500074b9a7250e00ae0125637e2a804950df0a26f44d3780287035cdd11a6e0560072a99c1481600e6bc4d36c24865130db0a61bc500d8281b825c3712800e5536e289b5134da00a689173646b80394cd70a06c41735e2986e258d712a66c920072b82b02cca11c2b40d0fa289aa244d491a1e849350049a525c3d0a813c4d35868bab25ed392964c8eb1046c0495ed30ad690558092a58f13ad189b6884b8dc25aac036 11 2047 4 15 11 2047 21 2097151
def cc_31_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0307e084107c6f45e0ba2722e05b1360684d019132047e8c118212420840cc0fa1e030c600c018006c08001 0x4f134f122b012d7bc26b5e0356025a977c97a6646da014901c9ef784e40726b8f131c4892e001586603ddc35c9992676c17170048b7024ec0a82d80916a048b4024ea8a82cc093a64a0b00545781a0c80b3b28b5d7456eb1ad750d5ba44add123ec70a4f40504fe273ac131ca894df815b9e09cae0241800f730970072b803c5ce6a2c72d150078a1ca35401ca66ac503920a87e25801d2a67c9200b2b87915802caa698543342902f02c1480e678520072682e01ce323600f1a0078c9c5460e21b670c9b0f829003944ce89c7081b05a0387a140 11 2047 4 15 11 2047 21 2097151
def cc_31_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x9629609609226d36c06a16a06a06a06a05a85a05a05a05815803713603603033003002272201c30a9043040040021001 0x1d523530c099fd1507f01420d45e7dd1760c35e82c97a0a25d8249713625581c949d42358105780395d00e5707915900e556001527fc545fe1507ec178c20267e4d7004d6c7e1591f14647dcd71f62347d44e1f413461019003a4c012d7804b4e7c8d2404b427c4d05f025d75c955e223d4d48d59a1597bc5440393d00e4d5ee05e608118c00260d00793925c00e571eb150013171ec4587a915004c507a4d51df24c7a0151d32440128d0bb0247991b1e14684d9191e546075cd912b2447488d0bd0642e809133254744910b90244e497139244 12 4095 5 31 11 2047 22 4194303
def cc_31_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xca2c80c80b45b019c59039009008c164a6406406406406404484403c2342340340340205200200143140140140005000 0x928d7e4735d90cd5dfa355012d3e403478fc97e3c25d8e095d4c25501293e352478c48dc0595f00e5762f15b2285640595700e5562e1538ac5440494f01652c0594701250e2513b0164de1f12b01649c0485e0121397a036314098058168691a004c608611521d354870151f93548695b20d5647c919004b5c6141913925c00e5707a1508584d218356834d55d62457848f61723500e4f61513900e4d5a613131009804c6c835161f845084cdb21226c8445b21016083c1b20825080c5420615c8085420835c4e49720515c804541fd05c1e91720615c8145420335c8089720125000e571fc05c 12 4095 6 63 11 2047 22 4194303
def cc_31_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xa614c24d49092120613420840fcdf83f0786ce5982d64ec9c13818f2e2584a894126231c588a112220438807 0x23434d8f8d16372565649180394d8f452403945884506241296040d95325c8ed1b23a36c5649700596c8e45823606c8dc9723606c32c0917f0440120d0ca0248d11b2334684d919232460750d91202643341117e03432409005a6c22c980039648c05500486c0160508b2680169900396c0121b00582401205005a5a0169580395e89c52a2d1468844ea2c1360164b88b12d0121797d0463200d8038260160580481400e5117c03400ed70048140121422a46c8a45b0791688a0592271605ec1122601400e510c702400e970048140121422436c88c5b054168888592211603180d220014 11 2047 4 15 11 2047 22 4194303
def cc_31_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xcb02fcc9b926c08d3a3407f397625d0144c510114c4501140420d08042010413a1c6a0170c5c0170034a0d003400c041860600180030c003 0x26234698496a6025601257a5f15a88855804952978529901468801585c02e10c07805c5faa115c05b5ea88d1803a5f01696ea025a00e95e9c25601694e9a24b00e91c03a3501657c0495ea6056e9315aa4455e8c15601654c04952a2052e7314a9c451e6714600e4d40585f87c15d8d0473480d49002f00e09e6401f1080766301797405405c5e016d5804a5e01696805a5601294803a450165680395600e514039396281158c02d96c09404b5e016d6805b56012d498c34a964d1805a560165680395600e4a40585e61c1180383600e05805c5f01715c03b5f00ed7803b5b016d6803b5700ed5803b53012d4803b4b968d2803b4700ed1805a5600e8f80395f00e56c0595a00e55c0395600e54c0394b00e51c0392901617c0585761811c0383f9600f40383700e0d40381f00e05c04b5e012d3a5625d9409564f23500e5740595900e554059510164d40484601607a5435d940d5404a5e01293a4e23600e5740595900e55405951016494048460160780395c9445413705c4dcd1004c5c949162504540131424f3549389524d04c012d7c04b57012d3c04b4d012d1e5534501297c04a5701293c04a4d01291e532459308dc0495f01256c0495701254c0494f00e5340494b0165240494700e514049430125040593b0164dc0592b01649c048560121180581e830d900484c60c0d242356830d1a3424d9249140394d9205240394589c5062a13934409a0335c9191b20c35c9149b00596c9105824106c908d724106c6080d159264012130cc024 14 16383 6 63 11 2047 22 4194303
def cc_31_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0188f10620b87702d0da0b41682b1351680b8d702c1542a8140a80500a014010c2003843200300000000000 0x9b49127e2349e40927c1449ec4d0050149e40b27614a9d451a8725aa149580495ea0856a8115601254a6c145a004d67f12e9f44b58e0453540d44e01d9e806a780169dc0567401400ed52723449b052003a5c012d426d12c01317a7045a9bd15804c529b8d5a6c34e9ac56a6a1569a44e66804d640114d4025110092661540dc5126513c10c09003a4434c1104301c 11 2047 5 31 11 2047 22 4194303
def cc_31_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a19a07537406e36e062662062062062048d4613873803803803801af1a01811801040c20c0082080080042040002000 0xa7cd4003c5e01717403b5e00ed4803a5e01293a9e23600e57a9d15d01253804942a144ea6a13600e4940385e00e148da02515c07660015a6d15269254a2c51005a6ca4099003a440165129913c0124b004b5ea5cd1803a3501655a90155a0852a961460164d40592ea544b4d70351500769401500e8d003b6c016d72922580125b29015801654003934a4117805c5da3cd766f35501697803a5c01293a8e23600e5740594901650403925a34176220553580966d2449b09528b144a284f28901401249276024a1857275014a104b2830149f84b27b018 12 4095 5 31 11 2047 22 4194303
def cc_31_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xb002c00a432900a3067c49c0e7009c027009c027009031b246c0178e5e0140e2e88b412c04ac1241c90023048c023008c0104c4000040000 0x12d7ac235ab04d5804b52b0095a8023eafc56abe156a2c4a598045af40f5040351b009060154aec512ba13c1ac09003a5465c1506b01cadcd16b625aad49580495ead056a2815601254ab313a4104da260562040b86b01e01717805b5fb88d5edc34500e97c05a5bb6896803a57b5895805a5300e9169a23b00e8dc0595f01257ad415bb3c56acd157b205580595301254803945b144ee7313ab0c4debc13601617e25057658115030372440bc03827ae407c6a01dae005eb201501715804b5e016d6805b56012d4805a5e00e8d80595a00e5580394900e4950203dac00d4ff02501317805c5a01715804c52016d590224dab89140595a00e55803939016178038463f80980381600f17c03c5e00f16c05c5a00f15c03c5600f14c04c52016d5803b4e01697c05a5700e93eaf24d00e91c03a4500e57c0395b0165680395700e5580395300e4e40392b00e49c0585f01615c0384fab41340384700e114fd02700e07c0381700e552a7234012512ab36ca98d12aa16ca085a26f164aa45826e144a9c57004c5e01314aa6356a8496a9e256a9493803a4d00e916a4242a6c8e69715aa38558039459c84d6a304d3741159503516807662015012d7aa134601297805a5da4895404a52a1c92a6b24600e8d40395600e554059350124b4dc0351640b661025 14 16383 6 63 11 2047 22 4194303
def cc_31_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xd60d60b13b009109008e18e06936805c65c05c05c05c042d40132732032032032014f1211200a40a0043040021001000 0x4c5e01314ae0356b6c96ad8256b7c93803a4d00e916de242a6c8e6d315ab2855803945b104d6dd04d420115070351fc076b701501317adb34501297805a5db3895404a5200e9168723aafc8d80395600e554059450124b59f0451f80b6b6025b64d4003c5e01717403b5e012d3803a5e00e94ad823500e57ad715d0125380494200e4d68512aaf84980385e00e1499d0351f0076b50150169b2cc26400e95005954b544f00492c01317ad334500e91405956b3055405945a084ead21360164bad112d6681147901db4005403a4400f1b005c5cb389600496cb305600595000e512cc45e01717405b5e00ed7004b4eb2c976c1255b288d40395d0165240594100e4d6c905d8a0155990359f88d2802449a4552c713cb1805003c54b10d528013800ed7004a50 12 4095 5 31 11 2047 22 4194303
def cc_31_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x9806600960a580873e1c0870214285021408309a996a01a805b3d6c0590964059015c257015c05508f190bc42810904201011c0400004000 0x28414000e532fd14000ed7aff34abf8d1804a5e01295afc2460128f80495a012558059390164a403925bec0f50c03542c0940394cbe05000393cbd44c004b4f012d1c03a4f01291c04a43be48eef723700e53c0494b01252803947012518049430164ec039370164ac0392701648c0484f01211dbd037bd80bef402701607c0381701296804a5600e57af214a6fc51af113a4304d80592e012178048566f01190a0360160b8038260120780394cbbc5000394cbb05000393cba44c004b4f012d1c04a4f01291eee23700e53c0494b01252803947012518049430164ec039370164ac0392700e13c0484701210eed03bbac0deea02bba009c0581f00e05c0581301317c04c57012d7c04b57c30d1c03a5f00e97404a5b01296803a5701295803a5501692c03a470168ec03a3700e57c0395e00e5740494d01252c0494a01251f07146012517001440124f40493b0124e804937be84d804935bcc4d00492f0164b80492d01217c048576ec11d090370160bc0382701207c0481d0120680481701205af0015b9c05003944b848d004934b951b2e0344b905b282168b04592e3160b004d2e115c 14 16383 6 63 11 2047 22 4194303
def cc_31_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xa45e900a10e840a10258b9602580893624089022408902240725cef73710dc02e24b802e00b022c0074f1d007401b086c01b006420064000 0x5b4b016d1c04b4301293c05a47c888ff2123700e53c0394b00e51c0394300e4fc0393700e4cc0392b00e49c0484f01611f2003fc7c0ddc302700e07c03817b6452003934a7c4a31d46c00f1a003c64c711831b36cc689b28514800e512d8138a784a31106c017175c635dc60d551325dc5c9540395d00e1580484e016119c20364400980381e00e05805b4f016d1c04b43c5493f142470128fc05a37c4c53f121470124fc05937c4449c0384f00e11c0384300e0fc0383b00e0dc0383300e0ac0382700e06c0381700f17c03c5e01717403b5f00ed7b2b35dc98d7003b5700ed5403b52012d3c05b4700e97c03a5ec8c9771e25c00e95c03a5500e94804a4f01691f1923700e57c0395e00e5740394f00e5380394b00e524039430125080394100e4eed613a00e4dc0393600e4ae9c12a00e49c0392600e17c0385ec581771005c00e15c0385500e1480484f01611dc103743c09c0381f2480740381700e0570a244bf48d284124bbc09003a5cc389430d15c012562fe15401254309144bf04d2ee01400e5330a14000f17804b5e012d5804b4ec2c936fe245c248d40495a012558059490164e403935c20135bf0456f80d40394cc145000394cc0850003b4f012d1c04b4301293c04a47c188ff0423700e53c0494b01252803947012518049430164ec039370164cc0592b00e49c0484f01211f0303fc040dd0e02701607c03817 14 16383 6 63 11 2047 22 4194303
def cc_31_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xb602d80a936a40a9029c2a7029c0a6067889e027809135a6869017ca31b8c40310090d240090024009000d5c3400d0000d00000000000000 0x131673e35dce4d5403a5e01293b3723600e5540494a00e51803925cf4175190554600940395cce81728614400f1733b458ce515003c50ce0d533725400e5333614001317b3434d72cd173324d4649140495a00e558039450121780384e7240d91702600e05803c5f01317803c5d012d7c04b5700ed3c03b4d00ed1f3f34501297c04a5700e93c03a4d00e91f3c245cd48dc0395b0125680395900e55c0395600e54c0395100e51c0394600e5140393b00e4dc0392b00e49c0485f01215c0384f00e13403847cc8115c803745809c0381f00e05e8725800e952db248a848e00595ca0856005954cc0542d3148a5c4e004c5f01715c04b5f016d5f2f34700e97c04a5e00e97403a5700e95404a5301294805a4bb6892803a4701691805a3ba808e803a370168d80395700e5580395501652ecf14a01651c059460164ee9313a0164dc059360124bc0492e0124b40485f01615dc70474540dc0582f2500b4038270160940581f2280740581701605405c5a012d7805b5600ed1b1d24dcb49171b23500e5340393900e4d5c604dcb0115c4035016d2c05b47012d0c04a4f01691f2a23fca48dc0394f00e52c0394700e50c0393f00e4dc0393300e4ac0392701213c05847ca00ff2703745009c0381f00e05c05c5ac74d372534501297805a5600e91b1a23600e5340392900e4951304dc9011511025 14 16383 6 63 11 2047 22 4194303
def cc_31_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xe806e1b605ac1d40ea03405886c406202e8b740b80d716b81542a80d40231d0c3840c202101041647b201900bc31b10d0068000d 0x9fd1735c15800e552df138a944a35e044d4c513590149b45027e140d6453279140d709727d25000e5535b144d684d358014d391735635cd549700394cd485035314c9f496352254b78922a423800e57284150d4017005014cd897b0e25201257b3015ad3c55804952d384ba7d12d7401151e0352600b40c0252580774d0154c4151cf0344740913705c01405004c5e8cd16b4a45601314b49356d209580394dd1c52403945258506dd139a8c4a64d05e4c41180b016d14d734425c4c41339445f01317b9245be3516b87457dcd15b6c45301314b66356d7c95b3515fcbc56f19157c3054f5d14f00e5375714b9cc5275414700e51751143d30506dc139a884a64c05f8c415f4b04fd18137430474c0115ce0354700949501f02805c04c5900ed7804b4ed0497739255ce08d4039550125280394600e4d74005d72c155ca035 13 8191 6 63 11 2047 22 4194303
def cc_31_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e28e08e08a28a08a08a08a08a08a08055b35a0581580580580580488480480480461460251240240240240221220011 0x1d80354980977d05cdf01437835cddc9737615cdd45413705ce1917b7045de14d7b8425ee0c5780395d00e5728215900e55780152dfc5477e150dec17b7a05dde417136055dd0149d70354940977235c0135b371564da91937035cd909936f138db84d36d03400e93004b5e012d3b6b349012d0b6a341da497b62246b4c5676815100e4f403935a984a76705d7501574903d4d40d52302500e93004b5e012d3b65349012d0b64341d8c97b62246a5c5676115100e4f403935b804a76005d4801574803d4ac0d5d2025 12 4095 5 31 11 2047 22 4194303
def cc_31_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xc006002b15580ac0550678cb625a02d0140a9c14429f0cf807813c01428a005002801400a003081800a084041430a0050000a000 0x798d779e355d808d80395de745640395526c5454d0568d81189a01e5381739b46ce68db23726c0165b399160534173b035feb4d77a9357dccd5404b4fe98d1c04a5e01293b5f23601657c0395de9056e9315901655c03955e8c54fa015101253c0594b01651c04943b884ec059370164979f05fe70177980575301540484f8d411de40374a00949901f01605f9346801318391454e58d5395254dc8d539356ce195936b464012d736526400e572841504dc17390014e44d5b8635500e4f78f13900e4d7301317641163303de380d5270250131b386458dc51438c36ce2c9b38a16ce245838806ce0854378050e0454377050a111737d05cdd81438235ce049700395cdf017375050 13 8191 6 63 11 2047 22 4194303
def cc_31_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00e800a00258a960258095063c66d89b4061318405530d60320cc803200a0a28009c1270084621008401e0c78018184861200480033c003 0x4b5c7ec191ee0345c8977bd255d9c8d40395def05640395527c545fb0569041189e01e7f0173ba46c908db3b926c0165b3b81607ec17004b5e012d3bcc25ff24977c5257dcc95404a4fe9891f6623501657c0395df0c56ecf15901655c03955f0854fbf15101253c0594b01651c049430164d6a812b01649fbe05feec177b70577e81540484f90011ded0355c009c9d01f01605c04b5e012d3804a4600e5740595900e554059510164d405929ed4175ea0557a40d7b334d7a8d1404a5600e5340594900e514059410164a40485e012139e803601605804b5f012d5c04b4f012d3404b47ed0d1404a560129180495f01256c0495701254c0494f00e5340494b0165240494700e514049430125040593b0164dc0592901217c0485701213c0484d01211fb204579c0dc0581f01605f8536401293363234ea0d5b8534600e537af14900e516e3141b944e5e604deb81152f025e08d73ac46ce14d73a726c0165b3ab160ea81b3a835ce9c9b362234012db005a6ca5498003964e9455005934012db29526801699005a3400e5b004934012d7b6134601696805a5600e8d40395eb8c52ba21460164d4049340164ba9512d4a80d49b01de8405404a5c53419129024 14 16383 6 63 11 2047 22 4194303
def cc_31_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x6702d996c09e62f81606b0058022291008414201b18d805461e30f0078000f 0x4b5601297804a4e00e5340594900e514059410164e405925f44135760455d409404b56f3c9357624500e5340594900e514059410164e40485e0121397402601605804b56012d1804a5f01295c04a4f01293404a47f409140495f01256c0495701254c0494f00e5340494b0165240494700e51404943012504059390164ac0592701217c0485701213c0484d01211fce0455cc09c0581f01605c04b5ce1099369234e1095ba724600e577cb15900e556a9151aac4a57205df28155f0035e04973c846cea0db38425c0165b3c7160f181b004c6c0169b2d126000e593c415401651004c6cb449a005a640169100396c01251004c5eda0d1405a5a01695803a4500e57805945012512a913af044d80592eb444b5ef04527c077c0015 13 8191 6 63 11 2047 22 4194303
def cur_31 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_31_30 (Nat.sub p 960)) (cc_31_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_31_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_31_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_31_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_31_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_31_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_31_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_31_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_31_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_31_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_31_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_31_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_31_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_31_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_31_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_31_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_31_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_31_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_31_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_31_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_31_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_31_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_31_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_31_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_31_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_31_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_31_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_31_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_31_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_31_0 p) (Nat.blt p 32)
def f_31 : Nat → Nat × Nat := unpackForestF 0x3d109be7245f3d26f9c1140169fdba5ff28acf94157b74bbe346cf18b078c1b3b74afe2154edcadf6e54fc026de0015edca8f6e17fbc4abde159edc2ef711b3b84d9dc160edc2b802d1fb50bbd9345ecda6f641140149fcc35feb8a4f5c117986bbd546cea8b07541b3986afd3b5ce9d36730d1fa52a9cc15be60a9f4251ba102bcc151e602ff3ad579d2b3cc05de6636732db3992c1cc05700523f2ad53954a9a1c5fe4eb668716f8e6adc8014e389cf1c0d7438b5c436ce21367105b3882c1c406cd0e2bee917b746bdba25edd0af702d73814b9ba152dd0a8ee85437c0b9be050dd02f6e8177740b9bab5cdd52e6ea573752a1ba052d0e2b6e4d736dac9b6b5cdb49c6da4d36d069a1c53d9da4eced07674bdb3951d9c2ee86d5b60693b0341d812f6c091b602a3b005dd0d2b6bc1134329fac25cd60a26b04d359299ac014d0ca5eaad73554b9a1947d4ca66a495343287a805cd34ab69a4bb4d02ba1941d0c27e8f15b476ada3a56d1ca4e86137446b9a225cd0c238028df404bba005dcc9a2e7ad773d0bb99245cda2c674173368a99b354cd92a66c5033246f99b4dccd26e641140129f98150cbda380252f2c48b96045c41aee4e8ff2746f9383fc9c1be20d732468b92045c412ee3e8ff1f46f8f83fc7c1be209731a8d98d460c69b66349b31046f8bb55c5d2ae201771149f88a47c44a7e2251f1124f8805c004a3e1a9430d2b973b47c2126e145030846b8404db9ca36028ff0528180a37c041fe045030106f73944beda55f6d1afd2817da46bec1edce4daf44777c140bd11bde80bef52617a027b9c9a5e252af127573815bbca05d08dee807776140ba01bdd00aee926174027b9c0a00250ee38d97196cb8cb0564d5ee12b96eb56b75275ba90add09b59345b6da2d6496ad96a16ba35b5caed6495ad52795915bb41a2da04dad025b68015ac8ad59c962b22af64c5eb252ed928d6c90bb59156b189e58c052b227762354ac89bd7ad6abd6ad5ea56af4ad57a55abd07b59136ae8a25744f2b203f59017acda2d6696ab34ad5995aacc9d5640540127758035ab526d5c916ad09a00937aa5b65525b2a92c12ec57a9cae546d5aa349d51a42a8c26cbad1aa168d2ea5aa7da853a8da9d2bb2ea56a6e2a4ba92e992792e95ba51a352851a9425b4a015974ad5249625d2af46c5ea35aed1a8da8d0bb2e956a24a25124f2890292e94b9d12d50c572744ad4192ca0c0a4e856a742ad3a1359d0974fc8d27425b3d9449ec9a4e806a790593a0169d00acea52a7528d3a014974a54e4d125d28f3445a9a22b4d0d5a6d2593434e9a0ad4d055a682733404d974a34ca552652792e81f9740bcbcd1a5e4b52f256978ad4bc52a5d02a0092b96c12cb0d2a5968d2c03d00493cac9764c68b2a35d93122c9b162512a126c54935aa49a9524d0992623700427c3ed7e4848b2414987daec891b2444d92216087dabc82d72410d90fb4787d2fc7ad163d2930fa5d8e636472db2392c10fa578d92e46c1b21f48f1946c8ca344651821f46f1815487cadc3e54e2c28d1613687ca8c4d1b2262d913164898b044c0521f2771036c880b6440592202c11001487c9580211e1c6a90e0545ea2fc355b17a8b70ab568551ac2c4d215272bd45a83db641e9b20f2d90796083c362f515dfb8bcfdb5e7ed2f3f6975fb4b90435c7ed2940a572052a0fd95e805ae402972014a0fd9527eca8bf6541fc2a0fe0507ec2f2f5159f96b8fa5647d1ae3e88d1f4270fa1345ea29bdcd25ee682f725d7b8a8bdc1797a6acf44587aca83d1151e86a8f40545e92fbcb1b1e58c0bd2575e927bbd159de6b4ef3567792f3bc4e57a49aedb5c76c2e2f491dcf8b4ec15073e2b39ed69d52a0e7b5674d2839e959cf47ce794173c272f48d5c98b0e625c7262a392d51c90a8bd15f5e8adb851b1c28c0e136c709363841b17a2aede15c6f0aa378511bc268de0145e8a9b748d17a29eda25c6d0a236c531b4268da0145e8a5b62d71b10b8bd1476bca635c9517a286d13456892f350911a8468d402468929344569a54b8d11566889b3444b97a282cbb4d65d2d33cd41974accba4e65d2132e569972accb93665c0b2f44e58e688ca344639283249118e2b8c7154638a831c5217a256c3b5861da830ed21874b8c395061c1e2f449d7b692bdb415ed2f2f69197b2babd93d5fda82f64957b0a2be05c5ec14af41580106eba3585dca02e8d51744a8ba05428a2fae2db1716c0514575b92a2dc150a26beb646c289adace9596748cb414459c94944d69618d8b0a6c584b62c2581610d8513575362f29ad794d6baa6b5c535a92b49414d4bcaba5c55d2829a579536b8a9b5054d2e29a5494d2a2a69505392829c1414d0bc5135652d2e28d191464a8a324c5189428c490a26a65134b5022f280969404aca0129289a527a9713d0b8513474c62d26ed71374b89b9504dc2e263159316ac98b4e4c5272625053109c513464a5aea529252948294a3a4a51b252545290bc512564762d24c5411d8ac92250475ab23a969212a08ea564751ca3a5051d09c5124645dac234d71176a88ba5445c2a14457ca22b68846c441b6220d81104d88806c288aba145510a298851444289a214050a22a682454411aa20cd110429882144288a59fcd70fe6a07f3483f92e1fc170a228e7e2542889f9ec930f92787b1543d89a1ec050a227679a4c3cc261444dcf127878244288999c0d18e04bc752443a91a1d4090e04a474344381251c0918e02b47235c380ab1c0528e028c7012e288989a6d28d368c69a5a36d281a6958d347c69a3234cad1a6558d32946994634c0b1444a4c66ba632493192098c8e8c646c6315e318a3194d40c626c6305131c2e18c064a20ac51c5a30c28147158c14a051b5628d2d17c140a34ac51a392eda8146558a329c57b4a2dc2015ed18af4945a0402bd2315e528b1080579462bc189464d0ad488518412ac1e1460e4a84685413828c10948500a40985203828c0c9441180104e4f16c278b013c1b00f8ae4d16c268b01341b00f6ae4b250258ae12c5400f68e07a5a24cae81e9580f49607a3b23c9e01e56c8b28c4593622c9681e568894b0079572162f10ad74854ba07956204a21024f0810280794b1ada28d69687d2b835a561e89a0f44b06b2b4359561dca20d64f46b26c359351c8a50e45186b2683592e1bd1a0d64b46c0783602c1ac0b01e5280f28e3045a1822b0c0d58652583034e181268c0568602ac3013903ca30b85505c2782e01403c9d886d18434b42c15c10d2b0aa510552582195a10cab0a44d04329a2794413c9a0865284328c21945128a5094518432882192e11d220864b4440982202c10c0b01e4e80f26e1bb5a0ddab06ed283768c1ba560ec9606e8f8372b41b9560dc9481e4d8350b812356091268625003109812235090ad05cd40242ac1214e090a10484e4240b4120560901a84c8d0240541202603c23020d281068c1005c0412b03a5001d09808246040ad034940102ac0813e040990204a4100b40805604d220201281008c0802503c1b00207c0b4a00595002c2e004d1c0868a0413600925006d18050280194a00ca30048e80102e0001f 10 11
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 978 bds_31 (dagTraceF m_31 s_31 8 f_31) (cur_31 0) s_31 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_0 : treeBlockF 0 32 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_1 : treeBlockF 32 64 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_2 : treeBlockF 64 96 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_3 : treeBlockF 96 128 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_4 : treeBlockF 128 160 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_5 : treeBlockF 160 192 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_6 : treeBlockF 192 224 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_7 : treeBlockF 224 256 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_8 : treeBlockF 256 288 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_9 : treeBlockF 288 320 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_10 : treeBlockF 320 352 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_11 : treeBlockF 352 384 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_12 : treeBlockF 384 416 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_13 : treeBlockF 416 448 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_14 : treeBlockF 448 480 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_15 : treeBlockF 480 512 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_16 : treeBlockF 512 544 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_17 : treeBlockF 544 576 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_18 : treeBlockF 576 608 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_19 : treeBlockF 608 640 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_20 : treeBlockF 640 672 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_21 : treeBlockF 672 704 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_22 : treeBlockF 704 736 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_23 : treeBlockF 736 768 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_24 : treeBlockF 768 800 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_25 : treeBlockF 800 832 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_26 : treeBlockF 832 864 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_27 : treeBlockF 864 896 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_28 : treeBlockF 896 928 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_29 : treeBlockF 928 960 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_30 : treeBlockF 960 978 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) = true := by decide +kernel
theorem nj_31_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_31_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_31_1 h1 h2)
theorem nj_31_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_1 (fun _ h1 h2 => treeBlockF_at nb_31_2 h1 h2)
theorem nj_31_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_2 (fun _ h1 h2 => treeBlockF_at nb_31_3 h1 h2)
theorem nj_31_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_3 (fun _ h1 h2 => treeBlockF_at nb_31_4 h1 h2)
theorem nj_31_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_4 (fun _ h1 h2 => treeBlockF_at nb_31_5 h1 h2)
theorem nj_31_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_5 (fun _ h1 h2 => treeBlockF_at nb_31_6 h1 h2)
theorem nj_31_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_6 (fun _ h1 h2 => treeBlockF_at nb_31_7 h1 h2)
theorem nj_31_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_7 (fun _ h1 h2 => treeBlockF_at nb_31_8 h1 h2)
theorem nj_31_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_8 (fun _ h1 h2 => treeBlockF_at nb_31_9 h1 h2)
theorem nj_31_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_9 (fun _ h1 h2 => treeBlockF_at nb_31_10 h1 h2)
theorem nj_31_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_10 (fun _ h1 h2 => treeBlockF_at nb_31_11 h1 h2)
theorem nj_31_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_11 (fun _ h1 h2 => treeBlockF_at nb_31_12 h1 h2)
theorem nj_31_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_12 (fun _ h1 h2 => treeBlockF_at nb_31_13 h1 h2)
theorem nj_31_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_13 (fun _ h1 h2 => treeBlockF_at nb_31_14 h1 h2)
theorem nj_31_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_14 (fun _ h1 h2 => treeBlockF_at nb_31_15 h1 h2)
theorem nj_31_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_15 (fun _ h1 h2 => treeBlockF_at nb_31_16 h1 h2)
theorem nj_31_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_16 (fun _ h1 h2 => treeBlockF_at nb_31_17 h1 h2)
theorem nj_31_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_17 (fun _ h1 h2 => treeBlockF_at nb_31_18 h1 h2)
theorem nj_31_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_18 (fun _ h1 h2 => treeBlockF_at nb_31_19 h1 h2)
theorem nj_31_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_19 (fun _ h1 h2 => treeBlockF_at nb_31_20 h1 h2)
theorem nj_31_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_20 (fun _ h1 h2 => treeBlockF_at nb_31_21 h1 h2)
theorem nj_31_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_21 (fun _ h1 h2 => treeBlockF_at nb_31_22 h1 h2)
theorem nj_31_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_22 (fun _ h1 h2 => treeBlockF_at nb_31_23 h1 h2)
theorem nj_31_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_23 (fun _ h1 h2 => treeBlockF_at nb_31_24 h1 h2)
theorem nj_31_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_24 (fun _ h1 h2 => treeBlockF_at nb_31_25 h1 h2)
theorem nj_31_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_25 (fun _ h1 h2 => treeBlockF_at nb_31_26 h1 h2)
theorem nj_31_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_26 (fun _ h1 h2 => treeBlockF_at nb_31_27 h1 h2)
theorem nj_31_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_27 (fun _ h1 h2 => treeBlockF_at nb_31_28 h1 h2)
theorem nj_31_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_28 (fun _ h1 h2 => treeBlockF_at nb_31_29 h1 h2)
theorem nj_31_30 : ∀ i, 0 ≤ i → i < 978 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := block_join nj_31_29 (fun _ h1 h2 => treeBlockF_at nb_31_30 h1 h2)
theorem nc_31 : ∀ i, 0 ≤ i → i < 978 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 978 (dagTraceF m_31 s_31 8 f_31) cur_31) i = true := nj_31_30
theorem lb_31 : LowerBin m_31 s_31 g_31 9 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xffff0000ffff0000
def s_32 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_32 : Nat := 0x11170000153f0000
def ep_32 : Nat := 0x4280000000000000000000000060000002a000000060000040c000011120000103000001114000015000000
theorem epk_32 : ep_32 = edgePack 0xffff0000ffff0000 g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_14, s_14, 5, g_14), (m_16, s_16, 5, g_16), (m_18, s_18, 5, g_18), (m_24, s_24, 5, g_24), (m_3, s_3, 4, g_3), (m_1, s_1, 4, g_1), (m_5, s_5, 4, g_5), (m_6, s_6, 4, g_6)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_12
  · exact lb_14
  · exact lb_16
  · exact lb_18
  · exact lb_24
  · exact lb_3
  · exact lb_1
  · exact lb_5
  · exact lb_6
theorem sub_32 : ∀ b ∈ bds_32, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xce0baaa4b8cc6d06c04b14a04a04a044344028e033001 0x6a596a51395d595939555951d05d4859305548516b4a6a4a6a46392d592939255921782d4829782548215a5a3a563a45595a59563945693e6932881d4819881548116b4a5a5a3a563a3d595a5956694a6946393d483138294821781d4819781548114c5e835d33557a597a51395d59593955595139454849483a2036782e4822381a38165250395c4150645a34564b4e6a496a41394d894939458941485a20564839881e4812c347b24b6a3b594b3947a13b3937392f9123484b7047483b1037782f4823881f381b38174813001f 12 4095 5 31 11 2047 16 65535
def f_32 : Nat → Nat × Nat := unpackForestF 0x342e8b47149624ec491c35d108e5169128215028ac415841b801f 4 11
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 14 bds_32 (dagTraceF m_32 s_32 7 f_32) (cur_32 0) s_32 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32 : treeBlockF 0 14 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 14 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 14 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 14 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := fun _ h1 h2 => treeBlockF_at nb_32 h1 h2
theorem lb_32 : LowerBin m_32 s_32 g_32 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xffffffff00000000
def s_33 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_33 : Nat := 0x1117155700000000
def ep_33 : Nat := 0x440000000000006004200000000000604020000000011121002000000001114155400000000
theorem epk_33 : ep_33 = edgePack 0xffffffff00000000 g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_23, s_23, 6, g_23), (m_20, s_20, 5, g_20), (m_21, s_21, 5, g_21), (m_22, s_22, 5, g_22), (m_19, s_19, 5, g_19), (m_4, s_4, 4, g_4), (m_24, s_24, 5, g_24), (m_5, s_5, 4, g_5)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_23
  · exact lb_20
  · exact lb_21
  · exact lb_22
  · exact lb_19
  · exact lb_4
  · exact lb_24
  · exact lb_5
theorem sub_33 : ∀ b ∈ bds_33, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := unpackCursorV4 0x2280feb7f039b1cc0c706302ab94c4a415202901442a204f1270534277224b885005e001 0x96b45a4a2d23128f58262392da0948e494c24248522c251717896b45a5e252d12958b4a4b1311c96c84a4724a51212c290e97494b43a561d2a8e8f94464395e1cae96528b28d013e30990e4b8925a48522c251717894b43a561d228e8f92464595e24ad12558b2a43945709f144c8b0a43a341c9a0e8d0d0807144340c1a060d090c35259a50e97944a4924a1d230e8f502bc495a24ab18548a29441461c9e9e148f094781a340c12d3c968e4a4b2521968ec729e494b1ca39250cb27639371c979e48cb076583a2c1b960d8d05e6823340f8e06c702e681325259690c729e494b1ca39650c725e79232c2796138909648472c2196108d05e6823340f8e06c702e68132da792d1c94973243891d8e53c9296394778a1b44ec726e392f1891881082074001f 13 8191 5 31 11 2047 17 131071
def f_33 : Nat → Nat × Nat := unpackForestF 0x51290c8724a431dc13e0a86e4f829d935226944948925115e3a8845488a511460a46110821d001f 5 10
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 21 bds_33 (dagTraceF m_33 s_33 7 f_33) (cur_33 0) s_33 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33 : treeBlockF 0 21 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 21 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 21 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 21 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := fun _ h1 h2 => treeBlockF_at nb_33 h1 h2
theorem lb_33 : LowerBin m_33 s_33 g_33 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def g_34 : Nat := 0x11171557153f557f
def ep_34 : Nat := 0x4284028000004400000404000060042002a002a00060402040c000811121002103000201114155415005540
theorem epk_34 : ep_34 = edgePack fullMask g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_26, s_26, 9, g_26), (m_31, s_31, 9, g_31), (m_33, s_33, 8, g_33), (m_29, s_29, 7, g_29), (m_28, s_28, 7, g_28), (m_25, s_25, 6, g_25), (m_32, s_32, 8, g_32), (m_27, s_27, 6, g_27), (m_30, s_30, 6, g_30), (m_19, s_19, 5, g_19), (m_9, s_9, 5, g_9), (m_11, s_11, 5, g_11), (m_21, s_21, 5, g_21), (m_2, s_2, 4, g_2), (m_22, s_22, 5, g_22), (m_7, s_7, 5, g_7), (m_16, s_16, 5, g_16), (m_6, s_6, 4, g_6), (m_4, s_4, 4, g_4), (m_18, s_18, 5, g_18), (m_17, s_17, 5, g_17), (m_5, s_5, 4, g_5), (m_12, s_12, 5, g_12), (m_23, s_23, 6, g_23), (m_24, s_24, 5, g_24), (m_15, s_15, 6, g_15)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_26
  · exact lb_31
  · exact lb_33
  · exact lb_29
  · exact lb_28
  · exact lb_25
  · exact lb_32
  · exact lb_27
  · exact lb_30
  · exact lb_19
  · exact lb_9
  · exact lb_11
  · exact lb_21
  · exact lb_2
  · exact lb_22
  · exact lb_7
  · exact lb_16
  · exact lb_6
  · exact lb_4
  · exact lb_18
  · exact lb_17
  · exact lb_5
  · exact lb_12
  · exact lb_23
  · exact lb_24
  · exact lb_15
theorem sub_34 : ∀ b ∈ bds_34, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_34_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xbd9db5dfae5ea69f9e6196de901b895b7cb370b0682264105a2856104c2844dd3c62351d2e1c21342100210020041fc11fc01f811ec319d40db1052200530001 0x271bc0b8d605c6704e31822dbc136dc08b6d02db3822d94116c608b62045a7822d2c1168e08b4301d3380e998074ca08a4f02d2582291c0b48608a3f0451e826588112540986e01c1b02209807ade03d6e046b680f1b8076de03b6e01db580ed9c076c603b6204daf816d6c0b6ae09b5301d3780e9b8154da09a5f04d2f01696c114a609a520551f8228ec1546e08a3301cb1026548070dc0985e01c130235bc11adc08d6d055b7826dac136ce0ab63055af81ed74156b604b59055ab81ed54156a604b51045358269a8114d203a6704d3302298c114c203a5704d2b00e9540747e08a3b01d1b8228cc152c405c6f02e3581719c0b8c603b6f01db3816d8c0769e08b4b01da3822d0c0b4ce05a6602d3281693c0949c05a4b02d2501691c0f48c05a43025210168fc1147c05a3d02cb10164a80d2500586e01c1b0160980bade05d6e02eb6816dbc0f6da05b6b025b4816d9c0b6ca05b63025b0816d7c0b6b605b5702da980e9bc074da03a5f02d2d8169640b4a608a5101d1f8228ec0746e08a3302cb101a5800b2a40586e01c360161780704c0ac6f04e3582719c158c603b6f045b5822da8076ce09b6601da7822d2c0768e08b430453782a9b8114da08a4f0252702292c0f49408a4703d2302290c0948408a3f0451f0228f4152c4088260181201f1bc098d607c670263180edbc116d603b67045b180ed3c0768e04b4303d3782a9b80f4d605a6a03d338169980f4c607a6203d2381e9180f48a07a3f0451f01e8f4152c40782603e3781f1b80f8d605c6a03e338171980f8c60bc6203db7812dac0f6ce04b6303da781ed380f69a03a6f0453580e99c114c603a4f01d2680e8fc0f47607a39025198228c4212c40ac6f04e3582719c158c603b6f045b5826da8076ce09b66045b180ed3c1169603b47045a182a9bc154dc08a6b02d3502699c0b4cc08a630553102a93c0949c08a4b0552502a91c2148c08a430252101a53c0d29606947034a181a4fc0d27a0393b01c9b81a4d40d2660692f0349681a4ac0d252069270349281a48c0d2420a86e01c1b00e098156de09b6b04db382ad8c176be09b5b04dab82ed4c074de08a6b04d3500e99c134cc08a6301d2f80e974114b609a5a01d2b826958074aa08a5301d1f8228ec0746e08a33054b782a5b4112d60596a04cb3816598152ca0896301caf80e574112b60595a04cab826558072aa03954044a982a4fc112760a9370449982a188408de0ac6b0563387d18c076de08b6b0f1b500ed9c3a6cc08b6301da7822d2c0768e08b43055378709b8114d61b26a05533868998114c61926207527812938114961824a0752385c9181148604a420b0b10541b80706c0382604e370131880b6d403b6601d370169a8074cc03a6201d2700e9280748c04a4201d1f0265880b0cc0383e04ebf0135f409aea04d7204e3b0131d4098bc04c5d01dbf016de8076ec09b7201daf012d68076ac04b5201da700ed340769804b4a01da484cd200768c03b4501da2012d080768204b4002d3d00e9d80749a03a4901d2280e904132e40494a034a40161d80707c0382e04e370271880b6d403b6601d370129a8074cc03a6201d2701e9280748c03a4201d1f0265880b0cc0383e0273f0139f4138fc0cc7d04e370131a4138c404c6101dbf00edf4076f805b7a01dbc816de0076ec03b7501dba026dc8076e21137001db7016da8076cc09b6201da701ed280768c04b4201d3e80e9e4074ea03a7102d3500e998132e40697004cb10161980707c0382e02e378171ac0b8ce05c6301db780edb4076ce03b6501db180ed3c0769603b4701da180e99c074cc03a6502d278129380b49605a4a02d2381e9180b48604a4201d1f80e8f80b2c40592a0349402f1bc138d609c6705e3180edbc076da03b6b04db500ed9c076cc03b6501da780ed2c0768e03b4301d3780e9b8074da0ba4f0252702e92c0f4940ba4703d2302e90c0948403a3f01d1f0268f4172c40a86601c1f02e0980604807c6f03e370131ac0f8ce04c6306e3100edbc076d603b6701db180ed3c0769a03b4701da280ed0c0f4de0ba6e03d358169a80f4ce05a6603d3181e9880748e03a4601d2280e8fc0747c1096204e378171ac0b8ce09c6301db780edb8076ce03b6304db100ed3c0769603b4701da180e99c074cc03a6504d2781692c1348e05a4301d1f80e8f81347a0996204c950161980707c0582e06e378271ac138ce0dc6301db780edb8076d605b6a01db380ed98076c60bb6201da780ed380769610b4a01da380ed180768604b4201d3780e9ac134d403a6701d3300e98c0749e03a4b01d2380e90c0d29e0694b034a381a50c0727e0693d01c9d80e4e40726e0393501c9981a4c40725e0692d01c9580e49c0724a039230543300e0f80705c0681601d260169000e26006840030a20184d00e488051540340c02ad7c0b6b605b57055a980e97c074b605a5a01d2b80e9580747e03a3b01d1b80e8cc072be0a13f0489d8204dc082660392f0542902adbc0b6d605b67055b182ad7c0b6b605b57055a980e9bc074dc03a6b01d3480e99c074c60aa6201d3080c980074be03a5e01d2d80e964074ae03a530552900e9440747e03a3b01d1b80e8cc072de0396e01cb580e5a4072ce03963054b100e584072be0395b02cad00e55c072ac0395301c9f80e4ec0726e039330543102a1481b8de1246b0823383718c076de03b6e01db583cda8076ce03b6601db1838d880769e03b4e01da5834d280768e03b4601da1812d08074de03a6b0613500e99c074cc03a6301d2780e92c0748e03a43058b10081980707c0382ea91afd30d6e8c6af3e3539d92fcd096e504aec32535f11fad48ed6046ea8233418a91f417cd80ae5803f1081b8500bc0204e0003f 16 65535 6 63 11 2047 21 2097151
def cc_34_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc60b890f004dfc1bf037c0ac2dce299c012f265e04b42930f2506422415c7e90fa0df20bd05770cee01d81341c59bab3015e22a073be2587c596002c 0x3b5c0b6a0a497034a80802407478168c024a003b5c116a01294025203d15c112b02055044a80993c09258124d025223a154178dc171a82e330bc62134d426999892703a4d07498229241d22ac242114822290024a70494d112922051424a10894109280124f9d89c8493272262124c120310bd7e0baf4175d85eb903b7d136f426dd81dbab035e076ba0ed7045ac83b55566a422d4445a803a7e074fb0497a012ebf25c0f4b4229643d2c07a567c4aa1e951412908a51114a0129383d2507a4609484268f84d1ea3172090bc12139e01338024688f8171d01da605b48526880ed01b11c03a340d27012d40252834478178e01f1b14a3405c64118c0cc190452608b5c0f4b01e951881207d7e6aaf41f5d86eb93237e076f426dd81db907b5e076ba22d7025a703a7e604e41e9681d2c87a58074ac0e9541d2a03a510f4940e9181d1b03a35212e412178242708b48076882e9f04d3a03a4c0b49026910452003c6c0f8c80e9301ca607b580f6a80e9703d1a2c034158f02f1c03e360ac680b8c80f181492e048240fafc2b5e83ebb2e5725a6fcacdc81dae87b5a0f6b21ed603dab03b550f6a81ed283da32a27e134f4269d9413903a5e074ba0e9701d2707a3e0f47a425c8242f0484e0f8de131ac3e3384c63076de2adb845b583b67116c622d881da787b4b0f6940ed1c3da308a6f154dc229ac2d3508a670b4cc2298c453103a4f0749c1e8fc3d1f07a3d152c40e930452004940092600ed7045a82525c0f4b01e9504528240240f8de2f1b84e3585c6a0f8ce1719886318bc620f6de12dac3db384b63234de269ac4d33a32632149e0e9343d258aa490f48e0e91485218aa410947e1e8ec3d1b84a330d29e1a53434a5869490d28e1a51434a1869410927e1a4f4349d869370d26a124cc34978692b0d24e1a48c24270483e0d02c1f1beba375446ba68d41f19e82334e4639a8c41edbc25b587b67096c72c9be3935c22676e4c6bc93c1d2687a4b304921e91c1d22a72434c482128fc3d1d87a37094668858824270483e09cfc139f44e3d04c79138ec131c44e3309c65136f426dd81db68ab6a116d222da065b303b65076c822d8445a488b41154fc169e82d3b0aa720f4dc2a9b43d360aa6a114d2229a065330aa651d4c81e988453087a600949c1e9283d2304a42152e42a1f81c1b0382609afa135e84ebb04d75158fc131f4262f04c5d136f426dd845ac84b510769a12d2845a488b480968c0ed141da204b41154fc169e82d3b0aa72094bc12968252b04a520949c12934252604a4a114922292025230aa451d48812908252084a40152e42a1f81c1b03826 15 32767 6 63 11 2047 19 524287
def cc_34_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x90568725805b80017ec572f06b1f645b638361c75adc539d4ed34bcc432341863b1a345b34012a672a01290427471e2519531883150e101404ed04030304000c 0x2edb825b505b66096c4269a84d3303a3d114720e8d425188494abe2921251824a08493d09274224e43c9c049361026a124c6d8310bc7e098f4171d8263903b7d136f426dd81dba83b4d116920ed1425a083a7e074fa12978252d04a56094a412938252684a4c0949422924452404a46c448a32910252104a4109480268f84d1eda172090ac1211b00135e024098de131ac263384c63076de22dac1db388b630769e12d381da384b4309684229bc553708a6b0b4d42299c2d3308a63114c40e91c1d2304a3f0947c128f454b1079380949822920652204a40b6048131bc263584c67098c612dbc5db704b6b096d412d9c2db304b63096c4469bc4d3589a67b44c61293c252584a4709486128fc1d1e84a3b15472128dc1d1a84a33094621253c24a68494b0928e1a51424a18493f0927a124ec349c849370d26a124cc24988692f0d2561a49c3491848460906c131bc263584c67098c612dbf59b704b6b096d412d9f51b304b63096c5a49bf3135e3267ba4c61293c252584a4709486128fc1d1e84a3bb8472128dc1d1a84a3309463645882423048360fade2f5b83eb684b6b0f6ce12d8c3dab87b560f6aa2e9bc4d3589a67174c61e97c1d2e87a5b114b21e95c1d2a87a530f4a2128fc3d1d87a37094662e5883c2b08a4009280124c1b1ae08b50524b81e9601d2a08a50ac0481f5f83ebe87d7c0baec1f5d42eba09d720f8fa1f1d43dbb07b750f6bc26d745dae04b4e6a4ba1e9643d2a8aa510747b548e41d1a89a31132e4264e8349c0485e0909c171bc3e3685c670b8ca1318c2db385b660b6ca12d3c25a705a6f0b4d61699c2d3184a4f0f4961e91c252185a3f0747a168ec451c85a370746a168cc2d18859620b2741a4e02e2d85b5f096b612d4c3da785a5f0b4b61695c2d298aa4f154962a91c552184a3f0f4761e8dc2519859521f28416d7c25ad84b530b4be1696c2d2b85a530947e1e8ec3d1b84a330b2a4175bc2eb705d6d0b8dd491b02db785b6e0f6da16d7c25ad84b530b4de169b81d3683a6c0b4d6169a42d3383a650b4c6169884530d12600b4be1696c2d2b85a530947e1e8ec3d1b84a330b2c41a5802ca90586e1b6b822d404d2e07a58074a8169403ebf07d7d0faf8275e83ebb07d750fae81f1f43e3a87b7e0f6fa1ed784dae85b5c0969c369743d2c87a555c4a20e8f6791c83a3550462425c8242f0484e0f8de1f1b4263587c670f8ca1edbc3db707b6d0969e12d385d3789a6b134ce2e98c252787a4b0f48e1290c5d1f83a3d17476228e45d1b83a3517466228c45cb103b5c90cfc0f9f45e3f05c7a0b8ec2f1c81e3703c6d078d80f1aa62348ac68078cc1f1943e3203c62078c20f1801db684b690f6ca0ed844d3d03a79074ec0e9c41d3303a650749c0e9341d2603a490748ab49081d208aa40232e412138241f05b5c074982290024a004930076b822d41492e07a580f4a822942481209d7e0baf4175d84eb909b7e076fa0edd44db903b5d116b20ed5445a883a76074eb289784d2e8da5c0f4b4169642d2c07a56134aa1e9504d2905a510b4a0129383d2507a4609485208f84d1e89972132541a4a0242f0484e138dc171a82e3309c62258bc3f1687e2b12c52256bc4ad481d2683a490748a0e9044cb111952250bc12138241f03b5c090b8120f03db705b6a0b6cc1ed881da703a6e134c40e8f41d1c83a35074622658824270483e076dc0eda81db483b68076cc12d8825b089b5e0b6b416d584da909a6a094d22699825308393d072720e4d41c988985207cfc279f41ebf4657c078fc1f1f43e3e03c7a078f20f1e01e3b03c75078e80f1ca2a38c4470138dc171a82e3309c62076fc1edf43dbe03b79076ea0edc825b884b70074fc0e9f41d3703a69134c40e9841d2683a490748a0e9041cb906970132c40e1fa183e0484e0907c22d70242e0483c0769816d003d223d024076dc16da82db303b620969c0e8f42d1c83a350b4629458824270483e 16 65535 6 63 11 2047 19 524287
def cc_34_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xb9aab1a0a9dfa29d9adf97cc8fe0885e80217c8e79cb6f6a6b5061e65e4e54a7496d40e23862319b2a5d21a32141200516e512520d54022d0182018000060000 0x9b6f05b6b05b6709b6309b5f0bb5d09b5b04b5909b5709b5509b5304b5109a6f0ba6d05a6b05a6709a6509a6309a5f03a5d09a5b09a5909a5703a5509a530aa510da3f0aa3b0da370aa330693f0693b06937069330692f0692b069270692305866058560a82e068160bb6f09b6b09b670bb630bb5f5735d09b5b04b5909b57823550bb5304b510ba6f09a6b09a670ba630ba5f03a5d09a5b8125909a5703a550ba53192510da3f8023b0da377f2337e1626d0666d0561502e04d7e04d7d04d7c04d6e05b7a04b7905b7805b7605b7505b7404b7105b6a05b6605b5605b550aa7d05a7905a750aa7103a5d0aa5903a550aa510aa390aa310597210970059620587e0586e0a82604d6f04d6e04b6b05b6a05b6705b6604b6305b5705b5605b550aa6f05a6b05a670aa6307a5f03a5d07a5b08a5907a5703a5507a5307a5104a3f07a3b07a3907a3704a330aa311096204c7d04c7a04c7904c7805c7604c7505c7404c6a05c6605b7e04b7d07b7c05b6e04b4e04b4d0aa7d05a7905a750aa710aa4904a4103a3d0aa3903a3504a310597270170059620587e0586e0a82605c6a05c6604b4e0aa490aa4103a3d08a3903a3508a31059620586e0a82605d7e0bd7d7957c04d6e04d6d04b7905b7504b7105b6a04b6905b6604b6105b5605b5503a7d05a7903a750aa710aa6d05a6503a5d0aa5903a550aa510aa390aa310597206970059620587e0586e0a82604c7d04c7904c7504c6d04c6a05c6604c6505b7e04b7d0cb7c05b6e04b6d04b4e04b4d03a7d05a7903a750aa710aa4904a4103a3d0aa3903a3504a310597206970059620587e0586e0a8260ac6f05c6b05c670ac6303b6f05b6b05b6a03b6705b6603b4f7434e08b4b03b4708b4308b4203a6f03a6e08a4f04a4e08a4b07a4a08a4707a4608a4304a4205a3f05a3e05a3d0a9620a86e03836088260302403d6e04b5d04b5904b5504b5103a5d03a5903a5503a5103a3903a310a9620a86e0382603b6a05b6604b4e03b4d04a4a04a4603a3608a350a9620a86e0382604c7d04c7904c7504c710ab7e03b7d7537c03b7a03b7903b7805b7603b7505b7403b7203b7103b700ab6e03b6a05b6603b6204b4e03b4d03a7e03a7d03a7c03a7903a750aa7203a717427004a4a03a4903a4603a4103a3603a350a972069700a9620a87e0a86e0382603b6e04b4e07b4a07b4604b4203a4e03a4904a4203a4103a3d03a3903a3503a310a9620a86e0382603c7e03c7d03c7c05c7a03c7905c7803c7603c7503c740ac7203c717247003c6e05c6a03c660ac6207b7d04b7907b7504b7103b4e0ab4d03a7d03a7903a7503a7103a4e03a4d03a3e03a3904a3203a310a972069700a9620a87e0a86e0382604c6a05c6605b6e04b4e04b4d0aa4904a4103a3d0aa3903a3504a310494d069450693905b6f10b6d05b6b05b6905b6705b6505b637036105b5f05b5b05b5705b5305a6f0aa6d05a6b05a6905a6705a6505a630aa6105a5f05a5b05a5705a530aa3f0aa3b0aa370aa330693f0693b06937069330692f0692b06927069230586e0585e0a82605b6f10b6d05b6b04b6905b6705b6505b6304b6105b5f05b5b05b5705b5305a6f03a6d05a6b05a6905a6703a6505a630aa6105a5f0aa5d05a5b05a5705a5505a530aa3f0aa3b0aa370aa330596f0596e0696d1796c0693f0693b06937069330692f0692b06927069230586e0585e0a82605a6f05a6b05a6705a6305a5f05a5b05a5705a5309a4f09a4b09a4709a430596f0596b0596905967059630a9610595f0595b05957059530994f0394d0994b0994703945099430a92f0a92b0a9270a92305862058527c36f7b36d05b6b04b6905b67503657a36304b617835f05b5b05b57773530aa6f03a6d05a6b1b26905a6703a650aa63762610aa5f05a5b05a570aa537323f0aa3b712370aa336f162069606e1526d06e6d05e0202604d6f04d6e04d6d04b6b04b6904b6704b6304b6104b5704b550ba6f09a6b09a670ba630ba5f03a5d0ba5b08a590ba5703a550ba5308a5104a3f04a3b04a3704a330b96204d6f04d6e04d6d04b6f04b6d04b5f04b5b04b5904b5304b5105a6f03a6d05a6b05a6905a6703a6505a6308a6105a5f05a5b05a5705a5304a3f04a3b04a3704a330596206960059526767e03e7d03c6d04c6904c6503c610bb7e04b7a05b7604b7203b6e03b6d03b6c03b6a04b6904b6803b6604b650ab6403b6203b6103b6009a7a03a7903a7603a7103a6603a6503a3d03a3903a3503a311197204846048360793804a4c08a480ca4404a406802409c7e04c7a05c7604c7209b7e03b7d03b7509b7203b4d08b4903b4504b4103a7603a7504a5e04a5a04a5604a5204a4e04a4d04a4c04a4a05a4905a4804a4609a450ca4404a4204a4104a406723e09a3d099720992a06928048560484612c5e04c5209b6e04b6a05b6604b6212b5e04b5a0fb5604b5203a3d03a3903a3503a310996211952048460483604b6d04b6a09b6604b6509a6e04a6d03a6a03a6603a6503a6403a6209a5e04a5a05a5604a520392d0392903925039210985203e7e09e7d03d7e6557c03c7e04c7d0cc7c03c7903c7503c7204c7104c7003b7e04b7d0cb7c03b7a03b7903b7803b7603b7503b7403b7204b7104b7009b6e04b6a05b6604b6203a7e03a7d03a6e03a6909a6203a6103a3d03a3903a3503a310397206970099620387e6407c048460483604a5c6102408a480494c0894861144049400993c 16 65535 6 63 11 2047 20 1048575
def cc_34_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xbfd25ca6acb35581ba44fca10637331b808dc046e02320b18028c0045e062f0117018a8240899cd6ec93b555ea30f518008a043c911c63ca47e441c1b4d8a46c2c4c002c 0x5c5b05b5f05b5b05b5705b530fb4f0fb4b0fb470fb4303a5f03a5b03a5303a4f03a3f03a3b03a3703a330694f0f94e0693f0693b06937069330392f0392b039230585f058570984f098470983f098370382f038270681f0681705c5f05c5b05c5705c5303a5f03a5b03a5303a4f03a4b03a4703a430694f0694b06947069430392f0392b039230585f058570784f098470382f038270681f0681704b5f04b5b04b5704b5303a5f03a5b03a5303a3f03a3b03a3703a330493f0493b04937049330392f0392b039230585f058570483f048370382f038270681f068170da5f0da5b0da570da5305a4f05a4b05a4705a430395b0394f0394e03943059420392f0392b03927039230985f098570584f058470982f098270381f0981d038170381505c5f05c5705c5309a5f09a5b09a5709a5305a4f05a4b05a4705a430395f03957039530394f0394b039430392f0392b03927039230685f06857068530682f0682b06827068230381f0381b0381303d6f03d6e05d6d03c6e9e46c03b6f03b6e10b6d9d36c03b6b03b6903b6703b6503b6303b6204b619c36005b5f05b5b05b5705b5303a6f03a6e03a6d03a5f03a5e03a5b03a5903a5305a5203a5103a3f03a3b03a3703a330396f0396e0696d9b16c0693f0693b06937069330392f0392b039230386f0386e0986d9a06c0386703865038620585f0985d05857058550983f098370382f0982d03827038250681f0681703b6d05b6a05b6603b6503a6e04a4e07a4a07a4604a4205a3e0693d069350692d0392906925069210986e058665b04e240460883e038360882e0681e0681603a4c05a40931309504c06840921449001492134901349324491154068188f0140ab5f05b5b05b570ab5303a5f03a5d05a5b05a5a03a5705a5603a5503a3f08a3b03a3708a330395f059570a9539713f9613b941378e1330592f03927089230683f0683b06837068330682f0682d0382b03827068250681f0381b06817068130ac6f05c6b05c670ac6303b6f03b6d05b6b05b6a03b6705b6603b6503b4f08b4b03b4708b4303a6f03a6e03a6d0aa4f04a4e08a4b0aa4a0aa4710a4608a4304a4205a3f05a3e05a3d0694f0694b06947069430693f0693d0393b03937069350392b039290986f058675a04f230470883f038370882f0a82d0a82a0a8270a826980258d0240681f0681704c6f04c6b04c6704c6303b6f0bb6e03b6b03b6a03b6705b6603b6303b6203b4f04b4e03b4d03a6f03a6b03a6703a6303a4b04a4a03a4903a4703a4603a4303a4103a3703a3603a350494f0494d0494b0494706945049430393f0393d0393b06939039370693503933039310392f0392b03927039230d86f0a8670484f048470383f0383d03837118350382f038270681f0681707c6f0ac6e04c6b07c6704c630ac6203b6f08b6b03b6708b6303b4f04b4e03b4d03b4703b4504b4304b420aa6f0aa6e07a6b05a6a0aa6705a6607a630aa6203a4703a4603a4504a3f04a3e04a3d0494f0694b06947049430693f0693d0393b0393706935069330692f0692d0692b06929069270692506923069210a86f0a8670484f078470883f038370782f0a82d0a827158250681f0681703c6f03c6e03c6b05c6a03c6703c6603c630bc6207b6f04b6b07b6704b6303b4f03b4e0ab4d03a6f03a6b03a6703a6303a4f03a4e03a4d03a3f03a3e03a3b03a3903a3304a3203a310394f0694d0394b03949039470394503943069410493f0693d0693b0693706935049330392f0692d0392b0392703925039230d86f0a8670384f1184d03847038450483f078370382f038270681f0681710a4803a4003a3808a3004b5f0ab5e04b5b04b5704b5304b5203a5f08a5b03a5708a5303a3f03a3d04a3b04a3a03a3704a3603a350495b0393f0493b04937049330892f0392b03927069230a85f0a8570483f048370882f038278801f870170aa6e05a6a05a660aa6203a4e07a3e0692d0692906925069210a8660484e0883e0482e0681604c6f0ac6e04c6b04c6704c6304c6203b6f08b6b03b6708b6303b4f03b4d04b4b04b4a03b4704b4603b4504a6f0aa6e04a6b04a6a04a6705a6604a6304a6203a4f03a4e03a4d04a3f0aa3e04a3d0494f0494b04947049430693f0393b03937069330492f0492d0492b0492a06929069280492704926069258612404923049210a86f0a8670484f048470883f038370482f0482d04827850250681f06817a735fa535ba4357a2353a125f9f25b992578c2538b23f8a23b89237842330693f0693b06937069330692f0692b06927069237e05f6e0575903f220371602f0b0270681f0681704d6f04d6d07b6f07b6e07b6d07b5f07b5e04b5b04b5309b5207a6f03a6d07a6b07a6907a6703a6507a6308a6109a5f09a5b09a5709a5304a3f07a3b07a3704a330995209c6f09c6b09c6709c6303b6f09b6e03b6708b6308b6203b4f08b4b03b4708b4303a6703a6608a4f04a4e08a4b07a4a08a4707a4608a4304a4208a3f08a3e08a3d099620ac7e0ac7207c6d04c6907c6504c6103b6d08b6903b6508b6104b4e03b4d03b4504b420aa7e05a7a05a760aa720ba6e0aa6d0ba6c09a6a07a6907a6809a660aa6509a640aa6207a6107a6003a4603a4504a3e04a3d0a9720a8760a8660883e0ac7e04c7204c6d04c6904c6504c6103b6d08b6903b6508b6103b4d04b4a04b4603b450aa7e04a7d0ba7c04a7a05a7604a7509a7404a720ba6e04a6d0ba6c04a6a04a6904a6809a6604a6509a6404a6204a6104a6003a4e03a4d0aa3e04a3d0a9720492a069280a8760a8660883e 17 131071 7 127 11 2047 20 1048575
def cc_34_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x90f445bb21cc5032d7d31bb5d1d02adfa26c4e338a984debe505957aae71435098e346589fcd8ebca74c439a31b170c2d853f626cc902d067682f5110fb051d81b360036 0x4c6f04c6b04c6704c6303b6fc136e03b6b03b6a03b67c036603b6303b6203b4f04b4e03b4d03a6f03a6b03a6703a6303a4b04a4a03a4903a4703a4603a4303a4103a3703a3603a358b1620d86f730670484f048470383f0383d03837bf0350382f0382704d6f04d6e04d6d03b6f08b6b03b6708b6303b5f03b5d07b5b07b5a03b5707b5603b5507b5307a6f07a6d07a6b05a6a07a6705a6607a6507a6303a5f03a5d07a5b05a5a07a5707a5603a5503a5407a5304a3f04a3e04a3d0a9620a86f0a8670785f078570883f038370782f0782704c6f07c6e04c6d03b6f08b6b03b6708b6303b4f03b4d04b4b03b4703b4504b430aa6f07a6b05a6a0aa6705a6607a6304a4704a460aa4504a3f04a3e04a3d0a9620a86f0a8670484f048470883f038370782f0a82707d6f07d6e07d6d07b6f07b6d04b6b07b6707b6504b6303b5f03b5d04b5b04b5907b5703b5504b5304b5103a6f08a6b08a6903a6708a6308a6103a5f03a5d08a5b04a5903a5703a5504a5304a5103a3f03a3704a330a9620a86f0a8670a85f0b85d0a8570a8550483f078370882f0382705c6f05c6e04c6b05c6704c6305c6203b6f05b6b03b6705b6303b4f03b4704b4305a6705a6605a6505a4707a4605a4505a3f08a3e05a3d059620592a069280586f058670484f078470883f038370582f0582d058270982505d6f05d6e05d6d05b6f05b6e03b6d03b6c04b6b04b6903b6703b6504b6305b6204b6105b5f05b5e07b5d04b5b05b5705b5504b5305b5203a6f03a6d04a6b04a6903a6703a6505a6304a6103a5f05a5b05a5903a5705a5308a5103a3f03a3704a330596206960059520586f0986d05867058650585f058570483f078370882f0382707b5f04b5b07b5704b5303a5f08a5b03a5708a5303a3f03a3704a330a95f0a9570a9530493f0793b079370892f03927089230a85207c6f04c6b07c6704c6303b6f08b6b03b6708b6303b4f03b4704b4307a6f0aa6e07a6d07a4707a4607a4507a3f08a3e07a3d0a9620a86f0a8670484f078470883f038370782f0782d0782a07827078260c825b802407c6f04c6b07c6704c6303b6f08b6b03b6708b6303b4f03b4704b430ca6f0ba6e0aa6b05a6a0aa6705a660ca630ba6203a4703a4604a3f04a3e159620a866078460883e0782e07c6fbd46e04c6b07c6704c63bc46203b6f08b6b03b6708b6303b4f04b4e03b4d03b4703b4504b4304b420aa6fbb26e07a6bba26a0aa67b926607a63b726203a4703a4603a4504a3f04a3e04a3d8a1628006f0a8670484f078470883f038370782f1802d0c827b602505c6f07c6d04c6b05c6705c6504c6303b6703b6603b6504b4f04b4e05b4b05b4a05b4707b4604b4304b4203a6f03a6d03a6b03a6703a6503a6303a4f03a4b03a4303a3f03a3d03a3b03a3903a3703a3503a3303a31059620593a069380586f058670484f078470583f0583d05837098350382f0382703b6e04b4e07b4a07b4604b4203a3d03a3903a3503a310b96211932069300b86e0484e0b83e0382607c6f07c6d04c6b07c6707c6504c6303b6f03b6e03b6d04b4f04b4e07b4b07b4a07b4707b4604b4304b4203a6f03a6d03a6b03a6703a6503a6303a4f03a4b03a4903a4303a4103a3f03a3d03a3b03a3903a3703a3503a3303a310b9620b86f0a8670484f078470b83f0b83d0b837b30350382f038270cc6f0bc6e0cc6b05c6a0cc6705c660cc630bc6207b6f04b6b07b6704b6307b4f07b4d03a6f03a6b03a6703a6303a4f03a4d03a3f03a3b03a33119620d86e03846078360382603c6f03c6e03c6bb446a03c6703c6603c63b246207b6f04b6b07b6704b6303b4f03b4eac34d03a6f03a6b03a6703a6303a4f03a4e03a4d03a3f03a3e03a3b03a3903a3304a3203a31891620d86f710670384fb104d03847038450483f078370382f0382704d6f04d6e04d6d03b6f08b6b03b6708b6303b5f03b5d08b5b03b5703b5507b5304a6f04a6b04a6a04a6705a6604a6304a570da5604a5504a3f07a3e04a3d0a9620492a0a86f0a8670785f0c8570883f038370482f0482704d6f04d6e04d6d04b6f04b6b04b6904b6704b6304b6104b5f04b5d04b5b03b5904b5704b5503b5303b5103a6f08a6b08a6903a6708a6308a6103a5f03a5d08a5b08a5903a5703a5508a5307a5103a3f04a3b03a370a9620a952069500a86f0b86d0a8670a8650a85f0b85d0a8570a8550483f048370882f0382704d6f04d6e04d6d04b6f05b6e04b6d03b6b03b6904b6704b6504b6304b6203b6103b6004b5f05b5e04b5b04b5904b5704b5304b5204b5103a6f03a6d05a6b05a6903a6703a6505a6308a6103a5f05a5b05a5903a5705a5308a5103a3f04a3b03a370596206960059520586f0986d05867058650585f0985d05857058550483f048370882f0382704c6f07c6e04c6b04c6704c6304c6203b6f03b6b03b6703b6303b4f03b4e03b4d03b4703b4507a6f0aa6e07a6b05a6a07a6705a6607a6307a6203a4703a4603a450a9620a86f0a8670484f048470383f038370782f0782d078270c8250aa780ba7005a640a8640bb7c0ab7408a4c05a3c0a8740482404c6f04c6b04c6704c6303b6f08b6b03b6708b6303b4f04b4b03b47ab26f0ba6e0aa6b05a6a0aa6705a66aa2630ba6203a4f03a4e08a3f07a3e851620a8660484e0883e0482e04c6faf46e04c6b04c6704c6304c6203b6f08b6b03b6708b6303b4f03b4d04b4b04b4a03b4704b4603b4504a6fae26e04a6b04a6a04a67ad26604a6304a6203a4f03a4e03a4d04a3fac23e04a3d841620492a069287f06f0a8670484f048470883f038370482f0482d04827a902504d6f04d6e04d6d04b6b05b6a04b6905b6705b6604b6304b6105b5705b5605b550aa6f05a6b05a670aa6307a5f03a5d0aa5b0aa590ba5703a5507a530aa5104a3f07a3b0aa3907a3704a330aa310495b049590493f0693d0693706935049330692f0692b06927069230986f058670785f0b85d0b857158550483f078370a82f0d8270681f0681704b5f05b5e04b5304b5204a3b0595f0595b05957059530493f0493b04937049330a92f0a92b0a9270a9230585f058570483f048370982f098270981f0981704c6f05c6e04c6d04c6704c6504c6304c6204b6705b6604b6504b4f04b4e04b4d05a6f05a6b05a6705a6304a4f04a4b04a4704a4304a3f03a3d04a3b0aa3904a3703a3504a3304a310494b0494704943049370493606935a61340692f0692b06927069230586f058670484f048470483f0483d04837098350982f098270681f0681704d6f04d6e04d6d05b6f05b6e0bb6d05b5f05b5e04b5b04b5904b5305b5204b5105a6f03a6d05a6b05a6905a6703a6505a630aa6105a5f05a5b05a5705a5304a3f07a3b07a3704a330596f0596e0696d1996c0493f0693b049330692f0692b06927069230586f0986d05867058650585f058570483f078370982f098270681f0681707b6e04b4e03a3d08a3903a3508a310494d069450693d0693906935069310986e0484e0483e0d8260681604c6f04c6d04c6b04c6a04c6705c6604c6504b6f0bb6e04b6d04b4f04b4e04b4d0aa6f05a6b05a670aa6304a4f04a4b0aa4904a4704a4304a4104a3f03a3d04a3b0aa3904a3703a3504a3304a310494f0494d0494b04947069450493b069390692f0692b06927069230986f058670484f048470483f0483d04837a30350a82f0d8270681f0681703d6f0ad6e03d6d0ab6f05b6b05b670ab6303b5f03b5d03b5b04b5903b570ab5503b5303b5103a6b05a6a03a6903a6703a6603a6303a6103a5703a5603a5503a3f03a3b03a3703a330395b069590693f0693b06937069330392f0692d0392703925039230986f0b86d058670a8650385f0385d038570a8551183f118370382f038270681f0681705b5f05b5b05b5705b5303a5f05a5e05a5305a5203a3f08a3b03a3708a330d93f0d93b0d9370d9330392b0585f058570983f098370882f0982d03827098250981f0981705c6f05c6b05c6705c6303b6f05b6e03b6d03b6703b6505b6305b6203b4f08b4b03b4708b4303a6703a6603a6505a4f04a4e05a4b05a4a05a470da4605a4304a4205a3f0aa3e05a3d0694f0694b06947069430393b0393706933059270592606925a01240586f058670984f098470883f0983d03837098350582f0582d05827098250681f06817 17 131071 6 63 11 2047 20 1048575
def cc_34_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x86810c061413fcb7f02fd05f613e817c82f901f203e407c80f709ee03d817b00f601ea0bd407a02eb25d603a816f96cb5166c222b3d1c4bbc397801c 0xcb1346e918328511c64b4e12567011f37c8c80928ac91446f09f0124f5260a4dc0320240d3504d1a6248d93506889233c4919c468d3240690a03404a196040cb1206a0a53445199e27cce1326689733048924084c803a650113204d1b44b4d82566b9273589080927a0493a0249b3544d592268910526382539cda9cc6cc04a4d02525012919c848adb24405cb7012588092aac6154024a70125341127c04932048970124b51c0c40481a0340c02ed7c156b60ab5705da980e97c114b6f925a01d2bbe09580747e08a3b01d1b8228cc072be0a95705ca9bd44fde2276e8137628998224bc0724e089234682902f1bc158d60ac6705e3180edbc076da08b6b8f9b500ed9e4c6cc03b6501da7822d2c0768e08b4301d3780e9b8074db2424f0252702292d6e495222479092302290c0948408a3f9011f47c8f5182c40b86f0543397413c6e08e0883f01c1b8220bc3205b1d02a8c013c18099f404ac402401eb7012d74096b204b55025a880e974074b203a5501d2882e588170dc0b85e0241b00e09807ade03d6e01eb6812dbc096d604b69025b3812d8c096c204b5f025ae812d6c096b204b57025aa812d4c096a203a6f01d3680e9ac074ce03a6501d3180e97c074ba03a5b01d2c80e95c074aa03a5301d2880e8ec0747203a3701d1980e8c4172c40b86f0543382e17c170ba0b8576102a8120fc0906e0382f01c1380f5bc07adc03d6d025b7812db4096d604b69025b3812d94096c604b61025af812d6c096b204b57025a9812d44074de03a6d01d3580e9a4074ce03a6501d3180e984074be03a5d01d2d80e95c074aa03a5301d1d80e8dc0746605962034b00165480b0de0986d02c338161940b0be058570241f8120dc0705e03827026378131ac098ce04c6306db782edb81d6d605b6a075b3816d981b6c60bb62025a7812d38074de03a6b01d3380e98c0749603a4701d2180e8dc0746a1196206c370121380707c03826 15 32767 6 63 11 2047 21 2097151
def cc_34_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xc20b080be12d499485f57617184061013934e013804d04f8f3a10e413510c832f0cb812d04a8310683430910240070818105040c20204002 0x7e92a3fc93009498fd244024260e8110096b8fe3547e13201e8f00d2500485c1c82a0120b0110480bc6f04e3582719c178c603b6f045b5826da8076ce09b6601da7822d2c0768e08b4301d3780e9ba0849e04a4e8112581e92a0048e07a467d9218129081147e05a3e4c0b102e1b8150cc5e04e1c0230220f80706c0882e02daf816d6c0b6ae05b5301d2b80e958074aa05a3f02d1d8168dc0b4660395f02cab81654dee27ef413b7809bb9c4cc0b25e0592b01c938161480b05403c5f01e2f017174076bc03a5f01d2f00e96c074ae03a5301d2901693c0b49605a4702d2180e57c072bc0395701ca980e5480729e0394701ca1bd84bde6256ee1277309180e1480b08403b6e025b5016d98076c404b4e025a6bdc9a9ec4cc03a3d0451c80e8d4094620494a790a481251809282049360409aa5c189ca288f436a799b3012939e449aeb2450252102e5b8172c408146758a28224f8112640492e02496a581880749805a407189801a101c426003b68779b03844800d06005a4c7009804610007498df130750200124b1ba26011a4c751203704c0078dc05c6a02e3300f189d669c0934d781353b8999da49c03a4d01d260169240748aec242045208229000929c0494d0249f3ac4e409264e41316d898250189d208406840719223685500d030e123405cae3605100d030d5154728a6350511a4268e22506889a33451198288dd030 14 16383 6 63 11 2047 21 2097151
def cc_34_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc3ef20b812e00b316b8591763c2891a0c68205fc37f01f427911c097001c005a596805a016415708fd816a44c30f10381071c1c0001c000 0x2b1b8098c403b6e025b5016d98076c404b4e025a68229240948203a3d0451c80e8d4094620a962056378271ac138ce0ac6301db780edb4116d608b6a01db3826d98076ca03b4f045a580ed1c1168603a6f01d3700e9b41149f1e24e045258229281148e0ca46045218229081147e08a3e0451e82a5881104c030248d9ae01ed5009478088248d92c0129400f4880484c828220129700f49004a408082e020150078fa08c7a04e3b00f1d4076fc04b5e8e1ad0f8d58096a405b4e01d3f00e9f6344bc08a5a8c92b0229481149c08a4d04d2602a5c8150fc0a8763002f0f01581109c038460441f0220b811058611447b89e438972144a8f424c024964344901124003b5c045a844c9007a2b8f013c0342844851228498e323c888aa4484f1a825911244024a6424511b4279133540252e420951ce499101640449642c490092400681805637013188076dc04b6a02db300ed880969c04b4d0453502a9981149204a4101d1e8228e40746a04a31870a48125040927b0d1390409a82a1880926804a44848aa00f1b8098d405c6601e3102adb8156c408b4e045a680e9b4114d40aa6601d3280e9340b49203a45045208228e4114620494d040a2c2c50614273081310543102b1bc158d60ac670563180edbc076da08b6b045b500ed9c156cc03b6501da7822d2c0768e08b4301d3782a99c154c71724f8b125c5491e1e48608a3f01d1b8228cc072de0396e01cb682253e1829c0894b044a502251e0e28c08943044a10224fc1127c0893d7c89e02a1880747808a30024a040c960094a007a44828223fc912066b807b540251e17c170760a80882c0441200ed70116a004a5c03d243f89000d2a10105c 14 16383 6 63 11 2047 21 2097151
def cc_34_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xf52ae9ede29dd8a8d022c4edc14eb7e6abb1a4db99ec92dc8c5a82297b5b6eb36a1265925ddf599155514fd642b53dd3336a3244282927821d69122d08670021 0x98de04c6d026358131a8098cf4446602632812dbe866dc04b6d025a7812d380969a0ba6f06d3583699c174c604a4f02525af09240948e04a43025208128fc0747a04a3ba111c8128dc0746a04a3302518a88588170de770670242781211c0907e0483d0241bcfc0d43e05e0d827026b78135b40fad607d6903eb38135940fac60ad6101db780edb8076da07b5f03daf012d6c0f6ae04b53055a900e9bc074da03a6b01d3480e99c074ca03a6301d3080e96c074ae03a5301d1f80e8f40747603a3701d1a80e8cc152a40786f0643681e19c0f0ca0a85f0542b8120fc0f06e0382f01c1382b5bc11adc0ab6f04db5826d9c156c60ab5f03dae82ad6c096b20ab5703daa82ad4c096a203a6b04d3500e99c074cc03a6301d2b80e9540747e03a3b01d1b80e8cc152c40a86e01c2f00e09807adf3756e01eb682edbc156d60ab6705db180ed7c076ba03b5b025ac80ed5e7a6aa03b5301da880e9ae744d403a6901d3380e998074c603a6101d2b80e958074aa03a3f01d1d80e8dc07466a116205c3782a19c070be0385d01c2bcf0154d207e4b03701c1780e09c07ade05d6e01eb6816dbc0b6d605b6702db180ed7c076b603b5701da980e99c074cc03a6501d2b80e9580b4ab2725402d1f8168ec0b46e05a3302cb10164a80b0de0586701c2f80e174070ae0985504c1f8260dc0b05e0582703e378131b80b8d603c6a01e3380f198098c604c6203db7812dac0b6d405b6702db3012d8c0b69e05b4e02da680e9bc074ce08a6301d2780e9340f49607a4901d2380e9140f48608a4101d1f81e8ec0f47203a37025198228c41b2c40986f02c3381e13c1909a0784703c228120fc0f06e0882f01c1380ed98074dc04a4e03d2501e918094840996204c3700e198d009c4904601c1f00e0d81105c0ac6f02e3581719c158c603b6f01db680ed9c076cc03b6501da780ed2c0768e03b4301d3780e9b8074da08a4f0252702292c0f49408a4703d2302290c094840a96204c3781619cce09e4804701c1f80e0dc1105e0882d0441502209c1104d38025018120171bc0b8d605c6702e3180edbc0b6dc03b6d01db380ed940b6c605b6201da7822d2c0768e08b4301d3380e998074ca05a4f06d2701692c0b49405a4706d2301690c0b48405a3f0451f0168f4072d60694f034a581a51c0d2860693302c3781619c1309e098470441f8220f40706e0983502c178160b40b04e098250340f81a05c138de05c6b02e3382718c076de03b67045b180ed3c1169603b47045a180e99c074cc09a4f0252702692c0f49409a4703d2302690c0948408a3f0451f0265880b0cc0883e02c170371bc0b8d605c6706e3180edbe746dc03b6d01db380ed94116c71f36201da7822d2c0768e08b4301d3380e998074ca0da4f0252701692d744940da479c92301690c0948408a3f9b91f47c8f53e2c53612a034940261bc0b0ce6604f238238220fc3c07a038370601a8160bc3605a098279a81282f1b80b8d405c6605e31013178098ba05b6a02db303ed68096b20fb56025a883ed181f68a03a4d01d2480e9140748203a3901d1883e5881f2a41285d07c2a84a1342508a1283d0941a8131a80b8cc04c5d0262d03f158098aa0bb6e025b5016d98096c40fb5e025ae812d380969a03a4901d2080e8f40747203a3501d1883e5881f2a40484d094228120f42506a05c5b06daf816d6c0b6ae0db5307da783ed2c1f68e0fb4301d2f80e96c074a603a4f01d1f80e8ec0746e03a33034af8365780b2b605957034a981a5480d27e0693b0349b81a4cc0725e0392b01c9380e48c130be0585707c2783e11c2307e1183701c1780e09c0d03e0681702e2d836d7c0b6b605b5706da9cccd3c1f6960fb47991a180e97c074b603a5301d2780e8fc0747603a3701d19a7854a622840985f02c2b84a13c1f08e6503f2301b80e0bc0704e04d6f026b70175ac0bad405d6702eb301f58c09ac407b6f03db7012dac0b6d405b6702db3012d8c1b6c403b5701dab00ed54074de03a6b01d3180e97c074ba03a5b01d2c80e95c074aa03a5301d2880e8fc0747a03a3b01d1c80e8dc0746a03a3301d18842588130de0586703c2f81e1740f0ae0c8550241f8320f40f06e0783501c1780e09c1b8be05c5b02e2b81f14c074be03a5b01d2980e93c0749603a4701d21a74548130be0585703c2783211c0705e03827025af812d6c096ae04b5301d2f80e96c074a603a3f01d1d80e8dc074669c15204c2f81615c0907e0483701c1780e09c0bade05d6d04db781edb4136d604b6904db381ed94136c604b6104daf816d6c0b6ae09b5301d3780e9b4074be03a5b01d2980e8fc0747603a3701d19826548070cc0985e02c2b1900f88606c0382e01c130131b8098da09c5e02e2d017158138a409a6a02534826998094c209a4604d2280e534072920394501ca0826148096da04b6a04db3012d94134dc04a6d04d2f0129680b4ac04a520251f0128f40725a0392901c9280e484130a405c5f02e2b82714e564be09a5b04d2bca894c1b49e05a4b02d2383690c072be0395701ca980e53c072960394301c9780e4ac0724e039234d02100f5bc07add2056d01e374c11b0076de03b6e979b6cb8db0076d603b6901db380ed94076c603b62025b0cb4d801b6be05b5b02dab836d4c074de03a6e01d3680e97c074bc03a5b01d2c80e94e4c4a403a5101d1f80e8ec0746e03a3301cb101a581322a40386f01c374b01b6520d80386701c3280e188130be058573181f9080dc0705e1d02d01c1380e094078be03c530552f82a96c154ae0aa5302d2781692c0b48e05a4302ca102617c150bc0985704c2901613c0b08e0982f04c1380f5bc07adc05d6d01e3700edbc076dc03b6b01db380ed8c076c405b5f02dad816d5c0b6a603a6f01d3702a9b64e4d803a5f01d2f00e9741547e08a3b0551b8228cc072c40595201c3780e1b8070ce0386202c2f81615c1307e09837044178260b4130540982705413026095f004803b4c045a001e9120a0480ad7e026b900f1f8098f405c7601e39013178098ba03b7d045bd02add8076ea08b59025a880ed341169203b45025a080e9f8074fa04a5a0452c822960094ac04a52025288129400948c08a4503d220228f81147a0a97202426c941141105a0882a8f01402209a3404b0c0240252e40409007afc04d7a02ebb00f5c8158fc0ac720462f023174076fa08b7a055bb00edd4076ba05b5901daa822d441169208b4101d3f00e9f4094bc04a5d0252e0129380f49408a4903d240129081148208a400451f0228f4152e52305d1f02a8220b4110540c828044134640960e04803c6f01e370131ac098d407c670263301f18c078c407b6f03db7012dac0f6ce04b6305db101ed3c0f69c07b4d01d378229ac074ce03a4f01d2681e92c0b49203a4701d2281e90c1148203a3f03d1d81e8e40746e04a3304518842588170de0a86703c278321340f08e078450241f81e0dc1105e0382702e378171ac0b8ce05c6301db780edb8076da03b6701db280ed3c0769603b4701da180e99c074cc03a6502d278129380b49605a4a02d2381e9180b48604a4202cb10164a80d2500586f02c3382613c1308e0383f0441e80e0dc0706a0582f02c1681609c1304a05c6f02e3581719c0b8c603b6701db300ed940b69e05b4b02da3816d0c074de03a6e01d3682293c1149608a47045218165880b2740586f02c3382613c1308e0583f02c1b8220bc1105a0882a044138220981304af9024 16 65535 6 63 11 2047 21 2097151
def cc_34_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4319d1c92aa8a2280e57cd0712f6a1c5faa581e5410486f3caf359c2b2a26d11e621525096f08440705001c 0x4c6b03e3381318c076de0ab6e045b580ed9c116c608b6201da781ed2c0f69403b4703da3012d0c114de04a6e0453580e9a8074ce03a66025318129880749e03a4e03d258169280f48e07a460252180e9080f47e07a3e03d1e82a58811254069280543782a19c0909e078470441f8220f40706e0d835044178220b41104e0d825026b78135b8096d607b67025b181ed5c0b6aa0ba6f04d3582699c174c60ca5f01d2e83296c114b20ca5701d2a83294c114a204a3f03d1d81e8dc094661596205c3701e1780f06c0d826026b78135b809ada04b6ba89b5012da40f6cf4b366025b1812d840f6af4b356a81aa82e9bc1b4d60da6705d3181e97c074ba0da5baa12c83695c074aa07a535b9288128fc0f476bd23903d1b8128cd5e462a716205c379e019c0f0be5705d0642bd4c1540907e078371001783609c09ade04d6e026b6812d9c0b6cc04b65025ab82ed58096ab4535402d378169ac0b4ce05a6303d2f82a96c154ae07a530251f8128ec1547204a37025198128c40b2c40493a02c3781619c0f0be098570241f8120dc1305e09827025b7816db8096da04b5f02daf012d4c096a404b5102d3780e9b40b4d605a6902d3380e9940b4c608a6102d2f81696c0b4ae05a530251f8128ec0946e04a3302cb101a5800b2a40586f04c3681619c0b0ca0585f02c2b8120fc0906e0982f04c13816da80b6cc03a6e02d35016998074c404a4e01d2500e9180948404a3e04cb10161980908c0883e044170131bc158dc04c6702631813188076de05b6b02db500ed9c0b6cc08b6301da7812d380969603b47025a1812d08074de03a6e02d358169a80b4ce05a660453180e9880949e04a4e0252580e9280748e03a46025218129080947e04a3e0251e82a588130de058670242781211c1107e03837044178220b41104f4f0250263781319c098c605b6702db3012d3c0969c09a6f02d3581699c134c604a4f0252581291c0948609a3f01d1e8268ec1147209a3701d1a8268cc114620996202c330121380907c0a82e02637d451b8098da04c670263281318c098c404b67a81b3012d940969e04b4e025a682a9bc0b4d605a670553181293c0949604a47025218128fc0747a04a3ba711c8128dc0746a04a3302518a94588092740693804c3781619c0909e048470241f8120f40906f4d0350541784809c09ade04d6e026b681317c098bc04c5d02d378169ac0b4d205a6702d3182a9840b4be05a5b02d2b81694c0f49e07a4b03d2381e90c0b2c40595202c3781619c0b0be0585703c2781e11c1305e0982702db5016d98074dc05a6a02d3300e9880749c07a4a03d2300e9080b47c0996202c330121381107c0882e03e3782b1b8098d604c630563100edbc0b6d605b6a01db3816d98116c603b4f03da581ed280768e07b46025a180e9bc074dc04a6b0253501699c094cc08a6301d3100e93c0749c07a4b03d2501e91c0f48c04a4301d210168fc0b47c05a3d054b10261bc0b0ce0484f03c238220fc0706e0882f0441682209e9404a04d6f026b70135b40b6de05b6e03db6816d7c0b6bc04b5b025ac812d4c0b6a404b5102d3782a9b40b4d605a6902d338169940b4c60aa6102d2f81696c0b4ae05a530251f81e8ec0f46e04a33024ad81a4ec0d25e0692b0349381a48c0b0de0986d02c338161940b0be058570241f81e0dc1305e098270340f81a05c09ade04d6d03db781edb40f6be04b5b025a98269bc074da09a6b0453482699c074ca09a630453082697c0b4b605a5704d298128fc0f47607a37025198265480b0cc0585603c1b02a0b809ade04d6e026b681edbe966dd4336d03dafd2cd78096b604b59025a9d10d48096a20aa6f01d368169ad744d205a6701d3282a98e924c20aa5f02d2d81695c154a604a3f03d1d81e8dc0946748162034b0290548130df4706d02c33940194130be058570241f81e0dc1505e100270262f81314c154be0aa5b0552b82a94c0b49e05a4b02d2381690c0b2840985f04c2b81613c0b08e0982f04c138135bc09adc04d6d025b7816db8096db4536c025af816d78096ba05a6f02d358169a40b4ce05a630553081697c0b4b605a5702d298128fc0947604a37025198165880b2a40586f02c3381617c0b0ae0483f0241b8260bc1304e04b6b025b5012da4096ce05b66025ab816d58096aa0aa6f02d3581699c154c607a5f01d2e81e96c114b207a5701d2a81e94c0f4a204a3f0251d81e8e40946e04a330251882e588130de0586703c2f81e1740f0ae0c8550241f8120dc1505e0c827026378131ac098ce03b6f055b7022dac076ce08b63045b100ed3c0969c04b4b01da3812d0c0968408a6f055370229ac074d403a6701d3302298c0f4c404a4f0252701292c0749403a4701d2301290c0948404a3f0251f0128f4152c40a86f0543381213c0908e0883f0441e80e0dc1b06a0882f0441682209c1b04a0db4c045a000e9101b04808b4806da200e9301b06804824026378131ac098ce0bb6f03db7012d3c0969c0ba6f04d3582699c174c604a4f0252581291c094860da3f01d1ed048ec114720da3701d1ad008cc11462a316205c370121380907c0d826 16 65535 6 63 11 2047 21 2097151
def cur_34 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_34_10 (Nat.sub p 320)) (cc_34_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_34_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_34_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_34_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_34_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_34_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_34_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_34_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_34_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_34_0 p) (Nat.blt p 32)
def f_34 : Nat → Nat × Nat := unpackForestF 0xa9a59a985500b5fa6c6ea6b66a7825a6a39a683500b5ba3b5ea5025a3a61a3962a386d00b57a2b6c9fc669fb6e9fa39a023ba02339f83500b539e3559e05500a5f9ab6e9aa469c0259aa3e9a92a9a82500a5b98b4f98b439894294c6c94b6d94b6c94b609486d9525f952539486c00a5793a6c62366928456224f9185d62247622466223e6223d8f24e6202a8cb5a8da588ca5e8ca566202783a4f83a4b83a478a24c883548913c88a448816483a4386949869398394e841418413984954841318394662026828447da4f81b5c7da4b8085c7da477fa4c7e3547ea447e2647da436202562a5a62a567b26a7b2666293f7936a793667924d6293b74a6a77b6074a6674a4e74a42749397524074842629376336a633667294c632456e25a712506e2566e23e6e2326e13e6ea306e0326324463a5a6cb5063a5663a4e63a42639356514a692406914065146681286513e651326512e65122659206502263934641346384a63154629336202400a53610555fb6e5fb665f83500a3f5b46e5b4625b26e5b26a5b2665c0245b2625b02500a3b58c6a5983558c625884d00a3754c6e54a6e54a6654a3e5526f552635482500a334235f531344235b4235751835423534225f501244225b4d46c4d36c4d3604d16c4d06c42257468254713f4713b4a84c4713747a44491344795448134478144713346824422534223f4223b422374381f43817429244282542233009523f3553f2593f23b3f2333f1620085f36b6f36b6d36b633cd7c36b5f36b5336a613a37c3a27036a3f3947036a373836136962369523685e008572cb6e2cb662ca6f3402433a3e2ca6b3257c3207c2ca672f245309442f0262f9492f0242ca632ca392d8242d2632c9620083f1146e2b0242aa391146b1146a28c6c28a601146627a391146311462264691126f2425e248242423e1126b21d7c21c7121c702187c112671c25e1c25d1c25c1c2551e95c1c0261c9391d1541c9311c024112631b2381857a19c78198641837e18824182721124f145721437e16034143721427e14a5c1427211243112411225c1202411a6311162008370ac6f0ac630ab6a0ab660aa6e0aa6a0aa660aa620aa4a0aa460a9620a86e0082f09b480146b08b70014670136a013620134a0126a011620213f0213b0213702a4403134029540213301a6001066008270003f 9 11
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 fullMask g_34 ep_34 341 bds_34 (dagTraceF fullMask rootStock 10 f_34) (cur_34 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 341 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 341 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 341 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 341 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 341 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 341 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 341 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 341 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 341 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 341 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34_10 : treeBlockF 320 341 (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 341 (dagTraceF fullMask rootStock 10 f_34) cur_34) = true := by decide +kernel
theorem nj_34_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 341 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_34_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_34_1 h1 h2)
theorem nj_34_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 341 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_1 (fun _ h1 h2 => treeBlockF_at nb_34_2 h1 h2)
theorem nj_34_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 341 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_2 (fun _ h1 h2 => treeBlockF_at nb_34_3 h1 h2)
theorem nj_34_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 341 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_3 (fun _ h1 h2 => treeBlockF_at nb_34_4 h1 h2)
theorem nj_34_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 341 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_4 (fun _ h1 h2 => treeBlockF_at nb_34_5 h1 h2)
theorem nj_34_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 341 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_5 (fun _ h1 h2 => treeBlockF_at nb_34_6 h1 h2)
theorem nj_34_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 341 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_6 (fun _ h1 h2 => treeBlockF_at nb_34_7 h1 h2)
theorem nj_34_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 341 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_7 (fun _ h1 h2 => treeBlockF_at nb_34_8 h1 h2)
theorem nj_34_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 341 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_8 (fun _ h1 h2 => treeBlockF_at nb_34_9 h1 h2)
theorem nj_34_10 : ∀ i, 0 ≤ i → i < 341 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 341 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := block_join nj_34_9 (fun _ h1 h2 => treeBlockF_at nb_34_10 h1 h2)
theorem nc_34 : ∀ i, 0 ≤ i → i < 341 → (dagCheckNodeV4 fullMask g_34 ep_34 bds_34 341 (dagTraceF fullMask rootStock 10 f_34) cur_34) i = true := nj_34_10
theorem lb_34 : LowerBin fullMask rootStock g_34 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def wg : List Gate := [⟨GateOp.or, [0, 4]⟩, ⟨GateOp.and, [1, 6]⟩, ⟨GateOp.and, [2, 7]⟩, ⟨GateOp.or, [3, 0]⟩, ⟨GateOp.or, [2, 7]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.and, [9, 5]⟩, ⟨GateOp.and, [10, 11]⟩, ⟨GateOp.and, [12, 13]⟩, ⟨GateOp.and, [0, 3]⟩, ⟨GateOp.or, [14, 8]⟩, ⟨GateOp.or, [16, 15]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4008241832 * 2 ^ 32 + 3938495104) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4008241832 * 2 ^ 32 + 3938495104)) (12 - 1) := by
  rw [show canon fullMask (4008241832 * 2 ^ 32 + 3938495104) = g_34 by decide]
  exact lb_34

end PEqualNP.Outside.L_meta_88253

theorem PEqualNP.Outside.L_meta_88253 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241832 * 2 ^ 32 + 3938495104) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241832 * 2 ^ 32 + 3938495104) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_88253.table2_from_lowerBin (4008241832 * 2 ^ 32 + 3938495104) 12 PEqualNP.Outside.L_meta_88253.root_lb PEqualNP.Outside.L_meta_88253.wg 17 rfl PEqualNP.Outside.L_meta_88253.wfits PEqualNP.Outside.L_meta_88253.weval
