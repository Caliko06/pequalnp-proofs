import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_87925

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

def m_0 : Nat := 0x202020202020202
def s_0 : List Nat := [0x2000200020002, 0x20200000202, 0x2020202]
def g_0 : Nat := 0x200020202
def ep_0 : Nat := 0x2020000000002000002000000000200020000000000000000000000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x202020202020202 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x202020202020202 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0xa0a00000a0a
def s_1 : List Nat := [0x20200000202, 0xa0000000a, 0xa0a]
def g_1 : Nat := 0x20000020a
def ep_1 : Nat := 0x20800000000000000000000000200000008000000000000000000000002000002000000000000000000
theorem epk_1 : ep_1 = edgePack 0xa0a00000a0a g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0xa0a00000a0a &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xcc000000cc0000
def s_2 : List Nat := [0x44000000440000, 0xc0000000c0000, 0xcc0000]
def g_2 : Nat := 0x40000004c0000
def ep_2 : Nat := 0x48000000000000000000000000000000000000000400000008000000000000000000000004000000400000
theorem epk_2 : ep_2 = edgePack 0xcc000000cc0000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xcc000000cc0000 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xf000f000000000
def s_3 : List Nat := [0x50005000000000, 0x30003000000000, 0xf000000000]
def g_3 : Nat := 0x10007000000000
def ep_3 : Nat := 0x60000000000000000000000000000000000000000000100020000000000010004000000000
theorem epk_3 : ep_3 = edgePack 0xf000f000000000 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xf000f000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xcccc
def s_4 : List Nat := [0x4444, 0xc0c, 0xcc]
def g_4 : Nat := 0x44c
def ep_4 : Nat := 0x48000000000000040800000000000000000000000000000440
theorem epk_4 : ep_4 = edgePack 0xcccc g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xcccc &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_6 : Nat := 0xf0f000000000
def s_6 : List Nat := [0x505000000000, 0x303000000000, 0xf000000000]
def g_6 : Nat := 0x107000000000
def ep_6 : Nat := 0x6000000000000000000000000000001020000000000000104000000000
theorem epk_6 : ep_6 = edgePack 0xf0f000000000 g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xf0f000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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
def g_7 : Nat := 0x2200022222
def ep_7 : Nat := 0x2220000000022000022200000002200020000000000000002000000000000000000000000000000000000
theorem epk_7 : ep_7 = edgePack 0x2222222222222222 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_7 : ∀ b ∈ bds_7, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_7 : Nat → List (Nat × Nat) := fun _ => []
def f_7 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 0 bds_7 (dagTraceF m_7 s_7 4 f_7) (cur_7 0) s_7 4 = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_7 g_7 ep_7 bds_7 0 (dagTraceF m_7 s_7 4 f_7) cur_7 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_7 : LowerBin m_7 s_7 g_7 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xa0a0a0a0a0a0a0a
def s_8 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_8 : Nat := 0x2000a020a
def ep_8 : Nat := 0xa0208000000020000020000000002000a0008000000000000000000000002000002000000000000000000
theorem epk_8 : ep_8 = edgePack 0xa0a0a0a0a0a0a0a g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_1
theorem sub_8 : ∀ b ∈ bds_8, 0xa0a0a0a0a0a0a0a &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := fun _ => []
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0x303030303030303
def s_9 : List Nat := [0x101010101010101, 0x3000300030003, 0x30300000303, 0x3030303]
def g_9 : Nat := 0x101010301030303
def ep_9 : Nat := 0x2020000000002000002000000000200020000000000000000000000000000000000000101010001000000
theorem epk_9 : ep_9 = edgePack 0x303030303030303 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_9 : KnownBin bds_9 := by
  intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_9 : ∀ b ∈ bds_9, 0x303030303030303 &&& b.1 = b.1 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_9, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_9 : Nat → List (Nat × Nat) := fun _ => []
def f_9 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 0 bds_9 (dagTraceF m_9 s_9 4 f_9) (cur_9 0) s_9 4 = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_9 g_9 ep_9 bds_9 0 (dagTraceF m_9 s_9 4 f_9) cur_9 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_9 : LowerBin m_9 s_9 g_9 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xcc00cc00cc00cc
def s_10 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_10 : Nat := 0x40044004c004c
def ep_10 : Nat := 0x48000800000040000000000000000000000000000400000008000800000000000000000004004400400040
theorem epk_10 : ep_10 = edgePack 0xcc00cc00cc00cc g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_10 : ∀ b ∈ bds_10, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xf000f000f000f0
def s_11 : List Nat := [0x50005000500050, 0x30003000300030, 0xf0000000f0, 0xf000f0]
def g_11 : Nat := 0x10007000500070
def ep_11 : Nat := 0x40000000000060000000200000000000000000000000000000000000100020000000200010004000500040
theorem epk_11 : ep_11 = edgePack 0xf000f000f000f0 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_11 : ∀ b ∈ bds_11, 0xf000f000f000f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := fun _ => []
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xaaaa0000aaaa
def s_12 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_12 : Nat := 0x220000222a
def ep_12 : Nat := 0x220800000000000000000000002200000008000000000000000800000022000022200000000000000000
theorem epk_12 : ep_12 = edgePack 0xaaaa0000aaaa g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_12 : ∀ b ∈ bds_12, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_13 : Nat := 0x4440000044c
def ep_13 : Nat := 0x800000000000000000000004000000048000004000000040800000000000000000000044400000440
theorem epk_13 : ep_13 = edgePack 0xcccc0000cccc g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_13 : ∀ b ∈ bds_13, 0xcccc0000cccc &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_14 : Nat := 0x4040000044c0000
def ep_14 : Nat := 0x48000000000000000000000000000000480000040400000408000000000000000000000404000004400000
theorem epk_14 : ep_14 = edgePack 0xcccc0000cccc0000 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2), (m_5, s_5, 4, g_5)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_2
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

def m_15 : Nat := 0xf0f00000f0f
def s_15 : List Nat := [0x50500000505, 0x30300000303, 0xf0000000f, 0xf0f]
def g_15 : Nat := 0x5070000070f
def ep_15 : Nat := 0x20800000000000000000000000200000008000000000000000000000002000002000000050400000400
theorem epk_15 : ep_15 = edgePack 0xf0f00000f0f g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_15 : ∀ b ∈ bds_15, 0xf0f00000f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xf0f00000f0f0
def s_16 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_16 : Nat := 0x107000003070
def ep_16 : Nat := 0x200000000000000000000000006000000040000000000000000000001020000030200000104000000040
theorem epk_16 : ep_16 = edgePack 0xf0f00000f0f0 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_16 : ∀ b ∈ bds_16, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xff000000ff0000
def s_17 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_17 : Nat := 0x150000005f0000
def ep_17 : Nat := 0x4a00000000000000000000000000000000000000040000000a000000100000000000000015000000500000
theorem epk_17 : ep_17 = edgePack 0xff000000ff0000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_17 : ∀ b ∈ bds_17, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xf0f0f0f000000000
def s_18 : List Nat := [0x5050505000000000, 0x3030303000000000, 0xf000f000000000, 0xf0f000000000]
def g_18 : Nat := 0x1010107000000000
def ep_18 : Nat := 0x60000000000000006000000000000000000000000010101020000000001010104000000000
theorem epk_18 : ep_18 = edgePack 0xf0f0f0f000000000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_6, s_6, 4, g_6)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
  · exact lb_6
theorem sub_18 : ∀ b ∈ bds_18, 0xf0f0f0f000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xff00ff00000000
def s_19 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_19 : Nat := 0x15007700000000
def ep_19 : Nat := 0x62000000000000000000000000000400000000000000100022000000000015004400000000
theorem epk_19 : ep_19 = edgePack 0xff00ff00000000 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_19 : ∀ b ∈ bds_19, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := fun _ => []
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xffff
def s_20 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_20 : Nat := 0x377f
def ep_20 : Nat := 0x48000000000000040800000000000032200000000000000440
theorem epk_20 : ep_20 = edgePack 0xffff g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_20 : ∀ b ∈ bds_20, 0xffff &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := fun _ => []
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xffff0000
def s_21 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_21 : Nat := 0x155f0000
def ep_21 : Nat := 0x4a000000000000040a000000000000100000000000000015500000
theorem epk_21 : ep_21 = edgePack 0xffff0000 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_21 : ∀ b ∈ bds_21, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := fun _ => []
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xffff00000000
def s_22 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_22 : Nat := 0x157700000000
def ep_22 : Nat := 0x6200000000000004000000000000001022000000000000154400000000
theorem epk_22 : ep_22 = edgePack 0xffff00000000 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_22 : ∀ b ∈ bds_22, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xaaaaaaaaaaaaaaaa
def s_23 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_23 : Nat := 0x22000a222a
def ep_23 : Nat := 0xa2208000000220000222000000022000a000800000000000a000800000022000022200000000000000000
theorem epk_23 : ep_23 = edgePack 0xaaaaaaaaaaaaaaaa g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 5, g_7), (m_8, s_8, 5, g_8), (m_12, s_12, 5, g_12)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_7
  · exact lb_8
  · exact lb_12
theorem sub_23 : ∀ b ∈ bds_23, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := fun _ => []
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 5 f_23) (cur_23 0) s_23 5 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 5 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0x3333333333333333
def s_24 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_24 : Nat := 0x1111113311133333
def ep_24 : Nat := 0x2220000000022000022200000002200020000000000000002000000000000000000001111110011100000
theorem epk_24 : ep_24 = edgePack 0x3333333333333333 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 5, g_7), (m_9, s_9, 5, g_9), (m_0, s_0, 4, g_0)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_7
  · exact lb_9
  · exact lb_0
theorem sub_24 : ∀ b ∈ bds_24, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := fun _ => []
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 5 f_24) (cur_24 0) s_24 5 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 5 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xcccccccccccccccc
def s_25 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_25 : Nat := 0x4040444044c044c
def ep_25 : Nat := 0x48000800000040000000000000004000480048040404000408040800000000000000000404044404400440
theorem epk_25 : ep_25 = edgePack 0xcccccccccccccccc g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_13, s_13, 5, g_13), (m_4, s_4, 4, g_4), (m_14, s_14, 5, g_14)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_10
  · exact lb_13
  · exact lb_4
  · exact lb_14
theorem sub_25 : ∀ b ∈ bds_25, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x38e9d1a29d0a0ec701 0x7500e9c32503aa0a140d1c1d3820710d3dda5a34716867508e9d001f 7 127 3 7 10 1023 15 32767
def f_25 : Nat → Nat × Nat := unpackForestF 0x74f3a5d9428a074751c20e0e8601f 3 10
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 9 bds_25 (dagTraceF m_25 s_25 6 f_25) (cur_25 0) s_25 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_25 : treeBlockF 0 9 (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 9 (dagTraceF m_25 s_25 6 f_25) cur_25) = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_25 g_25 ep_25 bds_25 9 (dagTraceF m_25 s_25 6 f_25) cur_25) i = true := fun _ h1 h2 => treeBlockF_at nb_25 h1 h2
theorem lb_25 : LowerBin m_25 s_25 g_25 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xf0f0f0f0f0f0f0f
def s_26 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_26 : Nat := 0x5050507050f070f
def ep_26 : Nat := 0xa0208000000020000020000000002000a0008000000000000000000000002000002000505050405000400
theorem epk_26 : ep_26 = edgePack 0xf0f0f0f0f0f0f0f g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_9, s_9, 5, g_9), (m_15, s_15, 5, g_15)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_8
  · exact lb_9
  · exact lb_15
theorem sub_26 : ∀ b ∈ bds_26, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := fun _ => []
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 5 f_26) (cur_26 0) s_26 5 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 5 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xf0f0f0f0f0f0f0f0
def s_27 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_27 : Nat := 0x1010107010503070
def ep_27 : Nat := 0x40200000000060000020200000006000400040000000000000000010101020100030201010104010500040
theorem epk_27 : ep_27 = edgePack 0xf0f0f0f0f0f0f0f0 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 5, g_11), (m_16, s_16, 5, g_16), (m_18, s_18, 5, g_18), (m_6, s_6, 4, g_6), (m_3, s_3, 4, g_3)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_11
  · exact lb_16
  · exact lb_18
  · exact lb_6
  · exact lb_3
theorem sub_27 : ∀ b ∈ bds_27, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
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

def m_28 : Nat := 0xff00ff00ff00ff
def s_28 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_28 : Nat := 0x150077005f007f
def ep_28 : Nat := 0x4a00080000006200000020000000000000000000040000000a000800100022000000200015004400500040
theorem epk_28 : ep_28 = edgePack 0xff00ff00ff00ff g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_11, s_11, 5, g_11), (m_17, s_17, 5, g_17), (m_19, s_19, 5, g_19), (m_2, s_2, 4, g_2), (m_3, s_3, 4, g_3)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_10
  · exact lb_11
  · exact lb_17
  · exact lb_19
  · exact lb_2
  · exact lb_3
theorem sub_28 : ∀ b ∈ bds_28, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_28_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xd21b30b20b20b20b20b208198008008008007c27c07c07637417405505405405405405025005004a3481480290033001 0xf9ae03c5e078ba58d3501a285a5d0b4aa169342d228b14d3c28a0e1681c2c98056070a2601181c2283c5e078ba70d7491aa9b25e0b4ba689702d2a85a520b49a16914c8ae87155300bc0e174c02703849070840e1041c1d0d03607054160981c0d02016284b84c5701da211234202680ed40b22f1545a248ac3d14871ab03b4e0b49a169142d1a8494d0928a0e168682b03839070341205849ae0825c0c288144d01c9203950164bc28968392b0425209494129182d1d05a36062ac164d81c970385a040ac0e128242303819a869f38d1e4927c32477046ecc53d68a3849374424e7413c1c2597047070860e0ec601b8382b0b04e0e06c080b8001f 12 4095 5 31 11 2047 19 524287
def cc_28_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x9639609609039008e170f7006c26c06a152c5205205205205202f22e02e02e02e028328028022320120002f020001000 0x200ae3f05c070a0f44d01c1c3c034070a10917a0a2d3e456768a4e8d59c92b0494d0928a124942c26838490b08a0e1042c1a838296e0b80e141a92604b5d096aa12d3425a2ac24d6c48abc55978a30b04d07092d01141c20b235e096bac4d7025aa84b520969a12d15812ea82555e2bcbc538249b231265c0ba0e164382a838510602aa8d71482e038504e4880e0a1301203850586bcacd6941ab253520969412d19212b04a46462ac160f41c1c85835070620e0a42c0aa115c 12 4095 5 31 11 2047 19 524287
def cc_28_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a08628608416cc6c06c06c06c06c04924804614604412ad2a0281280261260013000000000000 0x5804c070815893299ab533468449b5c91424ae849550929a12514b02683849aa08a0e10699af5334ea44baf8955d11ad115e092bb4057024aa849520929a12514249acf05d070b2481541c288e0359a2b92cd3211a6cc3458e4ad1c91960a6ca1450b0ba161542c26838490b08a0e1041c1483850078b920d75f1aac725e8e49ce48da30aea81554824b141782c2ec405c070b2161542c2903851070a0161342c2285825 12 4095 5 31 11 2047 19 524287
def cur_28 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_28_2 (Nat.sub p 64)) (cc_28_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_28_0 p) (Nat.blt p 32)
def f_28 : Nat → Nat × Nat := unpackForestF 0x2c04caa916b24caa1140b4f9ed3a7a5d9e57a795c9e1740b479a572534596d3251450293e235d8893a215d8817a205c0291dcc5e73169f95c7e171cc56784d1e03473149cb56729580a376e171a2456a931a0450253d735e5cd71725d5c539705d0251d1b5e46d694b5c521711b564c911302446d491a5646558092742570f3453ed70f1450213cc35d30978c25c30574c04e0211c6c5e1b1689a5c265706c56208d081341b1486b561a158083704978125a10d70425c0495829440a4d012520455810560205c001f 7 11
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 89 bds_28 (dagTraceF m_28 s_28 7 f_28) (cur_28 0) s_28 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_0 : treeBlockF 0 32 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 89 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_1 : treeBlockF 32 64 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 89 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_2 : treeBlockF 64 89 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 89 (dagTraceF m_28 s_28 7 f_28) cur_28) = true := by decide +kernel
theorem nj_28_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 89 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_28_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_28_1 h1 h2)
theorem nj_28_2 : ∀ i, 0 ≤ i → i < 89 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 89 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := block_join nj_28_1 (fun _ h1 h2 => treeBlockF_at nb_28_2 h1 h2)
theorem nc_28 : ∀ i, 0 ≤ i → i < 89 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 89 (dagTraceF m_28 s_28 7 f_28) cur_28) i = true := nj_28_2
theorem lb_28 : LowerBin m_28 s_28 g_28 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0xffff0000ffff
def s_29 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_29 : Nat := 0x15770000377f
def ep_29 : Nat := 0x220800000000000000000000006200000048000004000000040800001022000032200000154400000440
theorem epk_29 : ep_29 = edgePack 0xffff0000ffff g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_13, s_13, 5, g_13), (m_15, s_15, 5, g_15), (m_16, s_16, 5, g_16), (m_20, s_20, 5, g_20), (m_22, s_22, 5, g_22), (m_1, s_1, 4, g_1), (m_4, s_4, 4, g_4), (m_6, s_6, 4, g_6)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_12
  · exact lb_13
  · exact lb_15
  · exact lb_16
  · exact lb_20
  · exact lb_22
  · exact lb_1
  · exact lb_4
  · exact lb_6
theorem sub_29 : ∀ b ∈ bds_29, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_29_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x935c98244506e820c00a0010007e13f01b24d806c03601ac2b705912b0d504a8054029854c0a413da9e80f407622b80c4c06e001 0x1a918694b1a51c584b1a12848471a118481f1606c48171604c484c16101d34a1ad1952554c928b24654555114a70518393e0e4c8481d160644815160443a401a8d0a1345c9703a5055179a35d34d5593451a9783a59609483a510e941623a1a8d95149484e891361217458591215458510e941325a48958824544569015620514393e0e4c8505a1e158482d12094481d16064481516044483c160c03a5012170585028510784428910484c39168d45630d58834e0e9243a412c5689156204e4305a1e158784e12134484c1612448451c108584116100481d12054404c161003a3b228e86a36144ec31370e4bc392312114583b160dc382f0e08c581f1606c58171604c4b4e1293c4a471e8d4494e0e52c394312508392b1e4a869261213c484b1211c48431e0ac78270e07c381380d1c3a4b0e8edf23a788d9b14b5051cf13b184dc392f0e48c584b08128484704118583b120dc382f0e08c481f1606c48171604c001f 13 8191 5 31 11 2047 18 262143
def cc_29_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x98118d47814 0x3a782c18120a079643ca2363488aea2564d2ab095164a2984d448ba2c59122a8b144488a3c440f258791dd296b1470e97874ac3a4e1d23162591128488e3c460e17870ac384e1c23120f8b06c482e2c13 11 2047 5 31 10 1023 17 131071
def cur_29 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_29_1 (Nat.sub p 32)) (cc_29_0 p) (Nat.blt p 32)
def f_29 : Nat → Nat × Nat := unpackForestF 0x4257612a20b47051d028d9c694e14604a5aad75568aaa525d2e2a8e952920947412d2095902b48156049d8f16878ac3b561cad1491072ac39391c21024dc3276204c0c9b82128108c001f 6 11
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 35 bds_29 (dagTraceF m_29 s_29 7 f_29) (cur_29 0) s_29 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_0 : treeBlockF 0 32 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 35 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29_1 : treeBlockF 32 35 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 35 (dagTraceF m_29 s_29 7 f_29) cur_29) = true := by decide +kernel
theorem nj_29_1 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 35 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_29_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_29_1 h1 h2)
theorem nc_29 : ∀ i, 0 ≤ i → i < 35 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 35 (dagTraceF m_29 s_29 7 f_29) cur_29) i = true := nj_29_1
theorem lb_29 : LowerBin m_29 s_29 g_29 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xffff0000ffff0000
def s_30 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_30 : Nat := 0x15150000155f0000
def ep_30 : Nat := 0x4a0000000000000000000000000000004a000004040000040a000010100000100000001515000015500000
theorem epk_30 : ep_30 = edgePack 0xffff0000ffff0000 g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 5, g_14), (m_17, s_17, 5, g_17), (m_21, s_21, 5, g_21)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_14
  · exact lb_17
  · exact lb_21
theorem sub_30 : ∀ b ∈ bds_30, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := fun _ => []
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 5 f_30) (cur_30 0) s_30 5 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 5 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xffffffff
def s_31 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_31 : Nat := 0x155f377f
def ep_31 : Nat := 0x222000000000004a004800000000040a040800000000100032200000000015500440
theorem epk_31 : ep_31 = edgePack 0xffffffff g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_20, s_20, 5, g_20), (m_4, s_4, 4, g_4), (m_21, s_21, 5, g_21)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_20
  · exact lb_4
  · exact lb_21
theorem sub_31 : ∀ b ∈ bds_31, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x1e0f0783c1c2e07038193c86432190b95c2e170a1d02813190c824111883503801 0xc95cc150b244a928a124825c7a506944613c59343120214421243234295c19541144da4fd24bba479a43914f894b71475143492f412b39270923001f 9 511 4 15 10 1023 16 65535
def f_31 : Nat → Nat × Nat := unpackForestF 0xc9e192f0ae61500c8f491289451240c86153c2a5be5c7ca0151d6a22d3c5a68150c297852b0a4e28d04ae112412a82510291801f 5 10
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 28 bds_31 (dagTraceF m_31 s_31 6 f_31) (cur_31 0) s_31 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31 : treeBlockF 0 28 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 28 (dagTraceF m_31 s_31 6 f_31) cur_31) = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 28 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 28 (dagTraceF m_31 s_31 6 f_31) cur_31) i = true := fun _ h1 h2 => treeBlockF_at nb_31 h1 h2
theorem lb_31 : LowerBin m_31 s_31 g_31 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xffffffff00000000
def s_32 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_32 : Nat := 0x1515157700000000
def ep_32 : Nat := 0x62000000000000006200000000040404000000000010101022000000001515154400000000
theorem epk_32 : ep_32 = edgePack 0xffffffff00000000 g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 5, g_18), (m_19, s_19, 5, g_19), (m_22, s_22, 5, g_22)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_18
  · exact lb_19
  · exact lb_22
theorem sub_32 : ∀ b ∈ bds_32, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := fun _ => []
def f_32 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 0 bds_32 (dagTraceF m_32 s_32 5 f_32) (cur_32 0) s_32 5 = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_32 g_32 ep_32 bds_32 0 (dagTraceF m_32 s_32 5 f_32) cur_32 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_32 : LowerBin m_32 s_32 g_32 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def g_33 : Nat := 0x15151577155f377f
def ep_33 : Nat := 0x4a2208000000620000222000000062004a004804040400040a040810101022100032201515154415500440
theorem epk_33 : ep_33 = edgePack fullMask g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_27, s_27, 8, g_27), (m_28, s_28, 8, g_28), (m_29, s_29, 8, g_29), (m_25, s_25, 7, g_25), (m_31, s_31, 7, g_31), (m_23, s_23, 6, g_23), (m_24, s_24, 6, g_24), (m_26, s_26, 6, g_26), (m_32, s_32, 6, g_32), (m_30, s_30, 6, g_30), (m_7, s_7, 5, g_7), (m_8, s_8, 5, g_8), (m_21, s_21, 5, g_21), (m_17, s_17, 5, g_17), (m_19, s_19, 5, g_19), (m_18, s_18, 5, g_18), (m_9, s_9, 5, g_9), (m_14, s_14, 5, g_14), (m_12, s_12, 5, g_12), (m_22, s_22, 5, g_22), (m_5, s_5, 4, g_5), (m_15, s_15, 5, g_15), (m_3, s_3, 4, g_3), (m_2, s_2, 4, g_2), (m_1, s_1, 4, g_1), (m_0, s_0, 4, g_0), (m_6, s_6, 4, g_6), (m_10, s_10, 5, g_10), (m_20, s_20, 5, g_20), (m_4, s_4, 4, g_4), (m_13, s_13, 5, g_13), (m_11, s_11, 5, g_11), (m_16, s_16, 5, g_16)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_27
  · exact lb_28
  · exact lb_29
  · exact lb_25
  · exact lb_31
  · exact lb_23
  · exact lb_24
  · exact lb_26
  · exact lb_32
  · exact lb_30
  · exact lb_7
  · exact lb_8
  · exact lb_21
  · exact lb_17
  · exact lb_19
  · exact lb_18
  · exact lb_9
  · exact lb_14
  · exact lb_12
  · exact lb_22
  · exact lb_5
  · exact lb_15
  · exact lb_3
  · exact lb_2
  · exact lb_1
  · exact lb_0
  · exact lb_6
  · exact lb_10
  · exact lb_20
  · exact lb_4
  · exact lb_13
  · exact lb_11
  · exact lb_16
theorem sub_33 : ∀ b ∈ bds_33, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_33_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xf443f401eaa6e1a4d436caa6bf2eb5e5b20fa5f1993395cd95c0954291508eca8c4a7f3576a2711664f15c62507044af39eb2fa9256920d2162b08b600610001 0x1b4e80489300451e008a3c0258e405f1a80b62d003b6e02f6d405ed9801db1015b5a02b6ac04ad340249e80893900926a0224c40249680587e01b0f40441d802c3900386e0150d402a19801c3100b85a0170ac0780f806c1e81c83c01b0740220e40441c01d03601b06a0720d006c190088310110600120b40963d003b6e0256d405ed9801db1012b5a02b6ac04ad340249e80893900926a0224c40249680587e01b0f404a1d802c3900386e0150d402a19801c3100b85a0170ac0160f806c1e80583c01b0740220e40441c01283601b06a0720d002c1900883100b0600120b408eb7811d6b023ace04758c0b637816c670238be04715c04d37809a6b0134ce02698c04d2f809a5b0134ae02694c04d25809a470092de0225ac024b38089630092be02256c024ab80895301129601251c0449881813000925e0124b40449580992a00924e0264980249280986f0110d60261a804c338100660110c602617c01c2f00885b0130ae02214c01c2900884b01308e0260f40241780482d029ade0475ac0a6b3811d6302d8de05b19c08e2f814c570094de0129ac02533804a630094be01296c0252b804a5300949601291c0251e8049220190de0221ac0643500c8670390cc02218c0642f80385e0110b603215c0442980385201109603211c0241380482601904a01207408e2f811c5b0238ae04714c07daf80fb5701f69e03ed1c04d2f809a5b0134ae02694c04d27809a4b01348e02690c04d1d809a370112be02256c044ab80895301129e02252c044a38089430112760224dc0249780492d0110be02216c0442d00885701e0ac02214c0442780384e01109602211c044218038420110760220dc0241780482d02fade0475ac0beb3811d6301f8de03f19c07e2f80fc570304600225bc044b58089670112c602257c044ad8089570112a602252c044a380493d01125a0221bc0443580886a0110ce0381980443180885f0070bc02216c0442b8088530070a402212c0442380883d00905a016d88055ad00bb4a00b4c400e9780352d006a560074a401e92803d23005a3d00905a0220a40241280882100bade0175b802eb6805c6f00b8da0171ac02e3380ac6500b8c601717c02e2e805c5b0078b201715c0362a805c530078a2016dbc02db3805b5f00b6ba016d5c03daa80ab4f01568e0169ac02d31805a5b02c4b201694c02d2880aa4b01548602e8ec02c358088690090ce01618c02c308048570090aa01213c044258048470110860220ec0241b80482f0110460475bc08eb5811d67023ac603f1bc07e3380fc5f01f8ae036dac06db180db5b01b6a6036d2c04d1900496f0092ce02258c024af80895b0092ae02254c044a580494700927e0324f80449980893200925a02219c0e4330088650110be00e1780442d80685a0110ae01a1580442980385201109601e1280442380784601107e0360f80441980883201105a02207c0440f00881d0246d40229a801d2f006a5a00d4ac00e94803d25007a4603947a0120b404414804825011042048dc004538008d6e011ada00f1a401e30811c5d0238aa0265b404cb28088590110a20220840781000481d0130340260580240a808c5e0118ba00ed6401da8811b4d02368a02657404caa80885d00903a0235b8046b6803c690078c205f1740be2a80f1200110da0120b40440e808d6f011adc0235b40e637806c6d0238d600f1a40e633806c650238c600f1840962f81dc5d0238b607715c0ee2a811c530316de01edb40c5b3807b650256be062d5c08da7818b470394d60729a40e5318132610224b604a94c0bd25811a4302d4760404880243780486d0090be02216c0442c8088530110a201213c044258048470110860220ec0241b80482f03905c02208c0701100481d00b8be01716c02e2b805c5300b6be016d5c055a780ab4700b4b601694c0552580aa4301747601254c04ca780994b01328e02650c04c9d80993701325e02648c0242f80585b0090ae01213c044258048470110860220ec0241b80482f01104602204c02e2f805c5b00b8ae01714c02daf805b5701569e02ad1c02d2d805a5301549602a90c05d1d80485701109e02212c044238088430110760220dc0441780882300bade0175ac02eb3805d6300b8de01719c0562f80ac5700b6d6016d8c055ad80ab530176960125bc02cb58049670092be02256c024ab80895301129601251c0249f80893300b0de0161b802c3680585f0070bc01616c02c2d00585700d0ac01614c01c2900584b00b09401611c03c2300583f01b07c0160cc02c1900582d01805801607c0440f00581d01603801b17c01e2d806c570078a602ad7c055ab803b4f00d68e02a96c05529806a4b0074860368ec04caf80995b0132ae02654c024a580993b01326e0264bc04c9180485f0110b601215c0442980384f00908e00e10c0441d80483700905e02208c01c09806d6f007ad601b59c01eb180ac6f0158ce00f17c0362b80ab6b0156c601ad6c01da980db4b0092de0225ac024b38089630072be01255c01ca980894b00928e0124fc0449980686f00b0dc01a1ac034350068670150cc01a18c02c3100685700d0ac01a1540342580684a00d08e01e1180341f80d83e00d06601a0c80341680902c00d03e0220780340e806d6f00badc01b5ac056b5006d6700dacc01b58c02eb1006c6f0078d601b19c01e31806c5f00d8bc01b174055b780ab6700d6be01ed74035ab806b5500769e01ad1c0553580aa6300d4b601a96403529811a5100d49600e90c0851d80486f0110d601219c0443180385f0070ba00e13c034258068490070860221040441d80483700905e02208c05eb780bd6b017ace02f58c05db580bb6301b6b6036d4c024b780896b0092ce02258c024af80895b0092ae02254c0249f80893300f0de0161b803c3580786a00f0ce02e19803c3180586200f0be00e17803c2d80685a00f0ae01a15803c2980385200f08a01e0fc06c1f00783300f06401e0b403c0f80881e00f03a02f5bc05eb580bd67017ac601f1bc02e37007c6b0178d401f19c03e33007c6300b8c401f17c01e2f007c5b00d8b401f15c0362b007c530078a401ed5803da700ba6b0174c604296c08529807a4b00f49201e90c07d2080486f0110d601219c0443180485f0110b601215c0442980783900905e02208c0beb7811d6b02face04758c0b637816c670238be05b15c0bdad00da6f00b4dc0369ac0e53500da6701b4cc03698c02d3100da5f0074bc03696c0352d00da5700d4ac03694c01d2900da4b00f49403691c03d23008a3d0090de0221ac024338088630090be02216c0242b80885301109601211c04418808d6e011ada01b1b401e34806c650078c204717408e2a807b6d00f6ca03ed7407daa80486d0110d2012194044308088590110a20475bc08eb5811d67023ac603f1bc07e3380fc5f01f8ae0125bc044b58049670112c601257c044ad8049570112a602252c024a380886f00b0dc0221ac044350088670060cc02218c02c3100885f0070bc02216c0342d00885700d0ac02214c01c2900884b00f09402211c03c2300883d01105a02207c0440f00881d04aade0475ac122b3811d630448de08119c08e2f81f4570386d606cd8c0bdad811b5302d6960688c8024b780896b0092ce02258c024af80895b0092ae02254c044a580494700927e0644f80449981713200925a0721bc0a83700886b0280d407219c068330088630140c404617c01c2f00885b0100b404615c0382b0088530070a402212c0302500f84700a08c0360fc0201f0088330040640120b687a2fd0545b9c48af32d14e5c1afca335793469f1b4d1dfc92dbe92537a4496f0890dd691dba515b7282a6e0052da40a1b3713b5f8246bd017d5382da740574a80a689c13d098259fc0473c40866f40ecd901b98702f09804609807c0080980003f 16 65535 6 63 11 2047 23 8388607
def cc_33_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xe8146f29f2d99899ac480e14230a018108ba0d5d002cb3b3cd299c9468ce2d0f0f8e87c043a09ec62dcb36a08af8b1515694a83c9b982c48c6a438517948b4102e58002e 0x258f40edb895b517b66076c44ad68adab12b4d1b4f4369886d1d09a380b2fc125e894bb04972072dc125a854b303962092b42e5582c9f0493d0b278124e8249c849382526c124d49c9a0493209262124c024968483d09072120d42418848212bafc57598c63d12b7e2b6f45add895b903b6e2b6d45ad981db10da7a1b4c42e5f824bd18976092e40e5b824b510966072c41e4f8249e8793c09274124e4249c159360926a4e4d024990493109260124b4241e848390906a120c4241091d6f23ad64759c8eb192c6f318ce4717c8e2b8db6b1b6c636d6c6da98db4b094de169b8253684a6b094ce12994253184a62094be1296c252d04a57154ac1294c252584a4a0948e2e918251f8da3e09466128c84caf8395e132b62655c4ca983952132962651c4c9f899330925e124b424958492a0924e124984c928c12409246121bc243584867090c61217c242d84857090a61212c24238483f0907c120cc6c190481f0903626068240c848170902c1204c240883d6e07ada4b174ae2a85a6e094c416978252e84a55094a4129285d230da3e094640e5a894b312956072aa0e5341ca28392d0724a120f86c190381a0702c1e4d096b603d600b4d8129803d2203968742c82a491c2be03d702b8a84e9f025380a924090f84e1c096b712d622b8cc0f1786da48aa6e094c412974252d06a56094aa129143d220da3e094640e5a8c4b31595e072ba0e4b41c92848490907c360c81c0d0381607adc0f5b4963712c5e078b20f1481e2883b4d3168ad45b824b684965092c41657824ac84952092a20e5281ca30493a1726c364b8249104869090c212174242a8482e1b0440f5bddab703d6b07ace0f58c1eb13946f6e8ce0f17c1e2e83c576c8aa36dac6db183b5b076a636d2c25378aa6e094d61299c253184a62074be0e9741d2d83a5a074ae0e958252a83a530949612928252390a460947e368f8251984a32072de0e5ac1cb503967682cc0e58c1ca68394b0728e0e5141c9f839330725e0e4b41c958392a0724e124981c928912407246121bc243584867090c60e17c1c2d83857070a61212c24238483f0907c120cc6c190381f070360e068240c838170702c0e04c1c0885b62156b42ed28253103a5e0d4b41a9581d2907a4a0f48c168f42cb50a95209062120b424148482509042135bc26b704d6d0b8de171ac2e3385c630b8be171742e2d83c590b8ae1b1542e2983c510b6de16d9c2daf85b5d0b6ae1ed5455a78ab470b4d61698c2d2db22590b4a61694455258aa4317476165a82cad0c15815284121bc24368486b090ce12194242d848590909e1212c24238484309076120dc24178482307cf8139e0273a03e700d8d80f1804cb82e36a094d40e978352d06a56074a41e9283d2313a3d09062120b424148482509042b8dc0253804d6f09adc135b49e3786c6d238d60f1a49e3386c65238c60f184962f91c5b608ae4714c9db787b6d276ce1ed9495af98b572369e62d1c9d3593a69274c6bc985692d92a532f4964690cc51d84863090c21217c242e84857090aa1214c24278484b0908e1210c241d848370905e120b82411938220dade175b836b58ad6a0dace1b59836b185d620d8de0f1ac363383c63098be13178262e8ab6f156ce1ad7c3dae86b570d6aa0ed3c35a38aa6b154c61a96c352c86a53234a21a92c1d2190a3b152d41a54848a803942090de121ac243384863070a60e1441c278484d0908e121141c218483b0906e120bc241187c6e0f8ac2ed8885ad05a6e174d42e9982d3103a5e0d4b41a9581d2907a3d172d43654824188482517ade2f5ac5eb38bd630f8de171b83e358bc6a0f8ce1f1983e3185c620f8be0f1783e2d86c5a0f8ae1b1583e2983c520f6dc1ed5825a70ba6b174c64296c852987a4b0f4921e90d51208b96a212a4121bc243584867090c61217c242d84857090a6120d42417848232fade475acbeb391d63358de6b19c8e2f97c571b4de169b86d3593a6a1b4ce369986d3185a621b4be0e9786d2d86a5a1b4ae1a9586d2983a521b4961e9286d2387a460947a365a86ca90486f090d61219c24318485f090b61215c24298484b0908e120f4240897d6f23ad65f59c8eb19ac6f358ce4717cbe2b8da6a1b4a4125bc24b58496a092ce4e59824b18495f072bc1256c24ab84953072a41252c24a3849310925a4e1bc443593867110c64617c442d93857110a62212c7c238483d0902e120589c0acb56f23ad72559c8eb1c646f868ce4717e122bbf36b7c6c65ed6c8da9bd34b784d4cc94824b7b116e092d6125a824b3ac166092c61258824af8395e092b61256824abab156092a60e54824a58494a0928ea4518249fa813e09266124c824968486f090d61219c24318485f090b61215c24298484b0908e120fc241f048334e064120841f3f03e7d23af40f5e496bb03d7125acc47594963695c652f6d24ad848d190496d112d21259444b09493e2f264124b42c3f1187d0b0f8461e8943b118753b0e8161c82c371186d0b0d8461a8443488868250cc46194e43205862110c2161801c2f0685a0d0ac0e1485c250b8462f07c460c8241683e7e07cfa4b5f88ebe92d6e07ad2475881eb095c7d2b8ea47174c62a97b792f6e2469c84d3811a32092fa225e424ba889712927c5e4c824969d87e230fa721f0343d088790d0f01a1d88c3a86874230e4221c444380586e230da2a1b08c351d866230ca761902c310385e0d0b41a1581c290b84a1708c5e0f88c190482d134e0721f0343c06874110e04b5b41eb4a356507ac24b1d8963316b69256c256d24b5190496d112d21259444b0889492d27c3e4c824968587e1f0f44a1d82c390586e1f0da161b07c3508869110d04a1987c329c8640b0c4221842c300385e150b42a1581c291683e1f064120b4343608868390c81a1810abe83d792baea0f5c4963f12c6e2b8ac56de4b5b896a322b2fc125f424be08979092ea3e5c844b8889702d27c3e4c824969587e1f0fa721f03c3d088790f0f01e1d87c3a878741f0e4221c444380586e1f0d4621982c310385e150b42a1581c291683e1f064120b4973f18e7a2bcec4b9c88ebd18d762b8ec0f1b81e2f15b692d6c256d248d190496d112d21259444b0889492927c3e4c824968a87e1f0f4621d854391586e1f0da721b03435088690d0d01a1987c32868641f0c42218444300385e0d0b41a1581c290f8450f0885a0f87c190482d 17 131071 7 127 11 2047 19 524287
def cc_33_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa882a841a54ca444a440a401a247a105a100a100a0c19e0b91f18c177dba71ef672b5c6b4dfa41b1410234b23306320426ae250622c917ad0b320a430a010028 0x2c361541900706808d642f22a174d60194b00895801caa0161f0a80e80385c0442c0521500b0a00395001c36022160070a00385c046b8168dc0b24e0089700343c0221c0070b803d780beb800f1c00d090088402a9a20175f007af006d740a6b81595a0a8ac006c7c01e38042df0110d00884031b3f1899e8becec5c6722dabd1615d811adc08d6d07e3683f1941f8ba0fc5506534832984274b213a5109d188225e8ae2ec0396e01cb680e5b0072bc0895901ca9022544112a00493d09c97022488150fc0887a2983b0221c8070dc0386d01c3600e1780d0b4088590342c00e148110a2088500442503e1180907a1382e044110175b80bac407c5d0362a82a9880d4b40ca4a01cb502a5980d2bc0395d01ca680e5282128c03945084a200e4b4150d40a86601c2f0120b41103203811036b78175b80dad60ad6a036b381b5980dac605d620363780f1ac158d406c670363300f18c0d8be06c5e0362e82adbc156ce06b5f03dae81ad5c0d6aa03b4f085a681ad1c0d68a0a96b054b181a56c0d2b20695304ca881a52c0d29203943288a08424ec090de0886b0543501219c150cc0886301c2f80e178070ba0384f01c2701a12c0d0920384301c2102210411076048370240f82204c17ade0bd6b05eb382f58c0f8dc07c5605d3582e98c214b610a53024b78225ac112d40496705cb302258c092be0895b024ab82254c0925e0892303c378161b80f0d60786a03c3382e1980f0c60586203c2f80e1780f0b60685a03c2b81a1580f0a60385203c2281e0f40f05e0982e03c1181e0880f03e0881e03c0e82f5bc17ad60bd6705eb181f1bc0b8dc07c6b05e3501f19c0f8cc07c6302e3101f17c078bc07c5b0362d01f15c0d8ac07c5301e2901ed980f69c0b96b05cb184256c212a60794b03ca481e50c132820486f0443582e1a8090ce0b8660443181217c110b6048570442981e0e40903e0881308eb78475ac23ace11d630d63786b19c238be11c5704d35026948134940996f02cb70265ac132d40996709cb302658c0b2c40995f01caf02656c0d2b409957034ab02654c072a40994b03ca502651c0f28c0892d024378221ac090ce088630242f82216c090ae088530442581211c110437b56fb9ab5d5d59e90ac74146f9d233cc517e328af1826b8b131c4c96e0e4a61aa4b831188125bc112d6f916a024b3bb4598112c60495f720af02256c092ae08953710a902252c0928e0493d0249789c4b811246171226e037b6c1b8110d6d006a618339fc198110c67b0623382f80e178110b66505a2902b940158110a6038520442593c1281f08e4e0460241e84e0bc9a05c088230101100f9f807cfa11d7a01ebc84b5d807ae212d6608eb284b1b42b8ca17b69095b08469e8234d409a6801d290ec9400b2fc0497a094bb0125c80b2dc0496d02cb60125a8092d204968094b3012594272c804962024b0812580072bc0495a034ab00e548092940b9460bc9f0124c80925a0486d02434812194090c20483e0bc1901208409cf81197001f3f00f9f425afc11d7d096b700f5a423ac403d610ae3e8571d4238ba18c550bdbc85edc4234e409a7008d3500e948942fc0497d09cbe0125e8092f204978034bb0125d40d2e804972024b88125c00b2dc0496a180b3012588072bc0495a034ab00e548092940b9460bc9f0124c80925a0487d0243c8121d4090e20483e0bc19012084134e01397c024bc01a5d0092e00794409c9e0124e02726804930096b680f5a490aca03d610963b04b1988e6d212b610ada484a9e8254d409a681c9290165f8092f412976024b90165b8092da0596c024b50125a4092d012966024b284e590092c404961024b000e578092b40a95601ca90125140f2881a93e024990124b4090da0486902432812184090920483e0d419012084134d038250034b60125a0272c80496004d1c012500272780493809c9a0124c0090980483c044181155f407af215d7501eb884b1f8258dc15c560adbc910dc4314d4372520acbf0125f4272f80497a024bc8125e00f2ec0497503cba0125c8092e20497002cb70125a8312cc0496201caf012568152ac039520d49f0124c80925a0487e0243e8121f0090f2048750ac390121c4270e00483e0d41901208425cfc18e7a0af3b04b9c823af418d760ae3b00f1b8078bc15b690bdb0856d24234f411a6204d3000e9486c4a00a97e024bd0625d8092e41596e024b684e5b0092d404969024b401a598092ca06964024b1012584092c00395e024ad01a558072a40494503ca205e4f8092640492d024368121a4090ca04861024248120f82f0640482106d3a0b89300947804a3c0963905f1a8318b403b6e0bdb505ed98076c415b5a0adab04ad341b4f40da6202cbf0125e85a2ec0497201cb70125a8152cc03962024ad02e5588227c0493d09c9e0124e809272049382009b0124d42726804932024988124c00925a0483d0241c8120d40906204821 16 65535 6 63 11 2047 21 2097151
def cc_33_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xacb53a7e3aeb8bb7100db1da44b4416412c7058e02b5a5584ab01444a8805100a201440280250009e0928518f1233a10d81e08342029005000a00005 0x1717c2e2d85c570b8a616d7c2dab86b4f0d68e1656c2ca98694b0d2862e4ec242f8585b0b0b41215c2c2b0484f0d0961211c34218883b0906e1207c440985c5f0b8b61715c2e2985b5f0b6ae16d4c3da787b4b0f68e1ed0c2cad85953152962a50c3c9d87933090be1616c2c2d048570b0ac1213c442584847110861e0ec241b878330903e2204c2e2f85c5b0b8ae1714c2daf85b571569e2ad1c2caf8595b0b2a62653c4ca58994713286264ec4c9b8485f0b0b61215c24278884b0908e2210c441d848370903e2206c440985d6f0bad61759c2eb185c6f0b8ce2b17c562b85a6b0b4c62a96c55298ba4b092de165ac2cb5049670b2cc1257c44ad84957112a62252c24a38492f11246161bc2c370586d0b0be0e1782c2e8385c0b0b6161682c2b868560b0abf81502c29838520b09a1612c2c25058470f08c16117e8220583d0b05e260b82c16fc02c0b04a1608c2c110581f1103c16077aa2a7a370294e0225c0443c088700d0a80f5a044b4049640b0f9b81d02c3608868c80c816180241a77370092f8225c3003e088780d0e8161c388366d064294c00f1abaa3313a4907482468c444b514966292bc225481ca10493d2325c224885c370886ad20cc2218ba02f0785a0f0ac0e1281c23038420907a460b844110bb44192c00f5a392b205c7ce28e8171b01e3460464078c02ed103dae6c3540f8d9a91837abe03d70c88f80f1e0363a03c70dc8d9b519359be6934407cf5e59dbc2bf03d7aecaec0f5c81eb703d6d078da3f1941e2e83c5a078ac3f1579a2a13a69074c2329641d2891a31112f4525d844b483962072c20e58024aa8493d2325c2248b803f0887ad00ec221c81c3508869110d00e1981c3103861070c00e158442a86854110943e118241e9182e110441b17c1e2d86c57078a62ad7c55ab83b4f0d68e2657c4cad89957132a61a52c34a38394313276264dc242f8885b090ae2214c1c278484707086220ec241b8481f110362204c36b783d6b0dace0f58c56378ac67078be1b15c55358aa630d4b60e94c7d258496f112d6225a824b38a966112c60e57c1caf04957072a60e54844a5849470925e2248c34378586e0d0d61a1a834338a8660d0c616188342b868560d0aa1a12c3425068470f08c1a0f434178982e0d05b980b03412868230d0441a07c440f0681d0f6b81259320320395c112a02a1f2b03a0385c0b0b02a15044286147c096e0329c024be6007c 15 32767 6 63 11 2047 19 524287
def cc_33_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x950220d850e1017d1de837a01e807419d007305b076b05a816a0188861058405c156c156154c34f11189450508342010414100fc2342c034 0x8d6e08d6da546da4469a14659f4619e36e07b6c1a9691a9610486d08859088510fd7c07b7c983640fc6c0fd6e0fd6d9b36e9835608859088510883907e7807b6c9835c08d699836e9735e90346088690886106b6c03d7806d749547c03c789447403c7007b7c03b440484406d7c9257806d749157003c7806c7407b7c903641a9548e47c1ac7009a70139648d144048148b47c1ac7009a7808818048140bc7c09a70089700bc7c1397c088180481406d7c03d7010c7c1d97c069781d97406970088180481407b5c07b6c04a600696003d6007b6c8236006d7c03d7010c7c09a708617c0397885174039708416c831648114408d6f08d6e08d6dc246f06c6dbf46b03c69bc46706c65b846303c61b645fb545bb2457ac453ab36fa836e07b6da736ca636707b659d3629c35f9a35d99357963559334f8f3478c16b099698a163099618915b881538714b801431a93b0486f0486d0485f0885b0885908853088510484f0884b04847088430883b048370481f08813 14 16383 6 63 11 2047 20 1048575
def cc_33_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xf21ea4d6ad60d22d01c08be1ba2ac7ac0a6390b8e18e08a28818617877046e16c152d17e1031000e10e00e0064060003 0x7d6006c6c11c6010b6ca236003e7c5657c06c6cba460be37c10b6ca136004a70bd1700487cbb46c11960a036003d78ba57406c7ca937c9f370b9248088480484403844b757c0bb7c06d7c03d7006c7c03c7806c7403c700bb7c06c6c03c600bb6c03e7c06e7806e7403e7006c6c03c600bb6cb4270b31700487c0887007b5c07b6cb03600bb6c0bb6cb147c0bb7caf344ae248ad148088480484408d6807b749b36c97364a33540483408d6e08d6d08c599b45110b6daa36910b65a93618e1698b1610486d088590885107c5b07c5707c530bb5f0bb5b0bb570bb5307b4f07b4b07b4707b430b95b0b9530794b079431093b109330485f0885b088530484f0784b04847078430483f0883b04837088330481f088130fd7c9e37c07b6c10b44a336c04a60a21600486ca02480884804844 12 4095 5 31 11 2047 20 1048575
def cc_33_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x9181200de76aff45f02b8196e0ad425594ab015602ac0528c963ccf797c82d885b00b601156228045008a0110122003f1476203ad048a08040e08007 0xdf47403c68de46408e7e08e7d6356d03d69e156503d610fc7d0fc750fc6d0fc650ca690ca6113a310897a0897908978e017608971e01660496504964dd15e089520493d1392e089220887a0887908878c4076058720887105870c406608865d10647005e0885a0a856088520884a0b8460483d1382e0882205d6f05d6e05d6d05c6f05c6b05c6705c6305c5f05c5d05c5b03c5905c5706c5505c5303c5105b6f05b6d05b670bb6505b5f05b5d05b5707b550ab4f0ab470596b059630595b0995905953059510a94b0a9430b93b0586b0586a08869048670586605863058610485705856048550484f0884b04847088430883b048370481f08813b10640386c068640385c068580685403850048340385c06854d8370d72700497c089700387c0687806874038700385c06854d5454d4358d32580895804954b705406c6d03c6906c6503c619e36e07b6d07b6c07b650fb620fb5d0fb5509969099610486d08851da56fd956bd6567d25630fc6f0fc670fc5f0fc5713a6b13a6313a5b13a530fa4b0496f04967089630495f0895b04957089530894b049470492f0892308867d1066088650885f0385e0885b0685a088570685608853038520884b0784a08847078460883d0882f0982e08823088220881f0881e0881d08968049640586c0386864064068606f05c06854089680b87c088680886013a310896a0895acd156c714e089420493d1392e089220b86e0886a088620785ecc056078526b04e0884a10846088420483d1382e08822c835403c78ca474c9464c737cc604408e7c08d6c0bb7c0886808e7e08e7dcf57d03d795f57503d71ce47e0fc7dcb47c0fc750fc720fc6d0fc650ca790ca7113a310497d0896a089690896808961c515e089520493d1392e08922c407e0887d0587cc406e0886a08869088680886208861088606805e0885a53056088520884a0f8460483d1382e0882203d7cc147806c7410b7ca5370bb45407b6cc157c03d7006c746d464aa37ca4370c0344 15 32767 6 63 11 2047 20 1048575
def cc_33_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x97012e025c04b80940cf4d1e60bc037782ef01ce438857100de11b813586678e9bd1360229145008809100218243007d249b80f5006e003280018000 0x1fc8a8fd3587e12c3e0550110b0fb05482ab7c115adfeacefa56307e3783f19c1f8be0fc5709d3584e98c274b613a5307d2584e8c4092ce04966024b282257c072bc0895b044ab82254c072a40894b044a38224f41125e0d92e04491822488110de0586e0443682219c110ca0886302c3102217c110b60885a0442b82a158110a60884b0442502211c1708c0483d0441782208c110360581a02c223e15f00b0b80585001e3000f9f007ce003c607b1380325c1ea0f8088700342203f5f00b0d80585c02c2801e0e1e40f80887002c2e01e0d01508807838026bc3c15c00d0b0068540342201e0e0078d203c6104cb4826584192420885a024168135bc09adc08d6d026378131ac078d204c670263180f185ee8be14c5b7a22b85314c096de04b6e025b3812d89e66bef13570a5a7bbcd1c092d604969024b1836584192b60c953064a583250c192760c921024378121b9dc0dae005f02c2f02216c110a6058520a42782212c15094570470542302210c110760b83a07c1b82e0d80905a0c81f0440980f5b807ada03c6901e3080f164078a2ec26204cb482658419242de06d65032b7c175920aa0384a01c230120b4078d0ea4647403e0221c1cc8d4ca46604ca4826504192420886a6303300e1480905a03d6f01eb580f59c07ac603c6f01e3580f1a8078ceeb46601e3180f17c078bc03c5d749b7b9cd9c076be03b5701da780ed280768e03b46064b583258c072b60395301ca583652407286039410649d832485ba0de0886b6283382218c070b60385a01c2b80e158070a60384701c23394114110760f8370241683207c1102603d6e01eb680f1a4078c203c5901e288265a4132c211921044368221940709a0384a01c230221140905a03d6f01eb580f59c07ac60fc6f07e3380f17c078ae11a6b08d3180e96c074a60fa4b08d1880e5bc072d60396a01cb3b8c598072c60395f01caf00e574072960394701c9e80e4bc1b25c0392301c910221bc110d6088670443180e17c070ba0385b01c2d00e15c070ac088550442582211c0907a0882f0441180e06c0703414b70065380125f0112e06007c0343c01a1d0070e07205c0342a0239f0110d005860 15 32767 6 63 11 2047 21 2097151
def cc_33_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xe583c90b9207201dc217dee959cf0e87db0e0618135f56b02d115a00b1c96302c6016c82d804e349c01168937e0af0120c18302c1050208081000008 0x1da200ed123c2c11c46c02eb72495aa40acc05d628fa35475198078b31b3663a1ab00ed50132b2099510d4a486a504090aa0883997b3f4b99ea56ced2867293abd4915da468ec03c6e01e2f0329a4194c21aa590d5288528c41f2f4ef176910b70125b4092d808969024b283e588112c20896001caf00e548112920493d0bc9703e488150fc0f87a4783b02a1ca420dc0f86d8d03601a1a8110d2068680343303e1940d0c80f86204430822180070bc0f85d01c2e01a1680d0ac0f8550342a00e14811092078480241e8460b81f0440cb72065b5032d681968003a6e06535052998074c40ca5a0d52b0328f4272f40c976064b70465880929a0493d06c9e0264b80925a0492c044948124941324408921044900161f8270f48907602c3900e1b8150d40a86601c3102e168170ac0484d0641e8260f01305c0c82d04c160320a811052088280641304e094250480982204410822080194d40ca52044b500e5780d2b40695601ca901e5280f28c1386a06433032178230a40481d065bd032d88074dc0ca6a0a53300e988194b41aa560651e84e5e8192ec0c96e08cb10125340925a0c92a044948224a01924c04925024920224840b0fc1387a4403b0161c8070dc0a86a0543300e188170b40b856024268160b81905a0582c064150220a4110500c82609c12c5c0900b0440882102c1001f1700b0d9150648a33f0539c829ada1ad65065bd00ed883b4fc0ca7a0ed3b0329c8194b41aa5601d1e84e5e8192ec0396e01cb10125340925a0c92a044948224a01924c0492502492022484150fc1387a4383b02a1c8070dc1386d01c3601a1a80d0cc138650343200e188210b4108560242681a0b81905a0682c064150220a4110500c82609c128760900d044088210341001f170196800d93c02c364481901307807b5c064ba0225a0092c80587c4203a0161b0110d11006402c300120d21c6e00ca70065180125f0112e00c96406c964341f0110f0850740443802a1b1060c80385c0542a0260b0272d40c96601caf00e5481929c139420249e82a1b8270d4810660543100e178070ba0385c01c2d00e158270aa1085401c2942c1380f0940784609c210120f41905a0982c01e2e86b154194940596e848b52145980b2c40395a03ca501e518270d40c86601c2f00e1480907a0381e01c0ec459f807ce403d6d0d6b2832dc8076d40cb5a065a043c9f8074f50c27601d3900e974074b41aa5601d2ac289500747a1397a064bb00e5b8072c40494d0249e8364f00725c0392d01c960224a40924a0392201c9080e480150fc1387a4003b02a1c8070dc0386d01c3600e1a8070cc138652883200e188210b410856024268320f4130780382e01c1680e0b007054088290441400e0982704b0802401c1100e0840704014d6f08eb585359c23ac61ac6f0d63384717c298ae0cb6a065a90329bc134d60ca6704d3183297c134b60ca5704d2982692c1948e0496f044b584e5a8092ce0c966044b181257c192bc0895b024ab82254c232a40894b024a38224c4302600492f024968224ac192540492706493012494270de0886b09c3382218c230be0885b09c2b82214c110960f8470641e8120bc0905a1496402c36016180072d80395c01ca802a190110b00a85404c9040c4d0072b806854811b84049c0072f80397001cae4001f0110e006854 15 32767 6 63 11 2047 21 2097151
def cc_33_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xeb03946e30b4d0a1ca8409c166c1951a3c68e063807a511f34604fc73720d423500aca2a04a8020286c5180c600121824904140820104001 0x1e1e0110e00586c4c0320161727c0a808e7c02db60175a40d8da03c690363280f184132d2099610d4908121941f0b4f20567402703e1080905a1a81e07c094fd5f407af32b57501eb8cf51fa7a8dd234560653c8329c4354620497d044bc8125d4112e20f96a788b339c5781f2a40493d0d49703e48a780fc0f87d9d83e01e1e8110f20787803c3b03e1d40f0e80f872044388221c00b0dc0f86d05c3603e1a9320cc0f8654b032016188070bc0a85a0542b00e1481f08a078440241e86a0b81f04414a709c83e01a1d0070b93405403dae0225a0092c80586c044344dc1900b0c00b87c0443c2501d0110e00385c0542a05258007ad53456602e374cd1a9288cc05c6201e2d052564072a20994904ca08464841f0d41486601c2f00e1480709a0482d08c0f03e04807cf5386769b2bf00f5ea6aaec03d7201e3300f158294d203a610652c80e944234620f97a0a4bb00e5b8072c40395d044ac812554072a20493d08c9703e488150fc0f87a4983b02a1c8070dc0386d01c3600e1a8070cc0f8650843200e188070bc0385d01c2e00e168110b20885801c2b03e156640a80385201c2880e1400907a1182e07c1101ed70112d00496402c360221a2600c80586003c24012570112a00386c03432248170110b00a8540442800e170090692d370065380125f0112e12c07c0343c01a1d0110e00385c0342a0120d0078a92a3580652c022560092a80585c0442c4a41500b0a0078488f83601a190070b80a85403c244781700d0a807848931384941f00d0e91d05c0342a01e12007ae0078780443802a1b1200c91b05c0342a00e1300d08808d6c0343401a1900d08807838046b600ed50090d803b54 14 16383 6 63 11 2047 21 2097151
def cc_33_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xc100c002bd85bc82b411b302b08590c090808e058b068a818786870187008583781b689f5d175b835b014e1a2ebf2e012e00288b260524831e8c03b603010006 0xb8d803c600473e0171b0078c15e17cae8b8012dc00d0e803d6d02eb480f5940bac205c6d01e34817194078c207b6d03db2ce4d364a68a0996904cb0812196000b4f505601c2e016150274f9592703003e00e1700b0a803e7e01f3edc55faa8afb7156e01eb4d5558807ac36f47d95a3ace1176488ab6e372b59b85a49f8194f36727206538d909c0294636217e024be8125f0112f204975af8b90225c4112e0ff16a7a0b300e578072a40493d0bc9705e48ab80fd5b07dad03e01a1e8110f2068780343b17c1d40d0e958072044388221c00b0dcd606a59033016188070bc7905d01c2e01a1680d0ac580550342a00e148170940b8460241e8460b8230455657ca8a2a0529c0070b94a054044b40125900b0d80886832032016180076895305c03c2c01e150110a00784803c220529800b0d80385c08c1600f5aaa2acc14a5901d288468c5fc2d41496601caf00e5480927a1192e08c910161b9aa0d4af06602c3100e178070b40385601c295401380f09407846a78210120f42305c1182204d1c8268c5fa2d41496601caf00e5480927a1793a0a49b0124d42325c1192202c373501a95c0cc0586201c2f00e168070ac0385205c2502e1180907c0483d01c1d00e0d80706a0383401c190460b82304409a317e0b5032598072bc039520249e8264b8132440586e698352b41980b0c40385e01c2d00e158070a40b84a05c230120f41305c0c82a06413026088096b00385c0241e05258007ad54a56602e370231a8118cc05c6201e2f00f168078ac03c5203da681ed14094941495901ca882652413282119217d835052198070bc0385201c268120b42303c1181201f3e80f9eaaacec03e75aa2bf00f5f407adc03d6d01e2e80f168078ad52455a722a00ed6a9a6b014a6901d3080e968194b34c25801d2b00e94423462fa17a0a4bb00e5b8072c40395d01cad022564112b003956024aa812550072a20493d08c970464880b0fcd207a5603b0161c8070dc0386a01c3300e188070bc0385d01c2e00e168110b20885801c2b52c156920a80385201c2880e140170940b8460241e8460b82304404834a39b80329c0092f808970a303e01a1e00d0e80887001c2e01a1500f09008d6c02c3e0161700b0a007838046b601edb27c6a808d6a0362e80f1640d8aa03c519f1b3330d780f6b80995904ca8812174110732f56d01eb4d1559407ac33d4769ea330329a4194c21aa3107cbd3cc5d8092da0f96a044b48225a2882cc04965024b2022585d22bc0f952044a48124f43525c0f92202c3f03e1f40b0f80f87a4e03b03e1d5340e80587202c3703e1b40b0d80f86a044348221a2860cc0f865a1032016188110c20586001c2f02a168150ac038520442481e1200907a1a82e07c1101ed70112d004964034360221a2800c806860 16 65535 7 127 11 2047 21 2097151
def cc_33_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b81160604a32f76502c70d8c0af0a5d82b2256011d7b3984700cde09a0730106000be0921723823d287808c8a18822f0820f83c1040e07040e00007 0x1ed7007adc08d6a046b300f58af48d5724660362e80f1640d8aa03c51bf1af01ed740f6b807b55be9a9026564132a315149890a081217407cfc03e7dbcabd00f5e6e2aec03d71b8ab35dd5965e8db8546506534832986284b3112510a518c145e9ee2ec0496dc20b50225a4112d183166024b2812590112c20395e01ca90124f42f25c1792202c3f3681e96c0ec0587202c3718c1b40b0d98206a044348221a3020cd7f065be032016188110c20586001c2f01a1680d0ac0385205c2502e1180907a1182e08c1101ed72acac80586cbd0320120d2f06e00ca70024be0225c0c00f8068780343a0221c0070b80685401da2012570112a00386c054325d81700f0b0078540442801e120072b80385cbcb3f00f9f407cea03e72bbabb00f5d407adc03d6d01e36c9d194078bb754550652c80e944234630417a0a4bb00e5b8072c40395e01cae80e570112b20495501ca900e544072a00493d08c970464880b0fcd907a5a83b0161c8070dc0386d01c3600e1a8070cc5b0650543200e188070bc0385d01c2e00e168110b20885801c2b5d0154150a80385201c2880e140170940b8460241e8460b82304407b4cb30b05949c00b0b972054035b601e1f0110f17007403c3800e1700d0a807848b513e5a09c2c62f9611700343c01a1d00d0a8048340bc980268e4134630216a7b0b300e578072a40493db689d5b04d80926a1792e0bc913601a9680cc7a05d0342d01a158b40aa0483d0341d01a0d80906a04834024120339f2d44e01c97c09cb85781f00d0f00687409c3800e1300d08804834b2abe5a0dc0192f960170ae83e01a1e00d0e95907001c2e01a1500f6980585cb302a5955b829ac414c5d9322a8268c6022d40c96601caf00e5480927a0992e04c910161b9ae0d4b306602c3100e178290ba0385c0342d01a158b20aa0685401c2902e1281708c0483d04c170320a81904c09822024120239f2c64e01c97c064b801a1e00d0e8068440241a584dc0274f960270024be01a1e00d0e806854 15 32767 6 63 11 2047 21 2097151
def cc_33_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x9286924190488fc28d4a8cc28c818b847e36769e6975690166c95b2f532045773a6c30292f432dc621b11dcf12ad047904400305024301830141008300800002 0x752e012960154a804a500242e0221400d4699d3700753e0129e00d4e804a70064b80121f0110e007b4402d1a00f153366b005a5c0252c03a950094a007a44064ac022160090a807a44064b801e8d007ae1983700753e01e9d33ecfd9e67ace33b6699c829af599576cba3b00f1b8078bc0aa7e0253d05a9d8094e416a6e0253683a9b0094d404a690253401a998094ca06a6402531012984094c003a5e0252d01a958074a404a4503d220128f4192d20c961064ac83254423252049210b43d0121d8090dc0486d024360121a4090ca168620243083a180070bc03852024248120c40903c1481202e2f81716c0b8ae05c5302daf816d5c1569e0ab47024af81256c092a60994f04ca582651c132860993b04c9b81217c090b6048570242781212c0908e048430241d8120dc0903e0481b0240b81204c09ade04d6e026b68171bc0b8d605c6702e3181717c0b8ba05c5b01e2c81715c0d8aa05c5301e28816dbc0b6ce05b5f02dae816d5c0f6aa0ab4f055a38165ac0b2c60595b02cad0265672a2b00595602ca9816544152960a94305c9d8121bc090da0486b02c3501219c090cc048650242d816168090b20484f0242581211c090860483b0241b81207c0902614d7c01f3e0139e009ce803e700363600f180192e00487c074380135bc09adc04d6d0763781b1b41d8d603c690763381b1941d8c603c61c9a2f85316f248ae14c53075b781edb41d6ce07b650b5af85ad5c2969e16b47064b58265a4192c609961064ad83254c192960c9430649d81218c090c20485f0242e81215c090aa048530242781212c0908e048430241d8120dc0903e048130362f80f16c0d8ae03c53055af82ad5c0769e06b4704caf82656c132ae09953024a581251c072860993d04c9d8264dc1326a0485f0242d81215c090a60384f0242380e10c09076048370240f81206c0902e03813036b78175b80dad60ad6a036b381b5980dac605d620363780f1ac0d8ce03c630262f813178098ba0ab6f055b381ad7c0f6ba06b57035aa80ed3c0d68e0a96b054b181a5780d2b606959034a981a548132a390150034a580e50c192760486f0243582a1a8090ce048660243180e14c070a40385101c2780e1380909a048470242280e10c070840483b0241b81207c090260bd6f05eb582f59c17ac607c6f02e3701f1ac178d407c6703e3301f18c0b8c407c5f01e2f01f16c0d8b407c570362b01f14c078a407b6e03dab012d38172d60b963064ad83254c0f2960794903ca1826504090de0486b05c3501219c090cc048630242f81216c090ae048530241a81207c0902611d6f08eb584759c23ac616c6f0b63384717c238ae0996f02cb70265ac132d4099670e4b302658c0b2c40995f01caf02656c0d2b409957034ab02654c072a40994b03ca502651c0f28c0492d024378121ac090ce048630242f81216c090ae048530242581211c090620482d02d36012980290c80ea7c025380325c0070f80387001c2e6315bc29ad78b5670a6b185b1bc2d8ce14c5f0b62b8129bc0b4dc04a6b02531812988094be04a5b0252d01295c154ac04a53025258129280948e0ba460251e8325ac192c60c95b064a983252c092560492302433812198090ca0e85f01c2f02216c1d0ae0885301c2902212c1d08e048270241303a0941903e0c81e0440983204807adc03d6d01e3480f184078b203c51024b6812594092ba0495501ca500e5180925a0986904c3080f5bc07ad603d6701eb185b1bc2d8ce03c5f01e2b8129bc094d604a670253180e96c074b403a5701d2b00e94c0949604a470251e8325ac192c60395b01ca983252c092560492301c3780e1ac070d403867c483300e18c070be0385e01c2e80e12c0708e038270241300e0940703e0c81e01c0980e04b5aade14d6bd42b385358f4c8dfa04670a62fe5915c094df9426e025358129a8094cf9126602531812988094be03a5e0252d812968094af8f2560252980e9480949604a4a02523e389180947a0c96b064b183256c192a60c94b02495e344a40924604921024378121af140d4048670243301218c090be0485e0242d81215c090a7880520242581211c090620481f0240f01204c320258606c03c3401e190110c007844024b20161b00b0c008d6c02c2e016140c80c808d6cb922a02edb3008d80586c 16 65535 6 63 11 2047 21 2097151
def cc_33_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xc3eab637aa6fa2de95768d9f807576a773cb692b5ee953ad4675460144c5448143c33676360134c5340332c524b92288167114c61403130412c10d1701ed0007 0xbd6f08eb584359c17ac60db6b05db1836d6c1b6a609a6a04d290265bc0b2dc0996b04cb502659c272cc0996302cb102657c072bc0995b034ad02655c0d2ac0995301ca90264fc1b27c0993304c9901e4b4090de0886b0243382218c090be0885b0242b82214c0907e088330441082f5bc33ad610d6705eb1f851bbc08addc36b05db1842d6fb46a618a6b05d3184296fac4a7d4233024b78225afa62d404967e90b302258c092be0895b024ab82254c0928a0493f044998124bc112460b86fe803701e1af9c0d40b867e683301e18f960c41085f01c2f01e16f920b410857e382b01e14c070a4048450741fefc0f80f0664f03209c17ef80b80f0460602205eb782f5ac17ace0bd63025b3812d98096ca0bb5f01daf02ed6c0d6b40bb57035ab02ed4c076a40ba6b05d3184296c294a60ba3b05d1c82e8cc1f4620b96b05cb183256c192a60b93b04c9c82e4cc132620c923024378121b4090ce048650243181217c090b604857024298120ec090720482f0241181207c0902605c5f02e2d81715c0b8a605a5b02d2982a92c154860495f024ad81254c1329e0994b04ca382650c1325e099230242f81216c090ae0484f0242581211c090860482f0241181207c0903604817024098175bc0bad605d6702eb1812dbc096dc04b6d02daf80ed780b6b605b5a02dab81ad580b6a603b5202d3581698c154b60aa5302d1d85a8e40b46605a3102cb581658c152b60a95302c9d8164e813273bb13802c9b0164cc0b2620c923024378121b4090d60586a02433812198090ca0485f0242d81215c090a6048490241d8160e8090720482f0241181207c0902606c5f01e2d81b15c078a60aa5b0552981a92c074860995f04cad82655c132a60494b024a380e50c1326a0992f04c9181217c090b6048570242980e13c0908e038430241781208c0903e0481b0240b80e04c0dade03d6b036b380f58c0d6de05b6e035b581ada80d6ce0ab66035b1816d88096ae04b56025aa82a9ac154c606a5b01d2981a8ec2947206a330351882a5ac152c60695b01ca981a4ec0d27409939dc89c01a4d80d26606931064918121bc090d60a86a02433812198090c60385f0242e81215c090aa038530242480e0ec070720482f0241181207c0902604d7e05ebd0135d80bae403d6e056b501359807ac404c5e05db9042da8074dc10a6a0853300e988094bc16a5d07d2e012968094b204a580252b012954094a804a520b52883e9401747a0495906ca88324a4192420b87a0243b0121240905a04829024128120841fadc0bd6d0363680f1a40d8ca03c6105db701edb0132d2099610243682f5bc29ad610d6705eb182e9bc0b4dc0fa6b07d3503e99f6c4cc0ba6302d3103e97c074bc0fa5b0352d03e95c0d4ac0fa5301d290128f4192d60b963064ad83254c192620c92b04c9483248c132420486f0243583e1a8090ce048660243181217c090b604857024298120f40903e0481305eb78475ac21ace0bd6306db582ed8c1b6b60db5304d190265bc0b2dc0996b04cb502659c2b2cc0996302cb102657c072bc0995b034ad02655c0d2ac0995301ca90264fc1b27c0993304c990124b4090de0486b0243381218c090be0485b0242b81214c0907e048330241682f5bc17ad60bd6705eb18131bc098dc04c6702631817188098be04c5b0562d01315c098ac04c53025a702e9ac174c610a5b0a52981292c0949204a4307d2082e5ac172c60c95b064a981252c092860c92302433812198090ca0f85f0442d83e15c110a60484f0242703e1341d05e088230640f82204c17ade14d6b086b382f58c098de04c6e02635ef11a8098ce04c6602631ee9188098be03c5e0262dee1168098ae04c560262980f1480969db726b05d3184296c294a604a4b0252481290f6a4820c96b05cb183256c192a60494b024a481250f682820c923024378121af660d4048670243301218c090be0485b0242b81214c090720482f0241181207c0902607a34d89b003a9b0094d007a64025300135b00b4d804a600243200f9f807cfa14d7a01ebceb15d807ae3ac5660a6b2e7d1b7608ca05a7e0253d64c9d8094e405a6e025368169b0094d404a69025346bc998094ca0ea6402531012984094c003a5e0252d01a958074a404a4a05d230128f4192d20c961064ac8325442325204921c603d0121d8090dbae06a0243483a1a0090cc0486502432012184070bc0385202418812078290240c97003d3e0129e01d4e804a7003d220139f03b2f8149700253c01a9d0272f8149700243e00f9f807cfbac57e0a6beeb15b807ad214d6201eb0ead1f7388ea14c5dcca2aea89f8094fa0ea7c0253d0129e4094f006a760253a81a9d0094e404a71025380169b8094d5922660253100e978094b406a5601d290129281748c04a3d0ecbf0325e4292e40c971064b80464a4092420487e0243e8121f0090f204875d48390121c41d0e18b06a0243300e178070a4048310240f0520481d4f804a780353a0129c00f4880c9700243e0221c33eada03d69d3ab280f587488eda446602d3f0129e82d4ec04a7202d370129b40b4d804a6a025348129a02d4cc04a6507532012988094c204a6001d2f012968154ac03a520252281e9100947a0c969064b085a4a4092421687a0243b0121b42d0d40486907434012198090ca04864024308121782d0a404849024188120782d02406a6c0253403a990094c00886802432688dc01d4f807a74d123e012de00f6e807a3403d1a6891bb308ac04b6a0b5b300ed78076a404a3d0251d0128d80f46a07a340b49c8124c42d0d4048660242f05a1482d05404829024130120840903c16812d2abe80f5e738aea03d71d223f6911bb2e8ada3372d09b805a9f8094fa0ea7c0253d0129e4094f007a760253a81e9d0094e404a71025380169b8094d416a660253100e978094b40aa5601d290128f4192f20c9710b494812484090fa048790243a8121c42d0d4048660242f05a148090620481e0b4090169b0094d00ea640253001e910110d004864 16 65535 6 63 11 2047 21 2097151
def cc_33_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xddc2daccd02bcd4bc2eac185c141bd8fb132ad10a22c95f189f0855278f2711f64345773501d43343bdd2ef42b0f1ef11b0f15d511d0118111800f880b90002e 0xba4c03d1e02ed88216b405a6201d2f01a9680d4ac03a5204c94826484170d40b8660241682f5f817acc0bc720863500edb8216d410b6601db102ed540f6a80bb4d0651c8328c4172f40b976024aa8124f41127204935044988161f8170f40b87602c3900e1b8150d40a86601c31012157be07c0b83de201e02e0e80f07207838ef01b02e0d7ba0680b83203c1881e0c01b05c0b82201dad0169b8334d419a6602d3100e9681325209921074350521980705a10d7e01eb300f1a8176fc03b7a0cdbb00edc8076aa07b5401da68328e4074620e97a0a4bb0125540727a089390249a80e4c4150fc0e87a0cc3b02a1c8070dc0386a01c3300e188090aa0383e01c1e80e0f0070740783903c1c00e0d81d06bdb03401c1900e0c4070600d82e06c1170c133840780783806c1a01e0c00702810c6e01e2b0571500b2dc1896a0c4b3016588072b404945e109f7604c8270d40c8660242280e07417cfc03e72086bf00f5982bac80bb7201db5032d08174fc03a7a0c53b00e9c8074aa07a54ec92700e9080747a1397a064bb0125540927a0392d04494812494072420a87e0843d0621d8150e40386e01c3500e198070c404855e08270421081907a0983c01c1700e0b4070580382a03c1481e0a00704c10825eb81200e08807042038200a62b0329a8194a40596e0c4b50625980b2c40395e034ad01a558072a40e86a064330220c4110420481d0aebf053598196f40cb6205d3f0329e8314ec0ba7201d370329a8214cc03a620652a81e9501d2f40c976024aa822504112620492d04494812494112421287e0743d0621d81d0e40386e07435052198070c40485504c170320b4130580c82a03c1481e0a01904c0e825ea8120260880f0420782005eb782f5ac17ace0bd6305e3702f158176d60bb63075ad83ad4c174d60ba630852d84e94c1d4660896f02cb70225b4112ce0896503cb1816588112be0795b044ad02255c152ac07953024a28224fc1d27c07933044990224bc0f2460486702433012194110be0885b0442b82214c1108a0883f044198220bc110460781f02c0e8135bc09adc08d6d026378131ac098ce04c6305e2f82f16c178ae0bc53025b702ed781768c04a6b0253182e96c174a610a4b0a5218125ac092c60b95b05ca983252c192860c923024378121b8170da0b85f02c2f01e16c0f0a60585205c2781e12c150940b8470542301e10c0906a0b82fe001701e08c170440b81f03c09816d88156b405a6201d2f01a9680d4ac03a5202d1e84a4c4132520992102c350161980907a0482d044148120941104205d6f02eb70175b40b8de05c6b02e3381718c0b8be05c5d02e2d80f1640b8ae06c5502e2980f1440b4d605a6302d2df449640b4a605a510552582a90c0b2d60596302cad8265640b2a605951054a582a50c252460586b02c350221a4090ce0586602c31816184090ae058560242a81213c1109604847044218120bc110460481f0440982f17c178b60bc5705e2981ed780f68c0ba5b05d2b82e94c1d49e0ea4b0752383a90c172b60b953084a584250c1d2560e9230242f81215c110a60484f0442581211c110860482f0441582208c0903e0881305eb782f5ac17ace0bd6303e3701f158176d60bb63075ad83ad4c174d60ba630852d84294c1d4660496f024b382258c092be0895b024ab82254c0927e089330249782248c0f0ce0b86603c3281e17c070bc0785b0342d01e15c0d0ac0785301c2901e1140f07e0e83e03c1ef3c0f00f06a0783303c1901e0bc1305c0782303c1101e07c1103c0781d03eb781f5b80fada0bc6f0363682f1ac078d20bc670363282f18c078c20bc5f05e2d82f15c178a60bb6e025b602ed781768c0ba6be213482e98c174c20ba5b05d2984292c334860b96b04cb482e58c132c20b95b05ca984252c3128618923024378121b4090be0885b0442c82214c110a20484f0442581211c110860482f0441181207c1102605c5f02e2d81715c0b8a605a5b02d2982a92c154860595f02cad81654c1329e0994b04ca382650c1325e099230242f81616c090ae0484f0442581211c110860482f0441181207c110360881302eb78175ac0bace05d6302db5816d8c156b60ab5302d3581698c154b60aa53075198125bc0b2d60596a024b3816598092be0895b024ab82254c0927e089330249782248c0b0de0586e02c3681617c070bc0585b02c2d01615c0d0ac0585301c290161140b07e0e83e02c198160c80b05e0982e02c16f300b00b04a0582302c1101607c1103c0581d0362f80f16c0d8ae03c530552d82a94c0d49603a4304caf82656c132ae09953034a581a51c072860992f04c9181217c110b6048570442980e13c0908e038430241782208c0903e0881b0440981b5bc07ad606d6701eb182adac156c606b5b01da982a9ac154c606a5b01d2983a8cc092de0896b044b501259c152cc0896301caf81255c072a60493f044998124bc112460686f02c3701a1ac0d0d4068670543301a18c0b0c4068570342b01a1540d08a0683f0741f01a0cc0d0640682f04c1701a0b794058068250341181a0880d03e0881e0340e81ad680b4dc0aa6a055330169880d4b406a3d04c94826484150d40a86601c168220a40704a08821036b78175b80dad60ad6a036b381b5980dac605d620363780f1ac0d8ce03c630362f81b1780d8ba0aa6b0553181a96c0d4b206a53e412881a92c074860a96b054b181a56c0d2b20695304ca881a52c0728614923024378221ac150d4048670543302218c070be0385d01c2781a12c0d09203843044208120bc110460481f0440981f174218aa05b6202da902ad28174d40ba6603d2d01e9580f47a0b86a05c3301e1680f0ac0883103eb702f588178d40bc66055b101ad680d6940ba6a05d3301e9780f4a403a4e01d2101e8f4212921594105c3502e1980f0bc078520441882f1b8178ac0bb62085ad02e9981d4ca03a5e0352d01a958074a40ba450252202e8f413252099210241280e8d02bac809a3003caa70c53384278039380749a00e4c009adc08d6d025b702ed781768c04a6205d29042928092c40595e05cae83a5540b2a40694a034a301e4b417ade19d6b086b382f58f8c8ddc545605db1042d68174de05a6e07535f109a81d4ce0ea6605d318169881d4be03a5e0752d81a9681d4ae06a560752980e9480f47a1896b05cb184256f822a60e92b04c9483a48c132420486f0443583a1a8090cfc00660443181217c110b604857044298220c40903e08813 16 65535 6 63 11 2047 21 2097151
def cc_33_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xfdc877ee37f81b594cf5766036fd677d03be015d636bd5d5592a0554e0462c8915028a40c343e1a010c02742433ec5901ec8006047aa2c11f646e4327200a920069c0006 0x4d6e01358805c5d01715407b5d01ed540ea5903a944048660121940485600e1540684a01a1180e82e02208804d6f0135b804d6b01359c04d6301758806c6f00f1ac06c6700f18c04c5f01317808c5d02adbc0ab67012d7c0bb5d012d5c04b5500ed3c06b4702a9ac0aa6301296c04a5901294dff25101a92c03a430428ec0a96b02a58c0495b01254c0694b00e50c0c93b03248c048670121980486501217c0485e7f81740384f00e1380684b01a11c0384300e1080883b03e0dc0e82f02208c0c81f02204c04d6f0135b804d6b8495a804d6701359804d6383d58806c6f00f1ac06c6700f18c04c5f013179e345d02adbc10b67012d7e0d35d012d5c04b5500ed3c06b478209ac0aa6301296c04a5901294e0125101a92c03a430428ec0c96b02a58c0495b012564049538005440694b00e50c0c93b03248c0486f0121adfd06a01219c0486601218c0385f00e1780385d00e13c0384e01212c0484900e10c038420121040483b0120dc0482f01208c0481f01204c03d6a00f17403c5900f15403c5102ad9816a5905a94410a3902656409951012174068590121540685100e128038460220e41682e03e08803d6d00f5a403d6500f5840ac7602b19816b6902ad8410b490329a40aa610125b4089690125940896100e5740395a00e558049550225241693e03e4c80587e00e1e80a87600e1c80586e00e1b40586c00e1a80386900e1a00a86600e195fb06400e1880386100e1800385e00e1741683e00e0c81a82e00e0880a81e00e07403d6900f1b403c6900f19403c6105a9a416a610265a4099610121b4068690121940686100f5f403d7900f5d403d7102b1f80ac6e00f15810b7905adc40ca790329c41097e0125f40497c0225e40497503e5c8089710225c00395d00e568039560125541693e03e4c81087e00e1f5f907c00e1e80387900e1e00787600e1d40787400e1c80387100e1c00586e00e1a81986600e1880385e00e1740384501e1101683e00e0c81a82e00e0880a81e00e0740ea747b093003a3c016d3003a3c00e98803a5e00e96803a5600e94807a4a01e918099290264840482d01a0a40482501a0840ac7200f1a816c5a00edb803b6a00ed9803b62042d6810b5602ad340ca390328c40396d00e5a8039660125940493d0224e4049350224c40587e00e1e9eb07600e1c80386e00e1b40385a02e1580384d7a0131f703e00e0f5e603c00e0e80383900e0e1f603600e0d5f503400e0c80383100e0c00d82e00e0880a81e00e0740ab6a00e9a803a5e00e96803a5600e94807a4a01e918099290264840385d00e168038560121540482d01a0a40482501a0840ac7a00edb803b6a00ed9803b6202ad6810b5602ad340ca3902a8c40396d00e5a8039660125940493d0224e4049350224c40587e00e1e80a87600e1c80386e00e1b40385a02e1580583e00e0f40583c00e0e80383900e0e00a83600e0d5f303400e0c80383100e0c00d82e00e0880a81e00e07405b6200ed680bb4a00e98803a5e00e96803a5600e94807a4a01e91805a3d0264a4099210120b4088290120940882100f5bc03d6e00f5b403c6f00f1ac03c6900f19c03c6300f18403c5f00f17403c5b00f16403c5700f15403c5300f14405b6f016d9c05b5f016d7405b5701ed5403b4f00ed1c05a6b01698c05a5b7c496405a5301694403a4b00e90c0ba3b0165ac0596301656c0995901654c0595100e52c0394302e4ec119230121bc0586b0221a40486701618c0586101217c0485d01616c0885901215c0485501614c0585100e13c0384b00e11c038430220ec048370120bc0882301207c0881379cdc00ea6479cde1ec36a00e9a803a5e00e96803a5600e94807a4a01e919e723d0264a4099210120b408829012094088217b0dc003a7000f5bc03d6e00f5b403c6f00f1b403c6b00f1a403c6700f19403c6300f18403c5f00f16c03c5900f15c03c5300f14419b6f01edb419b6701ed940ab5f066d5c03b4f00ed1def26b7989a5ee2637b4985eb25b02a94c03a4b00e90c16a3b0465ac0996904658c0996104656c0a95300e52c039430464ec119230121bc0486d0221ac0686901219c0486502218c0886101217c0885b0221640485702214c0885100e13c0384b00e1280384700e118038430220ec048370120bd8902e02208ce302201207c0881300f5bc03d6b00f59c03d6301f1bc05c6e01f1ac0bc6a01f19c07c6601f18c05c6200f17c03c5e01ed9803b5e00ed380ba6b02e98c03a5b00e94c07a4b01e92407a4303e90407a3902e5ac0b96300e56c0395301e52c0794901e50c0994104648c0486f0221ac0486702218c0385f00e16c0385701e12c0684901e0e40482f02208c0481f02204c05b6e03adb40eb65016d8807b4a01ed1803a5e00e94805a3d00e8e803a3600e8d403a340220a40882103a9980ea6500e97803a5a00e95803a5201e92807a4679c8f4099290264840482d01a0a40482501a08403d6f00f5ac03d6700f58c16c6f05b19c03c5f00f15de836a00ed480ea6f0169b80ea6b7989a80ea6703a9980ea6301698803a5300e9480ea4b01e9280ea4701e91803a3d0465ac1196300e56c0395304652c0e92b0264a40e9230264840486f0221ac0486702218c0385f00e16c0385702212c048470220c40882301a0840481f02204c03d6f00f5ac03d6700f58c1ac6f06b19c03c5f00f15c0db6b036d8c03b5b00ed4c0db4b0269a803a520265bc0596e0265ac0996a02659c1396602658c0596200e54c0395202652c0794a02651c079460264fc0d93e0264cc0993200e4b40486f0221ac0486702218c0385f00e16c0385702212c048470120fc0c83e0220cc0d8320220840881301a04403d6f00f5ac03d6700f58c0ac6f02b19c03c5f00f15c0ab6b02ad8c03b5b00ed4c0eb4b02a9ac0aa6300e96c03a5303292c0ca330125bc0496b0225a8049670125980496300e57c0395e00e574039570125540395300e5480494b01251c0493f0124cc0492f01248c0686f0161b80686b01a1a80686702a198068630161880385700e1580485501a12c0684a01a11c0784601a0fc0e83e01a0cc0683201a0bc0982e01a0b40902c01a0940682301a0880381f00e0780381d00f5bc03d6b00f59c03d637e91bdf846700f17c03c577d0dadf236300ed6c03b5305ad2c11a6b04698c03a5b00e94c11a4b0468cc0496f0225ac0496702258c0395f00e5740395b00e5680395700e5580495502252c049470124fd8813e0224cce21320124bc0892300e1bdf006e00e1ac0386a00e19dea06600e18c0386200e17c0385e00e1740384b00e128038477a41180383f7940f80383300e0c80382f7900b80382300e0880381f78c0780381d0171bc0ac6b02b19c05c6301717c07c5d01f16c07c5704315405c5302edac05b6301ed6c05b5302ad2c10b4302e9ac05a6301e96c05a5302a92c10a430568cc0496f0225ac0b96a01259c0b96601658c0495f0125740795b01e5680495701e5580495501654c0494f02252c0494702250c0493f0224cc0492f02248c0586f01e1b40786b01e1a80786702e1980786501618c0485f0121740785b01e1680785701e158048550121500585301e13c0784b01e11c0784301e0fdc603e01e0cc0783201e0bc0782301b5bc07d6e01f5ac06d6701f58c0bd6201b1bc03c6b02f1a806c6702f19803c6302edac0ab6301ad6c07b5301ad2c03b4302e9ac0aa6301a96c07a5301a92c10a4900e90c15a410528cc0496f0225ac0b96a01259c0b96602258c0495f01e5780495d01a56c049570125540795301e5480394f01a52c0494700e50c0493f0224cc0492f02248c0786f01e1ac0786a01e19c0b86601e18c0785f00e1780485d00e1700685b01215c0485500e14c0385200e13c0384e01e1340684b01a11c0784500e10c0384201e0fdc503e01e0cc0783201e0bc0782302ed500bb4c03a9d004a5402e93007a3c 17 131071 7 127 11 2047 22 4194303
def cc_33_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x852e5f2c477e99c23b6a6c590335d6d554c252e493827474d8fbc336710cf942eea095cc23c3476321d4086c121b0006a0414cb851041204845061140044020f0402136020c80010 0x1b5bc03d6b01b59c03d6302b1bc0ac6700f17c06c5702adac0ab6301ad6c03b5303ad2c0aa6b02a98c06a5b00e94c0fa4b03a8cc0496f0225ac0496702258c0395f01a56c0495700e54c0894b01251c0493f0224cc0492f02248c0686702a1980686501a15c0685601a1540684b01a1280684701e1180683f03a0f80683301a0c80682f0260b80682d87c0b00682501a08c0682201a07c0881e01a07406d6f01b5b806d6d01b1bc04c6d00f1ac03c6901319c04c6500f18c03c6101b17c06c5d00f16c06c5701b15403c5302adbc07b6d02ad9c07b6502ad7c0ab5700ed3c06b4702a9ac14a6902a98c0aa6102a96c0aa5301a92c03a430428ec0a96b0265a40a9630265840a95b02a54c0694b00e50c1093b05248c0486f0121b40386b00e1a4048670121940886300e1840485f02216c0885901215c088530221440384f01a12c0484700e10c0883b0120dc0482f02208c0481f02204c05c5f00f16c05c5700f14c05b5f016d5c03b4f01ad1c05a5b01694c06a4b00e90c0ba3b01657c0595b01654c0694b01a51c039430264ec099370264bc0992301217c0585b01215c0585300e13c0684b01211c038430220ec048370120bc0882301207c0881b02204c05d6f00f5ac05d6700f58c05c6f01719c03c5f01b15c05b6b016d8c06b5b00ed4c0bb4b0169ac05a6301a96c03a5302e92c0ea330125bc0596b0165a8049670165980596300e57c0695b01255c0395302252c049470124fc089330124bc089230161bc0586e0161b40585701a1580585501612c0584a01611c078460160fc0e83e0160cc058320160bc0982e0160b61c02c016094058230160880581f0220780581d01b5bc03d6b01b59c03d6301f1bc05c6e01f1ac0bc6a01f19c07c6601f18c05c6201315c04c5601ad5806b4e02e9ac0aa6301a96c03a5301e92c07a4901e90c0fa4102e5ac0a96301a56c0395301e52c0794901e50c0994105248c0486f0221ac0b86a01219c0b86602218c0385f01215c0385300e12c0384901e0e40482f02208c0481f02204c06d6f00f5ac06d6700f58c0ac6f04319c03c5f01b15c06b5a02a9bc05a6e03a9ac14a6a03a99c0ea6602a98c05a6201296c04a5a03a92c07a4a03a91c07a4601a8f41496b02a58c0695b00e54c1094b03a4ac0992903a48c099210121bc0886b03a1a8048670521980886300e17c0385e01215c0385300e1480884b01211c0883100e08c0382101207c0881301b5bc03d6b01b59c03d6302b1bc10c6700f17c06c57036dac0ab6301ad6c03b53036d2c09a6a02698806a5a00e94809a4a0268c80996f0165b80996b0265a80996704e598099630165880495b0125680994b01e5280994701e5180993f0364f8099330264c80692d0121bc0886b01219c0886300e17c0485700e14c0884b01211c0483f0220cc0482d0220840381300e04406d6f00f5ac06d6700f58c0ac6f02b19c03c5f01b15c0ab6b02ad8c06b5b00ed4c0eb4b02a9bc0aa6b02a99c0aa6301296c06a5700e94c0ca4b03e91c0ea3f0328cc0496f0225ac0896a01259c0a96602258c0395f00e5780495d01255c0495500e54c0395202252c049470124fc089330124bc0892b00e48c0686f02a1b80686b01a1a80686702a1980686301a188048570121580485501a12c0684a01a11c0f84601a0fc0e83e01a0cc0683200e07c0381e00e0740ab6201ad6810b4a00e97806a5a01a95803a5204292810a4602a8f40d92d0264a40d9250264840482d0220a40482502208406c5f00f16c06c5700f14c0ab5f042d5c03b4f01ad1e1625b02a94c06a4b00e90c10a3b02a57c0995b04e55c0995301252c0694700e50c0993b0424dc0d92f02648c0485f02216c0485702214c0384f01a12c0484700e10c0883b0120dc0482f02208c0481f02206c0381301b5bc03d6b01b59c03d6302b1bc0ac6700f17c06c5702adac0ab6301ad6c03b5303ad2c0496f0225ac0896a01259c0a96602258c0395f00e5780495d01255c0495500e54c0395202252c049470124fc0893301a1bc0a86e01a1ac0686a01a19c0a86601a18c0686201215c048560121540684b01a1280684703e1180683f03a0f80683301a0c80682d0240b00381f00e0780381d01b5bc03d6b01b59c03d6302b1bc10c6700f17c06c57890dac0ab6301ad6c03b53042d2c14a6b02a98c06a5b00e94c10a4b0528cc0496f0225ae2316a01259e2216602258c0395f00e5780495d01255c0495500e54c0395202252c049470124fc089330124bc0892302a1be2006e01a1ae1e06a02a19e1d06601a18e1b06201215c048560121540684b7241280f8478681180e83f8640f8068331940c81382f8600ba1702d8540b21402501a08c0802200e07c0381e00e07406d6f01b5b403d6b01b59c06d6500f58c04c6701319804c6500f17c03c5e01b16c06c5a01b15c06c5600f14c03c5202adbc0ab6700ed7c06b5702ad3c07b4d02ad1c07b4502a9ac0aa6301a96c03a5302a92c0aa4902a90e062410428ec0a96b02a58c0695b00e54c0a94b0265240a9430265040c93b03248c0486f0121b40486b01219c0486501218c0385f01216c0485700e14c0384f00e1340484b0121240484700e114048430121040483b0120dc0482f01208c0481f01204c05b6201ad680bb4a01298803a5e01a96806a5600e94807a4a01e91805a3d0264a4099210161a8048660120c40482d0120a40482501208405c5f00f16c05c5700f14c05b5f016d5c03b4f01ad1c05a5b01694c06a4b00e90c0ba3b01257c0495b01254c0394f01a52c0694700e50c0993b0264dc0992f02648c0485f01216c0485701214c0384f01212c0484700e10c0483b0120dc0482f01208c0481f01206c0481701204c05d6f0175b403d6b01759c06d6500f58c04c6f0131b804c6d00f17c03c5e01716c05c5a01715c06c5600f14c03c52016dbc05b6700ed7c06b57016d3c05b4d016d1c07b450169ac05a6301a96c03a5301692e1124901690c05a4102e8ec0596b01658c0695b00e54c0594b016528099498405200594601650c0594102e4ec0c9230121bc0486d0121ac0586a01219c048660121940486300e17c0485b01215c0385300e13c0384d01212c0584a012124048470121180384500e110048430121040483b0120dc0482f01208c0481f01204c07c6e01b15805a6e02e9a80ba6601698806a5601e8f4099290264840b86a0121980482501b5bc03d6b01b59c03d6301f1bc05c6e01f1ac07c6a01f19c0bc6601f18c05c6201b16c06c5a01edb806b56012d180ba6b02a98c06a5b00e94c07a4b83892407a4301e9040b96b02a58c0695b00e54c0794b0265240794301e5040c9230121bc0486b02e1a8048670121980486300e17c0485b00e14c0384f00e134048350120bc0482301207c048130129500aa3c0131b803c5e01b16806c5600f14807b4d01ed140aa6201a96810a3a0265240994102a1a80486600e1340484900e1140484102ad320a27402a93004a3c0139f80ae7a0139d805e720135b80ad6d02f1b404c6502adc806b5a042d2804a6e8309b60b26c0129a804a690129a004a6601299404a6401298a0926181898003a5e01a96806a5600e94810a4a0429180aa3d0125a40d9610324a40c92102a1e80487600e1b80386d00e1780485900e148048510120b4048290120940482102adf20437402a93005a3c02ad8806b5a042d280aa6681099403a5e01a96806a5600e94807a4a01e9180aa3d0264a40992100e0b40482900e094048210431f004b7002ad8005a7c8109a00aa6001edb004a608115b80ad6d01b1b419b6e01edb407b6c01ed960336201298804a6002a94806a4a0428e8099690265840486d01b5bc03d6b01b59c03d6302b1bc10c6700f17c06c5702ad8806b5a042d280aa6f0169ba0726b8189aa052678089980aa6301698806a5b01a96810a4b01e92810a4701e91804a3d0325ac0a96301a56c0395303252c0c9310324ac0992903248c099210121bc0486b7fc1a8048670121980486300e17c0385e01216c0385300e1480484b01211c0483d00e0bc0382d01207c0481301b5bc03d6b01b59c03d6302b1bc10c6700f17c06c57036dac0ab6301ad6c03b53036d2c09a6201a96809a4a0268c80996f0165b80996b0265a809967072598099630165880695b01a5680994b01e5280994701e5180993f0364f8099330264c80492d0121bc0486b01219c0486300e17c0485b00e14c0484b01211c0483f0120cc0482d00e07c0381d02ad8806b5a042d2805a6e01698806a5a01e92807a460128f40c9310121980486500e1780385203a0f40e82d 18 262143 7 127 11 2047 22 4194303
def cc_33_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xba815b04ad8016a83b4c158c36956342909d48488c6430321808f43478063809139189c04303de762dd2d6d42b5e197c669cc34d81a6a0504626044211e0de5426920026 0x8f0dc003a7002ad8807b5a00ed280ba5e01e96807a5602e94803a4e00e92803a4600e9080aa3d0324a40c9210120b4048290120940482105e9d23c24c00e8f005b6800e9b003d6200f17403c5900f15403c5101ed7407b550265640995101217404859012154048510175f803d7a8f95d803d7200f5b803d6d00f17403c5a00f1580bc558f51500ab7200eda803b5a8bcd6019b4a00e9b803a6a00e99803a6200e97803a5d00e97003a5a8ec9662d25800e95a3a2558e495003a5200e94403a5004292810a4602a8f40d95900e5440c9290324840386a0121a40386600e184038560121540482d0120a40482501208405c6e00f18806c5e00f17403b4d00ed2803b4602ed140bb4402a9a80695e01a548048590121440384601211403d6a00f17403c5900f15403c5101ed7407b5502a9a8099590265440485d012164048550121440384a00e11805d7e00f5e80ad7600f5c803d6e00f5b403c5d00f16803c5602f1540bc5402ade803a6e00e9b403a6c00e9a803a6602a9963726400e98803a5e00e97403a5c00e96805a5901696003a5602a9563625400e94803a5100e9400aa4a0429180aa3d036564039510324a40a92100e1a80486900e1980386100e158048550120b4048290120940482100e8d2343680169b23326805e99005a6001e92003a5c05e9f007a7801e9d231270016db817b6d05ed9405b6201ed2807b4600e97803a520168f403a3a00e8d803a3500e8d00c9290324840482d01209417a6605e99403a5e00e96803a5600e94807a4a01e91a2e23d0264a4099210120b4048290120940482100f5bc03d6b00f59c03d638c91be3046700f17c03c578bcda803b5205e9bc05a6e05e9ae2d26a05e99c17a6605e98c05a6200e94c03a5205e92c07a4a05e91c07a4600e8f40c96b03258c0395b00e54c0c94b0324c40c92b0264a40c9230264840486f0121ac0486701218c0385b00e15c0385301212c048470120f40482f0120b40481f01204c0bd7e00f5e819d7600f5c803d6e00f5b410c7e00f19803c5601f15019b7a02a9f810a7a05a9d80aa7200e9b803a6a00e99803a6200e97803a5d00e97003a5a01e96407a5800e95810a5505a95003a5200e94403a50036564039510324a40c92100e1a80486900e1980386100e158048550120b404829012094048210269a00596c0265a01c9640165801c97c01e5e0079740265c00487c04e1c003d6f00f5ac03d6700f58e2a46f8a519c03c5f00f15c0db6b036d8c03b5b00ed4c0db4b0269a803a520268c80996f0165b80996b0265a809967072598099630165880395300e5480994b01e5280994701e5180993f0364f8099330264c80392d0121bc0486b01219c0486300e16c0385700e14c0484b01211c0483f0120f8048330360c80482d01207c0481d00f5bc03d6b00f59c03d6300f1be5246e00f1ac03c6a00f19e4e46600f18c03c6200f17c03c5e00f1764936f90cd9c03b5f00ed5c03b4f00ed3403b4a00ed1c03b46904d163f3448e09ae3526300e96c03a5300e92e2c24900e90c03a418ac8ec0c96b03258c0395b00e54c0394b8a05240394300e5040c93b03248c0486f0121ac0486701218c0385b00e1680485900e15c0385600e14c0385100e11c038460121140483b0120dc0482f0120b8048233900880481f01204c0ea7402a93006a3c01a8f00ac7201b1a810c5a00edb806b6a01ad9803b62042d6810b5602ad340ca390328c40a97a02a5d80396e0125b40496500e5880493d0224e4049350224c40587e02a1e80a8760161c8048660121940a85a02e15a2603e02a0f41483c02a0e80683901a0e22503602a0d41483402a0c80683101a0c00d82e02a0b61602c02a0940a82200e0780381d01b5bc03d6b01b59c03d6302b1bc0ac6700f17c06c5702adac0ab6301ad6c03b5303ad2c0aa6b02a98c06a5b00e94c0fa4b03a8cc0896f0165b80896d01a5ac0896702259406963016588049570125580495501a52c0894a02251c0b9460224fc0e93e01a4cc089320224bc0892d0224940692301219c048660121940385f00e1780885d01a16c068570221540385300e1480884b02211c0883f0220cc0882f02208c0681f0160740381b00e0680881700e0580881500e050068130135bc04d6e0235b404c6f00f1ac03c6901319c03c6300f18406c5f00f16c06c5700f14c04b6f012db804b67012d880ab5f02ad5c03b4f01ad1c04a6b01298c0aa5b02a94c06a4b00e90c10a3b0125ac0496302a56c0a95301a52c039430324ec0c9230121bc0486e02a1b40a85f0161780685b02a15c06853016148048470121180484501a0ec0a83a02a0dc0b83602a0bc1482e01a08c0a82202a07c0a81d02a05406813016d8806b5a02ed2805a6200e97806a5a01a95803a5201e92807a460168f4129310264a4099210161a8058660120f40482d0220a40482502208405d6f0175b805d6d0171bc05c6d00f1ac05c6701b19403c6301317c04c5d00f16c03c5901715c04c5500f14c03c51016dbc05b67016d7c05b5d016d5c07b5500ed3c06b470169ac05a6301696e2125901694c05a5101a92c03a4302e8ec0596b01658c0595b026564059530165440694b00e50c0b93b04a48c0486f0161ac0586a0221a404867016198058630161840485f0121740585b0161680385900e160048570161580485500e14c0385100e13c0684b01211c038430220ec048370120bc0882301207c0881301b17c03c5b01b15c03c5302ad7c0ab5700ed3c06b4702a96c0aa5301a92c03a430368ec0995b02655c0995301a52c0694700e50c0993b0264dc0992f02648c0485f02216c0485702214c0384f01a12c0484700e10c0883b0120dc0482f02208c0481f02206c08813 17 131071 7 127 11 2047 22 4194303
def cc_33_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xf007f1acf586b8c40c2085c29eac6b3444940c430e1d782e31160a2300097e04b71049a424c01112a888042c31b6c0da026510320117a2cad203d331b46870d427220027 0x4d6e0175b404b6e012d8804a620169480aa4a02e8e8049620125480694a01a5180793a01e4d80592d0175bc0ad6b02b59c05d630171bc0bc6702f17c0ac57016d880ab5a02ed2804a630129880ea5f00e9780aa5b01a9680aa5701a9580ea5300e9480ba4b01e9280ba4701e91805a3d04a5ac0596302a56e5f15302e52c0e92b0264a40e9230264840486f0221ac0e86a01219e5e06601217c0885b01215c0885302212c048470220c4088230220840481f02204c05d6f02b5ac0ad6701758c05c6f02f19c0bc5f02b15c0db6b016d8c0ab5b036d4c0bb4b0269a805a6202696809a5202692809a3201258c0496202657c0395e02656c0695a02655c0695602654c0395202652c0794a02651c079460264fc0d93e0264cc099320164b40486f0221ac0486701217c0885b01215c0885302212c048470120fc088330120b40882102204c088110175bc05d6b01759c05d630171bc05c6702b17c0ac57016dac05b6302ad6c0ab5302ed2c05a6f0169ac04a6302a97c0aa5b02a95c0aa5302e92c0ba4703a8fc0ca330125bc0496d0165ac0596a01259c059660125940495f02256c0495702254c0894b01251c0493f0224cc0492f0224ac089230121bc0486e0121b40585f02a1780585b0161680585702a158058530161480584b0161280584702e1180583f03a0f8058330160c80581f0220780581d016d880ab5a02ed2803a5e02a9680aa5600e9480ba4a02e91805a3d0264a40d9250264840482d0120940882101717c0ac5b02b15c05c53016d7c0bb5702ed3c0ab4796896c05a5302a92c11a4302e8ec0595f02656c0495304653c0994b02a51c099430264ec0b9370364bc0992301217c0885b01215c0585301213c0884b01211c088430220ec048370120bc0882301207c0881b02204c05d6f0175ac05d6701758c05c6f01719c0ac5f02b15c05b6b016d8c0ab5b02ad4c0bb4b0125bc0496d0165ac0596a01259c059660125940495f02256c0495702254c0894b01251c0493f0224cc0486f0121b80486d01617c0a85e01616c0585a01615c0a85601614c0585201612c0584a01611c0b8460160fc0e83e0160cc058320160b40c02c01607c0881e0160765601c0175bc0ad6b02b59c05d630171bc0bc6702f17c0ac5703adac05b6302ad6c0eb5302ed2c0ca6b01698c0aa5b03294c0ba4b0328cc0496f0125b80496d01259c0496501258c0596201257c0495b022568049570125580495301252c0894a01251c049460124fc0493e0124cc089320124bc0492301219c048660121940885f00e1780885b01a1680885701a1580885300e1480884b01e1280884701e1180883f03a0f8088330220c80882f0260b8088230220880481f0120780581d01717c05c5b01715c05c53016d7c05b5702ad3c0ab4701696c05a5302a92c0aa4302e8ec048570121580485502213c0884b02211c088430220ec088370220bc088230175bc05d6b01759c05d630171bc05c6702b17c0ac57016dac05b6302ad6c0ab5302ed2c05a6b01698c0aa5b02a94c0ba4b03a8cc049670125980496502257c0895b02255c0895302252c089470224fc089330224bc089230121bc0486e0121b40585f01616c0585a01615c0a85601614c0584b0161280584702e1180583f03a0f8058330160c80582f0160b4058259580900582301205c048160175bc0ad6b02b59c05d630171bc0bc6702f17c0ac579c4dac05b6302ad6e6f35302ed2c12a6b01698c0aa5b9ac94c0ba4b9a48cc0496f0125b40896b9545a8049679945980496501257c0895b01255c0895302252c049470124fc089330124bc089230121bc0486e0121b40a85f00e1780585b86c1680a85798c1580585300e1480584b72c1280b8479881180e83f9740f8058331ec0c81282f9700ba5b02d9640b25802501608c0a02202207e5701e95407405b6200ed680bb4a00e98803a5e00e96803a5600e94807a4a01e91805a3d0264a4099210120b4048290120940482100f5bc03d6e00f5b403c6f00f1ac03c6900f19c03c6300f18403c5f00f17403c5b00f16403c5700f15403c5300f14405b6f016d9c05b5f016d7405b5701ed5403b4f00ed1c05a6b01698c05a5b94c96405a5301694403a4b00e90c0ba3b0165ac0596301656c0995901654c0595100e52c0394302e4ec0c9230121bc0486d0121ac048670121940486301217c0485d01216c0485901215c0485501214c0485100e13c0384b00e11c038430120ec048370120bc0482301207c048138b8dc017a648b8de0ec0308f0da803a6a00e97803a5a00e95803a5201e92807a468b88f409929026484048310120b4048290120940482100f5bc03d6e00f5b403c6f00f1b403c6b00f1a403c6700f19403c6300f18403c5f00f16c03c5900f15c03c5300f14419b6f01edb419b6701ed940ab5f066d5c03b4f00ed1e5126b8b49a65026393c9863e25b02a94c03a4b00e90c19a3b0325ac0996903258c0996103256c0a95300e52c039430324ec0c9230121bc0486d0121ac0486901219c0486501218c0486101217c0485d01216c048570121540485300e13c0384b00e1280384700e118038430120ec048370120bc0482e01208ceb02201207c0481300f5b403c6d00f1a403c6500f18410b6602ad5a3326993498410a390265a4099610121b4048690121940486100e128038460120e40482e3a808807c548d0d6003a5c8cc9624b25400e94003d6d00f5a403d6500f58405c7e00f1e80ac7600f1c805c6e00f1b405c6c00f1a803c6900f1a00ac6600f1964c46400f18803c6100f18003c5e00f1740ab7602ad9803b4601ed124a26902a9863224900e90410a390325a40a9618a8524039410121b4048690121940486100e1680485900e1580385100e118048450120e40482e3a40880782800f5b803c5d00f16403c5500f1440ab6e02ad7803b469209663125102656409951012174048590121540485100e9400485c01f15003b5000e9b006a6400e9723125891895003a500120f00482c02208003c6a06719803c5e00f1740ab6e00ed5803b4601ed101394900e5040385a00e158038460221140e82e02208803d7d00f5e403d7500f5c410c7e00f1f64747c00f1e803c7900f1e007c7600f1d407c7400f1c803c7100f1c005c6e00f1a819c6600f18803c5e00f1740ab7e02adb803b5600ed1807b440429e6452718c092403a410325e40c9718a4524039410121f80487d0121f0048790121d4108720121c64407000e1680485900e1580385100e118048450120b8e702201f1b803c5602ed8803b5a0169b80ba6a02e99805a6200e97807a3d0264a40992101209407d6f0175b807d6b02f5a807d6701f59807d6301758803c6f00f1ac03c6700f18c03c5b00f16407b6e01ed9803b5e00ed3803b4602e9ac0ba6301e96c07a5901e94e4225100e92c03a4301e8e40b96b02e58c0795b01e564079530265440394b00e50c0793903248c0486f0121ac0486701218c048570121540384b00e11c038430120e4048350120bc0482301207c0481301f5b80bd6200f1540bb6201ed6803b4a02a9b80ba6a02e9980aa6200e93803a4201e8f40c9290324840482d01209407c5f02f16c07c5702f14c03b5f00ed6c03b5700ed4c03b4b00ed1c03b438f496c0ba5301e92e4024300e8ec03a3303256c0b95301e52c0c94300e4ec0393303248c0485f01216c0485701214c0484f01212c0484700e0fc0383b00e0dc038330120bc0482301207c04813 17 131071 7 127 11 2047 22 4194303
def cc_33_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xd6c8e9e334e03a583d005e22bee657563a9e59c8ccdff8eff017c0739695bb20c72d62033081169369937478a1e0b8ef0277803390926ec82221d48021900e0407000007 0x16d8807b5202ad2807a5e02e9680ba5601e94803a4e02a9280aa4600e90805a3d0324a40c9210120a40482501208403b5e00ed4806a5a01a95807a4a01e9180c9390324c67c03a0120d8048350120d0048349f0dc008a7001209004d6e0235b404b6e012d880486e0221b40485e01a1280684601e0e8078360139f80ee7d02b5f403d790135d403d710131f80bc7d9f91f004c750131c804b729f4dc005b6202ad680bb4a0129c80ea710229c003a5e02a9680aa5600e9480ba4a02e91805a3d0125e40d9710324a40c9210121f80487d0121b8048690161880486102a1680485602e128048469ec0a8048299e80a0048260120940482401208404e7e0179f40ad7d00f5e404d7500f5c404c7e02f1f40bc7c0131d404c72016da804a7e0169f40ea7c00e97805a5a02a95803a520169280ba460168f4049790365c40c9290164840487e0121f40486e0121a4058620121840a85a0121580b84a0121180482e0120b40482c0120a405822012084058200139f80ae7d0135f806d7d01b5f003d790135d404d7200f5c403d700131f810c7d0431f004c750131c80ab6a00ed4804a7e02a9f417a7c0129e804a790129e004a760129d404a740129c806a7101a9c005a6e02a9a80aa660169880aa4a02e91803a3d0125e40d9710324a40a9210121f80487d0121b80486902a1880486101a16804856042128048460120b80482d0120b004829012094068220120840a8200139f80be7d0435f403d790135d403d710131f807c7c02f1b80bc5602eda804a7e02e9f416a7c0129e804a790129e004a760129d404a740129c807a7101e9c005a6e02e9a80ba6601698803a5e02a9680aa5600e948049790365c40c92902e4840487e0121f40486e0121a40b8620121841085a0121580482e0120b40482c0120a40482501e0880482102e08011d6f0475ac11d6704758c12c6f06319c11c5f04715c0db6b036d8c0db5b036d4c0db4b0269a809a520268c80996b0225a80995f00e5780995b01a5680995701a5580995300e5480994b01e5280994701e5180993f0364f8099330264c80492d0121bc0486b01218c0485f01216c0485701214c0484b01211c0483f0120f8048330360c80482d01207c0481d0135bc04d6e95d5b404c6fa991b404c6b00f1a404c6701319404c6300f186a245f05316e9f45705314c04b6f012dba9d36da6cdb004b67012d9404b62a64d7e96357052d3e913470129ac04a6901298e7f2619e496e782539dc92c14a439d88ec0496b0125a4049639d45840c95b03254c0c94b03250c0c93b03248c0486f0121b80486d01217c0485e01216c0485901214e650520121440484f01212e2204a01211c0484601210c0483b7480e8048370120d80482f0120b8048233b40880481f01204c05a4c016d880ab5a02ed2803a5e01a96806a5600e94807a4a01e918099290264840586a0161980482d0171c80ac6a02f16803b6e02ada80ab6600ed880bb5a02ed5805b4d0328e40ca310125f40597a0165d8049750124f4049350224c40487e0121f40386e0161a80a86600e1880585a02e15a730360160d6720340360b80582d9680b0058250160880e81e01607403b5a0129b803a6a00e99803a6200e96807a4a01e918099290264840a86a02a1980382d0220a40382500e08403c6a016df803b7a02add803b7200ed680bb5600ed340ca3900e8c40497d02a5e80a9760125d40393d0224e40493500e4c40487e0121f40386e00e1a80386600e1880a85a0421580383e00e0f40383c00e0e8058390160e00383602a0d67003400e0c80383100e0c00d82e02a0b41182c02a0940a82203a0780a81d9841326003c0160e00d8340160c00982c00e5900595401e510038140175b803d6200f1740ac5501698803a5a02e9280ca320125b80396a00e5980396200e5680794a01e51a6013e9b44c80a92d0121b40a86a02a198048650120b40381d0220640381500e04405e7e00f9c803d6d02b59405b7200eda80bb5a032d0805a7e00e9e80aa7600e9c803a5d00e9680ba5600e9540ba549b893803a4200e8f40497d02a5e80a9760125d40493d00e4b408929012494039210121f80487d00e1b80386a00e1980386202a1681085697c1380a84202a0f40983c00e0b80382d00e0b00382a0160a40582800e0980a8259b00900382200e084038200320780a81d0329a80ca520125b80996a0265980496200e5780695a01a5580395201e5280794603a1a80c8660220c4088210120740881901205408811032de80cb620169f80ca7a04a9d805a7200e9b80aa6a02a99803a6202e9680ba560125f40e97a0325d804975022504089310124b408929012494089210121f80487d00e1b80e86a0521980386203a168158560320f40983c0260b80c82d0260b00c82a0160a4058280320980e8259a809009822016084058200320780e81d02e4d004c5f01316c04c5701314c0ab5f02ad6c0ab5702ad4c05b4f016d2c05b47016d0c0ba5f02e95c05a4f01691c0aa3f02a8de6815b99c54c0594b01650c0a93b02a4cc0b92b03216c0c85301612c0584302a0ec0a83302e0ac0c8130135bc04d6e0175b404c6f0131ac04c6701318c05c5f01716c05c5701714c04b6f012db804b67012d8805b5f016d5c0ab4f02ad1c04a6b01298c05a5b01694c0aa4b02a90c0ba3b0125ac0496301656c0595302a52c0a94302e4ec0c9230121bc0486e0161b66606c01217c0485e0121740584f01612c0584a01611c0a84601610c0583b0160e80583702e0d80582f9780b8058230160880581f0160740581501604c06b5a0169b803a6a00e99805a6201696807a4a01e91806a3d0264a40992102a1a80a86600e0b40882900e094088210135bc04d6e00f5ac03d6a01b59c03d6601758c04d620171bc05c6e00f1ac06c6700f18c05c6201717c05c5e01717405b6f02ad9c06b5f01ed7406b5701ad5403b4f02ed3406b4701ad140aa6b01698c06a5b01a96406a5399094406a4b00e90c0ba3b02a5ac0596301a56c0695901a54c0995101a52c0394302e4ec149230121bc0886b02a1a80486702a1980586300e17c0385d01a16c0685901215c0385501a14c0885100e13c0684b01a1240484700e10c088410220ec048370120bc0882301207c088130175bc0ad6b02b59c05d630131bc04c6e01f17c03c5e01f16c06c5a01f15c06c5601f14c03c52016db807b56016d380ba6b01698c0aa5b04294c07a4b01e92407a4303e9040b96b01658c0a95b04254c0794b01e52407943026504159230121bc0886b02e1a80486702e1980485f02216c0485702214c0784b01e124078390120bc0882301207c0881300e8d009a3002e5526114c9804f00393803a4d003930 17 131071 7 127 11 2047 22 4194303
def cc_33_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xd31b71d6c08ce679a0b07b60233c1162d6c5014b029404e9061f0c0097c12e845c04a8414c128064c109411241240240207820d471a0232086208031 0x7c6e01f1580bb62042d680ba6600e97806a5a01a95803a5201e8f4099290264840482501f5ac07d6a02f1bc0bc6b02f19c0bc6301f17c06c5d01f16c03c5901f15c06c5501f14c03c5101edb807b66012d5807b4e01ed180ba6b02e98c07a5ba7896407a5301e94410a4b04290c07a3902e5ac0b96301e56c0995901e54c0795103252c0c94301e4e40c9230121bc0486b01218c0485f0121740484f01212c0484701210c048390120d40482f01208c0481f01204c07d6201f17410c5502ed8807b52042d280ba6a02e99803a4e02a9280aa4600e90807a3d0324a40c9210120b40482501f16c0bc5701f14c0bb5f052d6c10b5702ed4c07b4f042d2c10b4701ed0e7e25b02e94e9c24b01e90c10a3b0528cc0c95b02e54c0c94b01e50c0c93b0324cc0c92301217c0485b01215c0485301213c0484701210c0483f0120ec048370120cc0482f01208c0481f01204c07c7ca2cdc00fa700220a0048240139f805e7d0135f805d7d03f5f00ac7d00f1e404c7500f1c405c5d00f1640ac5500f14404b7e01edf005b66016d5804a79a289c69a2590169440ba390125e412971032564059510121f80487d0121b804869016188048610121780485d01217004859016148048510161400a84a0121180483902e0e00482e3cc08807c7c012de00ea7c0120f00482c02208004d6e0235b403c6900f18404b6e01edb005b5e02ad180496904e5840486e0221b40485e01a1280684603a0b80882201f9e804e7901f9e004d6e02f5b40ac7d00f1e40ac7500f1c40ac6d00f1a404c6500f18405b7e012db807b6c016d780ab4602e9e6982710129a68926102e5e40c9710125a4189610121f80487d0121f00487902e1c804871a5c1c00486e0121b40485e012164058520121440a84a0121180482e3c40880ad6a02b59805c6e0231a808c6601718803c5e02ad9803b5e00ed3a95249a189040ba3902a5640c951026524099410121b80a86201a168048560121340684a01212404846012114048440121040483902e0e00482e3c008807c7ca20dc29327c0129e004a74a189c00882801209004e7e02b9f404d7e01b5f406d7c0135e804d790135e004d760135d404d740135c80ad71a515c005d6e02b5a80ad6601758806c7d00f1e404c7500f1c40ac6a02b19804b7e01edf00ab6600ed7803b4e0129e68527102a9669225102e8e4049790465c40a9590325440a9490325040487e0121f40486e0121a40a8620121840485d01a1680485902a16004856012154048540121440684a0121180483902e0e00482e3bc0880483400e09290368a3c9a004a34a34dc017a7c01a9e006a7403a9c00c9700121f00e8700120d28b36803e9a007a4805a9f007a7801e9d00ea700128d00482400ed5004824a20d828726c01a9a006a64a1898003a5c01a95007a48052db006b6405293003a3c012d8014b5000e9b006a580529400c9600121b00483401ed528224c01e9228e56f0535ae8c56705358e8a46fa2519c14c5fa1515e7d36a052d480ea6b0229a814a5f00e97a8425b01a96a8325701a95814a5300e94a8124b01e92a8024701e91804a3d0325ac0c96303256c0c95303252c0c9310324ac0992903248c099210121bc0486b01218c0485f01216c0485701214c0484b01211c0483d0120bc0482d01207c04813 15 32767 6 63 11 2047 22 4194303
def cc_33_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x875843a021b050b8485c04201e1001080084004141a0a0101877f82bfc01fb06fa867d403e805f400f6876f97b18c94b8283c42fe417e009e424c8518db0b02c46240046 0xbd6f02f5ac0bd6702f58c04c6701319807c5f00f17807c5b01b16807c5701b15807c5300f14807b6601ed380ba6b02e98c10a5b04294c07a4b01e92407a4303e90407a3902e5ac0b96304256c1095301e52c0794901e50c0994105648c0486f01219c0886301217c0885b01215c0885301e12c0584901e0e40482f02208c0481f02204ebd3680529a003a5c02a9600aa5400e9400ea7c0129e006a7405e9c2ba1700121f008870ae1152b7358a94962b61580221600485401ad6806b5601ed2807b4603a0a808829ad009809a3004a4f00993803a4d004930ac45301c93c0120501d93c01a4e00e93401a4c00881801205003a340268c2ae154ab4532ac13c00e4e00e93400e4c2bc56faed5aeb9567ad558c16c6f05b19c16c5f05b15eb336a0129ac04a6a03a97c03a5e03a96c06a5a03a95c06a5603a94c03a5203a92c07a4a03a91c07a460228f6b216bac058eaf15baac54c1694b03a4ac0992903a48c099210121bc0486702218c0485f02216c0485702214c0884b01211c0883102208c0582101207c088130475bc11d6b04759c11d6304b1bc18c6704717c11c57036dac0db63036d6c0db53036d2c09a6a0269480496b0125a80995f00e5780995b01a5680995701a5580995300e5480994b01e5280994701e5180993f0364f8099330264c80892d0121bc0486702218c0485f02216c0485702214c0884b01211c0483f0320f8088330360c80882102204c058110175bc05d6b01759c05d630171bc05c6702b17c0ac57016dac05b6302ad6c0ab5302ed2c05a6b01698c0aa5b02a94c0ba4b0328cc0496f0125b40496b0165a8049670125980496501257c0495b01255c0495301252c049470124fc049330124bc049230121bc0486e0121b40585f00e1780585b0161680585701a1580585300e1480584b0161280584701e1180583f03a0f8058330160c80582f0260b80582d0300b00582501608c0582201207c0481e016076f256fbc55aeed567b9558ee346fb8919ee045fb7915edc36bb68d8ed935bb58d4c16b4bb549aed3263b4896ecc25306a92ec92330125bec616e0125b404967012594089639545880495f02256e2315a01255dfd15602254c0894b74c528049476cc5180493f6284f8089333e44c80492f02248c0486701219804865b0c17c0385e02216e1e05ab0815ebf05602214c0385202212dce04a03e11ebe04603a0feaa03e0220ccd003204e0bea902e02208c1402202207ea801e95407403d6f00f5b806d6b01b5a806d6702b59806d6300f58806c6f00f1ac0ac6a01b19c06c6600f18c04c5701315804c5502adbc0ab6701ad7c06b5d01ad5c07b5500ed3c06b4702a9ac0aa6301a96c14a5901a94c06a5101a92c06a4900e90c14a410428ec0a96b02a58c0695b0265640695301a5440694b01a524039430325040c93b03248c0486f0121ac0486701218c0485f0121740385b00e164048570121540485300e1440384f0121340484b01211c0484500e10c0483b0120dc0482f01208c0481f01204c05d6a01759803c6e0131a804c6600f18803c5e01b16804c5600f14807b4d01ed16a5249a3c9040a959032544099490265040486e0161880685a0121580384d016128048490121180384500e1100484102e0e8048360120b8f802202f1f290370a3c9c00882801209004e7e0179f404d7e0175f6a457c00f5b803d6d01b1f403c790131d403c710171a803c6901719803c610171580ac55012df80bb7d02edf004b75012dc805b5d02ed5404a79a389c6a3259016944049790465c40c9590165440a9490325040487e0121f40486e0121a4058620121840485e0121740485c01216404855016148048510161400684a0121180b83a0120d80482e3dc08806d7c00f5c010c7ca34dc00ea7c00e9e004a7403a9c0f60300120b0088200135b808d6d01b1b404c65012db804b620129a40ea610121b80886d012178048520161280484601e0e80783603a0b80882200f9f803e7d00f9f006e7a0139e406e780139d804e750139d003e720139c403e7000f5f803d7d0135b80ad6d0171f805c7d0131b806c6d01b1b003c6901319404c6200f18403c6001717803c5901714803c5102edf40ab75012db80bb6d042db004b65012d880bb4d02ad140aa79a849c404a69a309840a97e02a5e40a9720325c40c9700125a4119610121f80487d0121f0048790121d40a8720121c6a00700121b80486d012178048590161480485101a1280484602e0e8048360120b8f4022 17 131071 7 127 11 2047 22 4194303
def cc_33_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xeade7500f7c59b591d0d4620cf0a0d7e8db2d9536c2970937298c5ec4c2e0e31030881013ea3db08ad506654aabcdd501c9c18405b9f618de3a513c1a5c8b04446240046 0x5e7e02b9e80ae760179c80ad7a02b5d80ac7600f1b803c5e02ada416b6102ed240aa690329840aa590629440a97e0125f40497502a5c80496d01a5a8089690225a006966012594049640225840695a01a5580894902e5201693e03e4c8048760121d40a86e03e1b6df06c01a1a80886901a1a00686602a1940686402a188088610221800385e01a1680685600e1480884901e1201683e03e0c81182e03e0880a81e02a07408a3cad01300482c0171c80ac6a02f16803b6e02ada80ab6600ed880bb5a02ed5805b4d0328e40ca310165f80497d0125d40597202a5a80a96602e5680b9560124f40e93a0224e408938b744d8049350124d0048760121d40386e02a1a80a86600e1880b85a02e1580e84dacc1300483e0120f40483c0360b80d8220160780581d016da803a5e01a96806a5600e94807a4a01e918099290264840586e0161880a85a02a1580b84a02e1180582e0120b405c7a00edb805b6a02ad9803b62016d680bb56016d340ca390168c40597e0125f4049750165c80a96a02a5980b95a02e5580593e0124f40493c0124d4059320164c4059300121d80487500e1b80a86a02a1980386202e1680b8560160d80e835b6c0d00d82e0360880581e0160740ac7a00f18805b7e02ade80ab76016dc80ab5a02ed5803b4d0328e40aa3102a5f80497d0125d40a97201a5a80696603a5681095601a4f80493d0124f0089390124d4069320224c4089300121d80487500e1b80686a01a1980386203a1681085601a0f80a83d01a0f00a83a0220e40883802a0d80e83505e0d0068320220c4068300360b80d82202a0780a81d0125f00897000e1f0038780121d00387000e9b803a6a01299803a6200e96807a4a01e918099290264840382d0160a40382500e08403c6a016df803b7ab60dd803b7200ed680bb5600ed340ca3900e8c40a97e0125f40497502a5c80396a00e5980e95a0525580393d00e4e8089390224e0039360124d40493400e4c4048760121d40386e00e1a80386600e1880e85a0421580383e00e0f40383c00e0e8088390220e00383603a0d6d703400e0c80383100e0c00d82e0360880a81e02a07405b7202ada80bb5a032d0803a6e02a9a80aa6600e9880ba5a02e95812a4e03290805a3d0165f80497d0125d40597202a5a80a96602e5680b956032538139420124f40492d0324a8089290224a00c926012494049240121d80487500e1b80a86a02a1980386202e1680b856ac8138138420320f40983c0120b80482d0120b00581e0160740493c0224c2b104c0720f005b7a02ad8803a6e0169a80aa6600e98805a5a02e95ad424e01690805a3d0165f80497d0125d40597202a5a80a96602e5680b956032538139420124b40592601249404924016484048760121d40386e02a1a80a86600e1880b85a02e15ab004e04e1080582604e0941c8240160780581d02b9f80ae720535b40ad6502ade803b620169f80aa7a02a9d805a7202a9680ba560769380aa4200e8f40a97e0125f40497502a5c80696a01a5981095a0325580c94e04e5080492d02a4a8089290224a00a92601249404924022484048760121d40386e04e1b40386c01a1a80686602a1940686400e1881085a04215aaf04e04e1080682e02a0b40682c02a0a8088290220a00a82604e0941d82401a0880882101a0800a81e02a0740aa700125f00897000e1f0038780121d0038700121900385c02a1500982c02a5b80496d0125940a96200e5680395601e528079460324f8139320121980486500e1780385a00e1580385202e1380784a01e1180b842ab80f81383202a0780a81d0325300493c0224c2ad04cab00f0088380360d00883000e5b00381400e5b80396a0125980396200e5680794a01e51aac13eb384c80486d0121940381d0160640381500e04412e7e00f9c803d6d0635940ab7200eda80cb5a032d0805a7e00e9ead127600e9c803a5d00e9680ba5600e956d0254b3c93803a4200e8f40a97e0125f40497502a5c80396a00e5981395a0325580c94e04e5080493d00e4b40392a0224a40892800e49804925012490039210121d80487500e1b80386d00e1b00386a00e19813865b001900386204216810856aac138138420320f40983c00e0b80382d00e0b00382a0220a40882800e09813825b340900382200e0840382002a0780a81d0125f0089700121f0088780121d0088700329a80ca520165b80496a0125980596200e5780695a01a5580395201e5280794603a1680c8560220c4138300220840481d016064048150160440cb7a032d8805a7e0329eacb2760169c803a6e02a9a80aa6600e9880ba5a02e9580c97e0125f40497503a5c80e96a0325980e95a0325580894104e500089310124b40c92a0224a40892803249804925012490089210121d80487500e1b80e86a0521980386203a168158560220c4098300260b80c82d0260b00c82a0220a4088280320980e825b2809009822022084088200320780e81d016d880ab5a02ed2805a6201a96806a5601e92807a460128f40c9310121980486503a0f40e82d0135a804d6901359804d6101b1b406c6501edb407b6503a9a40ea610121b80486d0121580485502a1380884a02a118088420220e80b83603a0b808822032078088120135bc05d6e0135b405c6f0171ac05c6701718c04c5f01317404c5b01315c0ac5501314c05b6f016d9c04b5f012d7404b5702ed540ab4f02ad1c05a6b01698c04a5bb2096404a530129440aa4b02a90c0ba3b0165ac0596301256c0495302a52c0a94302e4ec0c92301219c048660121940485701215ac70559981500a84f02212c0a84702210c0883b02e0dc0e82f02208c0c81f02204c0bc540529c00897000e1e00387001a15003c6a02f19813a4900e9040a96e0125b4049650225880795a01e5580394a00e5180e93e0224c8048660121940b85e01e1680785600e1380384a00e1180384203a0f8088320460b8088220220780881d00f9eac56760175f803d7a0135d803d7200f5b803d6d00f17403c5a00f1580bc55b111500eb5900ed4413a6900e9840ca5900e9440a97e0125f4049750225c80396a0225a40896800e5980396100e5740395a0225640895800e55804955012550039510225280f94603a4f8089320121d80487500e1a8088690221a00386600e1880386100e18003856022154068540221280f84603a0f8088320460b8088220220780881d0179f804e7a0139d803e7202b5e80ad760235b808d6d02f1b40ac6502ada40eb6102a9a40ca6102a96413a5102a5f80497d0125d40897200e5b40696a0165a40596801a598049650125900896101a56808959022560069560225440894a03e5180e93e0224c8048760121d40386e00e1b40386c00e1780685a0221640685800e148088510221400884a03e1180e83e0220c81382e0220880881e0220740ab6201ad6810b4a00e9b80aa6a02a99803a6201a96807a4a01e91806a3d0264a40992100e0b40882900e0940882100f5b803d6201f17406c5502a98806a5a0329280ca3200e5a80a96601a5780395d00e5340394500e4b40482d0220640381101b5bc03d6e01b5ac04d6a01359c04d6600f58c03d6201b1bc03c6b02b1a806c6701b19803c6301b17c06c5e01b1740ab6f02ad9c06b5f01ed7406b5701ad5403b4f01ad1c0aa6b02a98c06a5b01a96406a53b0494406a4b00e90c10a3b02a5ac0a96301a56c0695901a54c0995101a52c0694900e50ec01410424ec149230121bc0886b01219c0886300e17c0385d01a16c0585901215c0385501a14c0885100e13c0684b01a1240484700e10c088410220ec048370120bc0882301207c08813 17 131071 7 127 11 2047 22 4194303
def cc_33_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x866aa032d7a8c9d42c6bb2da80d63cc97e22590d14b324b0f92a04442ccf0c03bc0ceb0836490b7c32a474a58729208a480260648a9b220146a3c17c5848ad0ccac2a9103ed8001f 0xbd6f02f5ac0bd6702f58c07c6f0171b807c6b02f1a807c6701f19807c6301718807c5f00f17807c5b01b16807c5701b15807c5300f14807b6601ed5807b4e02e5a81095202e1bc0b86b02e19c0b86303217c1085b03215c1085301e13c0484d01e12c0784901e11c0484501e10c0884101e0e414d6f0475ac14d6704758c0fc6f03f19c0fc5f03f15c0496f0225ac0896a01259c0c96602258c0495f02256c0895a01255c0c95602254c0894b01251c0886f0161b80886b0221a808867032198088630161880885f00e1780885b01a1680885701a1580885300e1480884b01e1280884701e1180881f0220780881dcd55bc11d6bcc959c11d63cb51bf2646704717f24457c8c9ab17252c585bf1516e0265af1316ac4859f0916602658f0516204657c0395e02656f0415a04655f0215602654c0395202652f0014abfc51efe1460321bec906b03219e6906303217c1485b03215c1185375012c0c8474180c41a02102607c0481d03206efd01903205c0481502604c0201101717c05c5e00f16c06c5700f14c05c52016d7c0ab5700ed3c0bb4d01ad1c06b4502a96c05a5301a92c03a4302e8ec0595f00e56c0995701654c0494b01251c039430264ec099370264bc0992301217c0485b01215c0485300e13c0484b01211c038430120ec048370120bc0482301207c0481b01205c0381300f5bc03d6d0175ac05d6901b59c03d6501758c05d610131bc04c6e0131b405c5f01717803c5b01b15c03c5301714806b6f01edb406b6701ad9405b5f02ad5c03b4f02ed3406b4701ad1406a6b01a9a406a630529840aa5b01694c06a4b00e90c0ba3b01a5b80696b01a5a40696301a58809961bec5800a95b01654c0694b00e50c0b93b03248c0486f0121b40486b00e1a4048670121940386300e1840485f01216c0a85a01215c0485601214c0384f0121340484b01211c0484500e10c0483b0120dc0482f01208c0481f01204c05c6e01f15805a6e00e97806a5a01a95803a5201e8f4099290264840b86a012198048250175ac05d6901f1bc06c6d01f1ac03c6901f19c06c6501f18c03c6101717c0ac5b02b15c05c53012db805b5e01ed1807a6b01e9a407a63be49840ba5b01694c0aa4b04290c0796b01e5a4079630265840b95b01654c0a94b03250c0c92301219c0486501216c0b85a01215c0485601214c0484f01212c0484701210c048350120bc0482301207c048130179f804e7d0135b403d6902b59403d610131b40bc65016dc80ab5a02ed2804a6603a9940ea6400e9780aa5a02a95803a5202e9280ba460168f40d9690125840c9290324840587a0121e4048760121c4048660121940482d0120a4048210175bc0ad6b02b59c05d630171bc0bc6702f17c0ac57016d880ab5a02ed2805a6301698814a5f00e9780aa5b01a9680aa5701a95814a5300e9480ba4b01e9280ba4701e91804a3d0325ac0596302a56c0c95302e52c0c9310324ac0992903248c099210121aec806a01219c0486601218c0485f01216c0485701214c0484b01211c0483d0120bc0482d01207c048130175bc0ad6b02b59c05d630171bc0bc6702f17c0ac57036dac05b6302ad6c0db5302ed2c05a6202696809a4a0268c8059630165880995f00e5780995b01a5680995701a5580995300e5480994b01e5280994701e5180993f0364f8099330264c80492d0121ac0486701218c0485f01216c0485701214c0484b01211c0483f0120cc0482d01207c0481d0135bea856e0135b405c6f02b1ac0ac6701718c04c5f01317404c5b00f16404c57be915404c5300f14405b6f02ed9c04b5f012d7404b57be0d540bb4f02ad1ef726b01698c04a5bbd896404a530129440aa4b05290c0ba3b0325ac0596301256ef515901254c0495102a52c0c94302e4ec0c9230121aec606a0121a40486701219804863012184048570121580485501213c0484b01211c048430120ec048370120bc0482301207c048130224e004934af41301483c00f9f803e7d0175e803d790175d803d710175980ad650171b40bc65bccda405b610329a405a6102a96412a510165f80497d0125d4059720165b80496d0125b008969012594059620165840596001a5680695602e5280b9466304f9051320121d804875016198148650521900385e01a1680685600e1480b84a02e11abc03e3680c81182e0460880581e01607405e7e00f9f403e7500f9c80ad7600f5d403d6e00f5b403c6d02b19403c5d02b1540ab5900ed440aa5900e9440597e0125f4049750165c80396a00e5980395d00e56808959022560039560125540495400e5440b94a02e5181493e4104c8048760121d40386e00e1b40386c00e1a80386602a1940a86400e1880385e00e1740385c00e1680885901a160038560121540485400e1480385100e1400b84a02e11abb03e3640c81182e0460880581e01607404a30026481030304085000493c0224c0d804005e0f008838bc00d0038300175b805d6202f1740ac550165b80496d0125940596201a5680695602e5280b9460324f9011320324a80c9260121980486500e1781485d00e1700685a01a1580a85501a1500385202e1280b846ae80f8d70320260b80c82a032098038220160780581d00f9f803e7d0175f805d7d0175b803d6901758803d6102f1f40ac7502f1740ac5502ade6ef37102a9f80aa7902a9c80ca71bb89c00a97e0125f40497c0225e40497502a5c8089710225c00596e0125b4049650165880695a01a5580b94a02e5198b13e3fc4c80387e0121f40387c01a1e80887901a1e0048760121d40487400e1c80387100e1c0048660121940385eb141740385c01a1680685602a1540685400e1480b84a02e11ab903e3580c81182e0460880581e01607403d6a0175980aa5900e9440596e0125b4049650165880395a00e5580794a01e5181493e3f84c8048660121940385e00e1680385600e1480b84e01e12807846ae00f8d50320460b8118220160780581d052530fd1400124f008930adc130d4040a940f0179340160500596e0125b4049650165880395a00e5580b94a02e5181493eba84c8048660121940385e00e1680385600e1480b84a02e11ae903e05e0d8d40320460b8118220160780581d0165b80496d0125940596200e5680395602e5280b9460324f8fc1320324a80c9260121980486500e1780385a00e1580385202e1280b846ad80f8d30320260b80c8260260880581e01607404d740165600395400e1700581c00f9f403e7a0179d803e750175f803d7d00f5b803d6d00f17403c5a00f1580bc55bb115003b5abacd66e835800ed5803b5102a9a403a6100e9680ca59b9c96003a5600e9440597e0125f4049750165c80396a00e5980395d00e56808959022560039560125540495400e5440b94a02e5181493e3e84c8048760121d40386e00e1a80386600e18803856b98156a405402e1280b846ad40f8d20320460b8118220160780581d01b17403c5901b15403c51016d980bb5e012d7016a5905a9440ba39026564099510161b8058620161780485d02a1280a8460220e40b83805a0b80f8220175b403d6902b59403d610171d805c6605ada405b6102ed240ca690169840597e0125f4049750165c80596e0125b40496c012594059620165840596002a5680a9560225240b94805a4f80f9320121d8048750161980f865b901900385e02a1680a85600e1480884901e1201683e03e0c81282e03e0880581e0160740ad7d00f5e40ad7500f5c405c7e0171b80ac5602ede416b7102e9e40ca7102e5f80497d0125f00497502e5c8089710225c00596e0125b4049650165880a95a02a5581693e03e4c8048760121d4048740121980486500e1780a85a02a1580385202e1140784405a0f80f8320620b80f8220160780581d00f5a80bd6600f1b803c6a01319803c6200f16816a4905a9041495900e544099490265040384d0161240384500e10403e7a02f9d805d7e00f5e80bd7600f5c803c6600f15816b5900ed4414a6900e9840ca5900e9440a97e0125f40497502a5c80396a00e5980395d00e56808959022560039560125540495400e5441493e03e4c8048760121d40386e00e1a80386600e1880385e00e1740385c00e168088590221600385603e156e105400e1480385100e1401683e03e0c81182e03e0880a81e02a07405d6e0135a804d660175880ac6a02b19803c5902ad980bb5600ed5016a5905a9440ba390265640995102a5241894102a1b80a8620121740a85a0161640585801a158048550161440684a01a1180883905a0b80f822 18 262143 7 127 11 2047 22 4194303
def cc_33_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xb940dc60ae2036d08b0cbd8406a24130428e53c18b60018eaab6b93b5019a408cf066544b2a01871cc1845fc22a8ad4028939945491bae0b05a44a716d709e30225a0022 0x2208015c54c788d006c6cc7d5f003d700571531d370c705f00997002a5500794404b5b812d6205719803c5e00e9a818a6605697803a5d00e8f40a96e0265880995d01a56806956026554069540265140794400e4a80c8490320c40481d01205405b5c00f5b803d6d04b1b812c5e00f16403c5200f14403b4d062d171916e0265b4099650265880595e0265740a95c0265540595200e5340394a00e5180994502a5100993a02e4d8088690221840c85d0321540c8210120740481500f5bf2256e00f5ac03d6700f58c03d62c811bf1b46700f17c03c5d00f15f1a45500e9bc03a6b00e9a803a67c6099803a6300e93403a4b00e91c03a4500e8f40996f02a5b80996b02659c099630265880395f00e5740395b00e5680395700e55809955c0c5500994b026528099470425180392b00e4a80c86f0321ac0c86703218c0385f00e16c0385700e14c0c84b03211c0c83100e0bc0382b0320a40382700e08c0382102607c0481d02606c09817012054098130279f809e7d0475f411d750475b403d6904759403d6104b1b415c650269e809a780269480997a0265e40997804a5d8059720265c40597004a59809965c505901195e0265680a9560265480994a02e5180486d0321a4048650321840c8310260840981d0320640c81502604405d6f0175b805d6d0171bc05c6d0171ac05c6702b19405c6301717c05c5d01716c03c5901715c06c5501714c03c51016dbc05b67016d7c05b5d016d5c07b5502ad3c0ab470165a80a9420161bc0586b01619c0586301617c0485d01616c0885901615c0485501614c0585102a13c0a84b02a11c0a84302e0ec0b83701b1b403c6901b19403c6104717411c5501edb407b650121b408869012194088610475bc11d6b04759c11d6304b1bc18c6704717c11c5702659f141660265940995f00e5780995b01a5680995701a5580995300e5480994b01e5280994701e5180993d0264b40c86f0321ac0c86703218c0c85f03216c0c85703214c0c84b03211c0981f0120740981b022064098170120540981302204409e7e0279f411d7d00f5e411d7500f5c411d6d04759415c7d0571d409a6a0269a009a5204a5f80997d0165f01296e0265a8099690265a009962026584099600465780995a04655809952026528189460121f40c8790121d40c8710320c4098210260740c8190320540981100f5f009d6804758011c7801b1d30d46400f9f011d7c01b1b011c600475b811d6d00f1a403c6104b15811c5500f9f006e7801b9d003e7001b1b003c6004b17011c500265c003d6e0275a403d6202758403d6004b1b811c6dc3517803c5904714803c51046d3418b450465880c97c0225c004874032190089780325d00487c0260b009d6f0275b809d6dc451bc06c6d0471ac03c69c4119c06c6504718c03c6104b17f0f45d04716f0e457c3115411c53062dbc07b6d062d9c07b6504ad7c18b57046d3c18b470321bc0486dc2c1ac0886903219c04865c2818c0886103217ecb05b03215c1285303213c1484b03211c118430620ec0c83701717c05c5b01715c05c53016d7c05b5701ad3c06b470165680694201617c0585b01615c0585301a13c0684b01a11c0684302e0ec0b83701717c05c5b01715c05c53016d7c05b57016d4c07b4f01ed2c07b4701ed0c0595a0265080585f01616c0585701614c0a84f02a12c0a84702a10c0783f01e0ec0783701e0cc05c5f01716c05c5701714c05b5f016d5c0ab4f02ad1c0585f01616c0585701614c0884f02212c0884702210c0883b0220dc05d6f0175ac05d6701758c05c6f01719c0ac5f02b15c05a6a0269480596f0165b80596d01657c0395e0165740395c01656c0595a01655c069560165570815401654c039520165340594b0165280594701e51805945c1c5100593d0164b40586f0161ac0586701618c0a85f02a16c0a85702a14c0b84b02e11c0581f0120740581b01606808819c1806005817016058048150120500581301604406d6f00f5ac06d6700f58c0ac6f02b19c03c5f01b15c09a6a00e9480696f0165b80696b01a5a80696702a598069630165880695701a5580695501a52c0694a01a51c0794601a4f40692d02a1bc0a86b02a19c0a86300e17c0685b01a15c0385303212c0c84701a07c0481d01a06c0881901a05c0481501a04c0681101b17c05c5e01b16c06c5701b14c05c5202ad7c0ab5701ad3c07b4d01ad1c06b4500e57c0395b00e5680395702a5580395300e53c0694e00e5340393d00e4ec0393700e4d40a85f02a16c0a85702a14c0684f01a12c0684701a10c0c83b0320dc0381f00e06c0381700e04c06d6f0175b806d6b02b5a806d6701b59806d6301758806c6f00f1ac0ac6a01b19c06c6600f18c06c5f01b17806c5d02adbc0ab6701ad7c07b5d01ad5c06b5500ed3c06b4702a5a803942c0c5000a86f02a1ac0a86702a18c0685f0121740685b01a16406857012154068530221440384f01a12c0684700e10c1083b0320dc0bc5f02f16c0bc5702f14c0885f02216c0885702214c0884f02212c0884702210c0bd6f02f5ac0bd6702f58c09a6a0269480796f0165b80796b01e5a80796702e598079630165880795f00e5780795b01a5680795701a5580795300e5480794501e4f40792d02e1bc0b86b02e19c0b86303217c0c85b03215c0c85301e07c0481d01e06c0781a0220670101801e05c078160120540481401e04c0781104b5f818d7a0575d812d7200f5b811d6a04759803d620571d811c6602717809a7a0269880b97e0265e8189760265c81196e0265a8109660265880994901e5200485d032164048550321440c8490320c4098210260740c81903205409811 17 131071 7 127 11 2047 22 4194303
def cc_33_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xb712aaf1a6529a318f6b85a77a6d6e706a505db35c06579249b8498047c7478144cb3aa93a8038c738c034d03481318c26eb238d17ef093b025b020100470001 0x1717c05c5b01715c05c5301696c05a5302a92c0aa4301617c0585b01615c0585302213c0884b02211c088430220bc088230175bc05d6b01759c05d63016dac05b6302ad6c0ab530169a809a520165bc0596e0165b40595f00e5780595b0165680595701a5580595300e548059450164fc0d93e0164cc059320164b40586f0161ac0586701618c0a85f02a16c0a85702a14c0c83f0320cc0581f0120740581b01606808819cf806005817016058048150120500581301604406c5f00f16c06c5700f14c0aa5b02a94c06a4b00e90c0885f02216c0885702214c0384f01a12c0684700e10c0882f02208c06d6f00f5ac06d6700f58c0ab6b02ad8c06b5b00ed4c09a6a00e9480696f0165b80696b01a5a80696702a598069630165880695701a5580695501a5140693f0364f80693301a4c80692d02a1bc0a86b02a19c0a86300e17c0685b01a15c038530320fc0c83301a07c0481d01a06c0681a0220673c01801a05c068160120540481401a04c0681101b5bc05d6e01b5ac0ad6a01b59c06d6601b58c05d6201b1bc03c6b01b19c03c6301b17c06c5e01b1740aa6b02a98c06a5b01a96406a5304694406a4b00e90c0a96a00e5080a86f02a1ac0a86702a18c0685f0121740685b01a16406857012154068530221440384f01a12c0684700e10c0c82f05208c0bd6f0475ac10d6702f58c0ba6f0169b80da6b06a9a80da670369980ba630169880da5f00e9780da5b01a9680da5701a9580da5300e94807a3d0365a80d95202e1bc1686b03219c0b86303217c1085b03215c118530320bc0482d0360ac0882903209c0482503608c0882102f5bc11d6b04359c0bd6303adac0bb6303ad6c0eb530125bc0896b0225a8049670325980896301257c0c95e02256c0495702254c089520124fc089330221bc0586e0221ac0886a02219c0c86602218c0586202217c0385e02216c0685a02215c0685602214c038520220fc0c83e0220cc0883201e07c0781e01e0740bd6f0475ac10d6702f58f4536b02ed8c10b5b046d4f4426ad0c9480b96fd045b80796bd005a80b967cfc59807963cf45881095f00e5780795bcec56810957ce85580795300e5480d93fce44f807933c004c80b86f06a1ac0c86702e18c0c85f04216c0c85704614c0c83f06a0cc0781f0120740c81bce00640c8170120540781301804403d6e0275a809d6600f58811c6a04b19806c5d00f16406c5500f14407b5d01ed540485d0221640485502214403e7e00f9f411d7a00f5e412d7600f5c412d6604759412c6d05719411a7a0469a809a6800e94b222500165f81197d0165f01197a04a5d811975c3c5d0059720165b81196d0165b01196a0265a40996804a59811965cd8590059620265840596000e5780695a01a5580395202e5280b9460121b40e8690121940e8610520c41182101207414819012054118110279f003d6c01758005c6c00f1801197000f5b405d6900f59405d610171b403c6901719403c6101edb407b65046568039420121b408869012194088610520841181100f9f803e7d04b5f811d7d04b5b803d6904758803d610571f415c7504717418c550469c809a700469a803a52cd05f81197dccc5f00697a0265e40697801a5d81197501a5d0119720265c4099700165b81196d02a5b01196ac3859811965c305900596200e5781195d00e5700695a01a5581195501a5500395202e5280b9460121f40e8790121d40e8710520c41182101207414819012054118110269c33117c01a5e0069740265c00395c01a5500596c0275a806c5d00f16406c5500f14412b6601217408859012154088510560e412d6d00f5a73056500f58412c7604b19812a7a04a9a809a68c809480597e04a5e8129760165c80596e04a5b40596c04a5a8099690265a012966cbc5972e164016588099610165800395e02a5680a95600e5480486d03a1a40486503a1841584906a0c4168210120740f8190120540f8110269a31f25001a5b009968cb05900696001e51012c6e05715818a6ac7494b2a23a0625a81896600e578039520565140793a0220e40883105a0840481d012054079740175a406c6d00f1a406c6500f18415b4606256b1c1420121b40886901219408861cad5f403d790575d403d7104b1f812c6e05715815b72ca4dc018a6ac6c9481597eca05f72717c01e5e80997901e5e0079760565d4079740565c8099710265c00596e0625a8189660165880395e02a5680a95600e5481594501e5100487d03a1e40487503a1c41a83105a0840481d03e0640481503e04405d6e0635a818d6601758811c6a06319803c59056d980485d022164048550221441483904b9f818e7a0579d812e720475e818d760571d803c6e00f17811a7a04698809a6000e94b1a25002a5f81197a0625d80a9720565b81196dc945b00696a0265a40696801a5981196501a590119620265840996000e5780695a01a55803952046514079440121b40e8690121940e861052124148310460840481d03e0640481503e04411d6f0475ac11d6704758c12c6f06319c11c5f04715c09a5f00e97809a5b02695c09a5300e94809a4b02691c09a3d0265bc0596e0265b409967026594099630165880995f02656c0995a02655c0a95602654c0994b0265280994702e5180992b0164a80c86f0321ac0c86703218c0c85f03216c0c85703214c0c84b03211c0c8310260bc0982b0320a40982702608c0982102607c0481d02606c098170120540981300f5b803d6d04b17415c5500e9a812a6604a95803a5500e93403a4500e8f40596e0265b40596c026594059620165780995d016570099550165480994a02e5180392a0320c40481d0120540a94404b5b003d6000e9a3212640165b00596002a5500695c 16 65535 6 63 11 2047 22 4194303
def cc_33_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xb147af48a03d9ccd91ad8d908990898083987c9c7c417c017a867a8079847980751274c174c0718d672a59f54a7e498349414025323823ba1fcf152b0a6b0029 0x329c00c97c0225c0048740321900a8540260b00ca700225e00c9740325900487c0121b0038640260b003d6f00f5b803d6d00f1bc12c6e00f1b403c5f04b17803c5b00f16403c5300f14803c51062dbc07b6d062d9c07b6502ad7c18b5700ed3c03b4d00ed1c18b45d949af4b269d9098f63261d8496c0aa5300e92c03a430628ef60162d7c5800a95200e5281993ac604880c86f0121b75e06b0221a40c8670121975d0630221840a85f032176d105b03215c0c85502a14c0384f00e12c0384700e10c1883b0320dc0c82f43008c3401d01f1b80bb6200ed6805a6e02e9a80ba6601698803a5e01e8f40482d0220a40482502208403d6f00f5ac03d6700f58c07c6f0171b807c6b02f1a807c6701f19807c6301718807b6e01ed9803b5e00ed380ba6b02e98c03a5b00e94c07a4b01e92407a43d6c90407a3902e1bc0b86b02e19c0b86300e17c0385b00e15c0385301e13c0484d01e12c0784901e11c0484501e10c0884101e0e4078350320bc1a82302ad8803b5a01ed2803a5e00e96803a5600e9480ba4e01e92807a4602e9080aa3d0120b4138290120941382101f1b80bc6202ed8803b5a01ed280aa6e02e9a80ba6602a98803a5e00e94807a3d0120b4138290120941382101f1b80bc6202e5b80b96200e568039560125340794a01e518049450324f81393202a1b80b86a02e1980a86200e178038520121380484dd5c0f81383201e0780781d00f17c03c5b00f15c03c5301ed7c0bb5b01ed5c0bb53d6496c0ba5300e92c03a4301e8ef5823302e17ed005b03215c0b85300e13c0384b00e11c038430320fc0783b01e0df560330320bd0a02300e8d006928d50da005a6cd4c9a00da6401698007a480369f007a7801e9d351270016db80db6d036d9405b6201ed2807b4600e97803a5dd3c95403a520168f403a3a00e8d803a3500e8d00d92a0120b40482501a4a00da6603699403a56d3495407a4a01e91b4c23d0364a8069280120b4088290120940882100f5bc03d6b00f59c03d63d491bf5046700f17c03c57d38da803b520369bc05a6e0369af4b26a03699c0da6603698c05a6203692c07a4a03691c07a4600e8f40c86fb3c1ac0c8679b818c0385f00e16c0385700e14dd904b03211c0c83d0320bc0482d0360ac0882903209c0482503608c0882100f5bc03d6b00f59c03d6303f1bc0fc6700f17c03c5703adac0eb6300ed6c03b5303ad2c0ca320125bc0896b0225a8049670325980896300e57c0395e00e55c0395300e5480894b01251c0493f0224cc0492d0221bc0586e0221ac0886a02219c0c86602218c0586200e15c0385602212c0784a02211c078460220fc0c83e0220cc088320220b40902c00e07c0381e00e07403d6fdfd5b803d6b00f59c03d6300f58b7a46fdd119c03c5f00f17403c57dcd1576d36bdacd8c03b5b00ed4f6a34bda098803a5ad0c92b1723200e5bf6616e00e5ac0396a00e59f5c16600e58c0396200e5340394b00e52803947d6851803945d545100393fd284f80393300e4c80392d0321becc06b03219e6b06300e17c0385b00e15c0385375812c0c8470320fd070330cc0b40381f00e0740381bd24064038170120540381300e0440da7402e93007a3c01e8f00bc720431a803b6e042da810b6600ed880bb4d02e9e80da620165f80b97a02e5d80597200e5b80a96a02a59803962d1c4f80b93d06a4f00b93a01e4e407938d184d80b93506a4d00b93201e4c4079300120f40f8390120d40f8310120740e8190120540b81102f5bc0bd6b02f59c0bd6302edac0bb63036d6c0db530269bc05a6e0269b409a6702699407a6301698809a5f01e96c09a5a02695c0aa5601e94c09a3f0368f807a330268c80995f00e5780995b02655c0995300e548099450264fc0993301e4bc0592d02e1bc0b86b02e19c0b86303217c0c85b03215c0c8530320fc0c83301e0bc0482d0260ac098270120940782302607c0981b02605c0981300f5bc0bd6e00f5ac03d6700f58c03d62036dac0bb6300ed6c03b530269bc0aa6e01e9ac09a6701e98c09a6200e97c03a5d00e96c03a5a00e95c03a5602695409a3f0368f807a330268c80396f00e5ac0396a00e59c1996600e58c0394500e4fc0393300e4bc0392d02e1bc0c86b03219c0b86300e17c0385b00e15c038530320fc0c83301e0bc0482d0260ac098270120940782300e07c0381b00e05c03813016d880ab5a01698803a5e01a96806a5600e94805a3d0165a80a95206a0c40482d0220a40482502208405d6f0175b805d6d0171bc05c6b01719c05c6301717c05c5d01716c03c5901715c06c5501714c03c510169ac05a6301696f4225901694c05a5102a92c0aa430165a80a9420161bc0586b01619c0586301617c0485d01616c0885901615c0485501614c0585102a13c0a84b02a11c0a8430320bc1a82302f5bc0bd6b02f59c0bd6302edac0bb63036d6c0db5301e59c0b96601e5940795f00e5780795b01a5680795701a5580795300e5480794501e4fc0d93e01e4cc0793201e4b40b86f02e1ac0b86702e18c0c85f03216c0c85703214c0c83f0320cc0781f0120740781b022064078170120540781301e04407d6f01f5b807d6d02f1bc06c6d02f1ac03c6902f19c06c6502f18c03c6102f17c0bc5b02f15c0bc5302e9ac1aa6902e98c0ba6102e96c0ba5304292c11a4302e1bc0486d02e1ac0886902e19c0486502e18c0886102e17c0b85b02e15c0b85303213c1084b03211c118430320bc1a823 16 65535 6 63 11 2047 22 4194303
def cc_33_27 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0c057426b90352159c59cca32600b2b899501c90321566f4ac7902bac39cf0ee682714431ae17a26a53047171e0b09fa2480f17d88b4145706248e124008618263a0026 0x3b6c01ad9009a3801e5535414cd4c4f003938df84d00393000e99003d6a0171b803c6201717803c5d02ad9810b56d4c9677c2510428e40596202a5480695000e52b2112201217408859012154088510420e43a01d0175f803d720175b803d6d04b5b003d6900f59403d6200f58403d6002b1d80ac66df4da40ab61042d2405a7201698809a6000e96b202320165f80397a02a5d8039720165b80396d0165b00396a00e5a40396802a59803965dec5900396200e5840396000e51407944d484f80393200e4b40486d04e1a40486502a184108490e40b40381d03e0640481500e04403d6e02a98806a52c7c8c80396a02a5980695600e5540394501e5100392d0e00b403a30c784c0069200120b0088200575931d2400268c00795400e5035113c00e4e37813400e4c003a6c0220a00482400f5a403c6502adb80ab5e00ed1815b44dd89a7512610121b408869012194088610435f803d7dde55f003d7900f5d403d7200f5c403d7002f5b803d6202b1f80ac6e00f15815c54042de7773710429c809a7002a98803a5ac6c8c81097e00e5f77517c00e5e80397900e5e00797600e5d40797400e5c80397100e5c00596e00e5a81896600e5880394501e5135013e00e4c80392d0121f4108790121d4138710dc0b40381d03e0640481500e04406d6f04b5b80ad6b01b59c0ad6304b58815c6600f17818b6b02ad8c06b5b056d4c15b4902a98806a5ac688c80396f00e5ac0396a00e59c1896600e58c0395f0565780395d00e4fc0393300e4b40a86f0621ac0c86702a18c0c85f01a16c0685705614c158490320fc1a8330d80b40381f00e06c0381700e04c03b6c0368e34f14cd344f00393000f58807c5d01b1540aa6201a9680da4a00e5a80a96601a5780395d00e5340394500e4b40d82d00edb34d3640369d36224c00e8f00d93802a4a005b4c00e8f003a6200e96807a4a01e9180482d0220a40482502208412e7e00f9c803d6d0635940ac7200f1a818c5a00edb803b6d00edb003b6a00ed9b72365dc4d9003b62042d6810b5602ad340aa7200e9a80da5a0368e809a380165f80397ad845d80397200e5740395a02e55803955d645500394dd385337013e00e4f74b13c00e4e80393900e4e36f13600e4d76e13400e4c80393100e4c00392d0120f4138390120d4138310360b40381d03a0640481500e04405d6e00f58803c5d02b1540ab6a00e9a803a5a01e92807a460165880395a02e5280a92201a4800482d0220a4048250220840d81d0179f803e7200f5b40ad6502b1e803b6e00eda803b6600ed880ab5a042d580ab4d0169c803a6a02e96805a320268c00597e00e5e80a97600e5c80395d00e5680b95600e5540b9540164f80393d0164f00393a00e4e40393802a4d803935db04d00393200e4c40393000e4b40483d04e0e40483502a0c40d82d00e0740e8190120540381102f9f803e720435f803d6605759018c7a02adf810b7a062dd80ab7200edb803b6a00ed9803b6202e9c803a6a01e8c809a3002e5f80397a0625d80397200e5540795401e4f80393d01e4f00393a00e4e4039380424d80393505a4d00393200e4c40393000e4b40483d04e0e4048350420c40d82d00e0740e8190120540381100f17c05c5e00f16c03c5700f14c03c52016d7c0ab5700ed3c03b4d00ed1c0ab4502a96c05a5300e92c03a4302e8ec0495b00e53c0394b00e51c039430124ec049370124bc0492300e17c0385d00e16c0385a00e15c0a85600e1540385300e0f40383b00e0dc0383500e0bc0382300e07c0381b00e05c0381300f5bc05d6e00f5ac03d6700f58c03d620171bc0ac6700f17c03c5d00f15c0ac5502adac05b6300ed6c03b5302ed2c03a5f00e97403a5b00e96803a5700e95809a5500e94c05a4b02692809a4704291809a3f0368f805a330268c80396f00e5b40396b00e5a80396702a5980396500e58c0394d00e52c0394700e5140393f00e4cc0392f00e4b40392b00e4a80392702649803925d7c490039230161bc0a86b02a19c0586300e17c0385b00e15c0385302e12c0b8470320fc0c8330160bc0482d0260ac0982a02609c098260120976902401608c0381f00e06c0381700e04c05b6200ed680bb4a00e98803a5e00e96803a5600e94807a4a01e91805a3d0120b4088290120940882100f5bc03d6e00f5b403c6b00f1a403c6700f18c03c6100f15c03c55016dbc05b67016d7c05b5d016d5c07b5500ed3c03b470169ac05a6301696f6725901694c05a5100e92c03a4302e8ec0586f0161b40586b01619c0c86501618c0585f0121740585b02216405857012154058530161440384f00e12c0384700e10c0b83b02e0dc0c82f43c08f4c3700369900aa540365c009928d30de00d9700264836236a00e9a803a5e00e96803a5600e94807a4a01e91b4c23d4380c40482d0220a4048250220876237000e9c003a5c02a9500a9700264a003d6e00f5b405c6e00f1b405c6c01717803c5900f14803c5102edb40bb6500ed340ab450369a40da6100e5640394a0264e80b9360364b8099220321b40c8690321940c86102a1740c8550120740481500f17c05c5e00f16c03c5300f14805b5f02ad5c03b4f00ed3403b4701ad140aa5b01694c03a4b00e90c0ba3b00e56c0394b0264ec099370264bc0992301617c0a85b02a15c0585300e13c0384b00e11c0384302e0ec0b8370320bc0c82302607c0981b02605c09813 17 131071 7 127 11 2047 22 4194303
def cc_33_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x982b241be8acb60f3882039fd16798b9dd9173485c118694e18e2e5f68563b4542993ca84e8153981488bcfc4c3cc48d9b32fed0a5b4266607f351e23463aa13aa83533064e00032 0x5d6f02b5ac0ad6701758c05c6f02f19c0bc5f02b15c05b6202ad680bb4a03697c03a5e02a96c06a5a02a95c06a5603694c03a5202e92c07a4a02e91c07a460168f40d96a0365480586fb501ac0c86701618c0c85f02a16c0a85704614c0b84b02e11c0c82f0120b40d82b0220a40c8270120940d82302208405d6f0175ac05d6701758c05c6f01719c0ac5f02b15c05b6b016d8c0ab5b02ad4c0bb4b02697c03a5e02696c09a5702694c03a5202692c09a470268fc09a3301657c0595b0165680595702a5580595301652c0594a01651c0b9460164fc0d93e0164cc059320161bc0586b01619c0586302a17c0a85b02a15c0a85302e12c0b8470320fc0c8330260bc0982b02609c0982301607c0581d01606c0581a01605c058160320579601401604c05d6f0175ac05d6701758c05c6f01719c0ac5f02b15c05b6b016d8c0ab5b02ad4c0bb4b0169a809a5201657c0a95e01656c0595a01655c0a95601654c0595201652c0594a01651c0b9460164fc0d93e0164cc059320164b40586702a17c0a85b02a15c0a85302e12c0b8470320fc0c83301605c05816032054048140175bc0ad6b02b59c05d630171bc0bc6702f17c0ac5703adac05b6302ad6c0eb5302ed2c0496f0165b804967032598059630165880495f0325780895b0225680495702a558089530225480894b0225280494702e5180493f0324f8089330224c8048670121980885f00e1780885b01a1680885701a1580885300e1480884b01e1280884701e1180883f0320f8088330220c80581f0160780581d016d880ab5a02ed2803a5e02a9680aa5600e9480ba4a02e91805a3d0120b4088290320940882101717c0ac5b02b15c05c53016d7c0bb5702ed3c0ab47e6896c05a5302a92c11a4302e8ec0c85703213c0884b02a11c088430220ec0b8370320bc088230175bc05d6b01759c05d630171bc05c6702b17c0ac57016dac05b6302ad6c0ab5302ed2c05a6a0269480596b01257c0a95b01255c0a95302e52c049470124fc0c93301617c0a85e01616c0585a01615c0a85601614c0585201612c0584a01611c0b8460160fc0d83e0160cc058320160b79602c01607c0c81e0160740b01c016d880ab5a02ed2803a5e02a9680aa5600e9480ba4a02e91805a3d0165a80a9520120c40482d0120a40482501208405c5f01716c05c5701714c05b5f016d5c0ab4f02ad1c05a5b01694c0aa4b02a90c0ba3b02653c0394e02652c0994702650c039420264ec099370264bc0992301216c0484f01212c0484701210c0483b0120dc0482f01208c0481301717c0ac5b02b15c05c53016d7c0bb5702ed3c0ab47e5c96c05a5302a92c11a4302e8ef9615ada45080485b01213c0484b01211c048430120ec048370120bc048230175bc0ad6b02b59c05d630171bc0bc6702f17c0ac57e88dac05b6302ad6c11b5302ed2f9d26ada09480a95f00e5780595be145680a957e845580595300e5480594bcf45280b947e7c5180d93fe784f805933c144cb9d12d0161bed306b03219c0586303217c0a85b02a15c1185302e12c0b8470320fd1603301607c0481d03206f9c01ae6c0679901803205f980160120579501401604c0a01100f5bc03d6e00f5b405c6f02b19c05c5f01b17406c570431540ab6b016d8c06b5b016d4c0bb4b02a9a806a5a0165bc0696d01a5ac0696a01a59c0a96601a5940695b01a5680694b01a51c0693f01a4cc0392d0161bc0a86b02a19c0586301617c0685b01a15c0585302e12c0b8470320fd1403301a07c0681b01a05c0681301717c07c5701714c0ab5b016d4c07b4b042d0c0aa5a01a56c0a95a02a55c0a95601654c0a94f01a52c0794702a4fc0693300e4b40585f02a16c0a85701614c0c84f01e12c0784704210c0c83f0520cc0681f02a06c0a81701a04c03d6f01b5b803d6d0171bc0ac6700f17c03c5d00f16803c5700f15810c55e491500ab6b016d8c03b5b00ed6803b5600ed4c0bb4b02a9a803a5a01a5ac0a96a02a59c0a96601658c0395700e5580a95501a52c0a94702a4fc0693300e4b40586f02a1ac0a86701618c0385f00e16c0385a00e15c0385600e14c0b84b02e11c0c83f0520cc0681f02a06c0a81701a04c03d6f02b5b803d6b00f59c03d6300f58803c5605edac0ab6300ed6c03b530469a80a96f01a5ac1096a02a59c1896601a58c0395700e558109550364fc0693300e4b40a86f0521ac0c86702a18c0385f00e16c0385700e14c0c83f0520cc0681f03206c0c81701a04c06d6f01b5b806d6b01b59c06d6302b5880ac6600f1780ab6b02ad8c06b5b01ad4c10b4902a9a806a5201a5bc0696b01a5a80696702a5980696301a5140693f01a4cc0392d02a1bc0a86b02a19c0a86301a17c0685b01a15c068530421240c83f06a0cc0681f01a06c0681701a04c17b6c02ad900da7402a93006a3c01a8f00ae7e02b9c817d6d02b5940ac7201b1a810c5a00edb817b6d00edb006b6a01ad980ab6501ad9003b62042d6810b5602ad340aa7a00e9880597e02a5e80a9760165c80a95a02e55b8e13e02a4f41d93c02a4e80693901a4e38d13602a4d41d93402a4c80693101a4c00392d0120f4138390120d4138310120740e8190120540a81101b5bc0ad6e00f5ac06d6700f58c0ad6202b1bc0ac6700f17c11c5d01b15c0ac5502adac0ab6301ad6c03b53036d2c09a6f0169b809a6d01a9ac09a6702699406a6301698806a4b02692809a4702e91809a3f0368f806a330268c80395f00e5780995d01a56c069570265540395300e5480994b02651c0993f0264cc0692f0164b40392b00e4a80992700e4980992500e4900692302a1bc0a86b02a19c0a86300e17c0685b01a15c0385303212c0c8470320fc0c83301a0bc0482d0260ac098270120940682302607c0981b02605c09813016d8806b5a02ed2805a6200e97806a5a01a95803a5201e92807a460168f40596a00e5481d8310120b408829012094088210175bc05d6e0175b405c6f0171b403c6b01719c06c6500f16c03c59016dbc05b67016d7c05b5d016d5c07b5500ed3c06b470169ac05a6301696f8a25901694c05a5101a92c03a4302e8ec0596a0165680395800e5080586f0161ac0586701618c0585f0121740585b02216405857012154058530161440384f01a12c0684700e10c0b83b02e0dc0c82f07608c06d6f01b5b803d6b00f58c0ad6202b1bc0ac6700f17c10c5d01b15c06c5502adac0ab6301ad6c03b53036d2c0696702a5980696501a55c0695601a5540694b01a5280694701e5180693f0364f80693301a4c80692dd7c4b00a86f02a1ac0a86702a18c0385f01a16c0685700e14c0c84b03211c0c83f0320cc0681f0120740681b022064068170120540681301a04406d6f01b5b806d6d00f18c0ac6200f18406c5f02b17806c5d01b15c06c5500f14c0ac5202adbc07b6d02ad9c07b6502ad7c0ab5700ed3c18b4d01ad1c0ab4502a9ac1da6902a98c0aa6102a96c0aa5301a92c03a430428ec0a86f0121b40a86b0221a40a8670121940a8630221840a85f02a16c0a85702a14c0384f01a12c0684700e10c1083b0320dc0c82f07608c03c5b01715c03c53016d7c05b5700ed3c06b4701696c05a5301a92c03a4302e8ec0585f01616c0585701614c0384f01a12c0684700e10c0883b0220dc0882f02208c03d6b01759c03d630171bc05c6700f17c06c57016dac05b6301ad6c03b5302ed2c05a6a00e9480596f0165b80596d01655c069560165540594b0165280594701e5180593f0364f8059330164c80592d0161bc0586b01619c0586300e17c0685b01a15c0385302e12c0b8470320fc0c83301607c0481d01606c0581a0220678601801605c058160120540481401604c0581101b15805a6e02e9a80ba6601698806a5601e8f40b96a00e5480482d0220a40482502208406d6f00f5ac06d6700f58c07c6f0171b807c6b02f1a807c6701f19807c6301718806b5601ad380ba6b02a98c06a5b00e94c07a4b01e92407a43e109040b96a00e5480a86f02e1ac0b86702a18c0385f01a16c0685700e14c0784f0121340784b01e12407847012114078430221040c82f06a08c06d6f00f5ac06d6700f58c0ac6f04319c03c5f01b15c06b5a02a9bc05a6e0369ac1da6a03699c0da6602a98c05a6203692c07a4a03691c07a4601a8f40d96a00e5480a86f0761ac0c86702a18c0385f01a16c0685700e14c1084b03211c0c82f0120b40d82b0220a40c8270120940d82302208406d6f00f5ac06d6700f58c0ac6f03f19c03c5f01b15c0eb6b02ad8c06b5b00ed4c0eb4b0125bc0896b0225a8049670325980896300e57c0695b01a5680495701a5580894b01251c0493f0324f8089330224c80886f0161b80886b0221a808867032198088630161880385f00e1780884b01e1280884701e1180883f0320f8088330220c80681f01a0780681d01b5bf9356e00f5ac06d6700f58f9156202b1bc10c6700f17f9045d01b15f8f455e30dac0ab6301ad6c03b53042d2f8b26a00e9480a96fe245b80696be205a80a967e1c59806963e145880694bcec52810947e0c5180d93fe084f806933c104c80392d02a1bed206b03219c0a86300e17c0685b01a15c0385304212c0c8470320fd1303301a07c0481d03206f8101903205c0481501a04c0801100f5bc03d6e00f5b405c6f02f19c05c5f04b1740bc5705715412b6b016d8c12b5b016d4c0bb4b01698805a5202e92b2223200e5ac0396a00e59c1296600e58c0395704a5580395500e5340394b00e51c0394500e4fc0393300e4b40586f04a1ac0c86701618c0585f04a16c0c85701614c0b84b02e11c0c83f4440cc3b02d00e07c0381b00e05c03813 18 262143 7 127 11 2047 22 4194303
def cc_33_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x87c0c0ad1f9aef8527618b9c51b5e2d02b62962e8b16830a8ed4fd2a71352f26919842f79e6c4dd5866612d5795d34995642a81af98a0dc4f82240f0dd1039d4159c002b 0x1682002f5bc0bd6b02f59c0bd6302f1b80bc5602edbc05b6e02edb40bb6702ed9407b63016d880bb5f01ed6c0ab5a02ed5c0ab5601ed4c19a5f04296c10a5706694c0ba4501e8fc05a3d02e5ac0b96304256c1895302e4ec079330624ac1892302e1bc0b86b02e19c0b86306617c1085b04215c1685301e0fc0b83b02e0dc07833efc0bc1682bef809c1682306207c1681301717c05c5b01715c05c5301657c0595b01654c0994f02652c0994702650c0585f01616c0585701614c0a84f02a12c0a84702a10c0981f02606c0981702604c05c5f01716c05c5701714c0595b01654c0a94b02a50c0585f01616c0585701614c0884f02212c0884702210c0881f02204c05d6f0175b805d6d0171bc05c6b01719c05c6301717c05c5d01716c03c5901715c06c5501714c03c510169a80596b01658c0595b01656809959ef05600595601654c0595102a52c0a9430161bc0586b01619c0586301617c0485d01616c0585a022167bb05801615c058560121540485401614c0585102a13c0a84b02a11c0a84304a07c1281302f17c0bc5b02f15c0bc5301ed7807b4602e56c0b95304252c1094302217c0885b02215c0885302213c0884b02211c0884302207c0881302f5bc0bd6b02f59c0bd6301f1b807c5601e99c0ba6601e99407a5f00e97807a5b01a96807a5701a95807a5300e94807a4501e8f40b96b02e58c1095b04254c0792b0264a40792301e4840b86f02e1ac0b86702e18c1085f04216c1085704214c0782f0120b40782b01e0a808829ee40a00782701e098048250120900782301e0841581f05604c07d6f01f5b807d6d02f1bc06c6d02f1ac03c6902f19c06c6502f18c03c6102f17c0bc5b02f15c0bc5302ed780bb4602e5ac0996902e58c0996102e56c0b95304252c1894302e1bc0486d02e1ac0886902e19c0486502e18c0886102e17c0b85b02e15c0b85305a13c1084b04211c1684305a07c168130175bc05d6b01759c05d63016da805a6f0169b805a6d01697c03a5e01696c05a5a01695c06a5601694c03a5201691405a3d0165ac0596302a56c0a9530164ac0992901648c059210161bc0586b01619c0586302a17c0a85b02a15c0a8530160bc0482d0160ac0882901609c0482501608c0582104a07c1281301b5bc03d6b01b59c03d6302ada806a6f0169b806a6b01a9a806a6702a99806a6301698806a5701a95806a5501a91406a3d02a5ac0a96301a56c0395301a4ac0992901a48c0692102a1bc0a86b02a19c0a86300e17c0685b01a15c0385301a0bc0482d01a0ac0882901a09c0482501a08c0682105607c1581301b17c03c5b01b15c03c5302657c0995b02655c0995301a52c0694700e50c0993502a17c0a85b02a15c0a85300e13c0684b01a11c0384302607c0981b02605c0981301b5bc05d6e01b5ac0ad6a01b59c06d6601b58c05d6201b1bc03c6b01b19c03c6301b17c06c5e01b1740aa6a02a5ac0a96301a5780695b01a5640695301a54809951ed05400694b00e50c0a86f02a1ac0a86702a18c0685f0121740685b01a16406857012154068530221440384f01a12c0684700e10c1681f05a04c0bd6f0475ac10d6702f58c0996f0165b80996b0265a809967056598099630165880995f00e5780995b01a5680995701a5580995300e5480792d02e1bc0c86b03219c0b86303217c0c85b03215c0c85302607c0481d02606c0881902605c0481502604c0881101f17410c550165b805962016578059520225280a9460221a80b86601e1580781e01e07407d6e02f5880bc6a02f19810a4904e9040a96e0225880695a01a5580694a01a5180886a02e1980785e00e1380384201e0780781d0235b808d6d01b1b403c6901b19403c6102edb80bb5e02ed18099690265840b86e0121b4078690121940886201e1840786002e17808859022148088510221281084602f5bc19d6b04359c0bd63ec51bbb045604e9ac0ba6304296c13a530125bc0b96e0225ac0496702258c0896201257c0895b02256804957042558089530124bc089230221bc0586e0221ac0886a02219faf06602218c0586202217c0385e02216c0685a02215c0685602214c038520220bc0982e02208c0882201e07c0781e01e0740bd6f0675ac10d6702f58fc146ef0115bbd36a02e9bfba26e01e9afb826a02e99fb726601e98fb626204297c03a5e01e96fb525a04295fb325601e94c03a520625ac0b96304256f6a1530564afb212901e48f0012102e1bc1686b9d819c0b8638ac17c1085b04215c1685301e0bc0482d05a0afae02905a09c0482501e08c4f0210f407c1681300f9f803e7d0175f805d7d0175b803d6901758803d6102f1f40ac7502f1740ac5502ade417b7102a9c809a7001698806a5a02e92811a3200e5c80397100e5c00395e0465740395c01a5580a95501a5500395202e5280b94604a4f8119320164b40487d02a1e40487504e1c41182d01207412819012054118110171c80ac6a02f16803b6e02ada80ab6600ed880bb5a02ed5805b4d0169c80aa6a02e9680da3a0268e00396e02a5a80a96600e5880b95a02e5580d94d04a5300592d0120f4138390120d4138310360b40481d03a0640481503604403d6300f58803c6b02b1a806c6701b19803c6301b17c06c5e01b1740ab6f02ad9c06b5f01ed7406b5701ad5403b4f01ad1c0aa6b02a98c06a5b01a96406a5304694406a4b00e90c10a3b02a1bc0a86b02a19c0a86301a17c0485d01a16c0685901a15c0485501a14c0885100e13c0684b01a11c038430420ec0c8370320bc1482301f1580bb62042d680ba6600e97806a5a01a95803a5201e8f40482d0220a4048250220840bd6f02f5ac0bd6702f58c07c5f00f17807c5b01b16807c5701b15807c5300f14807b6601ed5807b4e02e9ac0ba6304296c10a5301e92c07a4901e90fa924101e8e40b86f02e1ac0b86702e18c0c85f04216c0c85704214c0784f0121340784b01e1240784701211407843022104078390320bc1a82304b5bc11d6b04b59c11d6304b1bc12c6704717c17c5704ada80da5f00e9780da5b01a9680da5701a9580da5300e9480da4b01e9280da4701e91809a3d0321bc1286b03219c1286303217c1485b03215c1185306212c0c8470320bc0482d0360ac0882903209c0482503608c0882104b5bc11d6b04b59c11d6303f1bc0fc6703f17c0fc5703adac0eb6303ad6c0eb5303ad2c0ca320125bc0896b0225a8049670325980495f02256c0495702254c0894b01251c0493f0224cc0492d0121bc0486e02217c0385e02216c0685a02215c0685602214c0385202212c0784a02211c078460220fc0c83e0220cc088320220b40c02c02207c0881e02207412d6f0475afac56704758c12c6f06319c11c5f06315fab36b04ad8c17b5b046d4c18b4be7498b8b25ad1092b2323204657c0395e02656f8815a04655faa15602654c0395202652f4014a04a51fa81460364ffa713e0264cf13132e744b40c86fb541ac0c86704a18c0c85f05216c0c85704614c1884b03211c0c83f4600cc3c02d02607c0481d03206fa601903205c0481502604c1401101693005b6202ad680bb4a00e97806a5a01a95803a5201e92807a460165a80a9520120b408829012094088210171c80ac6a02f16803b6e02ada80ab6600ed880bb5a02ed5805b4d0169e80aa6200e5b80596a02a598039620165680b956e904d805935e8c4d00592d0120f4138390120d4138310120740581a03a0679a01801605804815e5c0500581100f5ac03d6a0171bc05c6e00f1ac03c6301718805c5f01717805c5d016dbc0ab6701ad7c07b5d01ad5c06b5500ed3c0bb4d01ad1c06b4502a9ac05a6301a96c06a5901a94c11a5101a92c03a4302e8ec0a96a01a54b5f15000e5080586f02a1ac0a86701618c0685f0121740685b01a16406857012154068530221440384f01a12c0684700e10c0b83b02e0dc0c82f05208c05c6e01f15805a6e00e97806a5a01a95803a5201e8f40b96a0365480482d0220a40482502208405d6f02b5ac0ad6701758c07c5f00f17807c5b01b16807c5701b15807c5300f14805b6e01ed5805b4e02e9ac05a6302a96c10a5301e92c07a4901e90fa024102e5a8109520161bc0b86b02e19c0586303217c0a85b02a15c1085301e13c0484d01e12c0784901e11c0484501e10c088410320bc1a823 17 131071 6 63 11 2047 22 4194303
def cc_33_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xf95ef358e539ddddd172c5afb9b0af69ab50a0ab9c12906f8374808b776572d270c866a95aef59c459034d3042aa41454140400535e929b11cf30fb500fb0003 0x5c5f00f16c05c57016d7c05b5700ed3c06b4701657c0595b01654c0394f01a52c0694700e50c0993b0264dc0585f01616c0585701614c0384f01a12c0684700e10c0b83b02e0dc0981f02606c0981702604c05c5f00f16c05c57016d7c05b5700ed3c06b4701656c0595301a52c0394302e4ec0585f01616c0585701614c0384f01a12c0684700e10c0883b0220dc0881f02204c05d6f0175b805d6d0171bc05c6d00f1ac05c6701b19403c5b00f16405b6f016d9c05b5f016d7405b5701ed5403b4f01ad1c05a6a01696803a580165ac0596301656c0595a026567de158016558059530165440694b00e50c0b93b0161bc0586b01619c0586301617c0485d01616c0585a022167dd05801615c058560121540485401614c0585100e13c0684b01a11c0384302e0ec0b83704a07c1281301b17c03c5b00f14c0ab5f02ad5c03b4f01ad1c0995b02655c0995301a52c0694700e50c0993b0264dc0a85f02a16c0a85702a14c0384f01a12c0684700e10c0c83b0320dc0981f02606c0981702604c06d6f00f5ac03d6302b1bc0ac6700f17c06c5701a99c0aa6601a99406a5701a95806a5501a92c06a4a01a91c07a4601a8f40a96b02a58c0695b00e54c1094b01a4ac0692a0264a7db12801a4980692301a4840a86f02a1ac0a86702a18c0385f01a16c0685700e14c1084b04211c0682f0120b40682b0220a4068270120940682301a0841781f05e04c06d6f01b5b806d6d00f18c03c6101b17c06c5d01b15c06c5500f14c0ab6f01edb40ab6701ed940ab5f02ad5c03b4f01ad1c0a96b0265a40a9630265840a95b02a54c0694b00e50c1093b02a1bc0486d02a1ac0886902a19c0486502a18c0886102a17c0a85b02a15c0a85300e13c0684b01a11c038430420ec1083705e07c1781300f5ac05d6700f58c05c6f01719c03c5f01b15c05b6a0169bc05a6e0169b405a5701a95805a5501692c05a4a01691c07a460168f40596b01658c0695b00e54c0b94b0164ac0992901648c059210161bc0586b01619c0586300e17c0685b01a15c0385302e12c0b8470160bc0482d0160ac0882901609c0482501608c0582104a07c1281301b5bc03d6b01b59c03d6301f1bc05c6e01f1ac0bc6a01f19c07c6601f18c05c6201ad5806b4e02e9a80b96b02a58c0695b00e54c0794b01e524079430265040a86f02e1ac0b86702a18c0385f01a16c0685700e14c0784f0121340784b01e12407847012114078430221041581f05604c09d6e0275b40ac6e01b1b407b6d01ed940996201a5800995201a5280993a0121b4088690121940886102607406d6f00f5ac06d6700f58c0ac6f04319c03c5f01b15c09a6201a96809a4a0265bc0596e0265ac0996a02659fd616602658c0596202652c0794a02651c0794601a4b40a86f0321ac0c86702a18c0385f01a16c0685700e14c0c84b03211c0982d02607c0481d02606c0881902605c0481502604c088110235b808d6d01b1b403c6901b19403c6101edb407b650265a4099610121b406869012194068610221640885101a1280684601b5bc03d6b01b59c03d6302b1bc0fc6700f17c06c5704e9ac0aa6301a96c03a5303e92c0496f0225ac0496702258c0395f01a56c0695a01255c0695602252c049470124bc089230221bc0586e0221ac0886a02219fd406602218c0586200e17c0385e02212c0784a02211c078460220bc0982e02208c0882201a07c0681e01a07406d6f00f5ac06d6700f58c0ac6f04319c03c5f01b15fdf36a00ed480aa6ff709b806a6bf689a80aa67f6499806a63f6098806a4bed492810a47f5c91803a3d05e5ac0a96301a56c0395304252c1792bf544a406923c104840a86fb641ae7706702a18c0385f01a16c0685700e14c1084b04211c0682f0120b41782bf4c0a417827012094068231940841781f05e04c03d6a00f1740ab6600e928099590265440485d022164048550221441083900f5b403d6900f59403d6102b1d80ac6600ed6805a7e00e9e80aa7600e9c805a6e00e9b405a6c00e9a803a6900e9a00aa6600e997d126400e98803a6100e98003a3d0365a40a961f1c4a4039210121b40e8690121940a8610421240382d03e0a40482500e0840ac6e00f15803b5d00ed6803b56042d5403a6a06699803a4500e8f403a3a01e8d803a3501a8d3c612900e4840382d01209403d6900f194099690265840486d0221a40486502218403d7d00f5e403d7500f5c40ac7e02b1b803c56042dcbcf37000ed6810a7e00e9f7ce27c00e9e803a7900e9e007a7600e9d407a7400e9c803a7100e9c005a6e00e9a819a6600e98803a4501e91003a3d0365e40d971f144a4039210121f40e8790121d40e87100e0b40f8290120940382100f5bc03d6e00f5b403c6b00f1a403c6700f18c03c6100f15c03c55016dbc05b67016d7c05b5d016d5c07b5500ed3c03b470165ac0596301656c0995901654c0595100e52c0394302e4ec0586f0161ac0586701618c0585f0121740585b02216405857012154058530161440384f00e12c0384700e10c0b83b02e0dc1181f04604c1497c0225c004874052190089780525d00487c00f5bc03d6e00f5b403c6f00f1b403c5f00f16c03c5900f14c03c51066dbc07b6d066d9c07b6502ad7c19b5700ed3c03b4700e9281196b0265a4119630265841195b02a54c0394b00e50c1193b0521bc0486df2c1ac0886905219c04865f2818c0886102a17ed805b05215c0a85300e13c0384b00e11c038430660ec1483704607c1181300f5bc03d6b00f59c03d6301f1bc05c6e01f1ac0bc6a01f19c07c6601f18c05c6201ed9803b5e00ed380b96b02e58c0395b00e54c0794b01e524079430265040b86f02e1ac0b86702e18c0385f00e16c0385700e14c0784f0121340784b01e12407847012114078430221040783904607c118130269a00596c0265a01d964016583c63700765f00797801e5d00997000f5bc03d6b00f59c03d63f1d1bfc546700f17c03c570269a803a520265bc0596e0265ac0996a02659c1d96602658c0596202652c0794a02651c0794600e4b40c86f0321ac0c86703218c0385f00e16c0385700e14c0c84b03211c0981f0120740981b022064098170120540981302204403d6f00f5ac03d6700f58c0fc6f03f19c03c5f00f15c11a6b04698c03a5b00e94c0fa4b0125bc0896b0225a8049670525980896300e57c0395e00e55c0395300e5480894b01251c0492f02248c0886f0161b80886b0221a808867052198088630161880385700e1580884b01e1280884701e1180882f0260b8088230220880381f00e0780381d00f5bc03d6b00f59c03d63f411bfcd46700f17c03c5700ed6803a6ff309b803a6b00e9a803a67f2499803a6300e98803a4b00e92803a47f2091803a3d0465ac1196300e56c0395304652c0392bf104a40392300e4841486fb581ac148679bc18c0385f00e16c0385700e14dda04b05211c0382f00e0b40382bf0c0a4038270120940382300e0841181f04604c05c6f02b1ac0ac6701718c05c5f01f17407c5b01f15c10c5501714c0bb6a01ed6805a6f01e9b407a6b01e9a807a6702e99807a6501e96c07a5a01e93c07a4b01e91c07a4302e5ac0596301e56c0595302a52c1094301e4ac079230161bc0b86b02e19c0586301617c0785b01e15c0585304213c0a84b02a11c1084301e0bc0782bec40a40782701e08c0782105607c1581301b5bc07d6e01f5ac06d6701f58c0bd6201b1bc03c6b02f1a806c6702f19803c6302eda807b5201e9bc07a6b01e9a807a6702e99807a6300e94c03a5200e93c03a4e01e93406a4701e91403a4300e9080b96b02a58c0695b01e54c0694b042524039430565040792b01e48c0a86f02e1ac0b86702a18c0785f01a16c0685701e14c0384f01a12c0684700e10c0782f01e0afb002901e09c0782301e0841581f05604c0ea7401e95007a4c 16 65535 6 63 11 2047 22 4194303
def cc_33_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c804e4027201338b9092c1ad5e84ad8b76195b060d8300c1016040b02018002be83521aa3aacf84a62b328128dacc65102a90138389c004d02258212c009600440e0044 0x1ff237016c627fa6c4f84d680b5a5016a4a02d48cfc48f4074150088297f804cfbd1c9f0235016c5a8166dd024daa041b340736202d6b405ad59f79a6c0623980a4620124f40749d00893901127100c4d80249ac011347fe0ec03a1d5fd83a00386e0150d402a19801c3100b85a0170ac03a1355982600483e00907a0120f006c1700d82201d03c03a076362b7c6b56b8d2acf18958e30a37c604678b48bf14115df71b13df35a77a69513497c01d2f44725b7b44b511895e2292b43c2530074a50e092ddc12543724786c48cfb88f5d58b5ba21637182b6db454da28a5c3512b8682530c448d89890af706f5b80d69e419d38831a3805f4480b682015cfa0299dc04b36e08f0a80bc02416c1f02b82a05303809c02412bfa0231a00420fc07c0e009805c5f00b8bc00f16c01e29805c5200b6be02ad5c01da780bb4d00d68e01ad1402caf80395b0132ae01654c02ca580694700d28a00e50c04c9e80993b01326e0264d402c2f80a85b0150ae01614c01c2780684b00d08e00e10c05c1d80b83701303e02606c04c0b809813007ad600f5a802e37805c6e0078d600f18c02e31005c5f00b8bc01717402db780ab6700d6be01ed74035ab806b5500769e02ed34035a3806b450154d402a5ac02cb180695e00d2b601a564034a98069520132a2fe0540034a58039430172760161bc0543580a86700b0c601a17c0242e80685b00d0b201a15c0242a8068530110a200e13d1b82680684b00d08e01a11401c2180b83b01706e05e07c0bc09805d6f015ad602b59c02eb1807c5f0078bc01f16c0362d007c5700d8ac01f14c01e29005b6e00f6ac016d3805d3500b96b00b2c602a56c084a980794b00f29201e50c04ca080586f0170d602e19c02c3181085f0150b602a15c0842980784f00909a01e12c03c2480784700908a01e10c0442080783502b03e05604c075ba00bb5401d468fc80c0024120048347e4288fc41d1f801a005d6f00bad601759c02eb1805c6f00b8ce02b17c0562b80ab5f0156b602ad5c055a980bb4b01768e01697c02d2d805a5a00b4ae02a95802d29805a4b00b49401691c05d2300596b00b2c602a56c054a980b94b02527604a4cc02c9580592300b0de0161ac02c338058630150be02a16c0542b80a85301709602e11dfa81fbf403b7e606efbc0cc02c1780582b00b04e01608c0940f81281300bade02b5ac056b3805d6300b8de02f19c05e2f80ac5700b4c402696804d2500995f0072bc02656c034ad00995700d2ac02654c01ca900994b00f29402651c03ca300592d00b0de0321ac064338058630190be02a16c0542b80c85301709602e11c04c1680981f00903a02606c0440c80981700902a02604c04408805c7a0156dc016da8055b3005b6200b6b402ed5802da6812a3900b4620165f802cb900a96a0152cc02e56805cab00593e00927a0164f00249a80593200b2620164c00243b00386e0150d402a19801c3100b85a0170ac0120d80241a80483401b05c03608802c0f00581d00bade02b5ac056b3805d6300b8de02f19c05e2f80ac570254d601698c0552d813a530174960125bc02cb700496700b2c6016588024af80895b0112b401255c054ab008953011296022528024a380b94600925e02248c024338048660110be00e1780442d80685a0110ae01a1580442980385201109601e1280442380784601105e0260b80441180882200b03e01607802c0e805c7a00b6f400edb8055b5004b660076c402ed68025ab00aa6e00b4d402a99802d31005a5a0174ac0169340251f005a3d0114780124e406c9880c92900b2420121f802c3900a86a0090cc02e1680242b00483e00907a0120b80241680482c0090520160880241080582000bade02b5ac056b3805d6300b8de02f19c05e2f80ac577dc6d402a97c01d2f005a5b7b04b402a95dfb92b005a530074a401692ddb12500ba477ec48cfb88f4094b58059630152b6dac54c05ca581292b7da25201648d8289080586f5b40d69e019c02c31a3505f0150b602a15cf902980b84b01708e0160bc02416bec02b7d6052fa809c024128058230f60420f807c0d809803c5a0078ac02ad9401dab00ab550074ac01a95401d1d005b6200f69401ed1801d2d003a560074a402e92805d23005a3e00b47a0464a408c9081482d7ca0520520946a010814b4401d4e800e9b003532010a5400d49800e911f29a2014a447c4040350d11f109a3e10740070d801a1900342600384400dade00f5ac036b3803d630158de02b19c01e2f806c570156de016db8055b6806b6b0156ce02ad94035b1805b6200d69602ad28055a380bb460074be00e979f412e806a5b00d4ae02a95401d29803a5202149604291c0351f805a3d00747600e8e80551b803a367ce46a00e8d00351980a96b0152c601a56c01ca981094b01527601a4cc0bc958179230150de02a1ac0543380a8630070be01a16c0342b80385302109604211c0341f80a83b01506e01a0cdf3017be402b7c604ef8008c0bc0f817813 17 131071 7 127 11 2047 23 8388607
def cc_33_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xa31a881a2028809f0e7c09f0278195259af66019025c21700590d544328cc803200bc32d088ca2204688190454415003c60f001890504005 0x89680092c80121b00443401786400b0c002a1520e1b841b2700290f800e1120ca2a3e53588304b0022560024aa00385c0110b105c15001c2841e56f83aad706959e0b2b180fc6f01f8ce03f17c07e2b813a6b0274c604e96c09d2980fa4b0092de0225ac044b50049674f42cc01257c044ad8049570112a602252c024a380492f0112460121bc0243700885f0070bc02216c0342d00885700d0ac02214c01c2900884b00f09402211c03c2300882f01305c02208c0441100881f01103c0220760a11e00c9280074d801a9a00253200ea6000d4b000e9400243600e86082249803e8f007414007a5800f490012170074283f34727c68d4ef916802db9003b6e0156d4012d9801db100bb5a0096ac0529ba099354122660294c504096a0792b3f324d00947c03a8f40451e00493901b2620324a406490add07a0090ec0120f80241e80482e00905a0120b002414c0302200904300408206a2a0d43588180a800e1700342a0d834c8144700224e00249a00386c00d0c80120f001c1c01783400d0600521b00449c0049340070d802a19001c1e00683801506800e0c00e4120089280092480260f0024163f224c011478ff01d15a02640403c009058fc8d89f11ad016b4a8000cc03a1940741e80482e01d05b0080b00253000bc7c0096e0fc4d8004414400024 14 16383 6 63 11 2047 23 8388607
def cc_33_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xe081ba1f2b2e28bbe1d722a9b2cb9f82d2e8757f4af425b8c97811a522c2450285150611cd025d04b0082510401f0636206a08c4418022b144640023 0x43f3620076b4066d2801d2f003a5d87c4aa02a8f405639003c6a0338b400edb801db6803b6c0076d400ed9a219b2c413640336b4066d58055a6c402760074eb0f49d001d37003a6d0074b402e95801d2680aa4c01547c00e8f40351e0119390232620364a401c9081483d8480720520d60381880382d01d05201209401c1080bc6e0178ac066d780cda900bb4500d4b401a9580c49c81893185c07b0440d405e3700bc560176c4042d680cd2f010a5a0214ac06694805d22807a4401747a0624a40c49080e8250176c4042d680a52f010a5a0214ac05294805d1e80492901905203208405ebf00bd660178e40431a80cdb7010b6a0216cc066d8805daa807b5401769a02e9d805d3a816a740074dc02a9a805533003a620174aa02e9361d9260189390312620364a405c90c2d03d02d0730400d40b41880482d01705403a0a61d01400b82600904b0e409005c10803d6e015ad402b59801eb100bc760178bc02edc8085b5007b5a00b6b002ed200cd37010a6a0214cc06698805d24807a4801747a02e56406ca881892903124201217405c2c80485501d0a202e1261601681682981e04a05a08405eb780bd6b017ace02f58c03e2f803c5e00f8b601b16803e2b806c5600f8a600f14803db3007b4e0172d602e58c084ad81095300f29601e52403ca18099410170de02e1ac05c3380b8630210be04216c0842b81085300f09e01213403c2580784900f08e01211403c2180884100f07205607c0ac09812c7202f8d406316808db7017b6a02f6cc046d880c5ad018b5602569a0369e806d3100da3201346000e5b8054b500a9660072c402e56805cab00d92d01907b08c0e40641ac0603100903a03a0640240a80d811023ade0475ac08eb3811d630258de06319c08e2f811c570134d402694804caf80395e0132b601a56804cab8069560132a600e54804ca580794a01328e01e51804c9680c86f0190d603219c0643180c85f0190b603215c0642980c84b01908e02607c0240e80981b01103202605c0240a80981301102204ad8004c94017b5a03169405e9680bd2b012a3d01b25404b1c80be35018c5a0236dc05eda80bdb3011b620316b4062d58095a680da3a0134710cc5d806cbac321740072dc02a5a8054b30039620172b402e55806ca681294c01b25a0320f61101c80c83580a0620120740740c80481501b02200edb0035b2010b5400747801a8e00751a004a3001925003a0a00241240c26c02148801e8d003daa42e24c00f47003a0a00241200fa5c00f48802ed88085ad007b4a0294bc0429680852b014a5200f49401e91805d2100ba3d01925203248402414804825009042fd51c9f32353bf45a0296dd0c0daa179b3014b6285a6b50b0d59fa9a680ea760094ea03a9d001d37004a6a0154cc00e9880252e804a5a0174ac0129561592a004a4d4fa49803a8f80251e808a3c0192720324c406c948049218420740120e61001c00483600906a0120d00241880482600904b0a5151f29ac0089580092a800e1b00543200385c00d0b002a15001c2841c34c84e4700520d0024b600896002f0d801a1a0024320038600070b801a1520a01a0089280092480260f00241601c82401d4e89f09300451e00483480804803a99802532804a4d00948a0128f40241300e825804048fd11c9f2235016c5a8506dd098daa129b342436202d6b405ad59fa1a6c2323984446203a5e93d8bb42113e00927b0804f00249a80e9320112620224c00243f00386e0150d402a19801c3100b85a0170ac0120d80241a80483401b05c0360880740f00e81d 15 32767 6 63 11 2047 23 8388607
def cc_33_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xe187b82f6c16a8cbfd7791af00d992b00d4c529805204a4013c3211a40c576acc2ad7832b8e5700a62124a1aa8215011c42200305060004200020000 0xbd3a00ba4c00747800f15805d33017a650074ac02e8f404c9480992100905a0220a40241280882100b6b000e97001eb500bd660078c400f1680bcac8039510132920265040242680884900908a02210401f3d00be7600bafc00f5e805ebb003d720078cc00f158055b9003b6a0076b517cd6001d37003a6a0074cc00e98801d2f003a5d0074b800e96a2f12cc5d2580074ad1709562d92a003a520074a200e9400551e8179690072c203656401ca881192902324200e1740742c8048550070a20120b407c1480482501f04201ada8055ad006a6a00d4cc01a9680551e80bb4800bada017158035b5005b5a01769001a9a803533005a568b04aa02e92402d1e80a9690252c201656802cab00585a00b0ac02e12401e32005b6801769001a99005d2400aa3c00badc02b1a805633003c590156cc02ed5801daa00aa620154b4016960035250099590132a202a5240c4a080485d0110b20121540442880b8390156991509d005526006a3c0156c401ad68055334522650074bc02a8f404c9480992100905a0220a40241280882100bcfc02b9e80573cc59678015cec0179c805738c57670015af402b5d80563b003c6e0078bc02adc8035b500ab6800d6b402ed200553745626d8aa4d801a9a805534806a6800d4cc02a9940353200aa628a64c314498001d2f006a5a00d4ac00e94805d24807a4801547a02a5a406cb080a9590312a20464a408c9080486d0150d20121940743080b84900905a03e0a40241280f8210178a9128dc001d38006a5402f2e002f5a405eb0803c6a0178cc02ad8803dad003b4a0174bc01e96803d2b003a4a00748c00e9080551e8179490072820464a408c9081482d85205205209606810803e7a89ecec0175f801eb7003d6d0078ba00f16801e2b00bc5589c8a802adc801db53e83680076b4f9cd600cda5003a6a8984d312c9a001d33003a620074c200e98001d2b00aa5500d4a80669280cd2300aa3d02f2d200e58406cac80395102325204648401c2e80e8590090aa00e1440a416c2802902904b02c084035b2017a748884c912893001d1e0179280078b400f15801dad00aa660154ca00e9580552ac4225401547a02a4a806c9481192801524c02a486251ae806b560156aa01696803d25007a468380723600c4055b1006b5a02169400e9780bd2e811a5c00d4ac02a9540352a003a520214940429180551e80d92d01325200e48406416c2702901904b02808405639006c6a0218b400edba261b6c4b36c00d6cc02ad94035b2003b620216b4042d58055a680aa760154ea05e9d00553300aa650154b402e95805526c4924c00747c00e8f401d1e01793902f26202a4a806c94c4812801524c02a4861801ec2603982606b0240c40241680e82900904a02a08401f3900ad7a015aec02b5b8056b680bc6d0158ca02adc8035b5005b6800d6b402ad60085a5003a6e0074da00e9b001d2f006a5a0154b201a96001d294432518824a00429280852300aa3d0152d2036584054acb7215102f25205e4840243680a8690090ca03a18617816c2502982404b02008401eb1803d620078d602b1a803633806c660078c601b17c0362f006c5d0156de02ad9c035af807b5d00d6ae01ad5401da7806b470152d602a58c034ad80695900d2a6026544034a5806949007286dc45040849d80a86f0150d602a19c0543180685f0090ba01a16c0342c8068570090aa01a14c0442880384f00d09601a11c01c2181083b02106e05e07c0bc09803b6c87c4e91109b005526006a3c0154cc00e9940552f003a5d8844b800e8f406c948039210156e002ad8001d2e00aa54 15 32767 6 63 11 2047 23 8388607
def cc_33_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xd00b5ed2ad2496685b183d703ab30b5803a1d4cb8ae570b2b019442c44bdf35eec9a6999ad8e9464c8e2a40cc9acb4c12a5f822b8893c408f1e400f141805c88103c0010 0x2eb7005d620158d402b19805524813a410112d402a59803caf00795200729c00e50809c9700892200f0bc01e14801c2700384201d07c0220c803c0f00781d00d8de0171b801e35803c6900d8ce01f18c03e31003c610078c001b17c02e2f007c5b00f8b201b15c03e29805c5200f8a201adbc03db7003b6b0076d201ad9c01db1807b620076c201ad7c01dad80ab5a00d6ae02ad5801da9807a6b00f4d201e98e3f93080aa5b0154a601a92c03d21806a3b00746601e5ac03cb180a95b0152a601a52c03ca180693b01527200e4cc0ac9881592300f0de01e1ac03c3480786700f0c71f81840542f80a85b0150ae02a14c03c2780684b00d08e01e10c01c1f80683b00d06e00e0cccb81792302302b03e05604c0373f00ae7a00dcec02b9c8056bd006d7600f8ec00f1b801e2f00ab7200d6d401ada0035ad007b480154fc02a9e80553b00aa7200749200e9200351e80696902b2c201a5640aca88119290232431d01b40343480686502d0c201e1240241680f82900904a03e084055be45237400d69802a93002d1e007c7c00d6e002ad8002d3e4522680154c001a8f2292b700ad6d00d8da02edb805531006a600154a401a92804cb48099610090da0221a4024328088610074a91cc9300451e0168380090680228f00241601682000dade00f5ac036b3803d630156c401ad6805537805a6e8f64d71449aa3d133c792660154c60169880351e81796b0152c601a56c01ca981792b01325205e48c04c9080a86f02d0d6a4819c0543180385f00d0b601a15c01c29c7802f00905a05a0ac04414c7702700904a05a08c0441081781f02d02601b5bc01eb5806d67007ac6036dac055b1806b5b0076a60269880352d009a320132de0165b804cb580996a0132ce05659804cb180596201327e0364f804c9980993200d25a02a1bc0643580c8670150c600e17c0342d8068570070a60320fc0641980982d01303e01207404c0d80881901302e01205404c098088110078c91ccda00453400f828009048012092399b0008a600074b801a95003d24006e7e015cf401b9d80573900ad7e009af402b5d8026b9006d6e009ada0235b00563d006c760078b201edd801db7004b560076a800ed3803534c742618e44b201294403d1c8069690192c2046564024a88069490192820121f80543900686a0090d201a1a0024330048650090c80121840242b00485500d0940121180241c80783800905c4880880373f00ae7a00dcec02b9c8056bd006d7600f8ec00f1b801e2f006b6902d6c201ed2403534814a6100d4b2056944054bf00a9720092da01a5a8034b480696800d2cc012594034b200695a00d2ac01e52403ca401693e01f26402a1f80543d00a8760150e40121b80243680486c0070bc00e12401c2401683e01f0640460b807c1100681e00d03a0235b8046b6806c6d0078d201b19401e3080bb6e01d4d203a98404cb48099610150dc0121b4034348048650110c401a1840343000a85e0110b20221480442880684a00d08c03a0b804411006d6f007ad601b59c01eb180eb6b0156c601ad6c01da9813a6b0154c601a96c01d2980ea330092de02a5b8044b58049670112c602258801caf80695b00d2b401255c034ab00493f01d27c0224cc0449900492f0112460221bc02c3700886b0110d402219e3783300886300b0c400e17c01c2f00883f01d07c0220cc0441900882f01305c02208c0441100681f00d03c01a074036b7c9856e015ad725d5a8036b3c8d566015ac720d58803637803c6b9048d401b19e40233003c638fa6cc00ed7801da745026b0154c601a96dda92cc7c2538ec4a201a92c01d21bc02390312d602a58c034adb3b15902b2a71d4544034a5b8f149007286dcc5059209180a86f5bc0d6a4419c05431c7105f0090ba01a16ce482c8068570090ab1c014e3702880384f00d09601a11c01c219e003932c05e46408c2100f81f013007cfc00f9f402ebd003d7900baec00f5c402eb300ad6500b8da02f19402db9005b6200b6c001ad6805da5005a6602f4ca05e99001d2f006a5a0074a402e92805d23005a3d01b2d2016584054ac8129510232520464840243680e8690090ca01618402416c1e02900904a36808402f3f003e7d007cea00f9c8056bb003d75007adc00f5b401e3680ac650078ba02b15402db9003b6a0076b402ad6005da5003a6e0074da00e9b001d35003a660154ca02a99001d2d00aa5900d4b002e92805d23005a3d0152b200e54408c948119210070ba02a1640242a80385100905b0740a4024128d902100badc01758805e2e80ac5500b6c401ad6805da5003a5e02f4ba00e9700352b00aa5500d4a800e94805d2500ba4600b47a0364b404c9480d9250072420120b60d8148048251ae04200f9f801f3e805d7e00bafa0175b801eb4805d62007ac202f1f40563a80bc5d0158aa02adca249b8005b6200d6b402ed2801d39003a710074e000e97a2792e803a5c00d4ac02a9540352a003a5201749402e91802d1e80a97e0152f202a5c806cb8c6a1700232520464840243e80a8790090ea03a1c402416c1a02900904a35808401eb5005d6600b8c2016d8801dad007b4a0074b400e95801d2900ba4e00f49401e91802d1e80a9590072a20464a408c9080482d8320520120946a810805b5800b47800f5a802eb3003c5a00f69a01ed1402d31003a5a00b49402e8e8054ac8039510132920265040242680884900908a02210402db1003b5a01769400e96801d2b003a5201749402e91802d1e80992901b24a02648402416c1802900904a34c08402db1003b5a01769400e96801d2b003a5201749402e91802d1e8119290232420120b40441480e82501104201698801d2d00ba3a0072b400e55801ca900494e009294012518024a100b93a01726c0164b40640c80c811007cfa00f9e802f3b003e7500bafc00f5f401eb7003d6d0078ba00f16801e2b00bc558d08a8016dc801db5003b5a7ce6b002ed2801d35003a660074c400e95a3392ac6625401749402e91802d1e80a9690072c200e56806cacc651580072ac00e54408c948119210070ba00e1680742cc640580070ac0121563182a00385100905b0580a4024128d202100bada00f5a4056b2803d6100b8ec01719802db9005b6200b6c002ad6805da4005a6602d4ca05a99001d2f00aa5a0154ac00e94805d24807a4800b47a0365a402cb08129290252420121b40743480486500b0c202e1240241680f82900904a03e084056be803d79015aea00f5c402e3f005c6e0158ac02edca1d9b8005b620156b400e9780552d00aa560074a402e91403d22005a3d0172f20365c40c4948189210090fa02e1e40243a80e87100905a03e0a40241280f8210078ac016db805db6817b6500b6c400e97801d29005a3d00747400e8d801d1a803a3402325204648402416804825 17 131071 7 127 11 2047 23 8388607
def cc_33_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xc6585dab2c4534834965bc9c2e186cf3b175c83ae01d700eb807580ba809b73acd1d608c292e536269a814d4026a0134029a00458f1f078e0304dc51b1788e9414660014 0x3d6f007adc00f5b401e37803c6d0078be00f16c01e2c803c530078a200ed1805d35c5d2690174c602e98405d2d80aa5300749600e90c05cb58099690172c602658405cad80a95300729600e50c08c9180b86f0090da02e1ac0443480b8670090ca02e18c0443080a85f0170b602e15c0542980384f00709600e11c01c2181482f26a04604607c08c09803d6f007ad600f59c01eb1803c568be6d400ed4805d37805a6e02f4d71749a80bd33817a660174c601698801d1e81196b0172c600e56c01ca98119310232560264a408c918099210170de05a1ac0a43380b8630070be00e16c01c2b80385302907a0520bc0241681682b01105205209c0241281682301104204607c08c09803d6f007ad600f59c01eb180db6b0176c600ed6c01da9809a6a0074a40265bc02cb700996b0132d402659c0acb300996300b2c40264fc06c9f00993301326400e4b405c3780c86b0190ce02e18c01c2f80385b0070ae00e14c0641f80c83301303e01207404c0d80881901302e01205404c09808811007ade00f5ac01eb3803d630078ac03adac05db1803b5b0076a60469ac05d31803a5b0074a603a8cc024b780896b0112d401259c0a4b30089630072be00e57801cab8039530072a40124fc0449980492f02325c02248c0449100886f00b0dc0221ac044350088670290cc02218c02c310038570070ac0220fc0741f0088330110640220bc04c1700882301104400e07c01c0f00381d007ade00f5ac01eb5003d67942acc00f58c01e37c9f46e0078d600f1a801e33c9e4660078c600f18801dab003b468b44d602e98c01d2d803a5300749727492401d21803a410232d602e58c01cadb901590072a600e54401ca5c9c14900728600e50408c9180b86f5c00d605219c05c3180385f0070b600e15c01c2980384f00709a00e12e4d82480384700908a00e10c01c2081482f26204604607c08c09805b6200d6b40169880352d005a3d0132520264840241680882900904a02208402eb7805d6e00bada00f1ac02e35005c6700b8cc00f18c02e2b805c5600d8aa016d9802dab005a6b00b4c601696e4c92c805a5300b4a201a92c01d21807a3900b2d601658c02cad80995900b2a6016544034a580694900728604a5040949180586f00b0d601619c02c3180585f0090ba01616c0442c8058570090aa01614c02c2880384f00d09601a11c01c2180783933e05e4bc08c0940f81281300dade01b5b4036b3806d65007ac601b19c03633006c650078be00f17805535c592690154c602a9840352d803a5301549602a92405521c512410152d602a58c034ad803953015296026524054a180994103124602a1bc0543580a8670150c600e17c0342d8068570070a602a13c0242680a84b01109202a11c0242280a8430110826780bc9701181881f03102602ada8055b1006b5a0076a402a9a80352d006a3d02b2620264a404c9099d03d25a0620120b40441480482501104324c4c001c2e00685400d8be00f16c01e2980aa5b0154ae02a94c03525806a4700748602a56c054a980694b0072860564ac0ac9180a85f0150b602a15c0542980384f00d09601a11c01c21c9502f92805724809e4881181581f02b02601b17c01e2d803c530154b602a94c03525803a430132b602655c04ca980694b00d28e00e50c04c978099230150be02a16c0542b80a85300709e01a12c0342380384301905e03208c04c0f80981b01302e02604c0362f803c5b0078a602a96c05529806a4b00748602a56c054a980694b00728603a48c0442f80885b0110ae02214c01c2780684b00d08e00e10c0441780882301103e02204c036b7806d6e015ada01b1bc03637006c6d00d8be00f16c01e29806b6e00d4dc01a9ac03534806a6300d4c52589864813000aa5b0154a601a92c01d2180696e00d2d601a5a4034b18069620132c323c580054ad80a95300d29600e50c0ac9180686f00d0dc0121b40243600686b00d0d201a19c0243280686300d0c40221864703000a85f0150b602a15c0542980384f00d09601a11c01c2199c02f25604605607c0ac09805b6a00b6c401ad6801da9005a620074bc01a9680352b003a5200b47a04a4c404c9480992133607a4a80c40241680882900904a02208403d2248913000b8be00f16c02e2b805a5f00b4b601694c01d27806a4b00d48e00e90c02cad80595300d29600e50c0949581292300b0be01616c02c2b80585300709e01a12c0342380384391605f2280ae44013c8702302503e04a04c02e2f803c5b00b8ae01696c02d29806a4b00748601657c02cad80595300729e01a52c034a380394301325e02648c02c2f80585b00b0ae01614c01c2780684b00d08e00e10c0641780c82301303e02606c04c0b80981300b8be00f16c02e2b805a5b00b4a601a92c01d2180595b00b2a601a52c01ca180e92300b0be01616c02c2b80585300709e01a12c0342380384301105e02208c0440f80881300bade0175b401eb5805d6a00bace017598036b2805c6f00b8dc0171b401e2f803c5e00b8ba016d9802da3003b4400b4d715c9a402d31805a6100d4b600e94c02d25805a4a91849321892002d23005a4300b48202e8e402cb580596300d2b602a56401ca981295100b29601652804ca4c8514800b28c01650c02ca081292300b0de0161ac02c338058630070be01a16c0342b80385300b09e01213402c2580584a01109321012002c2380584600908a01211002c218058410170726680bc9401181281f02502601b5bc02eb7006d67015ac601758801e33806c660078ca00f17c0562f003c5d0156cc00ed7801da700aa6b0154c601a96c05529803a4b00748602e8e4054b580a96300d2b602a54c01ca580a94900728600e50408c9180a86f0150d602a19c0543180a85f00d0b601a15c0542980384f00709600e11c01c2180b83902905e49c08c08c0f81181300d8be0171780362d806c5300b8a402ad5801da700aa5b0154a601a92c0352180ba390072b602a55c04ca980694f00d29601a51c034a180b93501b25e02648c0542f80a85b0150ae02a14c0342780684b00d08e01a10c05c1c80c82f24c04602607c0640d80c81701302600f5bc01eb7003d6d00d8de0171b80362f805c5e00d8b601b16403629805c5200d8a201adb8055ab003b4e00d4d601a98c0552d80aa5300d49601a90c05d1c80696e00d2d601a5a4034b18069620312c3204580054ad80a95300d29601a50c0c49180686f00d0d601a19c0343180a85f0150b602a15c0542980684f00d09601a11c0342180b83933205e49008c0c40f81881300badc01f5a402eb1007d610158d402b198055b5007b5200768401e97803d29003a4e00748401e8f4054a481594102b2626600f404414808821 17 131071 7 127 11 2047 23 8388607
def cc_33_37 : Nat → List (Nat × Nat) := unpackCursorV4 0xc22ab573b405b3c1b285a82a9af5978d8b717db775df734a71c670856fc36f036e046cc561ad57695644564055054ba641e73e4e313524341c2010ae0d0e0034 0x2eb680ad69015aca01758402e3b005c6602d6d2016d8403da4812a6900b4c20165f802cb900596e0092da0165b0024b280596200b2c2016580054ad00a95600f29201e5200b49f00f9320090ec012198024328048640070bc02a1680542b00385200f09201e1200b41f00f83202505c03e08802c0f00581d00bade02b5ac056b3805d6301d6d6016d8c055ad80eb530254d601698c0552d813a5301d4660125bc02cb700496700b2c6016588024af80895b0112b401255c054ab00895300927e03a4f80449980893200925e02248c024338048660110be00e1780442d80685a0110ae01a1580442980385201107e03a0f80441980883201105e0260b80441180882200b03e01607802c0ecbb36800b4f803e9d004534007a4800906801f1b25d9b0008a6001f05001209002f3d004d6e00bada0235b005636803c690098ca00f18402e2e80ac590158aa01714402dbb004b6e00f6d8016d5802534cbc2619744b201694403d1c8049690252c203256402ca880487e00b0e40121b80243680485e0090ba0121700242c8058520090a20161400542500484600907201e0e00241714402200b8de02b1ac05633805c6300b8bf2611740562d803c590158af32115402e29803c5196a6cd2d4d5a30935805a6398e4b730096402d29bb6251015496f4090de091c81296b00b2c604a56e5f8ac80595367a2a202a52dbd0a1b2d12300b0deb8c1ad4c83380586300b0be0121765f02dcbd0599720ae01215402c299cb05149209e02a12c054239fa0433c20726980bca081184601f04402601ad6801d3700aa6a0154cc00e9880352d006a3d0132520264840241680882900904a02208401eb7803d6e0078d602b1a803633806c660078c601b15c0362b006c550154d602a98c0352dcb725900d4a601a94403525803a430152d602a58c034ad80995900d2a601a544034a5806949007286de45059589180a86f0150d602a19c0543180685f0090ba01a16c0442c8068570090aa01a14c0342880384f00d09601a11c01c219a502f27e04611407c10809807b6f00f6d601ed9c03db1805b5f00b6b6016d5c02da9805b4f00b69a016d2c02da380ab4500b68601e9ac03d34807a639664c201696c02d29805a4b00b48602a8ec0551980796b00f2c601656c02ca980594b00b28602a4ec0549981292300f0de01e1ac03c3480786700f0c729418402c2f80585b00b0ae01614c02c2780584b00b08e01610c0541f80a83b01506e02a0ccd201793d02302503e04a04c086be807d7900faea0435c403e3f4b347c00f8dc01f15803dbd007b780176d4042d4801d2f00aa5a0154ac00e94803d1e80797902b2e20564c40ac948159219540fa01e1e403c3a81687134607a0120b407c1480482501f0420171740562a805b6a00b6b402ad0803d1e81293134407a0220a404410807c540076c000ed4008534003a6000d4a800edb0085b2007a5402149801a8f195120009a3000f2800268e003caa01594c9524980228f00b41c0048340096980228f00242600482c02d04002f5bc0ceb5810d67017ac72cd1ba3fa2b43b36a79e6a52c897c01d2f010a5b00d4b404295c0352b4b12530074a401e8f40c4b580b9630212b6ddc54d94898cb012b0132532bc48c04c9080b86f02d0d6a6019c05c31a4505f0210b604215c0b4299a103d95c05e0120b40b41580882995a04e0120940b41180882108803e05a04c05eb7811d6b021ace02f58c06db580bb6301b6b6036d4c04d35009a520132be00e57804cad80695a0132ae01a55804ca980395201327e0364f804c9980993200f25a02e1bc0643580c8670170c603217c0642d80c8570190a60320fc0641980981f00903a02606c0440c80981700902a02604c04408ca93780114f003e0a0024124a93700114e00169b00b532007a4400fcfc0139f40473e005d690218fa01f1e403e3a810c710098da00f1a405632803c6100f6fc01ed7803da3007a799544e32a09a4025308079790192e20565a4024b080787a0090f201e1e00243b0048750090e80121c4024330048650170b40121580242701084200903c056048086be807d7900faea0435c403e3f4a547c00f8dc01f15803dbc816b7100f4f20569c4024be80797a00f2f201e5e003cbb00497500f2e802e5a805cb301095e01f2a40564b807c9100487e0090fa0121f00243700385e0150b402a15801c2901683e01f0640560b807c1100781e00f03a0171740562a80596a00b2cc01656802cab00a94e01128404a4b80449100e83e01106401e07803c0e80bd6f033ad604359c05eb1ca546e8fc8ac03adac05db180eb5b01d6a604e9ac05d31810a5b0274a603a8cc024b780896b0112d401259d4b8b300495f4882bc02256c024ab8089530112a40124fc0449980492f02725c02248c0449100486f0090dc02217c01c2f00885b00d0b402215c0342b0088530070a40220fc0741f0088330110640220bc04c1700882301104401e07c03c0f00781d0218df2d91b403e35803c6900f8cf23519408631803c610178be06716c0862b80bc5396a6dd2d4d7a3e9a3007a6b7704d32d098e56130c6025b0174a604292de692180796b6802d205658e558b081895b0172a604252dba0a1b2612394e0de0121b403c359ce06900f0ce01219653031ca40610170beb8816d4b02b80b85348609e04212c084239f804334005e4e808c2180f8200130078be01717801e2d803c530078a400ed1805d2d80aa5300749600e90c01cad8039570072a600e52c01ca380394301b25e02648c0542f80b85b0170ae02a14c01c2780384b00708e00e10c0641781482301303e03206c0640b809813007ade00f5b801eb6803c6f0218dc00f1b401e2f805c5e0078b600f14c01e29003b4600d4d604298c05d2d80aa5300749600e90c084b700696b0212d204258c084b10119619442c002e56c054a980394b00728604648c0843780686b00d0ce04218c0542f80b85b0170ae02a14c01c2780384b00708e00e10c0a41793802302303e04604c02db1003b5a0074c400e97801d2d003a560074a40168f404c9480992100905a0220a402412808821007ade00f5b801eb6803c6b0078d400f1a401e33805c660078c600f18401e2b805c560078aa0169ac02d31805a5b9404b201694c02d28803a4b0074860165ac02cb180595b0132b201654c02ca880394b01529200e50c01ca081192300b0de0161ac02c3380586300b0be01217402c2d80885900b0ae01215402c2980585100709e00e12c01c2380384302905e4d808c08c0f811813 16 65535 6 63 11 2047 23 8388607
def cc_33_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xf006f010375179e39c78f5e6aef3017013b8005925e9e5734b5934e44c9df16ae5275f272b6853a4276cd378797a84886a349f18c30be105e022e0215c28a80c2b52002b 0x5b620076b402ed2801d2d007a4a00f48c0168f404c9480992100905a0220a402412808821007ade00f5b801eb6803c6b0078d400f1a401e33805c660078c600f18401e2b805c560078aa016dbc02db3805b5f00b6ba016d5c03daa803b4f00768e0169ac02d31805a5b9bc4b201694c02d28803a4b00748602e8ec02cb580596300b2b602656402ca980595100729601a52401ca180394101727604648c02c3780586b00b0ce01618c02c2f80485d00b0b602216402c2b80485500b0a601614401c2780384b00708e00e10c05c1d80b83702905e55008c08c0f81181300b8dc00f15802d37003a5e00f47a0264a404c9080482d01105201209404410803d6f007ad600f5a801eb380bd6600b8de0171b801e2f803c5e00b6dc01ed9801daf003b5600769c02e9ac02d31803a5b0074a601e92c03d24807a439b848201e8e405cb58059630072b604256401ca980395100f29601e52403ca180994100f27204648c02c3780b86b0170ce01618c01c2f80385b0070ae00e14c03c2780484d00f09601e12403c2380484500f08602210403c1c80783502905e54808c08c0f81181300b69e016d1c02da1805a4b00b48601e8ec05d1980394b00728e00e50c05c9f80793b00f26e0264cc06c9780992300b09e01612c02c2380584301707e01e0ec03c1b80b83301905e05208c04c0f80c81b01902e02604c01e2f803c5e0078ba01ed7c035ab80ab5300b69e016d1c02da1806a5b0154a601692c02d21807a3b01746602a578034ad80a9590152a602a54808ca8cda15000b29601650c03c9d80b93302324602a17c0342d8068570150a601613c02c2580584700b08602e0fc03c1d8078370170660520bca881181181f02302600f5a805eb3005c6e00b8c400f15803da5005a6e00b4c400e97801d29007a3d0212b200e54408c9481192100905b3600a40241294f021007ad402f59802e37005c620078ac04296401d2880494d00f29401e518024a280586e00b0c400e17801c2900484e00909b3580f8a781901182e02304401e07803c0e803c5f0078b600f16801e2bcd94560078a6016d7c03dab805b5300769e00ed1c01da1c6825b00b4a600e92c01d21807a3b9ae46604656c02ca980394b72429200e50c01ca080793b02326604648c02c2faec05b0290ae01614c01c2780384b00708e00e10c0a41f80783b00f06f3540cc0a41794e02302303e04604c01eb7803d6b007ace0171bc05e33803c5f0078aef9cda802db1003b5a0076a402ed2802d31805a620074a600e94805d25807a4a01748e01e91801d1e81196b00b2c600e56c01ca980b94b0232620464ac04c948119230132420161bd7583581486700b0c600e17c01c2d8038570070a602e12c05c2381483d29a0620520bc0241681782b01105205209c0241281782301104204607c08c09811a39023462ba85a80a4b300395e0072a40124f40bc9d01493600926a0464b808c9100586e1a80d42b819802c3100385e0070b400e15801c2900b84a01708c0120f80241e81182e0230440520780bc0e803c5f0078b600f15c01e29805b5f0176ae00ed3c01da3805a5f7ce4b601694c01d27803a4b00748602e8ec05d1b81195b00b2a600e52c01ca180b93b02325604648c02c2fae805b0290ae01614c01c2780384b00708e00e10c05c1d80b83702905e05e0ac0a413cd202302303e04604c01eb7803d6b007ace0171bc05e33803c5f0078ae036dac02db1803b5b0076a602ed2c04d35005a620074b400e94804d25009a3200b2c601658801ca980395201329601e52804ca380794601327e0364f804c9980993200725a0161bc0643580c86700b0c600e17c01c2d8038570070a602e12c05c2380c83f0190660260b404c1080981f00903a02606c0440c80981700902a02604c04408803c5f0078b600f15c01e29805b5f0176ae00ed3c01da3c6525b00b4a600e92c01d2180ba3b00b2be02656c02ca980394f00729600e50c04c9d80b93701b25e02648c02c2fae705b0190ae01614c01c2780384b00708e00e10c05c1d80b83701905e53008c04c0f80c81b01902e02604c01eb7803d6b007ace00f58c02e3780bc670078be00f15c075b5805b630076b600ed4c05da5811a6b00b4c600e96c01d2980ba4b01d4660125bc02cb700896b0112d401259c0a4b300596300b2c400e57c01caf00395b0072b400e55c01cab0039530072a402252c044a500494701728c0124fc0749f0089330112640124bc08c970089230112440161bc02c3700886b0090d401219c0243300586300b0c400e17c01c2f00385b0070b400e15c01c2b0038530070a402212c03c2500884700f08c0220fc0741f0088330110640220bc04c1700882301104400e07c01c0f00381d0078be00f16c01e2b803c5300b6be02ed5c01da7803b478c84b601694c01d25803a4301747604656c02ca980394b00728602e4ec08c9180585f0110b605215c02c2980384f00709600e11c01c2180883b01706e03a0bc0441181181f01102600f17c01e2d803c570078a6012d7c025ad804b570096a600ed3c01da5803b4700768601697c05d2b803a4f00748e0128fc0251bc6315b00b2a600e52c01ca180493b00926602e4ac0642d80585300709600e10c0241d80483301705603204c01eb7803d6d007ad600f5a801eb3cdf566007aca00f1be6ea37003c6d0078be00f17801e2e805b6f0176ce00ed7c01dab803b4f00769a00ed2801da3803b469b668b350d1231135805a630074b600e94c01d25803a4a9a649334492001d23003a4300748202e8ec08cb58059630072b6e4456401ca980395100729600e52a680a4ccf14800728c00e50c01ca080b93b0232460161bd7283581486700b0c600e17c01c2d8038570070a600e13c01c2680384b0070953381266682400384700708c0121166602200384300708202e0ec05c1b81482f29004604607c08c0980ab6a00d6b40169b801d35003a6600b4c40169680351e80992901324251c0c40241680882900904a02208402e2f805c5e0078b600f14c02e2900aa5b00b4a601a92c01d2180595f0072b602655c02ca980594b00d28e00e50c04c9a80992f01324601617c0542d80a85700b0a600e13c034258068470070860320bc0641180981f01303602605c04c09803d6f007ada0171bc02e37005c6d00b8be01717801e2d803c5300b8a402ad5803535806a6900d4c73289840552d805a5300d49600e90c0851c80696e00d2d601a5a4034b18069620132c3324580054ad80595300d29600e50d9809180686f0090da01a1ac034348068670090ca01a18c0443080585f0150b602a15c02c2980384f00d09601a11c01c2181083934e05e51408c2400f82301300bada02b5a4056b2805d6100b8ec01719802db9005b6200b6c002ad6803da4003a5e0154b402a95801d29007a4900f4900168f4094b480596102525204a48402c368168699740ca01618403c2480482d01f05201209407c10807c540156d0016d6005534003a6000d4a800edb0055b200aa4c00d4780268c004d1c01294c00f4a92ec9300451e0168380090680228f00241601682000bade02b5ac056b3805d6300b6c402ad6a6312f803a5e0154b601a9680552b806a5698a4a600e94802d1e81296b00b2c602a56dbe8a9cc412b01325330c48c04c9080586f02d0d6a6819c02c31a4a05f0150b602a15c0b429cc202f00905a05a0ac04414cc102700904a05a08c0441084701f02d0260175bc056b580ad6700bac6036dac02db180ab5b01b6a601698804d2d009a320132be00e57804cad80695a0132ae01a55804ca980395201327e0364f804c9980993200b25a0161bc0643580c86700b0c603217c0542d80a8570190a60320fc0641980982d01303e01207404c0d80881901302e01205404c09808811 17 131071 7 127 11 2047 23 8388607
def cc_33_39 : Nat → List (Nat × Nat) := unpackCursorV4 0xd0c0e7c17380d9c00cdc0e621b01617a8cafdb52ea29701431190e1c14e5e250dbab6dc036415b200d6065e1a2e615563aab0055802a4111e686c4625618e48c41620041 0x9f60485b45027f09e00893000d0800120d0035a0008a3c02f2605b0100024164fa0209f60580224e27d09a00386c00d0c939c1300241e006d6f007ad600f58c05637810c670078be01b15e249b5006b5a0074d600e9a80352d805a5a02149601e92808523807a4600d47a05e5ac054b180695b0072a604252c0bc9580992902f24602648405437aef06b5420ce02a18c01c2f80685b00d0ae00e14c084258108472d60633fc0bc02416cfd02b0110533f009c02412cf902301104205e07c0bc0980aa5a00d49400e56802ca500b93a01726c01a4b4b501080481d02703201205409c08806d6e6bead800f1bc01e37003c6d00d6de01adb8035b6806b4f00d69c00ed2c01da4803b4301568400ed0403537810a6d00d4ce01a9940552780aa4700747e0428f40351b806a3500d2d601a5a4034b1cf716101529602a50c0349d80393302125601a1bc0e43680686b00d0d201a19c034328068630270c202a13c0542580a84701508600e0fc0341d8068370070660420ac0841381d81f2d202600f9f801f3e806d7e00dafa04b5f0036b7003d69015ac400f5840863e806c750218ba01b154035bc817b7100d4f401a9e00553500aa6200d4b400e94808525011a320072d401656805ca500b94602f27c0464c80349680c87d00d0f201a1d40a43881182d0230420120740a40c80481502302201b5b8056b1010c5d00d8aa02ada8035ad003a6a00b4b402e92805d23006a3d02f27a5a00c402416cf402900904a56408401eb7803d6e007ada01b1bc03637006c6d9e08d801b17c0362f003c5b0078b200f14c05629003c5100d6de042db4035b3806b650156be02ad5c01da7810b4d00d68e01ad1403535806a6900d4c73cc9840552d80aa5300d49600e90c0851d80395b0152ae02a54c034a58069470072860424ec0849b81792f02324601a1bc0643680686b00d0d201a19c034328068639d00c202a17c0542d80a8570150a600e13c034258068470070860420ec0841b81482f2ce04604607c0a40d81481702302601b5bc096b7003d6b007ac604758805637810c670078be0471740362b818c5501b6d602ad8c035ad803b5301b6960269a804d31006a5a0074a402692804d1900396b0072d401a56c02cad00994b00f29402651c03ca300993f01b27c0264cc04c9900692d0150de0321ac0643380a8630070be01a16c0342b80385301909603211c0641f80c83301305a02608404c0f80481d01303602206404c0b80481501302602204401e2f803c5e0078ba016d7c02dab805b4f00b69a016d1c05da2805a5b00b4a601692c02d2180ba3b0072b601655c02ca980394b00b28e01650c04c9d80b93701b25e02648c02c2f80585b00b0ae01614c02c2780584b00b08e01610c05c1d80b83701905e59408c04c0f80c81b01902e02604c0362fcf045e0078b601b15c01e29ce04520156be042d5c01da7ca234d00d68f204d163512d80aa5300d49600e90c0851d80395b6c02ae02654c034a58069470072860264ec0849b80d92f01324602a17d7702d80c8570150a600e13c034258068470070860420ec0641b80c82f2c804602607c0640d80c8170130273b0de00453c1630309dc050012092761b8008a700074b801a9500e4be00c97000dcfc0139f40473e003d7e007afa00f5b402eb4803d65009ac201b1f80363e804c6d0078d201b19401e30806c5e0078b202b14801e28810b7d00d6ea012db405db2810b4d00d68a01a9e676938ceb2690094c201a5f80e4be00697900d2e40325c4064b80119690092c201a1e80243c8068780090ec0121d40243a0048710090cc0121940542d00485600d094012118024171620222c22800224e00249a4e704c00907801b5b8056b1010c5d00d8aa02a5a8054b300695a00d2ac0524f8b009901492a02924c0121b801c3500386600b0c400e17802c2d0068560070a402e12805c234e603e2b20640120b80a41300982200d03c01a076739b8004a700272f93985c001f3f003e7d00dafc01b5f4036b7003d69015ac400f5840863e806c750218ba01b154035bcce937100d4fc04e9f00353c806a720294e33a09c0024be80697a00d2f201a5e0034bb00497500d2e802a5a8054b300695a00d2ac6a44f8af89900487e0090fa0121f00243700386a0070cc01618801c2f00585a00d0ac00e14805c2500b8469ca07c5600c808c1701182200d03c01a074036b7803d6b00dace00f58c0563780fc670078be01b15c075b580ab6300d6b600ed4c075a5813a6b0154c601a96c01d2980fa4b01d4660125bc044b580896a0092cea80598044b180395f00d2b601a568024ab8069560072a602252c024a380493f01d27c0224cc0449900492f0112460121bc0243700386b0070d402219c01c330088630090c400e17c01c2f00685b00b0b401a15c0342b0038530070a402212c03c2500884700f08c0220fc0741f0088330110640220bc04c1700882301104401a07c0340f00681d007ade00f5b801eb6806c6fa088dd3751b40362fd0445e0078b600f16401e29cdf4520078a2042dbe811b6806b6791a6ca02ad7c085ab803b4f94269a01ad1e401a2806a6b7b44d340098e7c130c6925b0154a601a92c01d21810a3b9ec2dc01a5adc40b4cf51639e42c53c4586778b03ac15b0152a601a52c01ca181093b6642473a81bc0243680686b43c0d201a19c02432ce40639c60c202a17d7682da9f0570150a600e13c034258068470070860420ec0841b9a802f2ae04612407c12009803c5f0078b600f15c01e2980ab5f0156ae016d3c02da380aa5b0154a601692c02d2180ba3b0152bc02a56c054a980a95200b29601650c05c9d8119230150be02a16c0542b80a85300b09e01612c02c2380584301707602e0dc0a41795602302303e04604c01e2f805c5e0078ba016d7c02dab803b4f00769a00ed2801da3803b4601768b368d1002d2d805a5300749600e92801d23003a4301747600e56c01cab80395300729600e52801ca38039460072860264ec05c9b80d92f01324601617c02c2d80585700b0a600e13c01c2580384a00708e00e11801c2180b83b01706e0320bc0a41180981f01903603205c04c09803d6f007adc00f5b401e3780ac6e0078db3851b001e2f805c5e0078ba02adbc035b3805b5f00b6ae00ed3c01da6803b4a00768e00ed1805da2cd934400d4d602a98c02d2d805a5300749600e92801d23003a4301747602a5b8034b580a9690152c602a58808cb0ce016000b2b601654c01ca580394a00728c00e50c05c9d8119230150de01a1ac0343380a86300b0be01616c02c2b80585300709e00e12c01c2500384700708c00e10c05c1d80b83702905e55408c08c0f811813 17 131071 7 127 11 2047 23 8388607
def cc_33_40 : Nat → List (Nat × Nat) := unpackCursorV4 0xf5407a807d009d030db996d4136a01b402cd995dd22ec057581bac05cc16b16b38c08f1ac5e35ec86f08b6c18b02bd4e66932837e393f006a6a300a0bd885414044c0004 0x51e02c0112714744d28c02600483c007ad601b59c01eb1805c6f0178ce00f17c0362b805b6200d6b402ed2801d31803a6200d4b601a96805d25807a4a01748e01e91802d1e81296b00b2c601a56c01ca980b94b02f2560264a40bc9180992100b0debcc1ad518338058630070be01a16c0342b80385301709602e11e9101780482da400560220a68f813804825a380460220840bc0f817813007ad601b59c01eb1805c6f0178ce00f17c0362b80db6b00b6c601ad6c01da980bb4b00b4c401a96804d25009a320072c600e588034ad80695a01329601e52804ca380794601327e0364f804c9980993200b25a0161bc0643580c86700b0c600e17c0342d8068570070a602e12c05c2380c83f0190660260b404c0f80481d01303602206404c0b8048150130260220440449c004934a300980120f28c1b4004a68007cfc00f9f402ebd003d7900baec00f5c402eb3006d6500b8da02f1968c9b4805b610254d20169840352c812a5100b2fc0165c802cb700496d00b2d801259402cb100596100b2c001a568034ab00b94a01728c6b84f8c209900387e00b0f40121d801c390048660090ca01219001c2f00685a00d0ac00e14805c2500b846a2e07c6080c808c1701182200b03c01607402eb7803d6b00dace00f58c02e3780bc670078be01b15c075b5805b6300d6b600ed4c05da5812a6b00b4c601a96c01d2980ba4b01d4660125bc02cb700896b0092ce01658c02cb100395f00d2b601a568024ab8069560072a602252c044a500494701728c0124fc0749f0089330112640124bc0449180586f0070dc0221ac024350048670090cc00e18c01c3100385f0070bc01a16c0342d00685700d0ac00e14c01c2900884b00f09402211c03c2300883f01d07c0220cc0441900882f01305c02208c0441100581f00b03c016076899b4008a6800906802f1b2899b0008a60a2405001209001f3f005e7a009cec00f9c801ebf003d7d009adc0175b4046b6005c7a0078f20171d801e38806c6d0078d201319401e30805c5600d8aa012db805db680bb6c0096ca012d8802dae80bb550094d34509868892c805a510092d2046584064ac80595100d2920325040243f0058720090dc0121b40242f00485d0090b801216402c2900485100b0a001a1280242300b83a00906c0120b8c1811003d6f007adc00f5b401e35d0e46a0078d201b19e82233003c630078c201b15e8222b50c45500b6de02ed9c02dafc9835d0176af494d5401da7806b478d84d601698e9192dd1b25900b4a6f6094403525803a4301747604a5ac02cb181295ba342b201654dc28a880694b72629200e50dbf8a080b93b66a2460161bd79035aa206700b0c601617c0242ed1605ba2a0b344015c0242a8058534360a200e13c0342580684700708602e0ec05c1b9ad02f2f604612c07c12809803d6f007adc00f5b401e33805c660078ca00f15c02e2b003c559c28a8016dbc02db3805b5f00b6ba016d5c05daa803b4f00768e0169ac02d31805a5b00b4a600e92c01d2180ba3b00b2d601658c02cad80595300729602a52401ca180394101727604648c02c3780586b00b0ce01618c02c2f80585b00b0ae01614c01c2780384b00708e00e10c05c1d80b83702905e5e408c08c0f8118130156d400ed6801d2d007a4a00f48c01a8f404c948099212f00620120b40441480482501104200f5bc01eb7003d6d0078de0171b801e36803c5f00b8bc00f16c01e2c803c530078a400f144035b7807b6d00d6ce01ad9402daf80ab5700769e00ed3401da3806b4500d4d601a9a403531d0d2610154b601694c01d25803a4301747601a5b8034b580696900d2c601a58804cb0b5f1600152b601654c01ca580394301727604648c0343780486d00d0d601a1a40343380486500d0c602218402c2f80a85b0150ae01614c01c2780384b00708e00e10c05c1d80b83702905e5dc08c08c0f8118130156c400ed6805533003a5e00f47a0264a404c9080482d01105201209404410803d6f007ace00f58c03e33806c660078be00f17803db3003b5e00769c02a9ac05531803a5b0074a601e92c03d24807a43a1648201e8e4054b580a9630072b600e54c03ca580794900f28602650408c9180a86f0150d602a19c0543180385f0070b600e15c01c2980784f00909a01e12c03c2480784700908a01e10c0442080783902905e5d408c08c0f811813007ade00f59c01eb180ac6f0158ce00f17c01e2b80ab6a0076a402a9ac03535003a530074a402a92c03d2500aa4700f48c00e8f4054b580a9630072b600e54c08ca580a92b01325202a48c04c9080a86f0150d602a19c0543180385f0070b600e15c01c2981984b02908e02a0bc0241680a82b01105202a09c0241280a82301104204607c08c09803d6f015adc00f59c01eb1803d620158de02b19c01e2f803c5d0078ae02b154055b580ab630076b600ed4c06da5809a6a0074a40265ac034b50039530072a402652c03ca500994700f28c0264fc06c9f00993301326400e4b40543780a86b0150ce02a18c01c2f80385b0070ae00e14c0642580c84701907e0320cc04c0f80481d01303602206404c0b80481501302602204401e2f803c5b0078ae00f14c055af80ab5700769e00ed1c0552d80aa5300749600e90c06d1d80995f0132b602655c024a980394f00729600e51c01ca180993b01326e0264bc04c9180485f0110b601215c0442980384f00709600e11c01c2180883b00906e0120bc0441180381f00703600e04c01eb7803d6b007ace00f58c0563780ac670078be00f15c055b580ab630076b600ed4c075a580aa6b0154c600e96c01d2980fa4b01d4660125bc044b580896a0092ce02a598044b180395f0072bc00e56c01cab8039530072a402252c024a380493f0112660124bc0449180486f0090dc0221ac034350088670150cc02218c0243100385f0070bc00e16c01c2d0038570070ac00e14c01c2900884b00f09402211c03c2300883f01d07c0220cc0441900882f01305c0220b68381600882501104602208801c0f80381e00703a00f5be872b7003d6d007ace00f59401eb1803d620078cf43119801e32803c5f0078bc00f174055b7819b670076be00ed7401dabc8235500769e00ed3401da3d0a3458d64d602a98c01d2d803a5300749742492401d21803a410334760465ac054b180395b0072a600e52e840a48039430072820464ec08c9180a86f5e20d605219c0543180385f0070b600e15c01c2980384f00709a00e12e8302480384700908a00e10c01c2081983b02906e0520bcb981181181f02302600f5bc01eb7003d6d0078de00f17c01e2f003c5d00d6de01ad9c02daf805b5700b69e016d3402da380bb4500d4d601a98c02d2d805a5300b49601690c05d1d80696e00d2d601a5a4034b18069620252c33c058002cad80595300b29601650c05c9d81292300d0de01a1ac0343380686300b0be01616c02c2b80585300b09e01612c02c2380584301707602e0dcd601797102302503e04a04c0362b00ba6600d4ac01e8f404c9480992100905a0220a402412808821007ade00f5b403637805c6d00d8be00f16c01e29806b6600f6ac01ad1803d35d0326900f4c601e98405d2d80aa5300d49600e90c03d1c80796b0132d201e58c03cb080b95b0152a601a52c01ca181592300f0de0121b403c3580886900f0ce01219403c318078610150be02e16c05c2b80a85300709e01a12c0342380384300f0726ac0bcb781181581f02b02604e9f27a1384ee17c0112e00121d001f3f003e7d00dafc01b5f4036b7003d69015ac400f5840863e806c750218ba01b154035bd006b780156d401ad6801d35005a5a01749402e9180351e80697e9ee2f801a5e4034b90179719e62e00464a408c90ced07d00d0f201a1d67483896e03100905b4040a4024129580219d84980228f27f01c004834 17 131071 7 127 11 2047 23 8388607
def cc_33_41 : Nat → List (Nat × Nat) := unpackCursorV4 0xc87b1cd7063220e28604186003 0x171b80362b00bb6a0076a40169b80352b007a3d02b2620264a404c909b103d00905a0220a402412808821007ade00f5b801e3580bc6a00d8ce02f19801e31806c5700d8aa016db802daf006b460174d601698c03d2d807a5900f4a749894403525803a430172d601658c03cad80795900f2a6026544034a58109490072860565040ac9180586f0170d602e19c02c3180785f0090ba01e16c03c2c8078570090aa01e14c0442880384f00d09601a11c01c219b002f30a04605607c0ac09808968a242c80121b001f3f003e7d00baf400f5e402ebb003d7100bacc01b59402e3680bc6500b6e4016d8802db0006b5a01769400e9c80352d00ba4a01748c0168f4094b480596100d2b204a54408c9481192100b0db4641a68883280586100905b4900a4024129820210174a944c9300451e5210380090694780929089e0089300090680228f00241651d020 13 8191 6 63 11 2047 23 8388607
def cur_33 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_33_41 (Nat.sub p 1312)) (cc_33_40 (Nat.sub p 1280)) (Nat.blt p 1312)) (cc_33_39 (Nat.sub p 1248)) (Nat.blt p 1280)) (cc_33_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_33_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_33_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_33_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_33_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_33_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_33_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_33_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_33_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_33_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_33_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_33_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_33_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_33_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_33_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_33_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_33_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_33_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_33_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_33_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_33_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_33_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_33_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_33_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_33_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_33_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_33_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_33_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_33_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_33_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_33_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_33_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_33_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_33_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_33_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_33_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_33_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_33_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_33_0 p) (Nat.blt p 32)
def f_33 : Nat → Nat × Nat := unpackForestF 0x293251a20d5692029a2096e8e02fa424f28e02ba3809e8f02ca3a4d28e023a2096688159a2eda68c368a2e0fa8805ba2016688a61a24d8289028a229668805700317e8356ea1a98683466a1690683345a0c92683149a0e0b28304900316e71c5ea069a671b6da020a671a639f20be7f13c9f20ae7c8279f60b27d1349f208e71a619ee5867196e9c658e7a0299e6986719629c65867845e9c6582770289d69c6763709d69a67186f9cadc672a709ccdc2731709ca0fa718639c618400c579c11b27016099959a6f2599991ba6e241998d166d1509ab15a6c0299aa8ce6b03e9aa0ce663449989266902399892266149998522660499981226604400314e64a619925825cc5597296e60a5f98294e6092b98248e6082f98209e5ca599725665c85b9721665d261976d825d25997215c00b5f96e9665246d948d7a5226395b1ba56a5f95a94e5692b95a48e5682f95a09e5226194858654271952dc2542699481be5206394b1ba52061002d5e5116093759a502599371ba4dc669369264d94993612400b4f9329663756e8dd5aa472619220be4882b9264c24882792208e4726091c582470608dd59a4224990e0be4382b9124c24382790e08e42248908522420488dd58a3746a902582374668fc9863f0618dcd9a372538ee9ae3ba678ee99a3b82f8ee09e372518dc546392618e6d82392598dc17e370538de19a37051002d1dfd56f7f55ae351707f559e31c548c695631a548c6562318588c6151fd5637f51bdfd4678b6d622da598b69622da558b6951fd45f8a39e22c2558a39c228a6d8a29b22a2748a2986292658a2981fd45789d9da274547f497e2436d890db22535d890932241287f496dfd2577f495a2226c87ad962125c87ad921ea7687cd8a1f25587a9d1fd2538729321c828872091fd24b7f491dfd2467f44adfd1298645da191747f448e15b6a856d9a1724c856d6a15b56856951fd02f8531521036e84e8e21036a840d9a103628408e6102318404fa1013c7f40ae0b56f82d5ae0db708369c20b56782f1520ba5882e1520b5637f40a60a23c81e9aa07a6682293207a5a81e959fd027819152060547f6dba052387f6da9fdb667f6d89fda397f68c60203c7f64da0102c7f64d2000247f61d9fe46e7f8d89fe0267f61d1fd02300296dfc1507d4959f52467de0fdf783b7de0ddf81447e01d1f80347de0cdf523d7d44a5f502b7d40a5f502700294df025d7c08d5f002f7cad11f002b7c009df09347c21d1f00237a6da9ee9587ba161e9a6e7b64a1e9a6a7a6999e9a627a6919eb1667a64a5ea0667a60a400a4b7a2991e1c6f79cdc1e727c78719de1a6e7941ade5063786999e1a4678b1bde337078b19de19297860a400a4375d1b9d745677c0bddf02775cda9dd958776161d726e7720a1d726a75c999d726275c969da15075c959d712975f1b9d7c5675e199d70290028edd356774cdadd3156752905d314674c4f9d301900256dd19367464d1cab6b72a559d024172a519ca93e72a4b5ca81a72a065cd25b72a061ca81672c96dcb15a72a050009537035b9c9454703589c0c5d703155c693e71a4d9c0b6b7029a9c52597025b9c096a702599c3018702589c2241702519c093e7020640094b6935b9bf1346f6da5be2516f6591a4c6f6eb5f1bc1346eadc5bb2696ea5f1a4c67693155b73656dcd91b713e6dc4d9b7134692dadb6134692d8da4b4b6d2091a4a626ce965a496e6ba9adaea636ba985b13706ba96dae9626ba581ae86b6ba18da49666b6905a49466ac96dab2336ae0f9ab033692511a9b686a69a1a5c6f6a29c1a5c6769e955a5b6a698955a623d6969a9a493e6920640094368c4f9a3136670dad9c26a670949a12596705b99c16a6705999f0186705899e0186705699c1566704f99c0190024ed9b1645fb5bd9997e6665f17ed676625f19756565c595971645fb1bd9616464f5f59523a64edc19397d64e5f17ec6764a5b17ec575fa9a98c56e6429918c46f6395f18f234638dc18e17c63119d8c4556325b98c2665fa9497e96f5fa5b98a1665fa5a97e9676151bd854676151758545761b179854556141ad850635fa5998315460c511830185fa5897e95a6065017e9566020617e94a5fa51d7e9465fa064009235f65817ac555f29857ab555ea9ad7aa595ea5640085f5e6da55456f5515ad780345dcdc57727055159d734545ccd65749325d20f9733585cc9617305555158d720645511bd544675c21515445f5be1b1544575ba4d95436b5b60d154363550d6d6bb765ae0d1543535509ad6a24e55098d5425b59a9d966a5459a9396713259a091542535949d9650245508cd63a5958e1555416e5899d96245455017d54057580945601415501595404657ada155d6f5575ad5d17055759d5b45456cd615b15855758d5a026556da95596b5625315596355656d561545585315613c55654d5403e5500b95401e00216d3ac6d54a92551d7c5469653ac5f5409c5500704eb15d4f2594eadb54e24b4eadb14d2594ead7d4ba7152e1c13ab5752a925495705269f1492514ead1d47b6851e9a14056f51adc140567516da14046f50119d4336050c9b14326050115d4025b50095d4124c50092d402474ea9853d47c4f4dc13e3704f40a93d0284ea96d3aa534ea92d3aa3b4ea584008574e40d9390344aadad380344aad4d3624e4da4c9360244aa94d350244aa8cd3395b4ce54d3306c4aa599322514aa1592a8464c05313013c4bc54d2f0664aa0f92a82e4aa0b52d25b4aa0b12a8254aa0792b0244aa074008534a69651446e49e9ad27a6349e9851446649a9852546449695125269450dbd242594891f1232544889c522070450d9d21251450d1520243450d111cd764731511e24c4729651ca554729511426b46c9911b25445098d19b684669a116c6f4629c116c6745ada91723d45a9a9142494508ed14c6f45319d1414900213d1283e44a0d90a36b4285a90a1664429650a06e43e0b10a06a4281990e02c4281890a0464280f90a02e4280b50b25b4280b10a02500212cfed6a420925081483fb589072493fad7504a6d4129b105274412984fea6b4049ad0126a40499d01d6e406d89012663fa944fe9513fc944ff05d3fa1a8008473f6190f1c6f3f21f0f1c673ea0f8fa8363ea0d0f1b6b3e60d0f1b633e2964f186e3d69acf5a633d6984f63703d696cf18663c6118f336a3ce8f4f326a3c60f8f182e3c60780084337d1b8df4563ba0f8ee8363ba0d0df36b3b60d0df3533ae938ec1323ae090df2533aa090df23337c5a8df1663a2964df06e39e0f0df06a37c198e602c37c188e502c37c168e425137c158e046e381158e026a384530e113c38054ce006637c0f8df02e0020ecd9c6a3764e0d9c623724e0d9c5a3669acdb266366904d99413661a800837362d80d746535c998d706a3115bcd4d6e3531f4d4a7e3521c8c456734f594c446f3435f4d0c6e342dc8d146e342dc0c446732f9f8cbe7a33adc0cbe76336d60cbe7232f5d8cc37032f1d8c445732a560c426e32517cc9457310998c8150310958c42463104a4c5d6f31759cc406a312198c40520020bcc306c2f9194be16a2f8598be06a2f8198c046c2f8194beb5e2fad48be06409b5bcbd0642e99f8bc3702e95d8bb05c2e9154ba05509b5acb90542b15b8b80742b11f4ac3722d84e8b61362b0dc0b52702b09f8b43702b09c8b30542cb5b8ac2702c69c0ac17e2c0dc0b02702b05c8ae97c2ba5c0ac07e2b01f4ac07c2b29c0ac07209b59cab57c2939d8a4d7e2a6170a4c5529f598a784e29e108a4c54292d60a4a58292154a556629215026d6328cdc0a307c285594a1166284198a106409b1bca00642775f49f0542771b89d87e2761f026c672721f09967626e1909957e2655d899d662671a89905409b17c980642359f88d67a258dc09607c2359d894b582521508d6722355e892a7024a1f08d5762351d88d16e2341b88dd662371a88f1602371988e46c236d988d06c09b15c26a6b22e09026a6322a1908a67e09a96c890642119f8880642109f886b7021a1f084276216138842542125a88402409a94c26a311f55bc7d56b2064d0803702009c08007c1f559c7dc541f6d607da581f61507d56309a5a87c57c1dd17c7aa701ea1f0774571dcd7c7907c1dcd5c785701dcd1c7706d09a598762621cb198754641cadbc7407c1cad9c7346a1ca1142695e1c6598269521bb5946e9661bd1d06f4641ba5782686f09a1b868d6f1a35ac6bb701ae9c068d671a715069b581a696068d631a21982686a1895f46247e198558660561891f06347418d1906435418cdf0630441885786206e09a19c4046f1815f0603441011ac5eb7c17a5c0404671771b05cd741729204046316f5f04045f10116c59a701665c04045715b1f05836015ad1056a4815a52040453100dbc54b69152d844036e100db04036713d1b44f469144db05116013d1945024813d1844f36e100d884035f136db84035d100d5c4bb6e12ed78403551291f04a474100d3c485781215c048364100d1c46c7c11a5104016b1171f04016310056c4015310052c4097c1025d04096c102590413601025104014309a1983e0540f81103e02c09a1883d3700d19d83457e0eedc0345760e91983a05e0d115038d640e31d03407e0d35f034c6c0d3190363540d2df0354600d2d103407609a17c3302c09a168320640a79f829e7a0c11f03007c0a79d82ec540bad6029e720a75e82cb700b29c029d760a65d82a5680aad102a5600a61d8268570a25042685609a1282684609a0b80082304f5bc2517e04f59c23d6508eda413c6f0895f42237104f19c13c570804f82013604edac13b6304ed2c13a6a0695b81d1640691bc1c57c06919c1a45506a5b81a16604e9481925904e5b816c5705a9841737005a96c1396604e5581524104e5181393e04e0c80081f0055bc015670475940146f0435f40146700515c0e83e03a0d80136b004d8c012320044f80c2300044c80b2590041b80106a01c9840937001c96c0712201e480070220041980582c016070010620120b00105a0041580104a0041180103e0061980103200204c0003f 11 11
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 fullMask g_33 ep_33 1319 bds_33 (dagTraceF fullMask rootStock 10 f_33) (cur_33 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_22 : treeBlockF 704 736 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_23 : treeBlockF 736 768 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_24 : treeBlockF 768 800 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_25 : treeBlockF 800 832 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_26 : treeBlockF 832 864 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_27 : treeBlockF 864 896 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_28 : treeBlockF 896 928 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_29 : treeBlockF 928 960 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_30 : treeBlockF 960 992 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_31 : treeBlockF 992 1024 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_32 : treeBlockF 1024 1056 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_33 : treeBlockF 1056 1088 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_34 : treeBlockF 1088 1120 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_35 : treeBlockF 1120 1152 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_36 : treeBlockF 1152 1184 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_37 : treeBlockF 1184 1216 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_38 : treeBlockF 1216 1248 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_39 : treeBlockF 1248 1280 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_40 : treeBlockF 1280 1312 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_41 : treeBlockF 1312 1319 (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) = true := by decide +kernel
theorem nj_33_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_33_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_33_1 h1 h2)
theorem nj_33_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_1 (fun _ h1 h2 => treeBlockF_at nb_33_2 h1 h2)
theorem nj_33_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_2 (fun _ h1 h2 => treeBlockF_at nb_33_3 h1 h2)
theorem nj_33_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_3 (fun _ h1 h2 => treeBlockF_at nb_33_4 h1 h2)
theorem nj_33_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_4 (fun _ h1 h2 => treeBlockF_at nb_33_5 h1 h2)
theorem nj_33_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_5 (fun _ h1 h2 => treeBlockF_at nb_33_6 h1 h2)
theorem nj_33_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_6 (fun _ h1 h2 => treeBlockF_at nb_33_7 h1 h2)
theorem nj_33_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_7 (fun _ h1 h2 => treeBlockF_at nb_33_8 h1 h2)
theorem nj_33_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_8 (fun _ h1 h2 => treeBlockF_at nb_33_9 h1 h2)
theorem nj_33_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_9 (fun _ h1 h2 => treeBlockF_at nb_33_10 h1 h2)
theorem nj_33_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_10 (fun _ h1 h2 => treeBlockF_at nb_33_11 h1 h2)
theorem nj_33_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_11 (fun _ h1 h2 => treeBlockF_at nb_33_12 h1 h2)
theorem nj_33_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_12 (fun _ h1 h2 => treeBlockF_at nb_33_13 h1 h2)
theorem nj_33_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_13 (fun _ h1 h2 => treeBlockF_at nb_33_14 h1 h2)
theorem nj_33_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_14 (fun _ h1 h2 => treeBlockF_at nb_33_15 h1 h2)
theorem nj_33_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_15 (fun _ h1 h2 => treeBlockF_at nb_33_16 h1 h2)
theorem nj_33_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_16 (fun _ h1 h2 => treeBlockF_at nb_33_17 h1 h2)
theorem nj_33_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_17 (fun _ h1 h2 => treeBlockF_at nb_33_18 h1 h2)
theorem nj_33_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_18 (fun _ h1 h2 => treeBlockF_at nb_33_19 h1 h2)
theorem nj_33_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_19 (fun _ h1 h2 => treeBlockF_at nb_33_20 h1 h2)
theorem nj_33_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_20 (fun _ h1 h2 => treeBlockF_at nb_33_21 h1 h2)
theorem nj_33_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_21 (fun _ h1 h2 => treeBlockF_at nb_33_22 h1 h2)
theorem nj_33_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_22 (fun _ h1 h2 => treeBlockF_at nb_33_23 h1 h2)
theorem nj_33_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_23 (fun _ h1 h2 => treeBlockF_at nb_33_24 h1 h2)
theorem nj_33_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_24 (fun _ h1 h2 => treeBlockF_at nb_33_25 h1 h2)
theorem nj_33_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_25 (fun _ h1 h2 => treeBlockF_at nb_33_26 h1 h2)
theorem nj_33_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_26 (fun _ h1 h2 => treeBlockF_at nb_33_27 h1 h2)
theorem nj_33_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_27 (fun _ h1 h2 => treeBlockF_at nb_33_28 h1 h2)
theorem nj_33_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_28 (fun _ h1 h2 => treeBlockF_at nb_33_29 h1 h2)
theorem nj_33_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_29 (fun _ h1 h2 => treeBlockF_at nb_33_30 h1 h2)
theorem nj_33_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_30 (fun _ h1 h2 => treeBlockF_at nb_33_31 h1 h2)
theorem nj_33_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_31 (fun _ h1 h2 => treeBlockF_at nb_33_32 h1 h2)
theorem nj_33_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_32 (fun _ h1 h2 => treeBlockF_at nb_33_33 h1 h2)
theorem nj_33_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_33 (fun _ h1 h2 => treeBlockF_at nb_33_34 h1 h2)
theorem nj_33_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_34 (fun _ h1 h2 => treeBlockF_at nb_33_35 h1 h2)
theorem nj_33_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_35 (fun _ h1 h2 => treeBlockF_at nb_33_36 h1 h2)
theorem nj_33_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_36 (fun _ h1 h2 => treeBlockF_at nb_33_37 h1 h2)
theorem nj_33_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_37 (fun _ h1 h2 => treeBlockF_at nb_33_38 h1 h2)
theorem nj_33_39 : ∀ i, 0 ≤ i → i < 1280 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_38 (fun _ h1 h2 => treeBlockF_at nb_33_39 h1 h2)
theorem nj_33_40 : ∀ i, 0 ≤ i → i < 1312 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_39 (fun _ h1 h2 => treeBlockF_at nb_33_40 h1 h2)
theorem nj_33_41 : ∀ i, 0 ≤ i → i < 1319 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := block_join nj_33_40 (fun _ h1 h2 => treeBlockF_at nb_33_41 h1 h2)
theorem nc_33 : ∀ i, 0 ≤ i → i < 1319 → (dagCheckNodeV4 fullMask g_33 ep_33 bds_33 1319 (dagTraceF fullMask rootStock 10 f_33) cur_33) i = true := nj_33_41
theorem lb_33 : LowerBin fullMask rootStock g_33 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def wg : List Gate := [⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [1, 4]⟩, ⟨GateOp.and, [2, 1]⟩, ⟨GateOp.and, [5, 4]⟩, ⟨GateOp.or, [3, 9]⟩, ⟨GateOp.and, [5, 3]⟩, ⟨GateOp.or, [6, 5]⟩, ⟨GateOp.or, [11, 7]⟩, ⟨GateOp.and, [10, 8]⟩, ⟨GateOp.and, [0, 12]⟩, ⟨GateOp.and, [15, 13]⟩, ⟨GateOp.or, [14, 16]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (3941264008 * 2 ^ 32 + 3936405632) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (3941264008 * 2 ^ 32 + 3936405632)) (12 - 1) := by
  rw [show canon fullMask (3941264008 * 2 ^ 32 + 3936405632) = g_33 by decide]
  exact lb_33

end PEqualNP.Outside.L_meta_87925

theorem PEqualNP.Outside.L_meta_87925 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941264008 * 2 ^ 32 + 3936405632) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941264008 * 2 ^ 32 + 3936405632) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_87925.table2_from_lowerBin (3941264008 * 2 ^ 32 + 3936405632) 12 PEqualNP.Outside.L_meta_87925.root_lb PEqualNP.Outside.L_meta_87925.wg 17 rfl PEqualNP.Outside.L_meta_87925.wfits PEqualNP.Outside.L_meta_87925.weval
