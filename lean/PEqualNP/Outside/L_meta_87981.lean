import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_87981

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

def m_0 : Nat := 0x2222222200000000
def s_0 : List Nat := [0x202020200000000, 0x22002200000000, 0x222200000000]
def g_0 : Nat := 0x2022200000000
def ep_0 : Nat := 0x220000000000002002000000000000202000000000000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x2222222200000000 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x2222222200000000 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_1 : Nat := 0x4444444400000000
def s_1 : List Nat := [0x404040400000000, 0x44004400000000, 0x444400000000]
def g_1 : Nat := 0x4044400000000
def ep_1 : Nat := 0x440000000000004004000000000000404000000000000000000000000000000000000000000
theorem epk_1 : ep_1 = edgePack 0x4444444400000000 g_1 := by decide +kernel
def bds_1 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_1 : KnownBin bds_1 := by intro b hb; simp [bds_1] at hb
theorem sub_1 : ∀ b ∈ bds_1, 0x4444444400000000 &&& b.1 = b.1 := by intro b hb; simp [bds_1] at hb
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

def m_2 : Nat := 0xf000f0
def s_2 : List Nat := [0x500050, 0x300030, 0xf0]
def g_2 : Nat := 0x100070
def ep_2 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040
theorem epk_2 : ep_2 = edgePack 0xf000f0 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xf000f0 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_5 : Nat := 0xaaaa00000000
def s_5 : List Nat := [0x222200000000, 0xa0a00000000, 0xaa00000000]
def g_5 : Nat := 0x22a00000000
def ep_5 : Nat := 0x2800000000000002080000000000000220000000000000000000000000
theorem epk_5 : ep_5 = edgePack 0xaaaa00000000 g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xaaaa00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_6 : Nat := 0xcccc
def s_6 : List Nat := [0x4444, 0xc0c, 0xcc]
def g_6 : Nat := 0x44c
def ep_6 : Nat := 0x48000000000000040800000000000000000000000000000440
theorem epk_6 : ep_6 = edgePack 0xcccc g_6 := by decide +kernel
def bds_6 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_6 : KnownBin bds_6 := by intro b hb; simp [bds_6] at hb
theorem sub_6 : ∀ b ∈ bds_6, 0xcccc &&& b.1 = b.1 := by intro b hb; simp [bds_6] at hb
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

def m_7 : Nat := 0xcccc00000000
def s_7 : List Nat := [0x444400000000, 0xc0c00000000, 0xcc00000000]
def g_7 : Nat := 0x44c00000000
def ep_7 : Nat := 0x4800000000000004080000000000000000000000000000044000000000
theorem epk_7 : ep_7 = edgePack 0xcccc00000000 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xcccc00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_8 : Nat := 0xf0f000000000
def s_8 : List Nat := [0x505000000000, 0x303000000000, 0xf000000000]
def g_8 : Nat := 0x107000000000
def ep_8 : Nat := 0x6000000000000000000000000000001020000000000000104000000000
theorem epk_8 : ep_8 = edgePack 0xf0f000000000 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xf0f000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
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

def m_9 : Nat := 0xff0000000000
def s_9 : List Nat := [0x550000000000, 0x330000000000, 0xf0000000000]
def g_9 : Nat := 0x170000000000
def ep_9 : Nat := 0x6000000000000001200000000000000140000000000
theorem epk_9 : ep_9 = edgePack 0xff0000000000 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0xff0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_9] at hb
def cur_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x9 0x7 2 3 1 1 3 7 4 15
def f_9 : Nat → Nat × Nat := unpackForestF 0x7 1 3
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 1 bds_9 (dagTraceF m_9 s_9 3 f_9) (cur_9 0) s_9 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9 : treeBlockF 0 1 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1 (dagTraceF m_9 s_9 3 f_9) cur_9) = true := by decide +kernel
theorem nc_9 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 1 (dagTraceF m_9 s_9 3 f_9) cur_9) i = true := fun _ h1 h2 => treeBlockF_at nb_9 h1 h2
theorem lb_9 : LowerBin m_9 s_9 g_9 4 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0x2222222222222222
def s_10 : List Nat := [0x202020202020202, 0x22002200220022, 0x222200002222, 0x22222222]
def g_10 : Nat := 0x2022200022222
def ep_10 : Nat := 0x200000000220000022200002002000020000000202000002000000000000000000000000000000000000
theorem epk_10 : ep_10 = edgePack 0x2222222222222222 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_10 : ∀ b ∈ bds_10, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := fun _ => []
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0x4444444444444444
def s_11 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_11 : Nat := 0x4044404040444
def ep_11 : Nat := 0x400000000000440000000400004004000000040000404000404040000000000000000000000000000000000
theorem epk_11 : ep_11 = edgePack 0x4444444444444444 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_11 : ∀ b ∈ bds_11, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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

def m_13 : Nat := 0xaaaa0000aaaa
def s_13 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_13 : Nat := 0x22a0000222a
def ep_13 : Nat := 0x200000000000000000000000002800000008000002080000000800000220000022200000000000000000
theorem epk_13 : ep_13 = edgePack 0xaaaa0000aaaa g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_13 : ∀ b ∈ bds_13, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := fun _ => []
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xf0f00000f0f0
def s_14 : List Nat := [0x505000005050, 0x303000003030, 0xf0000000f0, 0xf0f0]
def g_14 : Nat := 0x107000003070
def ep_14 : Nat := 0x200000000000000000000000006000000040000000000000000000001020000030200000104000000040
theorem epk_14 : ep_14 = edgePack 0xf0f00000f0f0 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_14 : ∀ b ∈ bds_14, 0xf0f00000f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := fun _ => []
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xff000000ff00
def s_15 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_15 : Nat := 0x170000003700
def ep_15 : Nat := 0x200000000000000000000000000000000000000006000000040000001200000032000000140000000400
theorem epk_15 : ep_15 = edgePack 0xff000000ff00 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 4, g_9)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_9
theorem sub_15 : ∀ b ∈ bds_15, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := fun _ => []
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0x5555555500000000
def s_16 : List Nat := [0x1111111100000000, 0x505050500000000, 0x55005500000000, 0x555500000000]
def g_16 : Nat := 0x1115155500000000
def ep_16 : Nat := 0x440000000000004004000000000000404000000000011101000000000000000000000000000
theorem epk_16 : ep_16 = edgePack 0x5555555500000000 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_16 : ∀ b ∈ bds_16, 0x5555555500000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := fun _ => []
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xaaaaaaaa00000000
def s_17 : List Nat := [0x2222222200000000, 0xa0a0a0a00000000, 0xaa00aa00000000, 0xaaaa00000000]
def g_17 : Nat := 0xa022a00000000
def ep_17 : Nat := 0x22000000000000a002800000000000a02080000000000000220000000000000000000000000
theorem epk_17 : ep_17 = edgePack 0xaaaaaaaa00000000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_5, s_5, 4, g_5)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_5
theorem sub_17 : ∀ b ∈ bds_17, 0xaaaaaaaa00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := fun _ => []
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xcccccccc
def s_18 : List Nat := [0x44444444, 0xc0c0c0c, 0xcc00cc, 0xcccc]
def g_18 : Nat := 0x40c044c
def ep_18 : Nat := 0x40000000000008004800000000040c040800000000000000000000000004000440
theorem epk_18 : ep_18 = edgePack 0xcccccccc g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_18 : ∀ b ∈ bds_18, 0xcccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := fun _ => []
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0x3333333300000000
def s_19 : List Nat := [0x1111111100000000, 0x303030300000000, 0x33003300000000, 0x333300000000]
def g_19 : Nat := 0x1113133300000000
def ep_19 : Nat := 0x220000000000002002000000000000202000000000000000000000000001110100000000000
theorem epk_19 : ep_19 = edgePack 0x3333333300000000 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_19 : ∀ b ∈ bds_19, 0x3333333300000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def g_20 : Nat := 0xc044c00000000
def ep_20 : Nat := 0x44000000000000c004800000000000c04080000000000000000000000000000044000000000
theorem epk_20 : ep_20 = edgePack 0xcccccccc00000000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1), (m_7, s_7, 4, g_7)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_1
  · exact lb_7
theorem sub_20 : ∀ b ∈ bds_20, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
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
def g_21 : Nat := 0x10103070
def ep_21 : Nat := 0x20600000000000000040000000000000000000000000101030200000000010100040
theorem epk_21 : ep_21 = edgePack 0xf0f0f0f0 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_21 : ∀ b ∈ bds_21, 0xf0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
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
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_22 : ∀ b ∈ bds_22, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := fun _ => []
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xf0f0f0f000000000
def s_23 : List Nat := [0x5050505000000000, 0x3030303000000000, 0xf000f000000000, 0xf0f000000000]
def g_23 : Nat := 0x1010107000000000
def ep_23 : Nat := 0x60000000000000006000000000000000000000000010101020000000001010104000000000
theorem epk_23 : ep_23 = edgePack 0xf0f0f0f000000000 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3), (m_8, s_8, 4, g_8)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_3
  · exact lb_8
theorem sub_23 : ∀ b ∈ bds_23, 0xf0f0f0f000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := fun _ => []
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xff00ff
def s_24 : List Nat := [0x550055, 0x330033, 0xf000f, 0xff]
def g_24 : Nat := 0x1f007f
def ep_24 : Nat := 0x60000000000000000000000000000e000800000000001000200000000000100040
theorem epk_24 : ep_24 = edgePack 0xff00ff g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_24 : ∀ b ∈ bds_24, 0xff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := fun _ => []
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 4 f_24) (cur_24 0) s_24 4 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 4 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xff00ff00000000
def s_25 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_25 : Nat := 0x1f007f00000000
def ep_25 : Nat := 0x60000000000000000000000000000e00080000000000100020000000000010004000000000
theorem epk_25 : ep_25 = edgePack 0xff00ff00000000 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_25 : ∀ b ∈ bds_25, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := fun _ => []
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 4 f_25) (cur_25 0) s_25 4 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 4 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xff00ff0000000000
def s_26 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_26 : Nat := 0x1100170000000000
def ep_26 : Nat := 0x600000000000000000000000000000006000000000011001200000000001100140000000000
theorem epk_26 : ep_26 = edgePack 0xff00ff0000000000 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4), (m_9, s_9, 4, g_9)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_4
  · exact lb_9
theorem sub_26 : ∀ b ∈ bds_26, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := fun _ => []
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 4 f_26) (cur_26 0) s_26 4 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 4 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xffff
def s_27 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_27 : Nat := 0x377f
def ep_27 : Nat := 0x48000000000000040800000000000032200000000000000440
theorem epk_27 : ep_27 = edgePack 0xffff g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_27 : ∀ b ∈ bds_27, 0xffff &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := fun _ => []
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 4 f_27) (cur_27 0) s_27 4 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 4 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xffff00000000
def s_28 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_28 : Nat := 0x177f00000000
def ep_28 : Nat := 0x6800000000000006080000000000001220000000000000144000000000
theorem epk_28 : ep_28 = edgePack 0xffff00000000 g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5), (m_7, s_7, 4, g_7), (m_8, s_8, 4, g_8), (m_9, s_9, 4, g_9)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_5
  · exact lb_7
  · exact lb_8
  · exact lb_9
theorem sub_28 : ∀ b ∈ bds_28, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_28_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x943282054007c4f81e130c600c0178ad25a0ac9582a13d8780f01d13a0740e09a2304600b89702c22b00c801 0x3e4d236950b4681233c519d07a1c39201a870c5104a30150e2020090388028140fa736935448ad23564a696515826a1c390e151e0983834201654a60710100681c300c0a204d16694a3464d23078f9227a4135449287128f08c1c290e0d04058c4984b480e200a0d038601824141a06090d4945a46291d108d8728c31360e9707128408c1c3a081b07066846f21377093870ed706e1c2b38138706c102e000f 11 2047 4 15 10 1023 17 131071
def cc_28_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0601d4e068b407430180480200 0xa8a6c2516626b0125a42687125408a1c41681aa6095f2493a4d8522cc8d5e24d284d0e24961143882c0351c0ac41303880f934 9 511 4 15 10 1023 17 131071
def cur_28 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_28_1 (Nat.sub p 32)) (cc_28_0 p) (Nat.blt p 32)
def f_28 : Nat → Nat × Nat := unpackForestF 0xa54da44d0637964d9635944d0537774a884c774676467d347546743d0527624d6235614d613504373f4a554c3f463e463d3d3d2541343c4604270a4a324c0a460a3a27480a3609460936143408460c2408360417000f 6 10
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 43 bds_28 (dagTraceF m_28 s_28 6 f_28) (cur_28 0) s_28 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_0 : treeBlockF 0 32 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 43 (dagTraceF m_28 s_28 6 f_28) cur_28) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_28_1 : treeBlockF 32 43 (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 43 (dagTraceF m_28 s_28 6 f_28) cur_28) = true := by decide +kernel
theorem nj_28_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 43 (dagTraceF m_28 s_28 6 f_28) cur_28) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_28_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_28_1 h1 h2)
theorem nc_28 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_28 g_28 ep_28 bds_28 43 (dagTraceF m_28 s_28 6 f_28) cur_28) i = true := nj_28_1
theorem lb_28 : LowerBin m_28 s_28 g_28 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0x5555555555555555
def s_29 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_29 : Nat := 0x1115155515151555
def ep_29 : Nat := 0x400000000000440000000400004004000000040000404000404040011101000101010000000000000000000
theorem epk_29 : ep_29 = edgePack 0x5555555555555555 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 5, g_11), (m_16, s_16, 5, g_16), (m_1, s_1, 4, g_1)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_11
  · exact lb_16
  · exact lb_1
theorem sub_29 : ∀ b ∈ bds_29, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := fun _ => []
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 5 f_29) (cur_29 0) s_29 5 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 5 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xaaaaaaaaaaaaaaaa
def s_30 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_30 : Nat := 0xa022a000a222a
def ep_30 : Nat := 0x20000000022000002220000a0028000a0008000a0208000a000800000220000022200000000000000000
theorem epk_30 : ep_30 = edgePack 0xaaaaaaaaaaaaaaaa g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_13, s_13, 5, g_13), (m_17, s_17, 5, g_17)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_10
  · exact lb_13
  · exact lb_17
theorem sub_30 : ∀ b ∈ bds_30, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := fun _ => []
def f_30 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 0 bds_30 (dagTraceF m_30 s_30 5 f_30) (cur_30 0) s_30 5 = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_30 g_30 ep_30 bds_30 0 (dagTraceF m_30 s_30 5 f_30) cur_30 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_30 : LowerBin m_30 s_30 g_30 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0x3333333333333333
def s_31 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_31 : Nat := 0x1113133311133333
def ep_31 : Nat := 0x200000000220000022200002002000020000000202000002000000000000000000001110100011100000
theorem epk_31 : ep_31 = edgePack 0x3333333333333333 g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_19, s_19, 5, g_19), (m_0, s_0, 4, g_0)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_10
  · exact lb_19
  · exact lb_0
theorem sub_31 : ∀ b ∈ bds_31, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := fun _ => []
def f_31 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 0 bds_31 (dagTraceF m_31 s_31 5 f_31) (cur_31 0) s_31 5 = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_31 g_31 ep_31 bds_31 0 (dagTraceF m_31 s_31 5 f_31) cur_31 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_31 : LowerBin m_31 s_31 g_31 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xcccccccccccccccc
def s_32 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_32 : Nat := 0xc044c040c044c
def ep_32 : Nat := 0x40000000000044000000040000c004800080048000c0408040c040800000000000000000000044004000440
theorem epk_32 : ep_32 = edgePack 0xcccccccccccccccc g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_11, s_11, 5, g_11), (m_18, s_18, 5, g_18), (m_6, s_6, 4, g_6), (m_20, s_20, 5, g_20)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_11
  · exact lb_18
  · exact lb_6
  · exact lb_20
theorem sub_32 : ∀ b ∈ bds_32, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x38e9d1a29d0a0ec701 0x38303828645051403840325c21283828823f723b423712333832382a001f 7 127 3 7 11 2047 16 65535
def f_32 : Nat → Nat × Nat := unpackForestF 0xa3f28eec50a500a37497112828cc01f 3 11
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 9 bds_32 (dagTraceF m_32 s_32 6 f_32) (cur_32 0) s_32 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32 : treeBlockF 0 9 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 9 (dagTraceF m_32 s_32 6 f_32) cur_32) = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 9 (dagTraceF m_32 s_32 6 f_32) cur_32) i = true := fun _ h1 h2 => treeBlockF_at nb_32 h1 h2
theorem lb_32 : LowerBin m_32 s_32 g_32 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0xf0f0f0f0f0f0f0f
def s_33 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_33 : Nat := 0x10f070f050f070f
def ep_33 : Nat := 0x40000000000060000000200000e0008000a0008000000000000000001000200000002000100040005000400
theorem epk_33 : ep_33 = edgePack 0xf0f0f0f0f0f0f0f g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_22, s_22, 5, g_22), (m_4, s_4, 4, g_4)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_12
  · exact lb_22
  · exact lb_4
theorem sub_33 : ∀ b ∈ bds_33, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_33 : Nat → List (Nat × Nat) := fun _ => []
def f_33 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 0 bds_33 (dagTraceF m_33 s_33 5 f_33) (cur_33 0) s_33 5 = true := by decide +kernel
theorem nc_33 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_33 g_33 ep_33 bds_33 0 (dagTraceF m_33 s_33 5 f_33) cur_33 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_33 : LowerBin m_33 s_33 g_33 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0xf0f0f0f0f0f0f0f0
def s_34 : List Nat := [0x5050505050505050, 0x3030303030303030, 0xf000f000f000f0, 0xf0f00000f0f0, 0xf0f0f0f0]
def g_34 : Nat := 0x1010107010103070
def ep_34 : Nat := 0x200000000060000020600000006000000040000000000000000010101020101030201010104010100040
theorem epk_34 : ep_34 = edgePack 0xf0f0f0f0f0f0f0f0 g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 5, g_14), (m_21, s_21, 5, g_21), (m_2, s_2, 4, g_2), (m_23, s_23, 5, g_23)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_14
  · exact lb_21
  · exact lb_2
  · exact lb_23
theorem sub_34 : ∀ b ∈ bds_34, 0xf0f0f0f0f0f0f0f0 &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x38e9d1a29d0a0ec701 0x7120e18325052a07140d1c113838710d3dda5a34716867128e19001f 7 127 3 7 10 1023 15 32767
def f_34 : Nat → Nat × Nat := unpackForestF 0x74f3a5d942aa074751c24e0e8601f 3 10
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 9 bds_34 (dagTraceF m_34 s_34 6 f_34) (cur_34 0) s_34 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34 : treeBlockF 0 9 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 9 (dagTraceF m_34 s_34 6 f_34) cur_34) = true := by decide +kernel
theorem nc_34 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 9 (dagTraceF m_34 s_34 6 f_34) cur_34) i = true := fun _ h1 h2 => treeBlockF_at nb_34 h1 h2
theorem lb_34 : LowerBin m_34 s_34 g_34 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0xff00ff00ff00ff00
def s_35 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_35 : Nat := 0x1100170015003700
def ep_35 : Nat := 0x400200000000600000022000000000000000000000006000400040011001200100032001100140015000400
theorem epk_35 : ep_35 = edgePack 0xff00ff00ff00ff00 g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_15, s_15, 5, g_15), (m_26, s_26, 5, g_26), (m_9, s_9, 4, g_9), (m_4, s_4, 4, g_4)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl
  · exact lb_12
  · exact lb_15
  · exact lb_26
  · exact lb_9
  · exact lb_4
theorem sub_35 : ∀ b ∈ bds_35, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_35_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa80a80a428cc8c08c088288070c7007007006c26c06c06636414cc4c04c04c04c04c046346042242040140028c033001 0x1d1500805c0c34d1e3491c3450f34104a4904a41039490394117056170460e03e0381e19238040341a35d14359073551835104a5904a5103959039511705e1704e030360482e132500805c112381013804034082441535e1435a123560f35204a3904a3103939039310e05e02046020360482e0a250091500805c0613804034043500c45e0b45a074560545204a4904a410394903941030560204e0203e0381edf34fd634bbb3479a3439224b882437c23b6b2336514b5d1434e13b3c1331f1231b04f160470d03f010370482f0381f0001f 12 4095 5 31 11 2047 20 1048575
def cc_35_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd41a0657c62883085f13e07c0f05e03a1740e81d0343680d0190b20602c0180300546a81502a0540a8112011 0x3e0249a8bd3114a51293d24a704652457a40ad44156802a4fc4f930993d12d0705a0e0741c0ab4154480288c051100a2b14442028d8051a1203214c62288c0051680a2b130522b8a0551380a24242464748852908993b35274694e4969c1213715e6a2b4cc55978a92e14e58294a851930a10381d07034940581c0aa0014 11 2047 5 31 11 2047 19 524287
def cc_35_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0513a20440804f85f03e0706e01c03616c0d05a030222040080100184300600c0180300318600c018001800 0x2f8a54b132c24b52890b20a75314ac628d0050b109f2f132c225a0e0741c0d600160702b7805210925002484291604f2309657014a8028f80b280a53e132b88bd6d14ad12d3d242b22bd5856aa8ab53152a427cb04c9e8968381d07035440581c0acf0148c2492c0923928461508a0b90c4f2109641014 11 2047 5 31 11 2047 19 524287
def cc_35_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4390b36a2a82a0a4690a0680a028094e41902318c2308493e4c13040d004003d0c0210801100400 0x4335a716850697a012d3fa567e4a4e28f4e898be9292c242090f412168242577468dc091e4123ba5075478e84a1cc12368246d278dc909b51d3db5271694f4979e12d3b256724a4e28f5c094931210485a090a9bc13024256c048d48e1089c34834614a4b4928e5193414e56294ce51920a13313e35264c24b40e1681c1d0382a8c5017c0a2f82c 10 1023 4 15 10 1023 19 524287
def cc_35_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c09449409405fb5e05e05c15c05c05a15623703603603603603603033002e12e010f1000c20c00c0063060060003000 0xa1128a01249f0289e024b345db145ab8456b5455b435eb335db234eb134d9825990251b023aaf239ae238ad236722315b1494c141aa13aa9139a8138a5136401310f03da203a9d0369c0359b034752388b13c8b2428723a99459984518a3528634a9724e8024a96246782428a23d95129351210482d0482a940260482593024772408e1408d04c8b03491459904518a35a7b3428f24e7e24a8c246722428a23d3b131891292f1210483d0482d0482575234870247524885148840447723c8212881024 12 4095 5 31 11 2047 20 1048575
def cc_35_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc1b8322b776c0d8191320640b89702e05c0b81322604c0714e01c0288500a0140280294500a000a00000000 0x4a5cbe2500395cbd1500805cd445eb245dd535eb435dd534ed4349b8342b5341d325e80259d2252d1251cf250cc15e56159c9152c8151c6150c105ec005dbf05c07055bc052ba35cb9150b735cb6250ac138a7134a4038a10347523cab128a612404828a0024ac238ab234a30389f0344223ca7128a6124038289e024a423804a34a31380393404034 11 2047 5 31 11 2047 20 1048575
def cc_35_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xd83a8721de3bc1782e0dc07a0e85c0ae548a90120202400800b29602c0314600c01042004008010001000000 0xba344b735477250461500805c752384213804034d9014de45edd45dd4455b1452dc356d4355db34eb134d9925991251da23978231d8139481311403dd7035c7150d02507745cce15ccb150c505c04850d045ccd15cca150c405cbe050d0349b63414645cce15ccd150c305c03850c735ccb25cca250c205cbd050c734eb9342c515cc4150c305cc2050 11 2047 5 31 11 2047 20 1048575
def cc_35_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x2208060080010 0xe3024db45eb345dde35add359d5356b3351d5346dc345e22497e241e1149531415c1394d1310c04de0045 10 1023 5 31 11 2047 20 1048575
def cur_35 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_35_7 (Nat.sub p 224)) (cc_35_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_35_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_35_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_35_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_35_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_35_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_35_0 p) (Nat.blt p 32)
def f_35 : Nat → Nat × Nat := unpackForestF 0xe3049c092780a4f00450169faf17b5e2eebb56d769dae8e7640a6b939d706a02d2ef1a75e349bc4bd7894af128e8349bc4a19a57334a85e15eca4b994942f0a95e151c769d7854308ae61150c20b984142f02f5e05dbc0b97a942f4a85e0520168f72d72e4a84dc56b66b96c9426e2acdb5e9b6bb36d3a6da6cda3a9b473368e26d1b55a38ab469364ea6c9ccd938a62514c4926c9b51a38a3271360ea78944f1249e0513c0926c1b4d8359b06802d0e4e2cc9c519349d2691a4c94c9826930480292e262cc4c518949d1a502342644a468b069128f6249480a4387048fad6a10a4420447d4bd024a204123ea5a7d4acfa949f49480a3b6c6a4d8979e4123625a774a0d8959cd1e3992873048d8949b11eb61296c04cda909b51d3602401466d28e1a41a3314e6628ccc4f804a5af14e5e28cbc4f97896af0165f294bc05004a1a7c5e4f8a49e9693caf2b93c570289e5693cab2a0144f2a49e4f93c0b2814a4f028024ecf62f1ec524b0487a948f4af1e95a454a08a541142e1e95641278824b1040a1e9523d27c7c090f49680933206a440d28812d10242202bc6c05080ad1a240202ac60530c0a218014202a440538b40a1014a2b260405189cae139542702840508800b10a4221474425288499100140124638d2474a80e3450109e2ed74651c0bb511709c0211c39af0735a134a01cd58411c081380e6a41c178041f8145e028b41094020a80405c028ac0c4e00a2902350020ac040f8041b8001f 8 11
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 228 bds_35 (dagTraceF m_35 s_35 7 f_35) (cur_35 0) s_35 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_0 : treeBlockF 0 32 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 228 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_1 : treeBlockF 32 64 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 228 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_2 : treeBlockF 64 96 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 228 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_3 : treeBlockF 96 128 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 228 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_4 : treeBlockF 128 160 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 228 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_5 : treeBlockF 160 192 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 228 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_6 : treeBlockF 192 224 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 228 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_7 : treeBlockF 224 228 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 228 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
theorem nj_35_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 228 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_35_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_35_1 h1 h2)
theorem nj_35_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 228 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_1 (fun _ h1 h2 => treeBlockF_at nb_35_2 h1 h2)
theorem nj_35_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 228 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_2 (fun _ h1 h2 => treeBlockF_at nb_35_3 h1 h2)
theorem nj_35_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 228 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_3 (fun _ h1 h2 => treeBlockF_at nb_35_4 h1 h2)
theorem nj_35_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 228 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_4 (fun _ h1 h2 => treeBlockF_at nb_35_5 h1 h2)
theorem nj_35_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 228 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_5 (fun _ h1 h2 => treeBlockF_at nb_35_6 h1 h2)
theorem nj_35_7 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 228 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_6 (fun _ h1 h2 => treeBlockF_at nb_35_7 h1 h2)
theorem nc_35 : ∀ i, 0 ≤ i → i < 228 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 228 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := nj_35_7
theorem lb_35 : LowerBin m_35 s_35 g_35 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def m_36 : Nat := 0xffff0000ffff
def s_36 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_36 : Nat := 0x177f0000377f
def ep_36 : Nat := 0x200000000000000000000000006800000048000006080000040800001220000032200000144000000440
theorem epk_36 : ep_36 = edgePack 0xffff0000ffff g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_28, s_28, 7, g_28), (m_14, s_14, 5, g_14), (m_15, s_15, 5, g_15)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_28
  · exact lb_14
  · exact lb_15
theorem sub_36 : ∀ b ∈ bds_36, 0xffff0000ffff &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_36 : Nat → List (Nat × Nat) := fun _ => []
def f_36 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 m_36 g_36 ep_36 0 bds_36 (dagTraceF m_36 s_36 7 f_36) (cur_36 0) s_36 7 = true := by decide +kernel
theorem nc_36 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_36 g_36 ep_36 bds_36 0 (dagTraceF m_36 s_36 7 f_36) cur_36 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_36 : LowerBin m_36 s_36 g_36 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def m_37 : Nat := 0xffffffff
def s_37 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_37 : Nat := 0x151f377f
def ep_37 : Nat := 0x226000000000000a004800000000040e040800000000101032200000000015100440
theorem epk_37 : ep_37 = edgePack 0xffffffff g_37 := by decide +kernel
def bds_37 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 5, g_18), (m_24, s_24, 5, g_24), (m_21, s_21, 5, g_21), (m_27, s_27, 5, g_27), (m_2, s_2, 4, g_2), (m_6, s_6, 4, g_6)]
theorem kn_37 : KnownBin bds_37 := by
  intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_18
  · exact lb_24
  · exact lb_21
  · exact lb_27
  · exact lb_2
  · exact lb_6
theorem sub_37 : ∀ b ∈ bds_37, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_37 : ∀ b ∈ bds_37, canon b.1 g_37 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_37, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_37_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xc80c42c40c40accac0ac085484082182082066e6606606416406216206204ac48148046146046046046042228d033001 0x3c0601c1442968f95e3a568e15636548253a094d81c2d070742c19070542c11075781d5d0755499520b5281d46224e81d36074b84122071581c550b1282c461a0e8c836300b8302207078981d2c4c01d5d265681d56075541c5e071742c4a0b118583a2a0d8a02e040881c1e2607481481c0b0895a075581d351e178685a1815858520b1282c46070d4242e090881c24075202044060d04a5a105681d56074b4385e0c1682856041482c4a0b118243a090d81c2d92d3e13477c93dba47548dd394b4450cd13b094ac1c4f2e12c1c472410c2c3b070dc502b0709c1c1f0204c001f 12 4095 5 31 10 1023 18 262143
def cc_37_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x89710218c2184100a0032e640c81903205e6bc1782c3580ac5582a137e6c0d80ed1c0308600c005408010002 0xd8d3601a2bc2567848c1252424a0849290709afc1241c228b041742a0e8971d1272c2367a6bac8d55e12f3c24e5646c1257824acbb152092a2e45401c2e8d059070aae0145a0a80385c660a0c44e1801c038345c0a0b0541b22f3545a648acbd14969ab2b256092921250424948384d0b0920e1142c20858390704a90949092504a3a3a294a4518249d049364825a240841c0ea80190702a180441c2626040484b46c52928a30493a0926c904b41c0ea30190702a08045002403844 11 2047 4 15 11 2047 19 524287
def cc_37_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x2704c1980cb580b00600b09602630a210001000 0x2614090d5a43466c9365a4594524d941071741c55071342c49071142c410b0e6205088d701c5c88d39723507136435e90d3a3a5d649556a353a56631510b1781c5d071702c590715628520b1461850071341c45071720850 11 2047 5 31 10 1023 18 262143
def cur_37 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_37_2 (Nat.sub p 64)) (cc_37_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_37_0 p) (Nat.blt p 32)
def f_37 : Nat → Nat × Nat := unpackForestF 0x2614094916514902d3e1b4e8697619518614a234e861400b4782141fb457e1240a4f70d75c24e70549d24e70541c0510291d5c5e571699950661415c56604e1803857149705056d596150569580a375051940190252d304046519192d46064094336969004836578f01836568d95636548093b300d8c02e0212cb130260d8982e26074084316568814816178702c16168585616148082b04968115a04178105a041581844060d010520204c001f 7 11
set_option maxHeartbeats 0 in
theorem rc_37 : dagCheckRootsV4 m_37 g_37 ep_37 77 bds_37 (dagTraceF m_37 s_37 7 f_37) (cur_37 0) s_37 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_0 : treeBlockF 0 32 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 77 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_1 : treeBlockF 32 64 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 77 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_37_2 : treeBlockF 64 77 (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 77 (dagTraceF m_37 s_37 7 f_37) cur_37) = true := by decide +kernel
theorem nj_37_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 77 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_37_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_37_1 h1 h2)
theorem nj_37_2 : ∀ i, 0 ≤ i → i < 77 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 77 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := block_join nj_37_1 (fun _ h1 h2 => treeBlockF_at nb_37_2 h1 h2)
theorem nc_37 : ∀ i, 0 ≤ i → i < 77 → (dagCheckNodeV4 m_37 g_37 ep_37 bds_37 77 (dagTraceF m_37 s_37 7 f_37) cur_37) i = true := nj_37_2
theorem lb_37 : LowerBin m_37 s_37 g_37 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_37 kn_37 sub_37 gl_37 rc_37 nc_37

def m_38 : Nat := 0xffffffff00000000
def s_38 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_38 : Nat := 0x111f177f00000000
def ep_38 : Nat := 0x66000000000000e006800000000000e06080000000011101220000000001110144000000000
theorem epk_38 : ep_38 = edgePack 0xffffffff00000000 g_38 := by decide +kernel
def bds_38 : List (Nat × List Nat × Nat × Nat) := [(m_28, s_28, 7, g_28), (m_17, s_17, 5, g_17), (m_19, s_19, 5, g_19)]
theorem kn_38 : KnownBin bds_38 := by
  intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl
  · exact lb_28
  · exact lb_17
  · exact lb_19
theorem sub_38 : ∀ b ∈ bds_38, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
theorem gl_38 : ∀ b ∈ bds_38, canon b.1 g_38 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_38, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl <;> decide +kernel
def cur_38 : Nat → List (Nat × Nat) := fun _ => []
def f_38 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_38 : dagCheckRootsV4 m_38 g_38 ep_38 0 bds_38 (dagTraceF m_38 s_38 7 f_38) (cur_38 0) s_38 7 = true := by decide +kernel
theorem nc_38 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_38 g_38 ep_38 bds_38 0 (dagTraceF m_38 s_38 7 f_38) cur_38 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_38 : LowerBin m_38 s_38 g_38 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_38 kn_38 sub_38 gl_38 rc_38 nc_38

def g_39 : Nat := 0x111f177f151f377f
def ep_39 : Nat := 0x40020000000066000002260000e0068000a0048000e0608040e040811101220101032201110144015100440
theorem epk_39 : ep_39 = edgePack fullMask g_39 := by decide +kernel
def bds_39 : List (Nat × List Nat × Nat × Nat) := [(m_35, s_35, 8, g_35), (m_36, s_36, 8, g_36), (m_37, s_37, 8, g_37), (m_32, s_32, 7, g_32), (m_38, s_38, 8, g_38), (m_34, s_34, 7, g_34), (m_31, s_31, 6, g_31), (m_29, s_29, 6, g_29), (m_33, s_33, 6, g_33), (m_30, s_30, 6, g_30), (m_10, s_10, 5, g_10), (m_24, s_24, 5, g_24), (m_28, s_28, 7, g_28), (m_11, s_11, 5, g_11), (m_12, s_12, 5, g_12), (m_13, s_13, 5, g_13), (m_2, s_2, 4, g_2), (m_6, s_6, 4, g_6), (m_16, s_16, 5, g_16), (m_22, s_22, 5, g_22), (m_26, s_26, 5, g_26), (m_14, s_14, 5, g_14), (m_15, s_15, 5, g_15), (m_21, s_21, 5, g_21), (m_4, s_4, 4, g_4), (m_17, s_17, 5, g_17), (m_9, s_9, 4, g_9), (m_23, s_23, 5, g_23), (m_0, s_0, 4, g_0), (m_19, s_19, 5, g_19), (m_18, s_18, 5, g_18), (m_25, s_25, 5, g_25), (m_5, s_5, 4, g_5), (m_20, s_20, 5, g_20)]
theorem kn_39 : KnownBin bds_39 := by
  intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_35
  · exact lb_36
  · exact lb_37
  · exact lb_32
  · exact lb_38
  · exact lb_34
  · exact lb_31
  · exact lb_29
  · exact lb_33
  · exact lb_30
  · exact lb_10
  · exact lb_24
  · exact lb_28
  · exact lb_11
  · exact lb_12
  · exact lb_13
  · exact lb_2
  · exact lb_6
  · exact lb_16
  · exact lb_22
  · exact lb_26
  · exact lb_14
  · exact lb_15
  · exact lb_21
  · exact lb_4
  · exact lb_17
  · exact lb_9
  · exact lb_23
  · exact lb_0
  · exact lb_19
  · exact lb_18
  · exact lb_25
  · exact lb_5
  · exact lb_20
theorem sub_39 : ∀ b ∈ bds_39, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_39 : ∀ b ∈ bds_39, canon b.1 g_39 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_39_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xaf855d0aae351919d973b02721495488a8ee8dd423a41718cd82d9a5b109533c9f1d342a6414716832cf059b4b36806d00d4195941b4024480318001 0x1f03c0170680528c005c9a01e24400b09800e1200e8220038400210480275b801eb100395d0072b400e558054aa80a93d0070da00e1a803c3300386500704a00e07401c0d00a81600702a06005001eb7003d6d0078d200f18401e2a809b6d01b6ca022d7402dac808b5500b6a201b17801e29003d6e007ada01f1b801e36807c5e0078b200f14801e28808b6d00b6d201ed9402db081935d00f6aa01e9880a5300078620300c001e14801c25003c5f0078b600f15c01e29810b5f01b6b6036d5c085a9803b4f00769600ed1c01da180ba5f0174b602e95c05d2980ba3f01747602e8dc05d19803d6f044adc00f5ac01eb3803d63007ac40811bc06e3580dc670388c600f17c01e2d803c570078a606c58801cad00386f0340dc00e1ac01c3500386702e0cc00e18c01c3100384f00b09c00e12c01c2500384701d08c00e10c01c2100382502c04800e0740343600886801b0c801a18002c0a018b700262e00561f00343c0068740110e00235b8046b6806c5d0078b201b15401e28808b6d0116ca016d6404cab00b95400fadc01f5b403636803c6900d8ca00f18402db0808b5d00f6aa01e9880a530006d6e00fad401b59804eb1006c5e00d8ba00ed44045a6806b45028ade0475ac092b3811d630118de0171ac04633805c630118be01716c0462b805c5300b28403a1bc0883700886b01d0d403a19c0803300886301d0c403a17c01c2f00885b01d0b403a15c0782b0088530070a401607404c3e00d87400d0d80161a006c3200586000c07802a1b001c2e00685400a07801a0500a530018b700182e002c1f002c3c00687400b0e002a1b003c3200385c00d0a80100f002eb7005d6d0138da02b1940362e803c5900d8aa00f14402db4805b6100b6aa0175b802eb6806c6d0078d201b19401e3080dc5d00f8aa016db402dac805b5100dadc01f5a8036b3009d620158d401b19802e2f005c5d0076ba016d2402da081096c0292c00141800322f811c5b0088ae04714c02daf805b5b00b6ae016d4c02da7805b4b00b68e016d0c084af81095b0212ae04254c084a781094b02128e04250c06ab7811d6b014ace04758c02e37805c6b00b8ce01718c02e2f805c5b00b8ae01714c02ca500586f0120dc0161ac02c350058670100cc01618c02c3100585f0070bc01616c02c2d00585700e0ac01614c01c2900583d0060780160744622f88945b0de8ae19514c301af85b35b0ae6ae140d4c261a784734b08268e0f4d0c1c82d82c05304609605410c0701d8020338448bf06516dc3a2bb654536bc6bed54d6da31abb3c35366c69ecb4d2d8c9a3b123436044beba095d6d127abf24751447e7c48dced8ad99b1532e62964ec50c8809d8ec13315c25601216c0242980484b0090860120ec0241980482b11c0540040980240980003f 15 32767 6 63 11 2047 23 8388607
def cc_39_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa9b32aa64c247c78b12f77dea13c837882ee0dbe7b6c46d02d515aa0328b5b28b115210a14b3e907c04e8419102b1c49346aa04a3041408000040000 0x78be0f16c1e2b83c530b6be16d6c2dab85b530769e0ed2c1da39095f1b2b63655c84a9839430b2663616c8c298384b07086160ec2c199081b210260f5bc1eb583d6707ac6171bc2e3585c670b8c60f17c1e2e83c5b078b40f15c1e2b05c55076df00db81db583b6a076cefcd981db183b62076be0ed781dae83b4f0b69c0ed341d1d3e2381b0d64618c1c2d838530b0961610c1c1d91839070660e0c42c26078481f088161003f3c0fe70356c03e1b03434068640f0c00f5883e3506c660d8bc1b17445ae85b590d6aa16d446eb787d6b0face3758c7e3787c6b0f8ce3f18c6e2fbc45b768ae3714d68b12715a1b0be0e1783c2da605a1b0aee81583c29838521f09e161383c258e84a1f08e3a1183c21858425a03a528e05c9e1ab4870088620f0c4163627c2b0f8620f01eb506c6e138c41b178362e88b5d0b6b21ad542da891b4d0d68a2a1a834291805007084261602c280884460078620b1912e0585c1109026100c41e0996a152a42a1784c2d0a856130a4c01384c251884613084260744e2f8ac5b158ae2714c4daf98b5b316ae26d4c8da78ab4b1568e46d0c8ca78a94b1528e4650ca49f9493b2926e524cc1caf03952130b42a1584c1e89d6f15ad62b59c4eb189c6f6e8d6d519c4e3191c5f158b62b15c8e29ad16a362a42a17c1c2f0985b4a0b42a15da02b09853070a4cc13c2c270984b1d094c411c7423098430b084bc0f5701e2d01d07adc0f5b454b50695a0d0da1a1a83c33068650d0b41a0f41c0e83c6c0d8c86ad202c26068482308816100c41e1882c0daf80f5c1493e1187c0d0f01e1d034381883c15adc2b5884cb70a96d152ca26588549e8385e1b0ba2a1541c290981d070340e0586c0a838140dadc1f5883c33068650d0ac1a1542c270684a1108c16108341e9483c0d03a600704cb503952130dc1a1b4342b068550b09c1a1284423058420d07a520f0340e86c5f078b61b15c1e298ab5f316b662d5c55a983b4f0d6961ad1c1da18a95f232b64655c54a99193f23276464dc8c9986d6f56adc0f5ac36b383d6323ac42b1bd5235a8467158c60f17c362d86c57078a69c5a81ca90a86f230dc1a1ad30350a867230cc1a18d28311184f0b09c1a12c7425118471d08c1a10c2c211183d480780e0741eb703d6d132c41a5481c35078661b0ac0e1541c128381d356d0261f0c83a0886c070d0841901c3010824 15 32767 6 63 11 2047 19 524287
def cc_39_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4929e599bca912b8c928659834c78ab7802754b75017014695b66ca5ca9589053944d594329404b3a973690340a29e925521f191c0c15d9134a08ab04900012 0x7adc1f5a836b303d620f8d41b1982e2f05c5d076ba16d641daa85b510b69216d04342c8d8510d092361046e2f87c5b0f8ae3714c2daf85b570b6a616d3c2da585b470b6861e56c6ca79094b2128e3650c2c998785b350a66a12c6c218583b0b0664206c84098796a1b2a4165083c350385e0d0b41a1581c29058420b03a375bc3eb587d671bac6171befa3705c6d0b8ce171942e3185c620b8be1716c2e2d05c57888ac1714c2db38eb660b6ca16d7c1daf05b5b0b6b416d5ef1ab05b53076a416d3c2da705b4d0b475748e03c35b7063540b63614c2c25858430b077700e42c198583107adc175a82eb303d620f8d41b198362b06c550d6ba0ed6445aa83b511169a1ad146c2c868510d092361042e2f8bb5f176b62ed5c5da98db4f0f6961ed1c6da188a5f1149e1692c2d2188a3f0b476228dc2d198b85b170a61e12db021a903b1b066220ac2c118796a1b2a4225282c350385e0d0b41a1581c290884a3107a520f03c0e85d6f0badc175b46e37da46d0f8d60f1a43e338ec651b8c60f1846e2f87c5b0f8ae3714c45b78eb6e1d6da22d7c75af05b5b0b6b216d4ea9a905b511169e16d2e59a508b471d68c16d0c74b75916c0f0d63a1a47431d80610f0b6d414d40258d84311076160ccc52d1095e0badc175b43db705b6dac6d81ed782dae85b4a1568c1e5b82c9b0b8240dadc0f5a81eb309d620d8dc271882e2f05c5d0b6d42ad981dae85b59076aa16d442da485b410d4a452940342cd4051138be2b16c562b89c530b6be16d742dad85b570b6aa16d3c2da585b470b6862697c5d278aa4b1548e2e90c2d1f8f85b130a62a12cf0218583b0b0662e0ac5c1189962152b41650844310385e0d0b41a1581c29058420b03a275bc56b58ad6713ac6171bc2e3685c6b0b8d41719eaa3305c650b8be1716c2e2b85c530b6de3adb82db685b5f076bc16d6c2dad05b57a66ac16d4c1da905b4f0b69c16d342c9b521341f0d62618c542d9c0530b0961610c2c1dd10390b066160c41eb703d6d078d20f1841e2e83c59078aa0f14445b688b650d6ba16d6445aa85b511b0b2261441eb703d6d078da0f1a41e3283c61078b20f14445b685b690d6ca16d8445ae87b55076940ed183d3114a600f0d2461841e2f83c5b078ae0f14c5daf8bb5b176ae2ed4c1da788a5f0b4b62295c2d2983a4b0748e0e90c451b8d85b230a60e12c1c218b83b17066220ac2c1183d6f07ad60f59c1eb183c6f9e8dc0f1ac1e3503c679c8cc0f18c1e3103c5f078bc0f17445b785b6b116ce16d8c1dad83b5a0b6b20ed5c1dab03b53076a20ed1c1da30eb450728d345106c3591863070b60e14c1c2591849070860e104441d858330badc175b41e3483c611b6dc16db44daf05b521168c16d146cb705d6e0bada1b1b4363286c5d078b21b1541e2885b6a0b6d226d982db085b5d0b6b40ed641dac09b560b6aa0ed444d2d14a581f0b2261442eb705d6d0d8da0f1a4363283c610d8ba1b1542db683b690b6ca0ed842dac85b510f0d22a18454b10695a0b284261b83c3507866130c41a1681c210581d0dade0f5ac36b383d630b8de171ac2e3505c67968cc1718c1e2f83c5e0b8ba1715c2e2a83c53078a416dbe51b705b6b0b6d416d9e49b305b630b6c416d5c75ab05b550769e0ed381da6bc06b150c61a16c1c298584b0b086160ee401c858330b0621b5b436b286c660d8ca0f1782e2d05c56078a422db43db283b4d0b6920ed142da087869150c22a1243c2086d6d0daca1b1b8363683c5e0b8b4171581e2908b6d136d426d9845b283b4d1369416d244da303b450768816d044ca30b9441f0d2261847c248984113adc275882e2f05c5d116cc16d9455af05b5d0769c0ed08552905a3a0d8be0f16c362b83c53116be16d6c45ab85b530769e16d2c1da18a95f292b65255c54a98594b072766a16c54298684b07086220ec2c199481b290262a58834ad0894a130dc1e1a83c33098620b0b40e128340e86d6f1dadc2b5ae32b506d671dacc2b58e2ab106c6f078d61b19c1e3185c5f0b8bc1717445b785b6b886d422d9c75b305b63076be0ed781dae83b4f0769c16d2c2da483b430768416d04752943250760d62a18c342d8e8591d0a70814434258384311076160cc1eb703d6d078d20f1841e2e83c59078aa0f1442db485b610b6ba16d642daa85b511b0b2261441eb703d6d078da0f1a41e3283c61078b20f1442db685b690b6ca16d842dac85b51076940ed183c3491861 16 65535 6 63 11 2047 19 524287
def cc_39_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xd101a2033c263cfc01f7e0afc05f80bf017e02f815f00be01761abebccec980728222a9c20d7ba2e64598d2c9a4eaa69d0d2015d21f323428174800b 0x6c5e03c5907c5203c5103d6e03d6d06c6e06c6d7946c06c5e03c5907c5203c517e36d06b6906b657d36106a627c2600fd6e0fd620796a0a9620695a039521314a0c1420386a0685a0584e0884a08846058420681d03c5e03c5d762407514c0a86c038640385c068547303c7202406c5f7945e03c5b03c536d4520ab5f07b5b07b570ab5303b4f06b4b06b4703b430385b078570a8530684b06847038437803f7703b740377103303d6f03d6e03d6d06c6f8846e6b46d06c5f8845e03c5b03c5903c536c45203c518736f0eb6d06b6b05b6906b670eb658636305b610ab5f07b5b07b570ab5303b4f06b4b06b4703b4384262832608106e0686b260697f0637b0627a061700600785b0a8530684b038431203b0a0330aa520a85e0a85206c5e03c5d03b4a03b4603a4a039460384a0384603d6e03d6d07c6e03c6d6e46c06c5e03c5d03b4a03b4607a6203a4a039460786e07869078620f8616d0600384a0384603c6a03c6906c6606c5603c5506b5d05b5908b5505b510d85906851068490384103c5f03c5b03c5705b5f05b5b05b5705b5303b4f03b4b03b4703b430d85b098530384b038430583b0583303c5f03c5b03c5708b5f0db5b08b5709b5303b4f03b4b03b4703b430d85b098530384b038430883b0e83303c5f03c5b03c5709b5f0db5b0db5709b5303b4f03b4b03b4703b4309953039431193f1193b1193711933049290d85b098530384b038431183b118331181b1181303c5f03c5b03c5709b5f03b4f09a5f0da5b0da5709a5303a4f03a4b03a4703a430ba3f0ba3b0ba370ba330493a0d85b098530384b038430b83b0b8331082b1082303c5f03c5b03c5709b5f0db5b0db5709b5303b4f03b4b03b4703b430985f0d85b098530384f0384b038430f83f1183b0f8371183303d6f03d6d03d6b03d6a03d676c56603d6503c6f6b46e03c6d03c5f03c5e03c5d09b6f0db6b0db6709b6303b5f03b5b03b5703b5303b4f03b4d03b4b03b4a05b496a34803b4703b460eb456934403b4303b4103a4a6824803946671440d86b098630385b1185903853038510384b0384a11849660480384603843038411183b1183303d6d05d6903d6505d6106c6e06c6d06c5e09c5208b6d03b6906b6503b610ab5a0ab5608b4d06b45068696406109c5f0ac5b0ac5709c5305b5b08b5705b5308b4f05b4b08b4705b43059531494f0a94b0a947149430893b0f85b098530a84b1a8430883b058331481b14813099620a95a0894a058620385e0685a06856038520784a0881d05d6f05d6e05d6d09c6f0ac6b0ac6709c6308c5f0ec5d0ac5b03c590ac576345508c5303c5105b6b5f36a05b6908b670eb6605b6305b6108b570eb560eb5508b4f05b4b08b4705b430ea5a622580f86b098630e85b61059088530e8510a84b200430883b0583305d6e05d6d09c5d0ac5507b6605b6509b5605b555635409a5a05a3a 15 32767 6 63 11 2047 20 1048575
def cc_39_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x800adeda57787db84c6a27d87435d68d54434d2fd153f3daf4d64131a7ca44524e84734118c805e89128a445890f6402a2709428220607c181f00058480999026000190006000003 0x3c5f03c5b03c5709b5f03b4f09a5f0da5b0da5709a5303a4f03a4b03a4703a430ba3f0ba3b0ba370ba330c95b099530394b039430b93b0b9330c92b0c9230485f0485b04857048530384f0384b03847038430383f0383b0383a038330482f0482b04827048230481f0481303c5f03c5b03c5709b5f0db5b0db5709b5303b4f03b4b03b4703b430995f0c95b099530394f0394b039430f93f2093b0f937209330485f0485b04857048530384f0384b03847038430483f0483b04837048330481f0481b048170481303c5f03c5b03c5709b5f04b5b04b5704b5303b4f03b4b03b4703b4309a5f0da5b0da5709a5303a4f03a4b03a4703a4319a3f19a3b19a3719a330c85b098530384b038430c83b0c8330c82b0c82303d6f03d6d03d6b03d6a03d6712d6603d6503c6f19c6e03c6d03c5f03c5e03c5d09b6f0db6b0db6709b6303b5f03b5b03b5703b5303b4f03b4d03b4b03b4a05b49a034803b4703b460eb459f34403b4303b4103a469e2440c96b099630395b0c95903953039510394b0394a0c9499d1480394603943039410c93b0c9330486f0486b04867048630385f0385b03857038530384f0384d0384b0384a04849048480384703846048459c04403843038410483f0483b04837048330481f0481305c5f04c5b04c5704c5309b5f0ab5b0ab5709b530ab4f13b4b0ab4713b4305a5b08a5705a5304a4f04a4b08a4704a4308a3f05a3b08a3705a330c85b098530c84b0c8430a83b0c8330882b0582305d6f05d6e05d6d09c6f0ac6b0ac6709c6308c5f0ec5d0ac5b03c590ac571cc5508c5303c5105b6b12b6a05b6908b670eb6605b6305b6108b570eb560eb5508b4f05b4b08b4705b430c96b099630c95b0c959089530c9510a94b0c9430893b059330486f0486b04867048630485f0485d0485b0485a0485904858048570e856048559a05404853048510484f0484b04847048430483f0483d0483b0483704835048330481f048130dc5f07c5b07c570dc5305b5f12b5e05b5705b5305b5205b4f05b4b05b4a05b471cb4605b4304a5f04a5b07a5704a530da4f10a4b10a470da4305a3f04a3b04a3704a330785b0c8530c84b0c8430583b058330c82b0c8230dd6f07d6b07d670dd6305c6f12c6e05c6d05c6705c6505c6305c6205c5f05c5b05c5a05c571cc5605c5305b670eb6605b6505b5f03b5e05b5b05b5a05b571cb5605b5303b5205b4f05b4e05b4d0796b0c9630c95b0c9530594b059430593b0c93905933059310486f0486b04867048630485f0485b04857048530484f0484b04847048430483f0483d0483b0483a04839048380483705836048359803404833048310481f0481305d6f05d6e05d6d0dc6f1cc6d07c6b03c6907c670ec650dc6303c610dc5f07c5b07c570dc5308b6f0eb6e0eb6d08b5f0eb5e05b5b05b5905b5312b5205b5108b4f05b4b1cb4a08b470eb4605b430796b0c9690c9630c9610795b0c9530c94b0c9430893b059330486f0486d0486b04869048670486504863048610485f0485b04857048530484f0484b04847048430483f0483b04837048330481f0481309d6f0ad6b0ad6709d6305c6f05c6d05c6b05c6a05c6712c6605c6505c5f05c5b05c5705c5305b6f0eb6e05b6d05b5f03b5e05b5b05b5a05b571cb5605b5303b5205b4f05b4e05b4d0c96b099630a95b0c9530594b059430593b0c93905933059310486f0486b04867048630485f0485b04857048530484f0484d0484b0484704845048430483f0483d0483b04839048370483504833048310481f0481303d6f03d6b03d6703d6303c6f19c6e03c6b03c6a03c6712c6603c6303c6203c5f03c5e03c5d08b6f05b6b08b6705b6303b5b03b5a05b5903b5703b5603b5303b5103b4703b460eb450c96b0c9630395b039530394b0c94903943039410893b059330486f0486b04867048630385f0385b03857038530384f0384d0384b04849038470484503843038410483f0483b04837048330481f0481306d6f03d6b06d6703d6305c6f05c6b05c6a05c671cc6605c6303c5f03c5e05c5d05c5705c5503c5303c5205b6f19b6e05b6b05b6a05b6712b6605b6305b6205b570eb5605b5503b4f03b4e03b4d0c96b0a9630695b039530594b059430593b0c93905933059310486f0486b04867048630385f0485b04857038530484f0484d0484b0484704845048430483f0483d0483b04839048370483504833048310481f048130ac5f13c5b13c570ac5306b5f03b5b06b5703b5305b4f03b4b04b4703b4308a5f05a5b08a5705a5303a4f04a4b04a4704a4303a3f05a3b03a330c85b0a8530c84b0c8430683b038330882b0582306d6f0ed6e0ad6b12d6a06d670ed660ad6319d6206c6f03c6b06c6703c6305c5f05c5e05c5d08b6f05b6b1cb6a08b670eb6605b6303b5f03b5e03b5d03b4f03b4e05b4b05b4903b4303b4205b410c96b0a9630695b0c9590c9530c9510694b039430893b059330486f0486b04867048630485f0e85e0485d9205c0485b048590485704855048530485204851048500384f0484b04847038430483f0483d0483b0483704835048330481f0481303c5f03c5b03c5703c5305b5f05b5b05b5705b5303b4f03b4b03b4a03b4703b4610a5f0da5b0da5710a5303a4f03a4b03a4703a4305a3f04a3b04a3704a330c85b0c8530384b038430583b058330c82b0c82303d6f03d6b03d6703d6305c6f05c6b05c6705c6303c5f03c5d03c5b03c5a03c5703c5605c5503b6f19b6e03b6b03b6a03b6712b6603b6303b6203b5f03b5e03b5d03b4f05b4e03b4d0c96b0c9630395b039530594b059430393b0c93903933039310486f0486b04867048630385f0385b03857038530484f0484b04847048430383f0383d0383b0383a04839048380383703836048359003403833038310481f04813ad45fac45ba14579b4539935f9735b96357953539434f9334b913478f3430c95b0c9530c94b0c9430c93b0c9330485f0485b04857048530484f0484b04847048430483f0483b04837048330481f04813099620695a038620685a0584e0884a08846058420681d03d6f03d6e03d6d03c6b8b46a03c6906c678846603c6303c6106c57884568a45509b6f0db6b0db6709b6306b5f0eb5d0db5b05b590db570eb5506b5305b5103b4f06b4b06b4703b430d86b098630d85b8d05906853250510684b2b04903843220411403b0d03303d6e03d6d06c6603c6509c5603c556e4540a8490384106c6e03c6d06c5e03c5203c5108b6d05b6906b6505b6106a6214a600686e0686906862118611806003d6f8b56e03d6d03d6703d6503d6303d6203c678a46603c6503c5f03c5e03c5d0ab6f07b6b07b670ab6303b5f03b5b03b5703b5303b4f03b4d03b4b05b4903b470eb4503b4303b410786b0a8630385b038530384b1184903843038411183b1183303d6e03d6d03c5e03c5d06a620686e06869068620f8617906005e7c06b7806b7418a708207c7e07005c7806c7408b7c852701587c7d07003d6e03d6d06c6e06c6d06c5e03c5907c5203c5118b6d06b6906b65853610686e1a86c0686906862800617c06006c5f03c5b03c530ab5f07b5b07b570ab5303b4f06b4b06b4703b430395b0694b1493f1493b14937149330785b0a8530684b038431883b188331481b1481306d6e1856c03c6e03c6d06b6e06b6d06b4e03b4907b4203b418226d06a6906a6515a61069621a9600fd7c8037006978 18 262143 7 127 11 2047 20 1048575
def cc_39_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x84424161a0a03050081034040a0102fb0b729638a15c00adf816d84b6a05ab14bf2d539821efcd27a690034801a400d200678333c019e00c80e50a7208f87d101f3e001f 0x696c089680d964069600997c079740395c089580a9540395006924bc270bb17c0697806974089700487007a640392403b4805c5808c540bb54b92580997c079740395c08958b81540395004858be56fbd56bba567b756308c6f05c6b08c6705c6308c5f05c5b08c5705c5305b4e0896f0996e0896b0796a089670796608963089620895f0395e0895b0695a08957069560895303952089470894608945089350892d0486b048630485b048530484b048430481b04819048130481106c6c0dc6808c6406c600484003c5c0ac5808c5403c50048400484008c7c06c7806c7410c7008b7c05b70b317004870048400484003c5c10c5808c5403c5005b5808b540ba54b11580485804840b556fb456bb2567b056308c6f08c6e08c6b07c6a08c6707c6608c6309c6208c5f03c5e08c5b06c5a08c5706c5608c5303c5208b6f05b6b08b6705b6308b5f05b5b08b5705b5308b4f08b4e08b4d05a3e0486b048630485b048530884e0484b04849048430884204841048400483b04833eb56fe856bde567db563d846f10c6bd646710c63d345f10c5bd145710c53ca34ec524a1696fc416e0b96bc316a16967c21660b963c11621695f0395e0b95bc015a16957bf1560b953039521094f0594e0b94bb614a10947af1460b943059420486b048630485b048530484b048430481b04819048130481103d6f03d6e03d6d03c6b12c6a03c6906c6712c6603c6303c6106c5712c5612c5509b6f0db6b0db6709b6306b5f0eb5d0db5b05b590db570eb5506b5305b5103b4f06b4b06b4703b430c96b099630c95b0c959069530c9510694b0c949039430c9410c93b0c9330486f0486b04867048630485f0485d0485b04859048570485504853048510384f0484b04847038430483f0483b04837048330481f0481303d6f12d6e03d6d03d6703d6503d6303d6203c6712c6603c6503c5f03c5e03c5d0ab6f07b6b07b670ab6303b5f03b5b03b5703b5303b4f03b4d03b4b05b4903b470eb4503b4303b410796b0a9630395b039530394b0c94903943039410c93b0c9330486f0486b04867048630385f0385b03857038530384f0384d0384b04849038470484503843038410483f0483b04837048330481f04813a924ca804c048400a96c039640395c06954a613404818a501406c5f12c5e03c5b03c5312c520ab5f07b5b07b570ab5303b4f06b4b06b4703b430395b079570a9530694b0694703943ab13faa13ba7137a41330485f0485b04857048530384f0484b04847038430483f0483b04837048330481f0481b048170481303c5f04c5b04c5704c5306b5f03b5b04b5703b5306b4f03b4b03b4312a5f12a5b12a5712a530aa4f07a4b07a470aa4303a3f06a3b06a3703a330c85b0c8530784b0a8430683b038330c82b0c82303d6f03d6e03d6d06c6f12c6e19c6d06c5f12c5e03c5b03c5903c5312c5203c5112b6f0eb6d06b6b05b6906b670eb6512b6305b610ab5f07b5b07b570ab5303b4f06b4b06b4703b430c96e0696b0c9690c963129620c961a31600795b0a9530694b039430c93b0c9330486f1286e0486da206c0486b048690486704865048630486204861048600485f0485b04857048530384f0484b04847038430483f0483b04837048330481f0481303c5f03c5b03c5705b5f05b5b05b5705b5303b4f03b4b03b4703b430c95b099530394b039430593b059330485f0485b04857048530384f0384b03847038430483f0483b04837048330481f0481303c5f03c5b03c5708b5f0db5b08b5709b5303b4f03b4b03b4703b430c95b099530394b039430893b0c9330485f0485b04857048530384f0384b03847038430483f0483b04837048330481f04813 17 131071 7 127 11 2047 20 1048575
def cc_39_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa2fa610a1539435940092c5872f86047aae7a8079066e2c6c8660716040604060015f045f005d0850f150c050c04f854d88417137292c6b216c15ee0a6e0029 0x3e7e03e7d0fd7e0fd7d0fd6e03d690fd6203d610ec7d05c790ec7505c71cd34ee7272e5270c724ae317e1697d1697c0697a0b97906978069761697506974e21720b9710b9700996e0796a07966099620395e0695a06956039520594eba14ab214605942df07e048790c872048710487004819048110eb4e08a4a0996e0796a07966099620395e0395a03956039520e94e0894a089460e9420481904811cc34e09a6e07a6a07a6609a6203a5e03a5a03a5603a5205a4eb924ab124605a420894a089460f9350392d048290482103e7d03e7a0fe7603e750fd7e03d7d03d6e03d6d03c5d03c5a05c5910c5803c560ec55dd45403c5103b560bb54cb34e03a5adc258c624a0997e0797a07976099720396e0396a03966039620395e0395d0395c0395a0b9590b9580395616955169540395203951039500594eb714ab0146059420385a048590485803856038510481904811da2701697c06978069740b97005e7e05e7d0ed6d03d69d956503d610fc7a05c790ec7605c710ec660ec650eb660bb6405b4e08a4a0997e0797a07976099720896e0e96d0896c0e96a0b9690b9680e9661096516964089620b961089600395e0a95a0a956039520594e0894a08946059420c86a04869048680e8660486104819048110696c0b9680d9640696005e7e05e7dd757d03d790ed7503d710ec7e0ec7d0ec6e05c690fc6205c6110c5a0ec560eb7e0bb7c05b4e08a4a0e97e1097d1697c0797a0b97907978079760e975079740e9720b9710b9700996e0796a07966099620395e0a95a0a956039520594e0894a089460594204879048710481904811d52701697c07978079740b970048700fd7e03d7ad457603d7203d6e03d6d03c6a05c6903c6603c6103c560ec5503b560bb5405b4e08a4a0a97e0d97a0d9760a9720396e0396a03966039620395e0395d0395c0395a0b9590b9580395610955169540395203951039500594e0894a0894605942048590385104819048110a97c079740795c0a9580a954079500ee7ed267a0ee760fe7205d6e05d6d10c7a0ec7603c6e03c6d03c5e05c5903c5205c510eb6e0bb6c05b4e08a4a0a97e0d97a0d9760a9720e96e1096d1696c0696a0b96906968069660e965069640e9620b9610b9600395e0695a06956039520594e0894a08946059420e86e048690c8620486104860048190481108944ce2701697c0b9700487005c580ec5405b580eb54cc2580b9581695404858d056fcf56bcd567cb56305c6f05c6b05c6705c6305c5f05c5b05c5705c5305b6f05b6b05b6705b6305b5f05b5b05b5705b5305a4a05a3a0b96f0b96b0b9670b9630b95f0b95b0b9570b9530594f0594d0594b0594a05947059460b9450593b0593a0486b048630485b048530484b048430483b048330481b0481316a7c0ba701597c089700487005c5808c540bb540ba5816a54089581595404858c956fc856bc7567c656308c6f05c6b08c6705c6308c5f05c5b08c5705c5305b4e10a6f0ba6b10a670ba6310a5f0ba5b10a570ba5305a4f05a4e10a4d08a470ea4505a4305a420e96f0896b0e967089630e95f0895b0e957089530e9350592f0592d0486b048630485b048530484b048430482b048230481b0481309d6f09d6e09d6d09c6f09c6b09c6709c6309c5f06c5d09c5b03c5909c5706c5509c5303c5109b6f09b6b09b6709b6309b5f08b5d09b5b05b5909b5708b5509b5305b510ab4f0ab4b0ab470ab430486b048630485b0485904853048510484b048430483b0483307d6f07d6b07d6707d6307c6f07c6b07c6707c630dc5f0dc5b0dc570dc530796707966079650795f0395e0795b0695a079570695607953039520794f0594e0794b0794a07947089460794305942079350792d0486b048630485b048530484b048430481b04819048130481107d6f07d6e07d6d07c6f06c6d07c6b03c6907c6706c6507c6303c6107c5f07c5b07c5707c5307b6f08b6d07b6b05b6907b6707b6507b6305b6107b5f07b5b07b5707b530db4f0db4b0db470db430786e0486b04869048630786204861048600485b048530484b048430483b0483309d6f09d6b09d6709d6309c6f09c6b09c6709c630ac5f0ac5b0ac570ac530996f0996e0996d0995f0395e0995b0695a099570695609953039520994f0594e0994b0894a09947089460994305942099350992d0486b048630485b048530484b048430481b0981a048190481809816048130481106d6f03d6b06d6703d630ac6f0ac6b0ac670ac6303c5f06c5b06c5703c530696f0996e0696b0696a069670796606963069620695706956069550694f0594e0694b0694a06947089460694305942069350692d0486b048630485b038530484b048430481b0681a048190481806816048130481106d6f06d6e06d6b07d6a06d6706d6606d6309d6206c6f03c6b06c6703c6306c5f06c5e06c5d0ab6f0ab6b0ab670ab6306b5f08b5d06b5b05b5906b5706b5506b5305b5103b4f06b4b06b4703b430486b048630485b0485904853048510484b038430483b04833 16 65535 6 63 11 2047 20 1048575
def cc_39_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x8bbc86557f5c7f4079586abb5d75503542f541463fc63f423f013d083cc13c813a0a2eae20b8162a160014860a2a088608800355034002440183018001800006 0x7cfc03e7d07ebf03f5f41fadc03d6907eb100f5840b8fa05c7902e3a8171c4216fa10b758513941c9c00b4950517e02cbec085f00b2f40597902cbc01a5d80b2ea0697402cb90165c40b2e00996e02cb682a5b00b2d40796602cb281e5900b2c40395e02cae80e5700b2b40695602caa81a550072a40593a7889b0164b5fe0fc04879064390121c4090e00c83a0501b016068090320481802c0b012044114940996e02cb501e5980b2c40395e01cad00e558072a40894e02ca68164e81d26c0592d0641d03a0d80b034048190240c0160580902205a4d02d250169181f48a0996e02cb501e5980b2c40395e01cad00e558072a40593a7789b03e4b80b25a0392a01c9300e49407248039220641d0460d80b034048190240c0160580902203d6d01eb503f59807aca06c6e02e350171980b8c403c5e01e2d00f158078a403b4d05d2682e915f62940593a064250121240909011846024208320a82304c03e7d01f3d03f9d807cea0fd7e01ebe80f5b807ada03c5d01e2d0171640b8b003c5602e2abf5150078a203b5d01dad00ed58216aa10b5401d2d3f09600b4940997e02cbd01e5d80b2e40396e01cb500e598072c40395e01cae80e570072b40595902cac00e5580b2aafa15401ca900e544072a00593a7709b0164b4070b4048590242c00e158070a20c83a08c1b016068090320481802c0b0120440bade05d6e02eb68271bc138da09c6b04e3382b194138c609c5f0362e82716c078b209c570362a82714c078a205b6b02db4816d9c0b6c605b6102dab816d540b69e05b4b02da3816d0c134de09a6d04d33842994134be09a5d04d2b82e9541549e0aa4702d1f8168dc090d6048630242d812164090a6048510242581210c0907604833024158320a81204c05d6f02eb70175b40f8de06c6d03e3580f1a40f8ce06c6503e3180f1840f8be0dc5d03e2d81f15c0f8aa07c5302db7816db40b6be05b5b02dac816d4c0b6a205b4f02da5816d1c0b68607a6f05d3681e99c0f4ca07a5f0852e81e95c0f4aa0da4f06d238168fc0b46e0486b0243481218c090c20485b0242981212c090860483b024198120ac1905408026036b781b5b80dad607d6a036b381b5980dac609d620363780f1ac158d406c670363300f18c0b8be05c5e02e2e816dbc0b6d605b6702db180ed7c076ba03b4f02da5816d240768605b410553782a99c0d4be0ba5d0352b81a9540749e10a4d0352381a9140b47e05a370243581218c090b6048590242981214409096038430241d8120cc090560c82a0381301adb01b6d00bb64035b002e9900907003b5c055ac02ad50076a00ba540241c0168d0090500483805dbe01ade00d6e8f337005d3a3c85c0090e004838024140120e00b8b00ec5401dae3c0d60176a803b5005d2a3bc560090b0048387aab7bd15ade2aceee56302e378171ac0b8ce05c6302e2f81716c0b8ae05c5305db7826db8176d607b6a05db381ed98176c609b6205daf80ed78176b606b5a05dab81ad58176a603b5205d3302e9580b49c05a3e02ca50121ac090c60485b0242981212c090860483b05c1d0120e4090700b836024198120c61eadf0b56b7f2b3be558c0b8de05c6b02e3381718c0b8be05c5b02e2b81714c216de10b67085af842d5c0b69e05b4702d250165bdf02dc0596b02cb501659dee2cc0596302cb101657c072bc0595b02cad01655dec2ac0595301ca90164ec0b274059377689b0164b4090d6048630242d81214c09096048430241d8320e80406c0481b02c0d01206409030058160240981204407cfc03e7d07ebd00f5e41faec03d7107eb33a55941d8da05c6907632817185a069cc924a04cbf01e5e80f2ec09972034b703e5b40d2d80d96a05cb482e5a01b2cc1696506cb201a588172c20696001caf01a5680d2ac0395202ca72f85296a28c059420243481218409032048117513805a5f00d2f00697405cb80121c01fcfc03e7d01f3a80f9c9d2aec03d7501eb700f5b4078ba05c590762a80f1459e69cc824a04cbf01e5e80f2ec0997201cb700e5a8072cc0396201caf00e574072b80395a05cac82a560072ac16955054aa00e548072a20395002ca72f45296828c059420242c80e144090320481107ebe3909f00d4f006a747083e0321c01fadc0fd62671a70269b80f4d407a6604d3100e9780d4b406a5601d2901693978494b324602d210225281128ce6135034968120a4090420be7c720b83801f0190e01697c05c3e0321c009cf8e11707003e01a1e00d0e80b870 16 65535 6 63 11 2047 21 2097151
def cc_39_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xa067943187f17af46df460f454b153845284528050c750c04e8944a837362a73290528c1260b1973160d160016000ce50bc40989098009410454030502c1000b 0x7f3f47d9e821cec0fe72046368171a4118ca05c610462e823154216ec03b6e01daf016908152fc0d97a06cbb02a5c8212dc0e96d0acb601a5a8112d206968034b303a5940d2c80e962044b0822580072bc0695a034ab00e5480b25a04869024308120640902208d6f046b70235b4138de09c6b04e3382718c138be06c5d04e2d80f164138ae06c5504e2980f144116de08b6d02db5822d9c116ca05b5b02dac822d3c0b69608b4702da18269bc134ce09a5f04d2e82695c174aa0aa4f055238168fc1146e0486b0243181216c090b2048530242881212c090860483b024198120ac190541102603eb781f5ac0face07d6303e378171ac0b8c608c5f02e2d82315c0b8a607b6f03db3836d7c1b6ae05b4f045a381e59c0f2cc0796503caf80e5780f2b60695a03cab81a5580f2a60395203ca38225180f28a0793b03c9d01e4dc1726c0792d0243581218c090b6048530242581210c090760c83a0741b01206c09032048130240881f5bc0fadc07d6d03e3781b1b40f8d603c6903e3381b1940f8c603c6103e2f81f16c0f8ae07c5302db1816d840f6be08b5d03dab81ed540b6a608b4f02da5822d1c0b68607a6f05d3681e99c0f4ca07a5f03d2b83693c1b48e05a3f0451b81e1b8090d6048690243181e188090c2048600242d81214c09096048430241d8120cc090560c82a080130275bc13ad609d6704eb18171ac118ce05c630462f81716c118ae05c5304db7826d9c156be0ab5702da7822d1c112de0996e044b682257c072bc0895b034ad02255c0d2ac0895301ca902251c1128c089450449d8224e81126e0b936044968121ac090c60485b0242981212c090860483b0641d03a0d8090360881a0240c8120601102c048130240881b5bc07ad606d6701eb18231bc0b8d608c6702e3180f17c0b8b603c53055b782ad9c076be06b5702da7822d1c0d2de0996e034b581a5a80d2ce07966034b181a5880d2ae06956034aa81a51c1128c069450349d81a4e80d26e0b936034968121ac090c60485b01c2981212c090860483b0641d03a0d8090360681a0240c8120600d02c048130240881b5bc0dadc06d6b03eb501b59c0dacc06d6304eb101b1bc078d606c6701e3181b17c0d8bc06c5d045b7816dac116ce05b6301da980ed440769e08b4d035a381ad14076860aa6f0553381a97c174ba06a570352a80e93c0d48e05a3f0451b8121ac090c60485b0242c81214c090a20484b01c218120ec090660482b0641503c0980d6d80db6805db201ad80076b80ab58055aa00ed40176f806b78035ba03adc0174f91517002438017160118a803b5c075ac02ed50076a00ba54898ac0121622eadf1656b8a2b3c4958c118de05c6b0463381718c118be05c5b0462b81714c176de09b6e05db581eda8176ce07b6605db1826d88176be03b5e05dad81ad68176ae06b5605da980ed481148c08a3e0243581218c090b6048530242581210c0907604839024198120c674adf3756b95ab3ca158c118de05c6b0463381718c118be05c5b0462b81714e4a6df23367901afc78d5c0b69e08b4702d213148e82b2df1d16e044b5c705a82b2cf1b166044b1c685882b2be0395e044adc645682b2af18156044a980e54811276b613a0749bc444d80b25a0486b0243181216c090a60484b024218120ec190740e0360240d812064090260481101f3f00f9f41faf403d7907ebb00f5c41facd0c56502e368171a40b8ca05c6107db6842d940b4940997e02cbe8265f00b2f40797602cba8365d00b2e40696e02cb681a5b00b2d40596902cb40365980b2ca0d96402cb10165840b2c00395e02cad01a558072a40593a7a89b0164b4090d2048610641d0340d80b034048190240c016058090220996c01cae01a5500d24804818024304389c21a2f805978034ba0165c0132d80796401cae01a550090e00481807f3f00f9f407cea03e72862bb00f5d407adc03d6d01e2e8171640b8aa03c5101dae842d540b4940997e02cbd01e5d80b2e40396e01cb680e5b0072d40396602cb282a590072c40395e01cae80e570072b40595902cac00e5580b2aa0a95401ca900e544072a00593a7a09b0164b4090b2038510641d0460d80b034048190240c016058090220fd7c830be0165e00d2e805970054b601e590072b806954034924041f0190e00481807eb703f5880b49a05a4a02d23424914132dc0596d054b60165a80f2cc0596502cb100e5780b2ba0395c02cad01a5580b2aa0695401ca90164e9e426d0812e02c968164a80d24c0592503492016488190740c03602c0d0120640903005816024088175800d8d803c60024300179f007ad805d600363600f1820c2e10007c0643801218009ad803d6d02eb480f5940bac206c6d01e34817194078c205b6505d3682e996082c40593a818370121a4190c404861024300320a81604c128640542e00e1300d08806814026b40139f2022e10007c02c3c01a1d00b0e0128640542e01e1500709806844 16 65535 6 63 11 2047 21 2097151
def cc_39_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x973f89387e6b7078652d64c16346582d5608560056004edd4ec04dc44cc44c814c804c804b063eb239d3331b24f92481230619a618840deb0d810c0601aa0006 0xf5bc07adc03d6d01e3781f1b8078da03c5f03e2f00f16c078b203c5301e2900f1440f6de08b6d03db5816da40f6ce07b6503db1816d840f6bf4f35d03dad81ed5c0f6aa07b5301da780ed2c0768e03b4303d3782e9b40f4ce07a6503d2fd349740f4ae07a5501d2780e91e9847f4923703cb14fc5800f2a40394a03c370121ac090d20486303c31012184090c00485b0242980e12c070860483b024198120ac190541702601eb780f5ac07ace03d63046378231b8118d607c6a0463381f198118c609c6201e2d80f168116de05b6b06db5022d9c116cc05b6301daf80ed78076b603b5301da900ed3c0769c03b4d0753783699c074be03a570452782e9341148e08a4502d1f83a8f41146e08a350243581218c070b6038530442701212c090920484304421012104090800483b024198120ac190540e82601eb780f5ac07ace03d63086378371ac1b8ce10c6301e2f80f16c078ae03c5305db7826db8176d607b6a05db381ed98176c609b6205da7816d381769608b4a05da3822d181768605b4205d3300e9781748c03a3e0243581218c070b6038530242581210c0907604839024198120c42c04803d6fb92b700f5ac07ace03d6301eb15bd1bc1b8d60dc67b4a3180f17c078b603c5701e29d94dbc1b6ce03b5f01dabd8cd3eb068f5426201d2d00e5bea22dc0396b01cb500e59e7c2cc0396301cb100e53c0b29c0394b01ca500e51e7a28c0394301ca100e4ec07274039379e09b00e4b4090d60486301c2d80e14c09096048430241d8320e82a06c0381b0240c80e04c0702203e7e01f3e83f5e807af20fd7601eb883f59a70aca08c6d02e348231940b8c20fb6d085b2816909924740997e03cbd01e5d8132e40696e07cb681a5b01b2d408969044b40365982b2ca0d964034b10225840d2c00395e034ad01a558072a4be13a8b89b0164b4090d2048610641d0500d8090320481102c924e49c02b2f806978034ba0225c0090e00fe7e01f3e80f9d407ce53857601eba80f5b807ada03c5d02e2c823154078a203b5d085aa816909904740997e03cbd01e5d8132e40396e01cb500e598072c40395e01cae80e570072b408959044ac00e5582b2aa0a95401ca900e544072a0bd13a8b09b0164b4090b2038510641d0460d8090320481107ebe4c89f00d4f006a74841380164925e0f80c87007eb703f588134dc07a6a03d33026988074bc06a5a0352b00e949784751523602ca74d45366828a0594205c9d02e4d80d25a0592a02c948164980d24a05924840908320e82606c04829024108239f2642e12e07c064384209c02b2f92d07c0643801605009cf92f1709703e01a1e00d0e92d07001f3f00f9f41fafc0fd7d07eb700f5a41fac403d610463e8171e4118ea05c71085be842dd66c4e53327002d2131c8ea622fc1597d0acbe01a5e8112f206978034bb0565d40d2e930172044b88225c0132dc0796a03cb3026588072bc0695a034ab00e549742751413602c96cb01f8090f20c872024388121c019074120360240c8120441749405a3204cb701e5a80f2cc0996201caf00e568072ac03952084a702e5281728c1094202c968321282108c04819024088269b80f4d407a6604d3100e978074b403a5601d292e48ea2646c0594e07ca683e5140b2840b93a05c9b00e4b40b2540592901c9300e49407248039210641d0460d8090520482101f3e80f9e81fcec03e7507ebf00f5f407adc03d6d01e2e80f1680b8b205c5801e2b023154118a803c5101dae80ed68076ac10b55951aa00e96a524b005a426311d0265f80f2f40797604cb900e5b8072d40396601cb100e578072ba0395c01cad022564112b0039560acaa856550072a40395101ca82dc4ea2426c0592d01c2d012164090b00385601c288320e82306c04819024088164924e4e01597c034bc01a5d0112e00487007eb680f5a64caca03d610463e8231d4118da05c69046328171841f6ec0fb6602d210265f80f2f40797604cb90265b81d2da0996c074b50225a4112d00f966074b2856590132c408961044b000e578152b40a95601ca90164b4090d2048610240c8120440d2d80896806cb201a58248afa03d79086ba80f5c41d8fc08c7d0463e0171e4118ea10c7202e388171c0118da08c6507dbf03edb8216ac05a42084bf03a5f42b2f80797a044bc81e5e00f2ec0e97503cba03a5c8112e20897004cb701e5a80f2cc0996201caf02a568152ac0395202c968121e4090e20481902408816492444e01597c03cbc01e5d0112e00487007ebf00f5ea42aec03d7201e36823194078ba03c5a02e2c817160078ac08c550462a00f144076cc03b5602d2102a5f81b2f40d976054b900e5b8072d40396601cb100e578072ba0395c01cad022564112b003956074aa856550072a40395101ca80164b4090b2038510240c812044152f80797403cae022560152a807950 16 65535 6 63 11 2047 21 2097151
def cc_39_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xa482a480a382969a958291887a2f798179807803544851064e0633b5338029152900220e1d891d011b8317091700170017001700160216001306130013000026 0x32062ba0295d0540441257d5b807ac405b4e01d355289980749a03a4a0452300e9140746a0996e04cb100e574072b403956af0aa81a5500725a0392a01c930224940d2480482901c1083206ab802c03c5c02d260271b80f8d407c6604e3100f158076920484902420d899f807ce40ad7e06ebd0375d815ae403d6e01eb500f59807ac405b5e02da75549c8074d560252ad9285485f8072f54917601cb9568578072bb5915c01cad00e564072b00895601caa822550072a40395101ca80165380729a0594c01ca50225180728a0894401ca100e4d4172680392d0242c8121440903203811a4092558970134a14712401eb78275b807ad603d6701eb180f588138de0ac6b0563382718c078be03c5b01e2b80f14c136de0ab6701daf80ed5eae69f5534701d2f80e974074b603a5a01d2b80e958154aa03a530552782692c1548e09a4304d1d82a8dc072de0396d01cb580e5a8072ce0796601cb280e58c0729e0394b01ca380e50c072760393701c9780e4b4072560392a01c9382a4980724b3f12401c918121ac090c60385b01c2981212c090860483b0641d06c0d8090560a82a0541301208c070360381304dbe036dd0136d805b6806db2016d80138f80dc74046360371a0118c809c6001eb780f5b807ada03c6b01e3480f19c078c603c6101e2b80f154136de09b6d04db5826d9c1b6ca09b6304daf822d74136b605b5904dab822d54136a605b5101da780ed2c0768e03b4304d378269b4134ce0da6504d2f826974134ae0ba5501d2780e91ea647f522370243581218c090b6048590242981214407096038430241d8120cc090560c82a0d01301f5b815ada07c6e01e2c80f1440b6d205b6103dab01ed54174da07a650552ed409540f2c40394a03c3701e188150b40a856064150640980fadc0ad6d03e3700f164078a208b6d03db282ad769c6aa07a5603cb100e5280f0dc07862075be016de00f6e805b70055b601ed90174f9481700243800ed90132b806944024300231f00f8f007c74a5a3802b1b00f8c947170a50a00121c28a4980484004cb600e590072b806954a189a012060078be06c5e01e2d80f14c078a407b5f03dad81ed5c0f6a603b4f01da580ed1c0768607a5f03d2b80e93c0748f4823fa391b80e56c072974613f8409dd104de842674112ba009381216c090a60384b01c218120ec090660482b064150600980903604813 16 65535 7 127 11 2047 21 2097151
def cc_39_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xa7469a7498879880968889367cf1722b70c56f85642e557b4a2d48084257347833c2338131c731812b1a1f6f1d481d0118920d6d0d4002ab0241024000870002 0x231f00f8f007c740563801f1a0158c006d6f036b701b5b4078c607c6201e3081b17c0f8bc06c5d0362b81b154078a607c5203db7822db40f6d605b6903db381ed940f6c605b6103daf81ed6c0f6ae07b5301da781ad2c0d68e03b4303d3782a9b40f4ce07a6503d2f81e95c0749e06a47bf91fdf88dc090d60486902431812184090b6048530242580e10c0907604833024158320a82304c0595c044aa0165300d2900e94402ca0012062f62b806958044aa01a5400b2980894405c9a01206007ad606d6701eb18271bc138d609c6704e3180f17c0d8b606c5701e29826dbc136ce03b5f035abdf0d3ef468e09a6a01d2901a5bc132dc0696d034ab81a5580d2aa0694f02ca701a52c0d29406947044a301a50c0b2840693b0349d01a4dc1726c0692d0243581218c090b6038530242581210c090760c83a1281b01206c0d034048190240c01a0580902604811036b780f5ac0dace03d63046378231b8118d607c6a0463381f198118c609c6201e2980f148116de05b6b045b3816d8c0b6b606b5a035ab81ad58076a606b4f035a701ad34154de0ea6701d2f81a95c1149e0ba4d045238229140b47e08a370243581218c090b6038530242581212409086048410241d8120cc090560c82a0741301b5bc07ad606d6701eb182b1bc218d610c670563180f17c0d8b606c5701e2982adbc136dc0bb6b03db502ed9c0f6cc0ab6304db102ed3c0b69c0bb4b045a502ed1c1168c0bb4302da101a9580d47c0486b0243181216c070a60484b024218120ec17074048390241c02e0d8090660483102c2601a12023088058400240e0461700d0b00b854034280120700dade06d6e01eb581b59c07ac60ad620563782b1ac158ce0ac6301e2f81b16c0d8ae03c53055b782ad9c076be06b57bb1a7dd4d1c154d403a520e49d01a1bc150dc0686b0343501a19c150cc068630343101a13c2109c0684b0342501a11c2308c068430342101a0ec0d0740683705c1b00e0b40903a0481c036b7e695b807ad606d6701eb1e65588158df9746bcaa3382b18c078be06c5b0362b80f14c156df9336701daf81ad5f2069f8b347c413500e948152df8416e034b5e005a8152cf7d166034b1de45882329e0594e034a5c645282328f78146034a18165080d276c013a08c9bddc4d80725a0486b0243181216c070a60484b024218120ec19074230360240d8320680903204818ba00b01204c0902203d6f01eb700f5b4138de0dc6b06e3382718c0d8be0dc5b06e2b81b14c136de0db67035af836d5ec869f6234704d3101a948072d60396a01cb381e598072c60395706cab00e5540729e0394b01ca380e50c072760393701c968121ac090c60485b0242981212c090860483b0641d0880d8070360381304cbe5405d01d2d80396805cb200e580172680486802eb700f5a807acc03d6204e3700f188078ba0ab6a055b300ed74076b207b5501da882a9b41b4ca0ba5d05d2a8265880729404859024288320a84204c05e7e02f3e8275f807ae403d6d01eb480f59407ac20ac7a02e3c82b1d80b8e20ac6606e3282adf41b6ea0ab6db89b28269c8074b40997e01cbe8265f0072f40797601cbad3c5d0072e40896e01cb68225b0072d40396901cb402a598072cb7016401cb100e584072c00594e01ca5022518072840393a0849b00e4b4150d4048690243402a198090c20c83a1001b01206407022069540349207c092dc4816d14c01ca402e510072800b9340f01a0128f013adc03d6202e368171a8158cc05c65045b700eda8076cc03b6201dad016d380769403b4601da102e8f41746a0996201cad5ac0f8090720c832024188120c0190541d02604f3f00f9c80bafa05d7a056bb0175d4158fc05c7d01e3700f1a8078cc03c6202e2f0171740b69b6c34504d3900e9a8132fc0397a03cbb00e5c80b2bc0395a02cab00e5480b29c0394d02ca600e528072920394802ca300e516d42880394201ca080e500072741093601c96812124090820c83a0e01b012064070221097c01cbc0225d0072e00996ca70b20165301128804c5c01eb50271b8078c403c5d055b6836d94116ba05b59045aa816d44154cc0996201ca559c178090b20c8520242881214013afc03d7201eb680f5a407aca03d610563e8371d4158da05c69b4232817184156ec0ab6604d3900e968132fc0397d04cbe00e5e80f2ec03975a68ba00e5c8132dc0396d04cb600e5a8072d203968054b300e596cc2c80396201cb080e5800b29c0394a074a300e5080725a0486902430812064070236467e01f3902b1f80b8f40dc7602e3900f1b8078d403c6601e31016d580b68d5727201d3554c5f8072f54c17601cb9016578072ba0595c01cad016558072aa0e95401ca90165380729a0594c01ca500e524072900594601ca283a510072840394101ca000e4b409092048410240c80e046be4a005b5c01d2c022950114880ba34b08b2022490132d80695c 16 65535 6 63 11 2047 21 2097151
def cc_39_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xb1c056a4a8959283988183d6d5e50cd53b68c3ad2e9611098314c00260010654830041012060501046baa35809a60c8b90428621008fa1c486a2087104007618046e0004 0x171a8078bc0ac5a0562b00f148136dc09b62055ad02ad581369c09b4d05d2682e9173e47b9e23504cb502a5483305409d6f04eb582759c13ac609c6f04e3582719c138c60ac5f0562d82b15c158a609b6f04db382ad7c156afa234fd01a38269a8154a41993a04c2f82a178130b60985a04c2b82a158130a60985204c27842138130960984a04c23e74118130860984204c1d8260e81306e0b83604c168120740903809d6f056b582b59c13ac609c6feba35f5519c138c7d245f0562d82b15f9c8a609b6fe61b3f24d7c156afc734fe09a3e909aaa84a40a95f01caf02656ef22b40a957dc8ab02654c072a5b614f02ca702652e34295b2147d88a302650c0b2840993b6089d6a44df5026da412d0243581218c090b6048530242581210c090760c83a1601b01206c19034048190240c670058090260481101eb780f5b807ada09c6f0563582b19c138c606c5f0362d81b15c0d8a609b6f055b381ad7c0d6af9234fc79a382a9a80d4b40696f034b681a5ac0d2d40696703cb301a5940d2b60695a034a781a52c0d28e069430349d81a4dc0725a0486b0243181216c090a60484b024218120ec190742b0360240d81a0680d02c0481301eb781b5b807ada09c6f0563582b19c138c603c5f01e2d80f168078ae03c5601e29826dbc156ce03b5f01dad00ed5c076ad9134fc71a382a9a8074b40696b03cb502a59c0f2cc0696301cab80e558152aa0a94f034a582a51c0d2860693b0549b80e4b4090d60486301c2d80e168070ac038530242581210c090760c83a08c1b01206c150340a816024098465300d2900b944034a0012120090300ae7e0573902b5f80bafa05d7502eb90175a80dacc0ac7602e3a80f1b80b8da03c6c02e3501b1980b8ca06c6401e310171780b8ba05b4dcc1a281e9e8074c40997e03cbd01e5d8132e40595e02cad0165580b2a40594e02ca68165300b29406949034a40165181528a1194402ca10165040b2800a93a0849b00e4b40b0940484902424016118090820c83a1501b02a06809032048180540b012044172f806978074ba01a5c017268290340240c0179f80bcfa0ad7e036be81b5f007af206d7506eb900f5c407ae00ad6e056b102b1f8158fa0ac6e02e3482b1880b8c206c5a0362b658df41b6ea0ab6d06db281e9a8074a40d97e054be8465f00f2f406979034bc01e5d8152ea07974054b901a5c40d2e00996e03cb501e598132c40594e044a50225180b2840a93a0849b00e4b4090f2048710641d0a00d815034048190240c02a058090220896c034b40425900d2c00594c044a20121a0090300ad7e036be81b5f007af206d7506eb900f5c407ae00ad6e056b16511f40b8f20dc7502e3882b1b41b8ca0ab7e055b701ad580f4d403a5206cbf02a5f4232f80797a034bc81a5e00f2ec0a97503cba02a5c80d2e20697004cb701e5a80f2cc0996202ca702a5281d28c0594201c968121e4090e20a81a0240c8120601502c04811c933f6459c8158fc05c7a06e3b0171c8078dc05c6a0363300f1880b6ac05b46c513d00e98b0e2fd8317abf8bb5f05c80b2bc0595a02cab0165480b29c0594d02ca60165280d2920694802ca30465141d2880594202ca08165000725a04849024208320680903204818bb00b0120441baf009d700362e046570090318f67ec733902b5f81baf40dd76056b900f5b80dad406d6601eb1016d780b69d8927a01d316145fb022f57e176bd0b9634578232ba1195c044ad01a5640d2b00895608caa822553182a406951034a8016538112940894602ca100e4b4090b2048510640d01206409031750160240880e490234b806a5001c9201b5bc15adc03d6b036b380f58c15ac40ac6f03e3581f19c158c603c5f0362d81b15c078a60ab6f03db380ed7c0d6af8a34fc49a382a9bc134dc0aa6d0353581e99c154ca06a6304d3102a93c0d4960aa470352181a8ec1546e0395f01caf0365740d2b606957054aa80e54c072a40d94f03ca583651c0f2860793b06c9b81a4bc1325a0392b01c9502a49c0724c0d92501c9201a48c090d6048630242d80e14c09096048430241d8320e84e06c0482b0541502a098090460481b02409826db00b6d00eb6402db002e990072d00483806e3c0271c0118d98646804632027180072d006d6f036b701b5b40d8de06c6d01e3581b19c0d8ca03c5b01e2c826dbc136d609b6704db1826d7c116ba09b5b02dac826d5c116aa09b5302da880ed3c0d69606b4701da18269bc134ce09a5f04d2e82695c174aa03a4f03523e1c8ff0a46e0996a04cad00e560072840486b0243181216c090b2048530242881212c070860483b024198120ac190541182602ca601a5201d2880594005c9a5204b0090318215c034ac0225500d2a14712c0240c01b5bc0dadc03d6b01eb181f5880f8de07c6b03e3381f18c078be06c5b0362b80f14c0f6de07b6701daf81ad5f0669f81347034b381e5980d2ca06957034ab01a5540d29e0594e034a581a5280d28e08946034a18165080d2760693a0349b82e4d80d25b3f12c0243581218c090b6038530242581210c090760c83a1301b01206c0d034048190240c01a0580902604811055be016de00f6e805b70 17 131071 7 127 11 2047 21 2097151
def cc_39_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xd901a72f3e46742cb0f5de6ae354c493d922163a2c5c675d8b6d56032c005686a61d4a0a7c64d8877909569280250048081fc83c0040e08000040000 0x138dc03c620362f00f174116ba06b5501da6ef8d140748c0a96a01ca903adb00b6d006b6402db000ed700d6a80ba6ca40b001ad500907008c6c0363401b193768c003c5c0362a51c58007ad603d6a0363781b1b8078d603c6304e3101b17c0d8bc06c5d04db782adac156ce09b63035af822d740d6b605b59035ab81ad540d6a605b5101da7efcd340d69606b47035a280ed0c134de0aa670352f82e9740d4ae06a5501d27ef49340d48e06a45de11fee88dc152d4069529f8a800e508090d6048630242d812164090a6048510242580e10c0907604833024158320a86804c0995804ca8022510212680c8180840a022550172680c81805c0a0275f80bae405d6a056b301f1d8078dc05c6a0563300f1880b8bc05c5d02daeee0d540b69bb734504d3d02a988152dc0996a054b30265880b2b40995904cac0165580b2a40595102ca80165181328a0894404c9d0424d81325a04849024208320e86606c0981a0240c8320601302c108140240881653017268320340640c02e0500b2b80994802ca00320633e0280895804ca8016533582680c818cf00a0175e807adc0ad6a056b300f588138fc09c720563502b198138bc09c5dda9aeeb8d576869bb334504d3d02a988152dc0996a054b30265880b2bc0595d02cae0165381129409949044a4016508132820994004c9d6ac4d81325a04859024288320e86206c0981a0240c8320601302d9d014024088275bc15ad60ad6704eb18171ac0b8d408c5f01e2f02316c0d8b408c570362b02314c078a408b6f045b7016dac0b6c609b62045af816d6c156b408b57045ab016d4c1169e08b4e045a68269bc1d4ce0ea5f0552b82293c1749a08a47045228168fc1d47a08a370451a8121ac090c60485b0242981212c0909204843024208120ec090660482b0641503a098212b80895402c9c0120e0190300b814d78ae0320601702805b5004cac02654021299ac1440640c02e0500b48005b5c045a4016d00174b9ac2440241c012d30334981a84c04c1400f1b8158d40ac6601e3101717b608b5ae45602e29026df8156cdad35604da70269e8154c40a96e04cb502a598132c41095e04cad6ac558132a40993904c9c0264b41909404849024246a8118090820981a0240c8320601302c0b814024088275bc15ad60ad6704eb18271bc218d610c6704e3184317c158b60ac570862982ed7c076bc0ab5b035ad02ad5c0d6ac0bb5301da902ed3c0b69c0bb4b045a502ed1c1168c0bb4302da10269b8154ac0ba4604d1f0121ac090c60485b0242981212c090860483b05c1d0120e4090700b836024198120c74c2b80995003eb781f5ac0face07d6303e3781f1ac0f8ce07c630562f82b16c158ae0ac5303db781ed9c156be0ab57d39a7e94d1c0f4be03a5e03d2d81e95c0f4a603a5203d2781e92c0f48e07a4303d1d81e8dc132be0995b04cad02655c152ac0995304ca782652c1328e0994304c9d8264dc090d6048630242d81214c09096048430241d8320e85a06c0482b0241181206c1303409816024098161733e0a80584c04c2468c1100b0800481cd082e026160170a80985008426678110170680481c 15 32767 6 63 11 2047 21 2097151
def cc_39_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8b19bb491a88436830482c17dd472ad7184672a64c95f95523651c150074a183d733b4832642fca2c8d212e2043156c14c213c4114a11400fc6046e04010010 0xf58c07ac403c6b03e3501b19c0d8cc03c630362f81b1780d8ba0ab6f03db581ed9c156c606b5f045ae81ad6c0b6b206b57035aa81ad4c0b6a203b4f035a581ad1c076860aa6f03d3381a97c174ba06a570352a80e93c0d48fe023fef91b8121ac090c60485b0242c81214c090a20484b01c218120ec090660482b064150e80981bade07d6b03eb383758c0b8c605c620462f80f178118b606c5a0462b81b158118a603c5202db581eda80f6ce07b6602db1822d7c0b6b608b5702da981ed3c0f69c07b4d0753781e99c1b4be0ea570452782e9341148e08a4502d1f8228dc090d6048630242d81214c1109c0484b0242481210c1108404841024200120ec090660482b0641503a0981bade07d6b03eb383758c1f8de07c6b03e3383f18c1b8be10c5b0862b83714c176be03b5e05dad81ad68176ae06b5605da980ed481769e05b4e05da5822d281768e08b4605da1816d080f4cc07a3e0243581218c090b6048530242581210c0907604839024198120c41bade07d6b03eb383758c1f8de07c6b03e3383f18c1b8bfee45bf622b83714c1f6de07b6706daffa8d5fd269fe1347d21316209681b2be0395e03cade005681b2afde15603ca980e5481f29e0594e03ca5c705281f28fdd14603ca18165080f276c313a07c9bf704db4825a0486b0243181216c090a60484b024218120ec19074390360240d812064090260481105ca202e4d009090048180251e01f1b80b8c405c5a0562b00ed780d6b406b5601da9016d281747a0ba3503cb502a54819074048390241c7640d8090620c82a1c01301f9e413ce207d7e02ebe8175d40bae405d6a056b301f1d80b8ea03c6e02e3502b198078c405c5e02e2e816d37b468a07a7a0553100e5b8132d40a96601cb10165680b2ac0595202ca3026517b02880993a0849b01e4b40b0940484902424016118090820c83a1b81b026068090320481804c0b012044172f80b9341b01a0120600bcfc05e7d056be80f5e40faea03d7103e3f0271f40f8dc05c6903e31017184158b40ac56eb1be81edd4136da07b6503d3502a9480f2fc0997d0acbe00e578132b40a95601ca9016538112940594204c9d0424d80f25a04879024388320e86a06c0981a0240c8120601302c0481101cb67005901d2b80995805caa02654017268118340240c00f1a8078bc03c5a01e2b00f148076b403b56035a6816d240d68a05b4101d2e82a9541749a0ba45054b500e54809092048410641504609813afc03d7a03ebb00f5c807adc03d6d01e350171a4078cc03c6101e2b02b154076da0ab6501daef50d54154f403a6201cb700e5b4072d80396a01cb302a5977e2c80396201caf00e574072b80395a04cac826560072ac0a955e98aa00e548072a20395002ca70225281128c059420549d0424d81525a0485901c288320e82306c0a81a0240c8120601502c048110241c744530132900b94404ca002e4d0090900481801e2e80f168078ac05c5501db500ed78076b403b5601da9016d380b69405b4602da102e8f41746a0a96a01ca90320e8090720483808c1b0120c4190541182601eb680f5a807acc05d6504e3f00f1e80f8ec03c7201e3700f1b40b8bc03c5d01da6f40d14154f403a6201cb700e5a8072cc0396202caf0165680b2ac0595201ca700e534072980394a04ca48265200728c0a945e78a200e50807282039400549d0424d81525a0384a024248121200708c038410641d0460d815034048190240c02a058090220896c02cb4042590112c00594c044a20121a0090300ad7d01ebc81f5d407ae207d6904eb0f351f40b8f207c7502e388271b40f8ca07b7e03db702ad580f4d40aa5203cbf0265f42d2f80395e04cad02a558072a40594e04ca503a5180b2840792d0243c8121c413034048190240c026058090221096c044b4022590132c00395cdf0aa01653011288048600240c00f1a8078b403b5d055aa822d340b69208b4502da080e958152d4039520242481210413afc03d7a03ebb00f5c8078da0ac6501e2e817167968aa03c5101db300ed58154f403a6201cb700e5b4072d80396a01cb302a5977a2c80396201caf00e574072b80395a04cac826560072ac0a955e50aa00e548072a20395002ca702a5281d28c0594205496812164070a20a81a0240c8120601502c0481102ca60320634602809c7e02e3d01f1d80b8e403c6e02e3502b198078c405b5602da369c9eaae4c40396ebe0b56f0598072c40595e02cae8165700b2b405956da0aa83a5500b2a40594e02ca68165300b2940994904ca401651b9028a0e94402ca10165040b281a712d0242481210419034048190240c6880580902209c5c02d260225534c2580c818d080a01f198078bc06c5a0362b00f1480b693a616aab0a9012124090820396ce18b26bc5700b298059340240c0275f80faf407d7604eb900f5b815ad40ad6601eb1016d780b69da527aaa93100e5baf42d5ba16601cb171857b8a2bbc415c044ad026564112b008956d70aa822553842a40995104ca801653b7029a0594c044a502251b6628a0894402ca16b44d417269a512d0242c81214419034048190240c680058090221182404e3700f1880d8bc03c5d02dac816d440768c06b4505d2e81a9540749bc0245054b500e5481905411826 16 65535 6 63 11 2047 21 2097151
def cc_39_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xcd0196132c062cbc50389071206240c28984070415ccfa25f11ce200c2c56e5ed6193dc260638504b948e211c02380460464a0c411784089c0820004 0xe571fe1540320601181400e9b2002647fc5f1fd174016570059447f04f00692c0320a011824012060089580660701185c7dc1500583404a0702181c0225415d140016d39e526a57094808a4a7e81b9f906a7e0199f6062046179f505a7d0158118520220b40481d0120721c56f86d5ae1756784d58c08c6f0171ac08c6701718c08c5f01716c08c5701714c05b4e7909a95b25202292a1216f0265ba0f16b01e5aa0e16701e59a0716302658a0615f00e57a0315b01a56a0215701a559fb15300e5480892d0121ac0486301216c0485301212c048430120840481b03206804819012061f301601204c04811a1d5be8256b98959e565630231be5446e93d1ae4d46a02319e4b46691118e4346202317c03c5e8e116e3645a02315e314568a514c03c52022dbc05b6b022d9c05b63022d7c05b5b022d5c05b5301693805a3e7845adc116362c56d5815302252cb614987850df21410224ec059330121ac0486301216c0485301212c0484901210c048410120ec0483301204c099247c09000f94c01e5200b94401e50005d7a01f5d803d6e0175b405d6500f58809c7e0171e807c760171c80ac6601719403c5e00f17405b4d7bcd140aa7201a9a80396e01a5a80696600e5880595e016568059560165480594e0165340594c0165280794901e520059460365140f944016508059410165000d93a0424d80a92d012124048410320e83c0360120640481102e5b00796803a5900796002e4d0048600279f807e7a02b9e407e7801f9d809e7202b9c40fe700175b805d6d01f1e807c7600f1b803c6d00f17805c5900f14805c517b4db40ab65036d740ab5502a9c806a5a02a5b80d96d03e5b00696a01e5a40696801a5980a96501a5900a96201e5840796000e5780695a01a558039520165380894a022518059420364e81093602a4b40a86e0121a40a862012184048600320e83b036012064048110225700795803e55007950016530089440279f807e7a01f9d809e727ad1b405c6902b19405c610371740ac5501edd803b6e00ed780aa7201a9680a96e0365b40f96c01a5a80796901a5a00696602a5940696402a5880796101e5800395e01a5680695600e5480594e0365280e9460165080a92d0121a404861012064048110271f805c7a01f1d805c7200f1b805c6a02b19803c62016d5805b4669c9c98a26a00e5b98316a780598039620165780595a016558059520165380594d0165300594a01e524079480165180f94503a510059420165040594069c4b4048490121040481901204405b5c02296008a5402249008824016d3803a5e00e94808a4a0229180996e79c5b5e61650265880695a01a5580892d0264a809926022494089240120a404821032069e501601f1700f95c01206009d7e01f5e807d760275c803d6e02b5a80ad6600f58805b5e016d39a52726249a9e82527909400396e6045a9df16600e589e315e03e5740f95c0225680795901e5600895603e554089547885480795101e5400594e02252808946016509a512d0121640485101206404811036db005b6801ad9005b600231b006c6801b1900dc60 15 32767 6 63 11 2047 22 4194303
def cc_39_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xf70fa07893a48c82e306f8950ba41510678510b7a3bc05e00d475c3ae01604a8254026113006cb28393049022c70838400104002 0x235fa2857a0235da275720235ba2656a02359a25562016d7805b5c016d39e827a58098808a5a02296008a4a88c5f9e217a8845d9c217200e5b98c16a87c598039620224b40485901214404821032068048190120600b816012044069248749a15f2500265f00797401a5b00d9680365900696001206003a5000e5b00696400e5700a95802a550039500120600996c00e5700695401a490048180121800396401a550059340120621a2708645f00697801a5d2181700265b00796400e570069540121c00481800e490048180120600395001212005c580231500bb5400e9821625800e57215158850550039500121600481879c9e008a688445e00997001e5900c8187e80520d1648449f007a748404f00992c0320a1f902401206008a787989a00997c01e5a20c160032061f80148345b20a154032060118140265b20a164032061f70140269f20c27482c5b209164016570059448204f00792c0320a1f602401206003a6000e9420516800e5800695403206011814804550069548149b006a648104f00392c0320a1f502401206008a605789400396c01a56200150032061f40147f85920115c03206011814 13 8191 6 63 11 2047 22 4194303
def cc_39_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0176002ba1d5c6ab035116610c88e79dedb6186c2cd04b3a5de4ba01509270c4e009c012062304229038305c5090a0c1818002040400050c0a00005 0x2414780271c008c6c9011a007c6400f18003b68022d900ba648fc5a0048688b4d723d1380120e008c7c00f1e007c7402b1c007c6802b1800db5c8109400395000e5300894402e4d008d7e9095e808d7602b5c803d6e0235b408d6c01b59808d6501b59003d620231b408c658f8dfa3c37a8ecdda3a372022d9808b6500ed7803b5d00ed7003b4e01697805a4e022566261518e44e58c131012164048510120e40483102a98806a5a0265b80796a01e5980996201a5680394e0225280894600e5080692d0120640481101b5bc03d6b01b59c03d630231bc05c6b02319c05c6300f17c08c5d01b15c06c5500f14c06b6f026db806b6b01ada806b6701ed9806b6301ad8806b5701ad5806b5500ed3c03b4e02a5ac0a96301a56c0395302252c0594301a4ee3713901a4cc069310121ac0486301216c0385301212c048430120ec048390120cc0483101204c03c5f01b16c06c5700f14c03b5f016d6c03b5301ed3c05b4b01ed1c05b4301a56c0395301e52c079430224ec0593301216c0385301212c048430120ec0483301204c03c5f01b16c06c5700f14c03b5f016d6c03b53022d3c05b4b022d1c05b4301a56c0395302652c099430224ec0593301216c0385301212c048430120ec0483301204c0aa6a02a98806a5a00e94808a4a0169080996e01e5a8079660265880695a0225280692d0120840481901204406c5f00f16c06c5700f14c08b5f016d6c08b57016d4c03b4f016d2c03b4302a57c0a95b02a55c0a95301a52c0694700e50c0893b0224dc0593301216c0485301212c038430120ec0483301206c0481301b5bc06d6e01b5ac07d6a01b5a63556801b59c06d6601b58c09d6201b5863456001b1bc03c6b01b19c03c6301b17c06c5e01b17408b6f016dac08b67016d8c06b5f01ad7808b5d00ed3c05b4b00ed0c06a5e02a5ac0a96301a5780695b01a5640695301a54a331518c85400694b00e50c0893b0164cc0486b01218c0685e01216c0485901214c068520121440485001212c038430120ec0483301204c03c6c8c119009b7c8b0dd006b4c00ed222d34400ed00048380371e009c700231b00dc6801f19006c600231f006c7801f1d22d47001f1a22c4607f0940069500235f80dd7a0235da2f57200f5b803d6d00f5b003d6a00f59808d6502359003c6d0231962e37e00edea2b37600edc803b6e00edb408b5e00ed7406b5c016d3805a5e016938089598945462a13900e4c4048590121440383a0120e40483800e0d8038318409222417c01e5d009948012120048188209200997c8885d0079480120620424800e5b00696400e520048187f09200396c88059006948012120048188911e009c7001f190089680231f007c6888918003c6c01b1622045002258161150 15 32767 6 63 11 2047 22 4194303
def cc_39_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xf509e70fcc0f5cfe88dcf0b9c0ef90c179657661acb04938b201e362bd66739cb3d14681d2f38866b18d6018892f865d087518271001200000000000 0x1b1b00dc6802319006c6000ed7005a5c0168f00394c01adb807b6a01ed9806b6200ed7803b5a00ed5803b5200ed3805a4e0168fa5c1398544c4048390120c4b92588589400f95c022560089548545400696c01e590048180271b807c6a01f19809c6200f17803c5a00f15803c5201693805a3e03e5365914903e516581410121240484100f9f403e7a97d9d803e759795f803d7d00f5b803d6d0271f807c7a9491e40dc7801f1d809c729251c409c7000f1b803c6a00f19803c6200f17803c5d00f17003c5a9751665b45800f15808c5502315003c5200f14403c5000ed7403b5a016d6405b5800ed5808b55022d5003b5100e9580ba5401693805a3e6385a40396100e56a5a15995c5600395600e544b714984c5040385a0121640485800e158038510121240484102717c09c5b02715c09c53016d6c08b57016d4c08b4f016d2c08b47016d0c0995f02656c0995302a53c0a94b02a51c0a9430224ec089370164cc0485b01214c0484b01210c0483b0120cc0481b01204c08d6f0275b808d6d0271bc09c6b02719c09c6302317c06c5d02316c03c5902315c06c5502314c03c51016dac08b67016d8c08b57022d5808b55022d3c05b4b022d1c05b430229580996b02658c0895b0225680f9599545600895602254c0895102a52c0a9430224ec059330121ac0486301216c0885a01216404858022158048530121440484b01210c0483b0120cc0481300f5b008d64022d9009b5c00f5b008d6402319009b5c02e99008e7800f1b006c6801b1900dc6001b1600dc50840940099500165300894402e4d2536799499c408d7e0235f408d7c01f5d808d7501f5d2465720235ba4256a0235980dd620231f408c75022dd808b7500edba3c36a944d9803b62022d7a4635d026d7005b4e01697805a4e022566281519404e5e21310121640485104e0e8048390120e00b8360120c407a6a0369480796a00e5780695a01a558039520165380894a0225180594201e4b40481901204407d6f01f5ac07d6901f59c07d6303758407c6f0231b407c6701f19405c6302317c05c5b02315c05c5301ed9c07b6601ed9407b5f00ed7807b5b01ad6807b5701ad5807b5300ed4805b4f016d380796b01e58c0d95b03654c0894b01650c0793b9384e40793301e4c40486b01218c0485b01214c0484b01210c0483b01e0e8048390120e0078360120cc0483101204c07a6a03694808a4a01e5a80395e01a5680695600e5480894a01e4b404821032068048190120600b81601204407d6f01f5b807d6d01f1bc06c6d01f1ac03c6901f19c06c6501f18c03c6101f17c07c5b01f15c07c5301edbc07b6e022db407b5f016d6c05b53022d3c05b4b022d1c05b4301e9b80796b01e5a4079639305840795b01e54c0d94b03650c0893b0164cc0486b0121a4048630121840485b01214c0484b01210c0483b0120cc0481300f5b008d6401ed7003d6c02359008c64022d9007b5c02e99008e7000f1b006c6801b1922d46001b16230450920580048600231d008b7c0121220825001e5424a6799259c408d7e0235f408d7c9195e808d760235d408d740235b80ad6a02359a2f5620231f408c75022df808b7d00edba3a36a91cd9803b62022d7a4635d01ed7005b4e01697805a4e022566271519144e5c2131012164048510120e4048310275bc09d6b02b5a409d6702758c09d610231bc08c6d0171ac08c6702319408c5f01716c08c5701714c08b6f022db808b6d026d7c03b5e026d6c06b5a026d5c06b56026d4c03b52016d3c05b4e0265ac0996302a56c0a95302252c059430264ec0f9390264cc099310121ac0486301216c0485301212c048430120ec048390120cc0483101204e4147c01f1d003b6c01ad9006b4c00ed224034401ad0004838 15 32767 6 63 11 2047 22 4194303
def cc_39_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x870a1c07741dc07701c077001c00691da015f257c05f017c05d095c6570158156015023f54fc03f00fc0381ce003800c8602c00800200002 0x6b5c01697003d6900f58408b6e00eda803b66022d8803b5e01ad6806b5600ed4805b4e01693a7d1398604c4048390120c54767c9ecdf006b7801add27a3709a01f00c8709cd5f27847c01b1e006c749dd1c26707c9901c0069482f09621a2509d457008958022552181500165300894402e4d14524c0121000996c00e5900395c01a550059340120626c1240169026c1349cd5ba605620271b807c6a01f19809c6200f17806c5a01b15803c5201693805a3e9c8536711499c05166f1419b84f66d1359ac4940484901210404e7c02edf006b7801add2693709a01f26707004f1f006c7801b1d2654700325f26417000f9f803e7da055fa5e57da055b803d6997d58803d61a011f808c7d0231f006c7a8f11e406c7801b1d808c7501b1d27f4729f91c67c4700271b807c6a01f19809c6200f17806c5a01b15803c52022df405b79022dd405b7101693805a3e9e45f9811799d85ca741719a85c0ba14985c5066607e0121e6630720121c404870012124048419855f260170 14 16383 6 63 11 2047 22 4194303
def cc_39_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xfd85f713de47bc0f703dd4749cdcb2b8835f4a617c84f77e4eb11ce23981700cdf05ac4aba83d687808e6291ec230240187e08e85065c0b040c28006 0x2a057ca7c5c006b6c016da00db64016d828d248016900cc2380165300e94803a5100594002e4e00f934026db805b6a01ed9805b6200ed7803b5a00ed5803b5201691805a360164f69b13903e4d405931a684a4048390120c403e7d00f9ea9e67600f9d69d57e00f5f403d6e00f5b403c5d00f16805c5901716003c560171540ec5400f14409b7e016de807b76016dc803b6e00eda803b6600ed8803b5e00ed7403b5c00ed6805b59016d6003b56016d540eb5400ed4803b5100ed4003a5602e95005a460168d99116900e5840395aa705669915800e55803951a304e40593132c4a40385a0121640485800e158038510120e4048310175bc05d6e0175b409c6f0271ac09c6702718c09c5f01b17409c5b00f16409c5701b15409c5300f14405b6b016da405b67016d8c05b61016d5c05b55016d3c05b4b016d1c05b430265ac0996302656c0f95902654c0995102a52c0a9430164ec059330121ac0486301216c0985a01216404858026158048530121440484b01210c0483b0120cc0481301207007a6a03694805a4a0165a80395e01a5680695600e5480594e016528059460165080792d032068048190120629601601204405d6f0175b805d6d01f1bc06c6d01f1ac03c6901f19c06c6501f18c03c6101f17c07c5b01f15c07c53016dbc05b6d016d7c05b5b016d6405b53016d4405b4f016d2c05b47016d0c0796b01e5a407963a545840795b01e54c0d94b03650c0593b0164cc0486b0121a4048630121840485b01214c0484b01210c0483b0120cc0481302a98806a5a0169280996e01e5a8079660265880595a0165380394a00e5180594201a4b40481901204406d6f01b5b806d6b01f5a806d6701b59806d6302758806c6f00f1ac06c6700f18c05c5f01717805c5d016dbc05b6b016d9c05b6300ed7c03b5d00ed3c05b4b016d2403b43016d040a96b02a58c0695b01a56406953a4c5440694b00e50c0593b0164cc0486b01218c0685e01216c0485901214c068520121440485001212c038430120ec0483301204c0696c0365a00d96401a5800395c02a5600a95400e54005924a3c9c01597c01a5e00697403a5c00487000e49005c5803b1500bb54a349600395c03a5601595400e54004858a455be9056ba3959e8c5630171bc05c6b01719c05c6301717c05c5b01715c05c530169080e96f0265b80e96b01e5a80e96701e5980e9630265880e95f00e5780e95b01a5680e95701a5580e95300e5480592d0121ac0486301216c0485301212c0484301206c0481901204c04811af55beb956ba8559e985630171bc05c6b01719c05c6301717c05c5b01715c05c53016dbe9736e016dac05b6a016d9e94366016d8c05b62016d7c03b5e016d6c05b5a016d5e92356016d4c03b5201691805a367a45adc716364056d6315301652c059430164ee8b1390164cc059313284a40486b01218c0485b01214c0484b01210c0483b0120e4048330120c40481301ad70048388749400f95c0225600895403654003e7e00f9f68657a00f5e68157600f5c681566a1559409c7e01f1e807c760271c806c6e0231b406c6c0371aa894690371a00dc6602319408c6401b18a3a46101b18003c5e01b16806c5600f14808b6d016da408b65016d8405a4e0168fa881695e85858f159588544be1498705040486901218404849012106615640231f006c7801b1d22d47051c5c00487000ed701195c0225600895402a54004818a199f803e7d00f9d403e72a155d803d7500f5b803d6d0271f807c7a94d1e407c7801f1d809c729291c40ac7000f1b803c6a00f19803c6200f17803c5d00f17003c5aa111640ac5800f15808c5502315003c5200f14403c5000ed7405b59022d5403b5101693805a3ea0c564039512f45261b14101216403851012124048419cc5c22d67c9ec5f27817002e1f01387000f9f008b7c9e85f2771709a41f265070 15 32767 6 63 11 2047 22 4194303
def cc_39_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xea12f6dbc06d47b01616b8405fc5781de007705bc86f01b81662170a5c016c15b0164259015c2425508042010803a20e80331c0330000000 0x165300d94803a5100594000f9f803e7daf15e803d79ae15d803d71ae159abb5650171b405c6901719405c61026df805b7a01edd805b7201adb805b6d01adb005b6a016da405b68036d9805b65036d9005b62016d8405b6000ed7805b5a01ad5803b5201691805a36af85a57c16164856564151a444e4059313404a404869012184048390120c6a056403adf005b7801add005b7002e9f1481700121c00594c02a5200e94401650004818af19f803e7d00f9d403e72aed5d803d7500f5b803d6d00f17405c5901715403c51026df805b7a01edd805b7200edb803b6a00ed9803b6200ed7803b5d00ed7003b5a016d6405b5800ed5805b5502ad5003b5200ed4403b5001691805a36ae856403951a404e40593133c4a40485900e144048390120c6ae1700179f2b517cac85c2a707c0621c005a7801a9d006a64ad05f2b117002e1f01f87001a5514867cad49f005a7801a9d005a70ad05f2a607c0321c006a64ab95f2b237c016de006b74016dc2b127ca941f2a3070a3c92005a403388e00595c0225500594c03a5200e9440165000b938aa84a14523c0120c2aa2445144d2ae56ea7d58809b6e016da807b66016d8803b5e016d6806b5600ed4805a460168d80594dab45140593dab04e6ab1350164c6a91290120e4048310139f2a727c0169e006a740169c00b97ca981f2a5070062df005b7801add005b7007e9f00c97ca8c5c003e7e00f9f6b857ea755f6b856e00f5a69e56200f58405c7d0171e405c750171c6b737e016df40eb7c016de805b79016de006b76016dd406b74016dc805b71016dc009b6e016da807b66016d8803b5e016d6806b5600ed4ab627e02e9f005a460168dab317e60c5e6b0172abc5c6a8170a384e4059313344a6a407e0121e6a20720121c4048700120e404831 14 16383 6 63 11 2047 22 4194303
def cc_39_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xd200e8e07400f8a2cb7dad5ec27e6333189588472760072e4b7724035c6dae00d2895d18a86c5195474b028e31087c830241801fc20ec247208358719c20c01c36540036 0x3924012062de2680225b2dd168046590089600121a00481800f5bc03d6b00f59c03d63b711bc0dc6b03719c10c6300f17c03c5b00f15c03c530369a803a520465bc0996e0365ac0796a03659c0796604658c0996204253c0594e04652c0894a04651c0894604250c0594200e4b40486b01218c0385b00e14c0484b01210c0481b032068048190120601181601204c0481100f5bc03d6b00f59c03d6300f1bee746e00f1ac03c6a00f19ee546600f18c03c62b84dbc0db6b036d9c10b6300ed7c03b5d00ed6c03b57b80d5403b5300ed3c03b4d00ed2c05b4900ed1edf34500ed0c03b4100e95803a460365adc916300e56c0395300e52edb14900e50c039414804ec109330121ac0486300e16c0385300e12c0484900e10c038410120ec0483301204c06d6f0275b806d6d00f1ac06c6700f18c06c5701b15806c55026dbc09b6b026d9c09b6301ad7c06b5d01ad6c05b5901ad5c08b5501ad4c05b5100ed3c06b4b01ad1c03b4302699806a560265ac0996301a56c0f95901a54c0695101a52c0394303e4ec0f9330121ac0486301216c0485901214c0485101212c038430120ec0483301204c06d6f01b5b406d6701b59403d6301b19c06c6601b19403c5f00f17807b6f01edac07b6901ed9c07b6302ad8403b5f01ad6c06b5700ed4c07b4f01ed3407b4b016d2407b47022d1407b43016d040796b01e58c0695b00e54c0794b02a5240794301e5051f13b0424cc0486b01218c0485b00e14c0484b012124048430121040483b0120cc0481301f17c07c5b01f15c07c5301ad7c03b5b01ad5c03b5301ad3c03b4b00ed0c0895b02254c0794b01e50c0693b00e4cc0485b01214c0484b01210c0483b00e0cc0481301e9a807a6201a96803a5204292810a4201e5a80695a0165380894a0225180594201a4b4048210120640481101b17c03c5b00f14c07b5f01ed6c07b5701ed4c03b4f01ad2c06b4700ed0c0795b01e55c0795301a52c0694700e50c1093f0424ec109370424cc0485b01214c0484b00e10c0483b0120cc0481b01204c06d6f01b5b807d6d01b1bc06c6e01b1b406c5f00f16c03c5301adbc06b6e022db6d736c01adac05b6901ad9c06b6501ad8c06b62016d8405b6001ed7c07b5b01ed5c07b5300ed3c06b4b01ad1c03b4301a9b80696e01a5ac0696901a58c06962b58586d516001e56c0795301a52c039430424ec1093301a1b80486b0121a40486301a188048610121800485b01214c0484b00e10c0483b0120cc0481301b5bc06d6d00f5ac06d6701b59406c6f01b1b806c6d00f17c03c5e026dbc09b6b042da409b67026d8c09b6100ed7c06b5b01ad5c03b53026d3c08b4d026d2c05b49026d1c08b45026d0c05b4102699809a4600e9100996b02658c0695b00e54c0994b03e524099430265040f93b03e4cc0486b01218c0485b00e14c0484b026128048490121200984601210c048410120ec0483301204c06c6e0171a805c6601b18803c5e02adb805b6902ad8805b61022d7406b5a01ad5808b55022d3405b49022d1405b4101e9980da6400e97ad2149b185041884a0121240484804211804841b20982d016c01a5a006964b185800395c01a5500b93401206005e7e0179f40ad7e01b5f406d7c01f5e80ad7901f5e007d7601b5d406d740375c80ad71b455c009d6e01f5a807d6602758806c7d00f1e406c7500f1c40ab7e02adf40ab6e016da40ab62016d8408b5d016d6408b55016d4408b4d01ad2806b46022d140ab4401e9980da6400e97803a4e0365e6cf17102a566c51510121e4048710121640485101b5bc03d6b01b59c03d630231bc09c6e0231ac07c6a02319c07c6602318c08c6200f17c03c5e022dbc08b6e016dac08b67016d8c0ab62016d6c06b5a01ad5c06b5600ed4c06b4701ad1806b457ac5ac0a96301a56c0395302252c1094902250c089410224ec059330121ac0486301216c0385301212c0484901210c048410120ec0483301204c06d6f02b5ac06d6702b58c03c6f00f1ac03c6700f18c03c5f04317803c5d022dbc05b6b022d9c05b63016d6c05b5901ad5c05b53016d4403b4700ed1806b4503699803a5e0365ac0a96301a56c1095300e52c039430224ec059330121ac0486301216c0485300e12c038430120ec0483301204c06d6f01b5ac06d6701b58c06c6f01b1ac06c6701b18c05c5f01717808b6f016dac0ab6a022d9c0ab66016d8c03b5f00ed7803b5d01ad3c06b4e016d2c05b49016d0c06b42016d040aa6601a97803a4e02a5ac0a96301a56c0695301a52c069430224ec059330121ac0486301a1780485b01214c0685201212c048430120ec0483301204c06c6f0271b803c6b00f1a406c6702b18c0bc6200f18403c6001b17c09c5e01f16c0ac5901b15c0ac530271480ac5101adbc0ab6e00edac03b6901ad9c03b6302ed8803b6101ad7c03b5b01ad5c03b5302e9bc07a6b01e99c0ba6302a97c0aa5d01e96c07a570369540aa5302a93c06a4b01a91c0aa4300e8fc0da3d01a8ec06a3702a8d403a3301e5ac0b96301e56c0a95301a52c0a94301a4ec039330424ac109230121ac0486301216c0485301212c048430120ec038330120ac0482301204c06e7e02b9e806e7602b9c810c6d01b1a406c6504318410c5d01b1540ab7600edb803b5e02a9c806a6a01a9a006a5a0429080a97e02a5e80a97602a5c80594e03a5280e9460165080692d0121a4048610120640481101a4900596402251003934012062c8270b1c5f00797801e5d2c61700265b0079640165300894402a9f007a7402a4f00992c01b5f006a7002a9800997c01e5a00a9600121c010a5c0229501093c0164b00bb5c01a94010a40016570089480425000485001b5bc03d6b01b59c03d6302b1bc10c6bb1519c0ac6300f17c06c5b01b15c03c5302a98806a5a0429080a96f0265bac416b01e5aac316701e5980a9630265881094f01653ac214b02252ac1147022518109430165080692d0121ac0486301216c0385301212c0484301206c0481901204c0481101b5bed956e02b5aed856a01b59ed456602b58ed356201b1bc03c6b01b19c03c6302adbc10b6bb38d9c0ab63042d7ecd35d01ad6c05b5901ad5e31355042d4c05b5100ed3ecc34d01ad2c06b47b2cd1403b43b2899803a5e00e939ea16b02a58c0695b300566c9153b005440694b00e50d1e13b0424cc0486b01218c0485b012164048530121440484b00e10c0483b0120cc04813 17 131071 7 127 11 2047 22 4194303
def cc_39_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xae6fa36c97ee97c0925692409048837476356de16d816d416c44698b67c76607644762c6628162415f0d542c46b63aef370f2a732a4025d2248518ef0dad0036 0x1f5f809d7dbfd5f005d6e0175b40ac7d00f1e407c7500f1c409c6d01f1a407c6502718409c5d00f1640ac5500f14405b7901edd405b7101eda805b6901ed9807b6501ed9005b6101ed5807b5501e9f807a6e0269b00aa4601e5e40f97101e5a40996103e564099510121e4048710121a40486102616804859012160098560121440ed6f0435b80ed6d02b1bc07c6b01f19c0dc6302317c0ac5b02b15c08c53016dac05b6901ed9c05b63016d8407b5701ed5807b55022d3c05b4b022d1c05b430269b80aa4601e5ac1096303a56c0895302a52c0d9430224ec059330121ac0486301216c0e85a03a1580485301212c048430120ec0483301204c05d6f0175b807c6f01f1ac07c6701f18c07c5f01f16c07c5701f14c07b6f01edb80eb6d01ed7c07b5e016d6c05b59016d4c07b52016d4408b4f016d2c0db4a022d1c0db46016d0c07a6e01e9780da4601e5ac0796301e56c0795303652c0d9430224ec059330121ac0486301216c0485301212c048430120ec0483301204c06c6e00f17805c5a01715803c52022db407b6a01ed9808b65036d9003b5e00ed4803b4d016d2403b45016d040aa6e01a95afb149bc850404849012106f4270be45f00797801e5d2f21700265b00796402e4d00ad7e01b5f406d7c01f5e80ad7901f5e007d7601b5d406d740375c80ad71be95c009d6e01f5a807d6602758806c7d00f1e406c7500f1c405c5e01717408b7d016de408b75016dc408b6d01eda807b66022d940db6400ed7803b5d00ed3805b4900ed0805b4102a9f80aa6e01a9180aa440365e6f117102a566f81510121e40487102a1780485902a1480485101214007b6f01edac07b6701ed8c07b5f01ed6c07b5701ed4c09b4f026d3409b4b026d1c0ab45026d0c07a6f01e9ac07a6701e98c07a5f02697407a5b01e95c07a5501e94c09a4f02692c09a4702690c0aa3f02a8ec0aa3702a8cc0796b01e58c0795b01e54c0994b02650c0a93b02a4cc0f92b03e48c0486b01218c0485b01214c0484b01210c0483b0120cc0482b01208c048130375f407d7901f5d40dd710431f407c7901f1d410c710431b407c6501edf807b6e02ed5807a7a01e9e007a6a0369480395e02a5680a95600e5480594e03a5280e9460165080792d0121e404871032068048190120600b816012044069240121400595400e51009934012062f4260bcc5b00696801a592f216000e5700695401653008944012180048180369b006a640364f00392c0320a2ec02401206007a600369400396c01a5600d950032062eb01404297008a540424f00592c0320a0108240120600bb5c016570089480425000c8180420502181c01e54007a6a0369480d85ebb016aeb0560361481084e042128108460421080782d0120740481c0375bc07d6b01f59c0dd6303f1bc07c6b01f19c0fc6303717c10c5bbc515c0dc5301e9a80da5203657c0395ebc056c0695abbc55c0695603654c0395204253c0594ebb852c0894abb451c0894604250c0594201e4b40486b01218c0485b01214c0484b01210c0481b03206804819012062ea01601204c048110371bf0146d01f1ac03c6901f19ed446503718c03c6103717c07c5b01f15c0dc53042dbf0036d01edac05b6901ed9e4b365042d8c05b61bf8d7efd35d01ed6c07b57bf0d5410b53036d3c10b4bbdcd1c0db43bd89baf625eb289180796b30c5a6f5163ba45840795b73054d9314b03650d2313b0424cc0486b0121a4048630121840485b01214c0484b01210c0483b0120cc0481300f5bc03d6e00f5b403c6b00f1a403c6700f18c03c6100f15c03c55026dbc09b6b026d9c09b63026d7c08b5d026d6c05b59026d5c08b55026d4c05b5100ed3c03b4b00ed1c03b430265ac0996302656c0d95902654c0995100e52c0394303e4ec0f9330121ac0486301216c0485901214c0485100e12c038430120ec0483301204c07a6a00e9492224a00e5a80395e00e5680395600e5480594e022528089460165080792d0120640481100f5bc03d6e00f5b403c6f00f1b403c5f00f16c03c5900f14c03c5101edbc08b6d01edac05b6901ed9c07b6501ed8c05b6101ed7c07b5b01ed5c07b5300ed3c03b4b00ed1c03b4300e9180796b01e5a407963b985840795b01e54c0394b00e50d2113b0424cc0786e0121ac0486901218c078620121840486001216c0485300e12c038430120ec0483301204c03d6d0175a403d6500f58403c6d00edb403b6901ed9403b6102ad680ab5600ed3408b4500e91add169b9058404869012186de25800e572dd15803e550039500179f805e7d00f5b403d6900f59403d610271f803c7a01f1d803c720231b803c6d0231b003c6a00f1a403c6802b19803c65b8d19003c6200f18403c6002ade805b7902add805b7102ad980db6500ed7408b5500ed3405b49022d1403b4100e95803a46b885a40a961b705240394102a1a8048690121a00a8660121840484900e10406d6f02b5ac06d6702b58c03c6f00f1ac03c6700f18c03c5f03b17803c5d022dbc05b6b036da808b67036d9805b6300ed7c03b5e00ed7403b4f00ed2c05b4900ed0c03b4100e9180d96b02a58c0695b03a54c0394b00e50c0893b0164cc0486b01218c0e85e01216c0485303a1480384b00e10c0483b0120cc048130235bc08d6e0235ac07d6a02359c07d6602358c09d6200f1bc03c6b00f19c03c6300f17c03c5d022dbc05b6b036da808b67022d9805b6300ed7c03b5e00ed7403b4f00ed3803b4b00ed0c03b420365adcb16302256c0895902254c1095100e52c039430224ec089390164cc109310121ac048630221780485b01216404853022148048510121400384b00e10c0483b0120cc04813 16 65535 6 63 11 2047 22 4194303
def cc_39_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x92e0632b28b0360fb97b319c947695219a165d5296e8d550d53ab34650d10913dccce0ad35a50c02d2aaac9231248008795212186eac1b8046d811ac14562a0eed42331020d80010 0x2e4e006d6f00f5ac06d6700f58c08c6f0171ac08c6701718c03c5f01716c03c5302adbef836700ed7c06b57016d3c08b4702a98806a5a0229280a96f0265bb2116b01e5ab2016701e5980a9630265880595b0165680394b00e52b1f13b02e4eb1e13702e4d80692d0121ac0486301216c0385301212c048430120ec0c83a1080d80481b012064048130120440ea5502a5880694a0224e80a86e02a1a80a86602a1880584a00e0e80b82a02e0980681d01b5bc06d6e01b5ac0ad6a01b59c06d6601b58c0ad6201317804c5c01adbc03b6b01ad9c03b63016d7c05b5e016d7408a6f0169ac0aa6a02299c08a6601698c03a5f00e97803a5d00e8fc03a3e0168ec05a3900e8cc03a320168c40a96f02a59c0695f02e5740695701a5540e94500e4fc0e93d01a4dc069350164bc0892702a1ac0a86301a16c0685901a14f1c05101a0ec038330220ac0582303a06c06d6f01b5b806d6b02b5a806d6701b59806d6302b58806c6f00f1ac06c6700f18c05c5f01717805c5d022dbc05b6b02ada808b67022d9805b6300ed7c03b5e00ed7403b4f00ed3805b4b016d2403b4300ed0805b4102a9bc0aa6701a97c0ea5d01a95c06a5500e93c0ea4d01a91c06a450168fc08a3702a5ac0a96301a56c0695901a54c0c95101a52c039430224ec059330324ac0486f0121ac0486701218c0484b01211c0384300e0ec048370120cc0482b0120a80482703a0980481f01204c06d6fcb15b80ad6bcad5a806d67c9d5980ad63c9958806c6f00f1ac06c6700f18c05c5f01717805c5d022dbc05b6bc94da808b67c90d9805b6300ed7c03b5e00ed7403b4f00ed3805b4b016d2403b4300ed0805b4102a9bef726703a97f2325d01a95e3125500e93ee024d01a91ecb2450168fc08a377b05ac0a96301a56d19159c8854f1d15101a52c039430224ec059333444ac0486b01218f1b05e01216c0485901214f1a0520121440485001212c038430120ec048330120ac9102a1040980481300f5bc03d6e00f5b403c6f00f1ac03c6900f19c03c6300f18403c5f00f17403c5b00f16403c5700f15403c5300f14405b6f016dac05b69016d9c05b63016d8405b5f016d7405b5b016d6405b57016d5405b53016d4403b4f00ed2c03b4700ed0c09a6f0269b409a6703699409a5f02697409a5702e95403a4f00e91c05a3f0168dc0996b02658c0995b036564099530265440394b00e50c0593b0164cc0f92b0121ac0486301216c0485901214c0485100e12c038430120ec048330120ac1982a1000980481301e9a803a520169280396a00e5780395a00e558039520165380594a0165180594202e4e80b93601e4b40c83a0460d80c81a012064048180460580481100f5bc03d6e00f5b403c6f00f1b403c6b00f1a403c6700f19403c6300f18403c5f00f16c03c5900f15c03c5300f14405b6f016db405b6b016da405b67016d9405b63016d8405b5f016d6c05b59016d5c05b53016d4403b4f00ed2c03b4a00ed1c03b4600ed0c07a6f02e9b407a6701e99407a5f04297407a5701e95403a4f00e91c05a3f0168dc0796b01e5a407963c5c5840795b01e54c0394b00e50c0593b0164cc1092b0121ac0486901218c0486101216c0485300e12c038430120ec048330120ac1282a0fc09804813016d380996e01e5a8079660265880395e0165380b92d032068048190120600b81601204403d6f00f5ac03d6700f58c05c6f0171ac05c6701718c03c5f00f17403c5b00f15c05c5502edbc09b6e02edac07b6a02ed9c07b6602ed8c09b6200ed7c03b5e016d3c05b4e02e99803a5e01693803a3e0365add016300e56c0395301652c0594302e4ec0b93902e4cf151310121ac0486300e16c0385301212c048430120ec0b83a0120e40483802e0d8048330120c40481300f5bc03d6b00f59c03d630171bc05c6b01719c05c6300f17c03c5b00f15c10b6f036d9c03b5f00ed5c05b4f016d1c0da6a00e94805a420428e81196f0265b80d96b01e5a80d96701e598119630265880395300e548059430165081093b02e4e81093702e4d80392d0121ac0486300e16c0385301212c048430120ec0c83a0460d80481b0120640481301204403d6f00f5ac03d6700f58c05c6f0171ac05c6701718c03c5f00f17403c5b00f16803c5700f15805c5500edbf1836e00edac03b6a00ed9f1636600ed8c03b6200ed7c03b5e00ed7403b4f016d3803b4d0429bc0da6700e97c03a5701693c05a4700e8fc03a3d00e8df142350365adce16300e56c0395301652c0594300e4ef1313900e4cc039310424ac0486b01218c0385b00e14c0484b01210c0383b00e0e8048390120e00383600e0cc038310120ac8f02a0f40980481301b5b809d6202698806a5a49c9280996e00e5a8039660265880695a0165380894a0225180594201a4b40481901204403d6f00f5b406c6f01b1b806c6d01b17c06c5e00f16c03c5302714806b6f022db406b6b016da406b6701ad9406b63016d8409b5f02ad6c0ab57026d4c03b4f01ad2c06b4700ed0c0aa5601a5ac0696901a58f1116102a56c0995301a52c039434984ec1093301a1b80486b0121a40486301a188048610121800485b01214c0484b00e10c0483b0120cc048130175bc05d6d0271bc09c6b02719c09c6302317c09c5b02715c08c53016dac09b6a016da408b67026d9805b63016d8408b57026d580eb55022d3c05b4b022d1c05b4302699809a560265ac0996302656c0895302a52c0a9430224ec059330121ac0486301216c0985a0261580485301212c048430120ec0483301204c07d6902758407c6e0231b407c6202b1680ac5600ed7806b5a01ad5803b52016d3807a6603e4e40f93104a0e8048390120e0108360120c405e7e0179f407d7e0275f70e57c02b1f403c7901f1d403c710271b407c6901f19409c6102717403c5902b15403c5101edf809b7d01edb808b6d026db005b6901ed8805b61022d7405b59016d440ab4a02ad1807a6601e99007a5601e5e40f97101e5a40996103e564099510121e4048710121a4048610121640485103b5bc0ed6e0435b40ac6f01f1ac07c6703718c09c5f02b16c0ac5702714c08b6f026db809b6d022d7c05b5b016d6405b53016d4408b4f016d2c0ab4a022d1c0ab46016d0c07a5601e5ac0e96303e56c0995302a52c0d9430224ec059330121ac0486301216c0485301212c048430120ec0483301204c05d6f0175b408c6f01b1b408c6b00f1a408c6701b19408c6300f18409c5f02b16c0ac5702714c08b6f022db808b6d022d7c08b5e016d6c05b53026d4808b4f016d2c0ab4a022d1c08b46016d0c0896b0225a4089630425840f95b02654c0a94b5a050c0893b0164cc0486b0121a4048630121840485b01214c0484b01210c0483b0120cc0481300f5b403c6d00f1a403c6500f18406b6d016da406b65016d8408b5d022d5403b4a00ed180aa56c145a70a1610421b80486906218804861012183062680265b3051680465900996001206003d6d00f5a403d6500f58409c7e00f1e807c7600f1c809c6e00f1b409c6c00f1a803c6900f1a00ac6600f1970946400f18803c6100f18003c5e00f17408b7d022dd408b6d016da408b65016d8403b5a016d6403b5600ed4403b4602ad140aa7602a99b0416902a5870814900e504048690121840484900e104039240120630625800e5730515803e550039500275bc0ad6b02b59c09d630271bc0fc6b03f19c09c63c1117c0ac5b02b15c10c530269880aa5a0429080f95f00e5780a95b01a5680a95701a5580f95300e5480f94f0165380f94b0225280f9470225180f9430165080992d0121ac0486301216c0485301212c0484301206c0481901204c048110271bc0ac6b02b19c09c6302717ed945d02b16c03c5902b15f1045502714c03c51026dbf0f36d042daf0d367c30d9409b63026d7e5435d042d6c05b59042d5f0b355026d4c05b51c1cd3c0ab4b02ad1c10b43bd899af625603e5ac0996303e56f0315902654cc115102a52d651434944ec109330121ac0486301216c0485901214c0485101212c048430120ec0483301204c03d6f00f5b803c6b01f1a806c6701b19803c6301b15c06c5601b1540ab6f01edac07b6702ad8c06b5f01ad7406b5b016d6406b57022d5406b53016d4403b4f01ad2c06b4700ed0c0796b02a58c0695b0365640695301a5440694b01a524039430365052413b0424cc0486b01218c0485b012164048530121440484b00e10c0483b0120cc048130175bc05d6e0371bc07c6b01f19c0dc6302317c06c5d02316c03c5902315c06c5502314c03c51016dac07b6a01ed9c07b66016d8c07b5701ed5807b55022d3c08b4e016d2c08b47016d0c0db4201e5adcd16302256c1095902254c0895165052c0d9430224ec089390164cc109310121ac0486301216c0885a01216404858022158048530121440484b01210c0483b0120cc0481301f5a409d6101f1a807c6601f19403b5e01ad6806b5600ed4805b4e01e9b80aa5603e4e40f9310120e404831 18 262143 7 127 11 2047 22 4194303
def cc_39_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xbfccee5b3b1702a2c6a6252734b968ca3fb587b0a02b876b41b6c86bc3d8bc76103d6bb1548cd314244af4eec836aa0d1922f6a09d411db3458bc0d7181bb401aa804840041c0002 0x9d6f02b5ac0ad6702758c05c6f0171b405c6b01719c05c6501717c05c5b01715c05c53026dbc08b6e02ed7c03b5e02ad6c06b5a02ad5c06b5602ed4c03b52016d3c05b4e0269b80aa5601693805a3e03e5ac0996302a56d6c15301652c0594302e4ec0b93902e4cf3f1310121ac0486301216c0485301212c048430120ec048390120cc04831148090048130275bc0ad6b02b59c09d630171bc05c6b01719c05c5f01716c05c5701714c09b6f03ed9c10b5f02ad5c05b4f016d1c09a6202a96805a420428e8099630225880f95f00e5780a95b01a5680a95701a5580f95300e548059430165080f93b02e4e80f93702e4d80592d0121ac0486301216c0485301212c048430120ec0c83a1440d80481b0120640481301204409d6f02b5ac0ad6702758c05c6f0171b405c6b0171a805c67d0d19805c6501717c05c5b01715c05c53016dbf4236e016db405b5f00ed7805b5b016d6805b57d00d5805b5300ed4805b4f016d3805b4d0269bc10a6704297c0aa5701693c05a470168fc05a3d0168df3e23503e5ac0996302a56d6915301652c059430164ef3d1390164cc059310424ac0486b01218c0485b01214c0484b01210c0483b0120e4048330120c40482b2540a85002601204c03d6f00f5b803d6d00f1bc03c6b00f1a403c6700f18c03c6100f17c03c5d00f16c03c5900f15c03c5500f14c03c51022dbc08b6d016dac08b67022d9405b63022d7c06b5d016d6c05b59022d5c08b55016d4c05b5100ed3c03b4b00ed1c03b430269bc09a6702697c09a5d02695c0ba5500e93c03a470168fc08a370265ac0996302656c0d95902654c0995100e52c039430224ec0593303e4ac0486b01218c0485b012164048530121440384b00e10c0483b0120cc0482b0660a84f02601204c07a6a00e94805a423548e80396a00e5780395a00e558039520165380894a0225180594202e4e80b93601e4b40c83a0460d80481901204403d6f00f5b803d6d00f1bc03c6d00f1ac03c6900f19c03c6500f18c03c6100f17c03c5b00f16403c5700f14c03c5101edbc08b6d016dac05b6901ed9c06b65016d8c05b6101ed7c08b5d016d6c07b5701ed5405b5300ed3c03b4b00ed2803b4700ed1803b4301e9bc0ba6d01e99c07a6501e97c07a5700e93c03a470168fc08a3701e5ac0796901e58f3a16101e56c0795300e52c039430224ec059333504ac0786e0121ac0486901218c078620121840486001216c0485300e12c038430120ec048330120ac1282a1380980481300f5bc03d6b00f59c03d6302f1bc09c6e02f1ac07c6a02f19c07c6602f18c09c6200f17c03c5e022dbc05b6b022d9c05b6300ed6c03b5700ed4c08b4701ad140ba6600e97803a4e0228d80d96b75058c0395b00e54c0b94b02e5240b94303a5040893b0164cc0b9290121ac0486300e16c0385301212c0484901210c048410120ec048331340900481300f5bc03d6b00f59c03d630231bc05c6b02319c05c6300f16c03c5700f14f0836f036d9c03b5f00ed5c05b4f022d1c0da6a00e94808a4a0465bc0996e0365ac0796a03659c0796604658c0996200e54c0395202252c0694a0464ec0b93a0464dc0b93600e4b40486b01218c0385b00e14c0484b01210c0483b0320e81183601206c0c81a012064048180460580481301204403d6f00f5ac03d6700f58c03c6fced1b803c6b00f1a803c67ce519803c6300f18803c5f00f17803c5d022dbc05b6b022d9c05b6300ed6c03b5a016d6403b5700ed5803b5300ed4403b4700ed1b31345c1c9bc0da6700e97c03a5d00e95ecc25500e93c03a4d00e91f382450168fc08a370365add216300e56c0395300e52f3714900e50c039410224ec0593334c4ac0486b01218c0385b00e14c0384b0121240384300e1040483b0120cc0482b2500a84c02601204c05d6f0175b805d6d01b1bc03c6b00f1a406c6700f18c03c6101b17c03c5b01b15c03c53016dbc0db6e016db405b5f026d7805b5b016d5c05b53016d4805b47022d1805b450369bc07a6702a97c0aa5d01e95c0da5500e93c06a470168fc05a3701e5ac0d96301e56c0a95301a52c039430164ec059330424ac0486b01218c0485b01214c0484b00e10c0483b0120cc0482b0720a84b02601204c05d6f0175b805d6d01b1bc06c6d00f1ac06c6701b19403c6301b17c06c5d00f16c03c5901b15c06c5500f14c03c51016dbc05b6b016da805b69016d9c09b66016d8c05b61016d7c05b5d016d6c05b5a00ed6403b58016d5c09b56016d5403b5300ed4403b4f016d2c05b4700ed0c09a6f0269b409a6704299409a5f02697409a5702e95403a4f01a91c05a3f0168dc0996b02658c0995b03e564099530265440694b00e50c0593b0164cc0f92b0121ac0486301216c0985a01216404858026158048530121440484b00e10c0483b0120cc0482b0660a84a02601204c05d6f0175b805d6d01b1bc06c6d00f1ac03c6901b19c06c6500f18c03c6101b17c06c5d00f16c06c5701b15403c53016dbc05b6d00edac03b69016d9c05b65016d8c03b61016d7c05b5b016d6405b57016d4c05b5100ed3c05b4b016d1c03b4301e9bc0aa6d01e99c07a6501e97c0aa5d01e95c07a5500e93c06a470168fc05a3701e5ac0796901e58c0a96101e56c0795301a52c039430164ec059330424ac0486b0121a4048630121840485b01214c0484b00e10c0483b0120cc0482b04a0a84902601204c0aa6200e96805a4a0265b80796a01e5980996200e5280b93a02e4d80692d0320e80e8360120640481101b5bc06d6e01b5ac07d6a01b59c06d6601b58c09d6200f1bc03c6b00f19c03c6300f17c05c5e00f17405b6f016dac05b6a016d9c08b66016d8c03b5f00ed7803b5d00ed3c03b4e00ed2c05b4900ed0c03b4200ed040aa6f02a99c06a5f02e97406a5701a95403a4f00e93403a4701a91405a3f0168dc0a96b02a58c0695b01a56406953cc85440394b00e50c0593b0164cc0e92b0121ac0486301a1780485b0121640485301a148048510121400384b00e10c0483b0120cc0482b03a0a80e82601204c05b4e7c09a803a520265b80796a01e5980996201a5580594e02e4b40c81a0120640481802e0580481101b5bc03d6b01b59c03d630171bc05c6b01719c05c6300f17c05c5d01715c05c5500f14c0ab6f026db80bb6b01eda80bb6701ed980ab63026d8806b5701ad5803b4f00ed3806a5601693805a3e7bc5ac0a96301a56c0395301652c0594302e4ec0b93902e4cf301310121ac0486301216c0385301212c048430120ec048390120cc0483101204c06d6f00f5ac06d6700f58c05c6f0171ac05c6701718c03c5f01715c03c5302adbc10b6700ed7c06b57016d3c05b4702a98806a5a01690810a3a02a5bc0996e0565ac0796a05659c0796602a58c0996201a56c0695a00e50c039420424ec0b93a0424dc0b9360164b40486b01218c0485b00e14c0484b01210c0483b0320e84803601206c0481901204c0481101b5bc03d6b01b59c03d630171bc05c6b0171a805c67cd519805c6300f17c03c5e01717405c5701715403c5300f14805b6fcd0db805b6b016da805b67cccd9805b63016d8805b57cc4d5805b5500ed3c03b4e00ed340aa6f04299c03a5f01a95c05a4f01691c05a3f0168f405a37cbc8d5ee16b02a58c0695b00e54c0594b01650c0593bcb84e4059330164c41092b0121ac0486301216c0385301212c048430120ec048390120cc048310120ac9302a11c0980481301b5bc09d6e01b5b406c6f00f1ac06c6700f18c06c5701b15806c55022dbc05b6b026da808b67022d9805b6301ad5c06b56022d5403b4f016d2c06b4700ed0c09a6f02699c06a5f01a97406a5702e95403a4f01a91c05a3f0228dc0996b02658c0695b03e5640695301a5440694b00e50c0893b0164cc0e92b0121ac0486301216c0685a0121640485801a158048530121440484b00e10c0483b0120cc0482b03a0a80e82601204c06d6f01b5b403d6b01b59c06d6500f58c06c6701b19806c6500f17c03c5e01716c05c5a01b15c05c5600f14c03c5201edbc08b6d016dac07b6701ed9405b6300ed7c05b5b01ad5c03b5300ed3c03b4d016d2c05b4901ed1c03b45016d0c05b4101e9bc07a6700e97c06a5701e93c07a4d01e91c0aa450168fc08a3701e5ac0796901e58c0a96101a56c0395301e52c0a94901e50c079410224ec059333484ac0486b01218c0485b00e14c0484b012124048430121040483b0120cc0482b04a0a84602601204c07c5f01f15c07c5301ad7c06b5700ed4c06b4f00ed2c06b4700ed0c08a5f02295c05a5301e93c05a4b01e91c05a4300e8fc05a3b01a8dc03a3302e56c0b95301e52c0794301a4ec039330224ac0592302e1780485b01214c0b85201212c048430120ec038330120ac0482301204c07a6a01e98806a5a00e94808a4a0169080ea3a01e5a80695a0225280b93a02e4d80692d0320e80e8360120840481901204406c5f00f16c06c5700f14c07b5f016d6c07b57016d4c03b4f016d2c06b4700ed0c07a5f01e95c03a4f01a91c05a3f0228dc0795b01e55c0795301a52c0694700e50c0893b0224dc0593303a4ac0e92701216c0485301212c038430120ec048330120ac0e82a03a0980481b01204c06d6f01b5b807d6d01b1bc06c6e01b1b406c5f00f16c06c5700f14c06b6f01adb808b6d01ed7c05b5b01ed5c05b5300ed3c05b4b01ad1c03b4301a9bc06a6e02e9b72a26c01a99c06a6501a98807a5f01e95c03a4f01a91c05a3f0228dc0696e01a5ac0696901a58c06962ca45872816001e56c0795301a52c039430224ec0593303a4ac0686e0121ac0486901218c068620121840486001216c0485301212c038430120ec048330120ac0e82a03a0980481301b5bc06d6d00f5ac06d6701b59403d6301b1bc06c6e01b1b403c5f00f17805c5b01716806c5701715803c5300f14808b6f022db405b6b026da808b67026d9808b65016d8c03b5f016d6c06b5700ed4c03b4f00ed3405b4b026d2805b49022d1c09b4600ed1403b44016d0c05b410269bc09a6700e97c06a5702693c09a4d02691c0ba450168fc08a370265ac0f96902658c0996101a56c0395302652c0f94902650c099410224ec0593303e4ac0486b01218c0485b00e14c0484b012124048430121040483b0120cc0482b0660a84502601204c06d6f0275b807d6b01b59c0ad6302758806c6f00f1ac06c6700f18c05c5f01717805c5d016d9c08b66016d9405b5f02ad7805b5d00ed3c03b4e016d2c05b4700ed0c03b4202a9bc07a6702a97c06a5700e93c0da4d01a91c0aa450168fc05a3701e5ac0a96301a56c0a95301a52c039430164ec059330424ac0486b01218c0a85e01216c0485302a1480484b00e10c0483b0160e8058360120cc0482b0720a84402601204c05d6f0175b805d6d01b1bc08c6e00f1ac03c6901b19c08c6302318803c6100f18006c5f02317807c5b02316406c5702314c09c5202314406b6f022db803b6b00eda406b6700ed8c08b6200ed8406b5f00ed6c06b5700ed4c05b4f016d3805b4d0229bc07a6702a97c0aa5d01e95c0da5502293c06a4700e8fc0da3d01a8dc0aa3501e5ac0896301e56c0a95301a52c0894301a4ec0393303a4ac0486b01218c0485b01214c0884e01212c048430221080483b00e0cc0482b03a0a80e82601204c0ad6f0275b80bd6b01f5a80bd6701f5980ad6302758806c6f00f1ac06c6700f18c05c5f01717408b6f016dac08b67016d8c03b5f00ed7403b4f016d2c03b4302a9b806a5601a91808a367b45ac0a96302e56c0e95902e54c0b95101a52c039430224ec0593302e4a40486b01218c0b85e01216c0485901214c0b8520121440485001212c038430120ec0483301204c06e7e02b9e806e7602b9c805d6e0175b40ac7a0231d803c6e00f1b403c5e01716403c520171440eb6d01ad940eb5d01ad540aa7201a9a806a6801a96808a4a02a5f80a97a02a5d80a9720165680394a03a4e80e93601a4b40686ec701b00486901a188048610321800c83a03a0d8048190120440aa7c01e9d00a93c0264b006d7c01a9c00aa600265f00796802a5800487002e9100e93c 18 262143 7 127 11 2047 22 4194303
def cc_39_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x84715f5397d205eb9272711a4ca6783584345aacd48454912109363c0c8ef0236aa4d70734e1cd10533c10ce0233604cd013163cab352251088021d6945b350e3142e1501f34000f 0x175bc05d6e0175b409c6f02b1ac0ac6702718c08c5fcb11740ac5b00f1640ac57d8d15408c5300f14405b6bd74da805b69022d9f53366016d8c05b61022d5f53356d68d5408b4f016d2c08b47016d0c09a6fc3c9b6fe267bf499408a5f9509740ea57d88956e124f02a91c05a3f0228dc0f96b02658c0f95bd84564089534685440a94b5bc50c0893b0164ccd812b0121ac0486301216f6005a01216404858d7c158048530121440484b01210c0483b0120cc0482b2640a86002601204c05d6f0175b805d6d01f1bc07c6b01f19c07c6302317c09c5d02716c09c5702b15408c53016d9c07b66016d9405b57026d5805b55d10d5005b4f016d2c05b47016d0c07a6f01e99c08a5f02695c0aa4f02a91c05a3f0168dc0796b01e58c0995b02254c0a94b02a50c0593b0164cc0f92b0121ac0486301216c0985a0261580485301212c048430120ec0583a0160d8048330120ac1282a17c0980481301207007a6a03694805a4a00e5780695a01a558039520165280b93a02e4d80792d0320e80e836032068048190120635c01601204405d6f0175b805d6d01f1bc06c6d01f1ac03c6901f19c06c6501f18c03c6101f17c07c5b01f15c07c53016dbc07b6e016db405b5f01ed7805b5b016d6405b53016d4805b51016d3c05b4b016d2805b47022d1805b4301e9bc0ba6d01e99c07a6501e97c0ea5d01e95c07a5503693c0aa470168fc05a3701e5ac0796901e58f5b16101e56c0795302a52c0d9430164ec0593303a4ac0486b0121a4048630121840485b01214c0484b01210c0483b0120cc0482b03a0a80e82601204c06d6f00f5b806d6b01f5a806d6701b59803d6300f58806c6f00f1ac07c6a01b19c06c6600f18c05c5f01717805c5d016dbc05b6b016d9c05b6300ed7c03b5d016d6c05b59016d5c03b55016d4c05b5100ed3c05b4b016d2405b4700ed0c05b4102a9bc07a6701a97c0ba5d01a95c06a5500e93c0da4d01a91c06a450168fc05a3701e5ac0a96301a56c0695901a54c0d95101a52c0694900e50c0d9410164ec059330424ac0486b01218c0485b012164048530121440484b00e10c0483b0120cc0482b0720a85e02601204c05b4e01e5980395e01a5680695600e5480594e02e4b40c81a0120640481802e058048110375bc07d6b01f59c0dd630171bc05c6d01719c05c6501718c05c5f01716c05c5701714c07b6701ed980bb5f00ed780bb5b01ad680bb5701ad580bb5300ed4805b4f016d3807a6601693805a3e01e5adda16366056c0d95301652c0594302e4ec0b93902e4cf581310121ac0486301216c0485301212c048430120ec0b83a0120e40483802e0d8048330120c4048130375bc07d6b01f59c0dd630171bc05c6701718c05c5f01716c05c5701714c0fb6f01ed9c0db5f042d5c05b4f016d1c07a6a03694805a420428e80796b01e5a80d95f00e5781595b01a5681595701a5580d95300e548059430165081093b02e4e81093702e4d80592d0121ac0486301216c0485301212c048430120ec0c83a1700d80481b012064048130120440dd6f01f5ac07d6703758c05c6fd751b805c6d01719c05c6501718c05c6201717c05c5b01716805c57c9515805c53016d9f5a366016d9405b5f00ed7805b5b016d6805b57d64d5805b5300ed4805b4f016d3805b4d0429bc07a6703697c10a5701693c05a470168fc05a3d0168df5723501e5add716365c56c0d95301652c059430164ef561390164cc059310424ac0486b01218c0485b01214c0484b01210c0483b0160e8048390120e0058360120cc048310120ac9702a16c0980481300f5bc03d6e0175ac05d6a01b59c05d6601b58c03d6201b1bc03c6b01f1a806c6701b19803c6301b15c06c5601b15408b6f016dac07b67016d8c06b5f01ad7403b5b00ed6406b57022d5405b5300ed4403b4f022d3405b4b01ad1c06b4500ed0c0aa6f01e99c06a5f01a97406a5702e95403a4f01a91c05a3f0228dc0796b02a58c0695b0365640695301a5440694b01a524039430365040893b0164ccd712b0121ac0486301216c0485901214c0485101212c038430120ec048330120ac1c82a168098048130175bc05d6e0175b405c6f01717c05c5e01717407b6f01edac07b6701ed8c07b5f01ed6c07b5701ed4c08b4f022d3408b4b022d1c0ab45022d0c07a6f01e99c07a5f02697407a5701e95408a4f02291c0aa3f02a8dc0796b01e58c0795b01e54c0894b02250c0a93b02a4cc0e92b0121ac0486301216c0485301212c0884a022118048430120ec048330120ac0e82a03a098048130175bc05d6d02f1bc06c6d02f1ac03c6902f19c06c6502f18c03c6103717c07c5b01f15c0dc53022dbc08b6d022d7c05b5b016d4c08b4f016d2c08b47016d0c07a6601e9580ba4e0228d80b96b03a5a40b96302e5840795b75854d9614b03650c0893b0164cc0b9290121ac0486901218c0486101216c0485301212c048430120ec048331640900481301e9e00481c0179f805e7d0375f407d7901f5d40dd7101f1f808c7d01f1b805c6901f18805c6103716808c5603adf407b7503adb407b6501e9e807a7801e9a80da520229280596a00e5780a95a02a558039520225280e93a03a4d80792d0121e4048710320e80e83603206804819012063510160120440da6c01a9900d93c00e4b00c828d280900481801e9800da5000e5b0069580365400c818d240500ba4403a4f00c82802e0900481802e4e0048480320600b81402e4d0048180860700795001e9a80da5202292b4b13a0161a80d85ed2816b490560361480884a02e0e80b83601e0b40481d0120700dd6f01f5ac07d6703758c08c6f0171ac05c6302317c05c5b02315c05c5303edbc07b67036d7ecf357016d3c08b4701e9a80da520229280596b0165a80d95f00e57b4f15b01a56b4e15701a5580d95300e5480894b02252b4d13b02e4eb4c13702e4d80792d0121ac0486301216c0485301212c048430120ec0c83a1600d80481b032068048190120634801601204c048110175bc05d6e0175b40dc6fd511b407c6b00f1a407c67c9d1940dc6300f1840dc5f01f16c07c5703714c08b6fd4cdbb4236d022d7f5335e016d6c05b59016d4f43352016d4408b4f016d2f3534a022d1f24346016d0c0ea6fd489b407a6792c9970d25fc3097407a57bf09540da4fb3891c05a3f0228dc0796b4705a750163d1c5840795b75454d9514b03650c0893b0164ccd612b0121ac0486901218c0486101216c0485301212c048430120ec048330120ac9602a15c098048130131741095d01717c05c5b01715c05c5302ad7c0ab5b02ad5c0ab5301ed3c07b4b01ed1c07b4304297c10a5701e93c07a4702a8fc0aa3703e56c0f95301e52c0794302a4ec0a93303e4ac0485b04a16b4505601214c0484b01210c0483b0120cc0482b04a0a85602601204c05d6f0175b805d6d01f1bc07c6b01f19c07c6301f17c07c5b01f15c07c53016dbc07b6e016db74436c016d7c07b5e016d7405b4f016d2c05b4a016d1c0ab46016d0c07a6f01e99c07a5f01e95c0aa4f02a91c05a3f0168dc0796b01e58c0795b01e54c0a94b02a50c0593b0164cc0f92b0121ac0486301216c0485301212c048430120ec048330120ac1282a154098048130175bc05d6e0175b409c6f01f1ac07c6702718c08c5f01b17408c5b00f16408c5701b15408c5300f14405b6b016da805b69016d9c07b66016d8c05b61016d5c07b56016d5405b4f016d2c05b47016d0c09a6f0269b407a6703a99408a5f02297408a5702e9540aa4f02a91c05a3f0168dc0796b02658c0895b03e564089530225440a94b02a50c0593b0164cc0e92b0121ac0486301216c0885a01216404858022158048530121440484b01210c0483b0120cc0482b03a0a80e82601204c06d6e02758809a6201a96805a4a0265b80396a00e598099620165680594e00e528039460165080b93a02e4d80692d0320e8540360120640481101b5bc06d6e00f5ac03d6a01b59c03d6601b58c09d6201b1bc06c6e00f1ac06c6700f18c09c6201717c05c5e01717405b6f016dac05b6a016d9c0ab66016d8c03b5f00ed7405b5b016d6405b5700ed5405b53016d4403b4f016d2c05b49016d1c03b43016d0409a6f02a99c06a5f02e97406a5701a95403a4f04293406a4701a91405a3f0168dc0a96b02658c0695b01a56406953d045440694b00e50c0593b0164cc1092b0121ac0486301a1780485b0121640485301a148048510121400484b00e10c0483b0120cc0482b0720a85302601204c05b4e03e9a96e2520265b80395e01a5680695600e5480594e02e4b40c81a0120640481802e05804811 18 262143 7 127 11 2047 22 4194303
def cc_39_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f6023d8088ed200c677f09ce23710519c5064a4d81235ea355dba5504d3e2c4bc791aa93fcdcff003cc60f28139864e60039408db9331ca49fcf2525870c815ad03db206f100037 0x3c5f01b17803c5d01ed7c07b5b01ed5c07b5300ed3c03b4b00ed2803b4700ed1803b4301e97c09a5d01e95c07a5500e93c03a4a00e91c03a46a7c8fe6023700e56c0395700e54c0394b00e5280394700e51803943e144ff8413be084df7f133df84af7d12701216c0485901214c0485100e12c0384a00e118038430120ec048330120ac1282a1b40980481b01204c03d6f00f5b803d6d00f1bc07c6e00f1b78646c00f17c06c5e00f17407b6f01adac06b6701ed8c07b5f01ed6c07b5701ed4c03b4f00ed2c03b4a00ed1c03b4600ed0c07a6f01a99c07a5f02697407a5701e95403a4f00e92803a4700e91a9e23f97c8dc0796e01a5ac0796901e58c0796203e5877c16001e56c0795300e52c0394a00e5180394303e4ec0f93303e4ac0786e0121ac0486301e1880485b012164048530121440384b00e1280384600e10c0483b0120cc0482b04a0a86c02601204c03d6f00f5b803d6d00f1ac03c6a00f1a403c6701b19803c6300f18403c5701b15803c55026dbc07b6b01ed9c09b6301ad7c06b5d01ad6c05b5901ad5c08b5501ad4c05b5100ed3c03b4b00ed1c03b430269bc07a6701a97c06a5d01a95c0ba5500e93c03a47a748fe5e23701e5ac0996301a56c0d95901a54c0695100e52c0694900e50c0394103e4ec0f93303e4ac0486b01218c0485b012164048530121440384b00e10c0483b0120cc0482b0660a86b02601204c03c5f00f16c03c5700f14c05b5f016d6c05b57016d4c03b4f00ed2c03b4700ed0c09a5f03695c03a4f00e91c05a3f0168dc0d95b02654c0394b00e50c0593b0164cc1092b01216c0485300e12c038430120ec048330120aca002a1a8098048130229280996e0165a8059660265880395e00e5680395600e5480394a02e4e80b9360224b40c83a03a0d80c81a012064048180460580481100f5bc03d6b00f59c03d630231bc06c6e0171ac05c6a02319c05c6602318c09c6200f17c03c5e00f16c03c5a00f15c03c5600f14c03c52022dbc08b6e016dac0db6a022d9c08b66016d8c09b6200ed7c03b5e00ed6c03b5a00ed5c03b5600ed4c03b5200ed3c03b4e00ed3409a6f03699c03a5f00e95c08a4f02e93408a4702291405a3f03a8f408a370228d40d96b02658c0395b00e54c0894b02252408943de05040893b0224e4059333f44c40e92b0121ac0486300e16c0385301212c0484901210c048410120ec048390120cc048310120ac0e82a03a098048130229280996e0165a8079660265880395e00e5680395600e5480e93a03a4d80892d0320e80e836032068048190120601181601204403c5f00f16c03c5700f14c08b5f036d6c08b57026d4c03b4f00ed2c03b4700ed0c09a5f03695c03a4f00e91c0ea3f0228dc0d95b02654c0394b00e50c0893bdd84ccdd12b01216c0485300e12c038430120ec048330120ac9f02a1a40980481302ed380996e00e5780594e022528089460165080b92d032068048190120600b81601204403d6f00f5ac03d670271bc06c6e00f17c03c5e026dbc0db6b036d9c09b6300ed7c03b5b00ed5c03b5302ed3c08b4d02ed2c05b4902ed1c08b4502ed0c05b410269b80ba6600e97803a5600e9380ba3e02e8d80d96b02658c0395b00e54c0b94b02e5240b943dd05041093b0424cc0b9290121ac0486300e16c0385301212c0b84a0121240484802e118048430121040483b0120cc048292780a06702401204c0bb49042d040ba4a0265b80996200e578039520164f81093a0424d80593202e4b40b84a02e1180c81a0120640481802e0580481100f17c03c5b00f15c03c53026d7c0bb57026d4c03b4f00ed1c03b4302697c0da5b03695c09a5300e93c03a4b00e91c03a4302e8fc0ba3b02e8dc0ba3303256c0995300e52c0394302e4ec0b9330324ac0c92301217c0485b01215c0485300e13c0384b00e11c038430120bc0482b01209c0482301207c0481300f17c03c5b00f15c09a5f02e95c09a5300e93c03a4700e90c04a3d02657c0d95b03655c0995300e53c0394b00e51c0394302e4bc0b92b02e49c0b92303616c0985300e12c0384302e0ac0b82304206c1081300f17c03c5b00f15c03c53026d7c0bb57026d4c03b4f00ed1c03b4302697c0da5b03695c09a5300e93c03a4b00e91c03a430428fc0ba3b02e8dc10a3303656c0995300e52c0394302e4ef721334a84ac1092301216c0485300e12c038430120ef7103adc00d8048330120ac0482301204c03d6f00f5ac03d670271bc0dc6b03719c09c6300f17c03c5b00f15c03c53026dbc0db6700ed7c03b57a70d3e5a3470369a809a6200e96803a524a4928fc2423708e80996301a5880395300e5480f94f0165380f94b0225280f9470225180f9430165080f93b02e4e80f93702e4d80392d0121ac0486300e16c0385301212c048430120ec0c83a0460d80482101206c0481901204c048110169380fa4d03e91405a42da48e80fa360265b80796a01e5980696200e5780395a00e5580395203e5180f9459644eb6d1360164b80592d0820e811836012064048110120e005a4d01692805a4603e9140996e0165a8079660165880395e00e5680395600e5480594e0165340593adac4d80f92e0164b42083a0460d80581a012064048180160580481103e93004840a68d3b6924a03e9180fa350265b80796a01e5980696200e5780395a00e5580395201653a5914ada05180594203e4d40481901204403c5f00f16c03c5700f14c09b5f036d6c0db57026d4c03b4f00ed2c03b4700ed0c09a5f03695c03a4f00e91e9923f95c8dc0995f03656c0995300e53c0394b00e50c0f93fdb04ec0f937da84cf6712b03e49c0485b01214c0384b00e10c0483b0120cc0482b2740a86602601206c0481300f5bc03d6d00f5ac03d6a00f59f7b56600f59403c6fde91b803c6d00f17c03c5e00f17409b6f036dac0db67026d8c03b5f00ed6c03b5700ed4c03b4f00ed3403b4b00ed2805b49de4d2003b4700ed1b77345dd4d1003b4300ed0409a6f03699c03a5f00e95c03a4f00e93403a4a00e91c03a46dcc9176f244a608fe562370365ac0996300e56d9915900e54c0395100e52c0394adb85276614800e5180394300e5052813b3e44ccdb12b0121ac0486300e16c0385300e12c0384a0121240484800e1180384300e1040483b0120cc0482b26c0a86502601204c06d6e02758809a6201a96805a423688e80996e00e5a8039660265880695a00e5380894a0225180394202e4e80b93601a4b40c83a1900d80481901204403d6f00f5b405d6b0175a406d6700f59406d6301758406c6f01b1b806c6d01b17c06c5e00f16c06c5700f14c09c5201adbc08b6d016dac03b6901ad9c06b6500ed8c03b61022d7c05b5b02ad6808b5702ad5805b5300ed3c08b4d016d2c06b4701ad1403b4301a9bc0ba6d01a99c06a6502697c0aa5700e93c06a470168fc08a3701a5ac0696901a58f6416102a56c0995301a52c039430224ec059333644ac0486b0121a4048630121840485b01214c0484b00e10c0483b0120cc0482b0720a86302601204c05d6f0175b809c6f02b1ac0ac6702718c0ac5f01b1740bc5b00f1640ac5701b1540bc5300f14405b6b022d9c05b63022d5c07b55022d3c05b4b022d1c05b430269b808a5e02a91808a3603e5ac0996302e56c0b95902e54c0e95102a52d711430224ec0593302e4a40486b01218c0485b02e168048590121600b85601214c0485101212c048430120ec0483301204c09d6f02b5ac0ad6702758c05c6b02319c05c6302317c05c5b02315c05c53026dbc0fb67b88d7c0ab57016d3c08b470269880aa5a022928059630165880f95f00e5780a95b01a5680a95701a5580f95300e5480894b01e5280f93b02e4e80f93702e4d80892d0121ac0486301216c0485301212c048430120ec0c83a1840d80481b0120640481301204405d6f0175b805d6d0271bc09c6b02719c09c6302317c08c5d02316c0ac5902315c0ac5502314c08c51016dac09b6a016da408b67022d9805b63016d8408b57022d5808b55022d3c05b4b022d1c05b430269bc09a6d02699c0ea6502297c08a5d02295c0ea5502a93c0aa470168fc08a370265ac0996302256c0c95902254c0895102a52c0a9430224ec059330324ac0486f0121ac0486301213c0484b01211c048430120ec048370120cc0482b0120a80482703a0980481f01204c05c6f0171b805c6d01317404c5c026dbc09b6b026d9c09b63022d3c08b4d022d2c0ab49022d1c0ab45022d0c08b410169ac09a6a0169a408a6702299805a6301698408a4702291808a450228fc05a3b0228dc05a330265bc0996d02659c0e96503a5740894f0225340894702e5140a93f02a4dc0592f02249c0986b02618c0884b03e124088430221040a83b02a0cc0882b01608c0e81b 18 262143 7 127 11 2047 22 4194303
def cc_39_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xb980b980b882b880b586b580b580a5a0893989008900890089008783878087808407840084006b3268855e153b46184604a70480048004800303030003000006 0x4ada1ce89e0128640150b800e15001c2600684473604801ad3c035a7003b4b00768601ed0803d27807a4b00f48e01e90c01d1f806a3b00d46e00e8cc094aa80794f00f28e00e4fc0349baa512f4ce24e00e12c03c2380784300d07601a0dc01c19b9f02f73c056e7009dcd011b9901b73002e0135b8026b6003c6f0078dc00f1b4035b7806b6e00d6da01ad3c035a7003b4b00769200ed0c03da1003b4100d4dee8c9b403535806a6900d4ce01a99403531810a6100f49e01e92c03d23807a4300747e01a8ec0351b803a3300d2de02e5b4034b38069650252aa01e53c03ca380393f00d26ea904bd3309380686e7440d801a1ac0343480686300d0c4e80185cb83000784b00f08601a0ec01c1992c02b1fe04637c06dc992639204c00908002a5b001cb200395c00d2a8e404d00240c38f01400d8be01b17801e2d803c590098ae00f14c03e29003c5100f6be01ed6c03dab807b5300769e01ad2c035a3803b4300f4be01e95c01d27806a4754647e9908dc01cad80795700f2a601a52c034a380394372a27ee504edc889bb8e13371a256e3049c01c2d8048570090a601212c0242380384300907e0120ec0241b8048330090560120a802413b8a02600902e01204c0362f003c5900f8a400f14402497003d6e007ada01b1b803636806c5e0078b201f14801e28813b6d00d6d201ad94085b080696e0172d80124b80343700c86c00d0d201a18806430b8a060007ade00f5b801eb6806c6f00d8dc01b1b40362f806c5e0078b600f16401e29807c520078a201adbc09db6806b6b00d6d201ad9c035b2806b630376c201ed7c03dad807b5700f6a600ed3c035a5806b4700768601a9bc0fd36806a6700d4ca01e97c03d2b803a4f00d48ea888fd3191b80696e0192d801a5ac034b480696300d2c4032585c58b000795b00f2a601a52c01ca180c93b0192660324ac01c2d8048570090a601212c0242380384300907e0120ec0241b8048330090560120a802413b8902600903e01204c01eb7803d6e007ada01b1be0c23737a46d00d8bf06117801e2d803c590078a6ded14801e28c1536f8246da01adac02db4806b6764e6cb03cd8c02db080ab5f00f6b601ed5c055a9803b4f00d69601ad1c01da1c0926f80e4da01a99d6a13280aa5f00f4ae00e93c03523aa123f4c446f0045b8034b59801697f22c6f8c589e98b0ba516000f2b602a54c034a58039432562763f84cc6f095b9606e0090d60121a402431b880620090c20121800242d80485300909600e10c0241d8048330090562840a8378130048130078be00f16c01e2b803c530156be02ad6c055ab80ab5300f69e01ed2c03da3807b430154be02a95c03d27807a4754047e9848dc054af00a95b0152a602a54803ca580794301f27603e4cc07c9580a85e0090b601214c0542900484b0090860120ec0241980482b0250541b809802409807c6870649801210004cb60039640072b8e04551c009a004818 16 65535 7 127 11 2047 23 8388607
def cc_39_29 : Nat → List (Nat × Nat) := unpackCursorV4 0xea03a80e80b29ec41b100c20afc3bf02fc0bf02fc0b722466910244090063827955e407901e407805e006744f2b3b04a1316484c3004c000 0xef8933bd240f295bb8256201f1a807c6601b16806c56f08d390834df2493bc824df1093270245f0c90aad23d9b48d40594e0165340593ef084e405932ee04c7ae12aea049bbf04e012127bc0420121040484029c0a8740260265b00396401a57003954ed84d004818ee4533b51340120e0a60281c8093b645ee011480593d0164e805936ed44d7b402aecc09bba56edfd58805a4d01692805a46ee09140996e0165b40a96c00e5a803966016594039640165880395e0165740395c016568069560165540695400e5480594e0165340593d0164ebb71360164d7b21344204b80592d2900e8710360160680481901206005816012046aa23c51493004840ec15bb7e562aa4d3baf24aeb891ba72350265b80396a00e5980996200e5780695a01a5580395201653a7114aeb451805942e9c4d4048190120466c134ead5bb7d56201eda807b6601ad6806b56016d3baa34a9c0d1805b429ac91ba723eea452ba8146e9c4a4048390120c406c5ff4917803c5b01b15c03c53df11480ab5f01ed6c07b5702ad4c03b4f01ad2c06b4700ed0c0aa5f01e95c03a4f01a91ea823f9a88dc0395b01e55c0a95301a52c0694700e50fcf13ff2c4efbb137ec44cfac12be9849c0485b01214c0484b00e10c0483b0120cc0482b28c0a87002601206c0481303219003c5d01716403c5501f14406b5d00ed6406b5500ed4406a5601a95407a4a01e91806a3a01a8d81296502e5740b955e901652d05101a8fc03a3b00e8cc0793f01e4ec0793701e4cc0392f01a4ac0692700e48c1285501e0fc0783700e0bc06827a9807e6801704ada00b93c01a0c006c5e01f14812a6501e5680795201a528039424bc4e9011323844a80385a01a1280583e4b40eba10360160c80b82a02e0980681d 14 16383 6 63 11 2047 22 4194303
def cc_39_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xc102e09b802d82b602d02b402a8aa80a982a30dab942a10804200b162c00ac12b0045a0f083420a0c2800a0028006100c303000c00300003 0x3de35c01a96006a504d09210924001657008948f6c50004850f70533da134016533da144016973db25402a5f00397400e5b006964f64513d813c0224b00481801a9500482802e913d613c01a920e623802e4e006d6f03f5b803d6b00f58c0fd6202b1bc07c6b01f19c0ac6300f17c06c5b01b15c03c5302adbc07b6700ed7c06b57abcd3e7434701e9a80aa6201a96803a524cc929072423948e80396b00e5a80695b01a56be214f01653bdf14b02252bdd14702251bd714301650bd513b02e4ebd413702e4d80692d0121ac0486301216c0385301212c048430120ec0c83a1e80d80482101206c0481901204c0481100f17c03c5e00f17407b5f01ed6c07b5701ed4c06b4f01ad2c06b4701ad0c07a5f01e95c06a4f01a91eae23f9cc8dc0395b01e55c0795300e52c0694701a50fd113ff384efca137ee84cfb012beac49c0485b01214c0484b01210c0483b0120cc0482b04a0a87902601206c04813f455bb85562016da807b66016d6806b56016d3805b4d0169366e2450168f7d023501652bcd149016518059410164d9441350120e4048312ac0a878026ee4513ce56ee1158805a4ef34937c224501690baf23aea48d80996e00e5a8039660265880395e01a5680695600e54944146f085167113af304d80592e0164b4aa03a1dc0d804819012047c724c012103c104cef8100048302a40a075024f1d17b83452f180bbc5022514933c004cef410004b4cf04533c0140 14 16383 6 63 11 2047 22 4194303
def cc_39_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x888388808703828981036b2c6b005d9b5d804f1d4e024d024314430043003f083d043c813c803c803b03360a34832f8a2d842d802b8408470487040102040004 0x7ac4f002e4d0024381451600170d803218002e3c008b7c7fa6e0ff0930a20b80069407420f80321c00242000ba7c0170f80321c001f3f003e7d00dafc01b5f407ebe006d6e007ad201f58801eb0c0047d00d8f201b1d5ffa38bfe37d00d6ea01a9e80353c007a6a00f4c401a96801d2913624a21448439c8e801cb500695a00b29c4c0529fd8a30059421c4274fe84d80349680687e7400f80121e4034390048710190e00320e83f81b00482100903201204401eb6805d69007aca01f58403636803c6900d8ca00f1840362f007c5200d6cc01ad9403dad007b5600d69401ad193c136bf826500b2d2fc0594840b0bf113d7d826a0121a40243081282a0fc04c01b5b801eb4807d62007ac20171a803e33005c5a00d8ac01edb801db5003b6600b6c400ed7802dad006b560076a4016d3802da6805a3d7ec46a016535f58a29081397da26a0164c40241c8048310250541f409803536004860009ad804a55001eb6806c6d00d8bc00f16403e29003c514f06da016da5fa1b2805b6100d4cc01e958035232b123e7ca24afcc1b8024348128620090c2012181e8abe3f147c00b8e0fc0df002dbc006b7473e0f8e541c1e72be13217c73c0f8e501c0024183c746c73a0d8e4c181e52be005c7800d8e8fb51c1f61be3eb3707d4498e701f1c883800484076c8d8e6c1b1c80303ba57c20c2f802a5b001cb200395c00d2a8fa04d1cd03e38e070009030ec15f0720be39907c71a0e0ead5f1f293e39807c7180e000f5bc01eb7003d6d00d8de01b1b803636bd246c00d8be01b17801e2d803c590078a601f14801e28806b6f7ee6da01adac035b4806b6700d6ca01ad8dfa9b0807b5f00f6b601ed5c03da9803b4f00d69601ad1c01da1806a6f7e44da01a99c03532807a5f00f4ae00e93c03523ab023f4ec46e00e56c03cab80795300d29601a51c01ca1bef13f7dc276fa44ddf3899be612b7c824e01a1b9cb83600486b0090d201218c034310048617160c001216c0242980484b0070860120ec0241980482b0250541ec0980240d80481326a4b001694003524005a407c22b0016540044a23dc14400b4d800e9700352a0048287c24b8022951f009e00592c 16 65535 7 127 11 2047 23 8388607
def cc_39_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xc089d7326ad193f2f921b41101d16ee5867084b18d98b02bb944c6325619270878b63b029c624dd0c6e013583156ac9e1a35b31ac00ae50550429821107814e8050a0005 0xaa620074b402292802cb700796a00f2cc01658801caf00395a0072ac00e54801ca500b93a01726c0224b40641d00e83600903201204401eb7803d6b007ace00f58c04637805c6e00f8d601f1a803e33806c6600b8c601718801e2f803c5e0078b600f16801e2b803c560078a600f148045b7805b6b00f6d401ed9c03db3005b630076be00ed7801dad803b570076a600ed4801da7803b4e00769a02a9bc03d33803a5f0074ae02293c05d26808a4701148a0168fc0451b80796b0152c600e56c01ca980894b01129202250e0f0a080893b00b26603a4ac024358048630070b600e14c0442700484b00909201210c044210048410090800120ec0241980482b01d05403a0980240980aa620074b404290803cb300395e00b29c022528044a300594201525a01206402408803d6f007ace00f58c03e33806c660078be00f178055b7807b6b00f6ce02ad8c01daf803b5b0076ae00ed4c055a7808b4d015696016d24055a3808b45015686016d0403d33003a5e00749c01e5ac054b180395b0072a602a52c054a480a9438382820424ec0849980486b0090c600e16c01c2980484b00909201210c0242080483b00906601204c01eb780ad6e007ace00f58c01eb100ac6f00f8d601f19c05631803c5f0078b600f15c01e2980ab6f00f6ce00ed7c01dababa34f50668e01e9a801d2900796b00d2d400e54c01ca900a94f00b29c02a52c044a500a94701128c02a50c02ca100a93b01527402a4dc05c9b00392d0090d601218c01c2d80385300909601210c0241d80c83a02306c01206c0540d00481900903002a05802409804811007adf0855b801eb6803d67007aca00f58c01eb1003c6783e8cc00f19401e2f803c5e0078ba02adbc03db5807b670156c600ed7c01dad803b570076a600ed3c01da6803b4b00b69200ed1e0e9a2803b4300768202a9bc03d33803a5f0074ae00e93c01d26803a4783648aae48fd4111b80796b0152c600e56c01ca980394b83429200e50c01ca093713b2162663a04ac024358048630070b600e14c01c2580484900708600e1040241d8048330090562b00a844813004813007ade00f5b801eb6803c6f0078be00f17801e2e806b6f00d6d601ad9c035b1807b5f00f6b601ed5c03da9806b4f00d69601ad1c035a1806a6f00d4ce01e97c03d2b806a4f00d48eae08fd4091b80696e00d2d601a5a4034b180696201f2c2f4858003cad80795300d29601a50c07c9d80f93301f25601a1b80243580486300d0c401216c0242980484b0090860120ec0241980482b02505422009802409805e7c0174f90185f1fc0b800b87c0270e0f809c002cb800596c00f2c800e570034aa3a407c0190e001206002f3f005e7d00bcf800f5f801ebe803d6d00bad200f59403eb0806c7e00d8fa01b1b401e34806c650078c201b17801e2c807c520078a201ade802dbc806b7800d6ec01add4035ba005b7100d6cc01ad9403dad007b5600d69401ad1a0713e806a755004db05c994034bf40517c00d2f201a5ca000b8bf717082c2d24c05840343f3a307c0090f201a1c8024388138700090d20121840941508702600903802292802cb700796a00f2cc01658801caf00695a00d2ac00e548034a500b93a01726c0224b40641d00e8360190340120640240c41401600902200f5bc01eb6805d6b00bad201f59c01eb2808d6300bac201b1bc03636803c6b0078d201b19c03632803c630078c201b17c01e2d806c570078a601ad9c035b3006b650116be016d6c03dad007b5700f6ac016d4c01da7805b4b00d69401ad1c035a3003b430114de0229b40453380ba650154be01e95c01d27806a4700b47e0228dc044b5c131690112c602258403cad80a95300d29600e50c0449d80593301d2560121ac024348048630090c201216c0242980484b0070860120ec0241980482b01d05403a09802409808b7c0174f80565f1fb0b800b87c0370e0f609c0044b801087c0190e000f9f801f3e806d7e00dafa01b5b801eb4807d62007ac20171f402e3d005c7900b8f001b1d802e3a806c7400b8d401f19802e2d006c5600d6fc016df4045be007b6e0076d400ed9802db1003b5e00b6b401ad5801da9005b4e00b69a0429f40353a805a3d82246a01a5f80acbe00697900d2e4ffc5c5fa8b841013900b26201a1f80843e00487900d0e40121c40dc3800483900906204a0a843013005e7c00b6f0022dd005d3200487000bcf8022db0085b0006a7c8082d8fd05800243800b86c0270c0f589c003cb20069540170f80321c00240c004924816af80135b0034ba0129548060f8fcc1c001ebf003d7d007ada01b1f80363e806c6d00d8bc00f16403e29003c5181c6fa01ade4035ba810b715006da016da6069b2805b6100d4ec01a9d003533007a5600d48cad88f8034bf40217c00d2f201a5c9ff0b8bf21708182d23885840343f00b87c0090f201a1c80243881f8708140dc0121a4094310048610090c002ed3803cb300695600b29c022528044a300594201725a0320680240c80481801702c01204401eb7803d6d00d8de01b1b40362f803c5b0078a602edbc045b680bb6b00b6d202ed9c045b280bb6300b6c202ad7c03dad807b570156a600ed3c035a5806b4700768601a99803d2b006a4601747c02e5ae040b480b9630172c201e56c054a980694b0072860424ec0849980b86e0090d60121a40243180b8620090c20121800242d80485300909600e10c0241d80483300902600f17402e2c803c5500f8a201ad7401dac806b550076a201a9580352a807a4a00f48c01a8e80351b27b15d80c2aa0121640242880c81a10402c01a5b002430004c5c02508800f174035aea7b25d00b4b301095402d2880695600f28c01a4d95a09740305e0090b20321480242880485000dadc4fd5b001e37803c6e0078da01adbc035b7006b6d00d69e01ad3801da5803b4900768601ed0801da0806a6f80a4da01a9ac03534806a6700d4ca01a98c0ad30807a4f00f49601e91c03d21803a3f00d47601a8dc01d1980696f8042da01a59c034b280794f00f28e00e4fc0349bab312f4f224e01a1b9d103600486b0090d201218c034310048610190c001212c0242180483b0070660120ac0241180481b019034204059f013c10827000b2f0016530044a23d824800b480016571fe8aa008948 17 131071 7 127 11 2047 23 8388607
def cc_39_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xce81c396a0c6998e822f69b148c22e3523160046 0x240e00da6a0074a402292804cb700596a00b2cc02658801caf00695a00d2ac00e548034a500b93a01726c0224b40641d00e8360190340120640240c42801600902200f5bc01eb7005d6b00bad402359c02eb3008d63007ac401b1bc01e35806c670078c601b17c0362e803c5b0078b201b15c0362a803c530078a2022dbc045b7005b6b0116ce016d8c04db1006b5f00d6bc01ad7401da7805b4b00d69401ad1c035a3003b430134de03699c0452f80ba5d0114ae02295401d27806a4700b47e0228dc06cb58099630112b6022564044a9c2715100d29600e50c0449d80593301d2560121ac0243180485b0090b201214c0242880484b0070860120ec0241980482b01d05403a0980240980da6a0074a40265b8034ab00594e01129402251802ca100b92d0190340120640240c00b81600902200f5bc01eb7003c6b00d8ce00f18c0362b806c550136de036dac06db3809b630176be022d7405dad805b590176ae022d5405da9805b5100769e01ad2c035a3803b430134dc01a9780352300d96b0132c602e56c05cac80b95384a2a201a52c01ca181093b0212660121ac0243180485b0090b201214c0242880484b0070860120ec02419804813007ad601b59c01eb1809c6f01b8d603719c04e31803c5f00d8b601b15c01e29809b6f01b6ce00ed7c035ababe34f51068e0269880352d0039630072c401a56c034ad00d94f00b29c03652c044a500d94701128c03650c02ca100d93b0172740364dc05c9b00692d0090d601218c0242d80385300909601210c0241d80c83a11a06c01206c0240c80481300902200f5bc01eb7003d6d0078d70851a801e34806c678308cc00f18c01e30806c578308ad07d15404db780db6b01b6ce026d8c035afb2c35d01b6b6016d6406dabc2635500d6a6016d4401da7806b4b00d68e00ed0c04d3780da6700d4beb6497406d2bc2425500749e01a91d5e91fa8723701b2d602658c06cadc2315900d2a65e4544034a599a1490072865c85049d09d90f1331d62560121ac0243180485b0090b201214c0242880484b0070860120ec0241980482b15a05423009802409803d6f007adc00f5b401e33806c660078ca00f15c04e2b003c5570c8a801edbc03db5807b6700f6c601ad7c04dad809b5700d6a600ed3c01da5803b4700768601e9bc03d33806a5f0134ae00e93c01d23abc23f50c46e01e5ac03cb180995b00d2a600e52c054a480394300728203e4ec07c9980f92b0090d601218c0242d80485300709600e10c0241d80483300905604a0a84581300481300dadc00f58803d35003a620074b400e9489c92510e2421d447400e56802ca700894a01128c01650805c9d00b93600d25a0320e808c1b00482100903201204401eb7803d6e007ada00f1bc03637003c6d0078be01b17801e2d803c590078a600f14801e28806b6f0116da01adac02db4806b6700d6ca01ad8c02db0807b5f00f6b601ed5c03da9803b4f00769600ed1c01da1806a6f0174da01a99c03532807a5f00f4ae00e93c01d23abb23f50a46e01a5b8034b580696900d2c601a58a100b093f16000f2b601e54c01ca58039432702764304cc7489580686e0090d60121a4024318068620090c20121800242d80485300709600e10c0241d80483300905604a0a845013004813 16 65535 7 127 11 2047 23 8388607
def cur_39 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_39_33 (Nat.sub p 1056)) (cc_39_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_39_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_39_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_39_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_39_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_39_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_39_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_39_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_39_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_39_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_39_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_39_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_39_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_39_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_39_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_39_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_39_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_39_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_39_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_39_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_39_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_39_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_39_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_39_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_39_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_39_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_39_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_39_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_39_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_39_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_39_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_39_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_39_0 p) (Nat.blt p 32)
def f_39 : Nat → Nat × Nat := unpackForestF 0x21401684e54611b5584a54611a5584656400c5f8355ba1016183519a0f141834d160e1418349160d14900316dc445e82c9960b169710dbe0a0168265a5c436d8208d608139710d8e0537d814d96051698175f20506e7109be041697109b6031558049b601a5580617a0116d7105b9fd47d7f51c5fd37d7f8dc1fe24c7f4519fd13671058dfc2657c8db5fb2357c8d85f9b657e61b9f226d7e11f1f837c7c84fdf213b7d51c1f537c7d4dc1f524c7c84ddf41347c84cdf212b7ca9f1f2127710589ea14f7c0971f013c7a852def35c7a851dee14c7b0951ed1447b0511ec13c7a850deb13c7a84edea137710585d345e7a15b9e823574c4fde656e798935e613674c4edde56e778939de24d78b179e282e78a089de24c778909de139780531e0140778139dea4c77a901de04274c4ddd956e772531d92457644d9d9c5e7664d5d982a766099d913474c4cdd6d6e75a929d6a4675a519d312b74f5b9d3b4a74e529d394674e4a5d3127710581d205972e9b5cb86c7420d9cb8617300bdcc02b73a4f1cc027736091cc02373006dcc01772e181c406e7184fdc613b724931c904c7184ddc793471e051c61337184adc6127712581c5060712099c406200315dbe46c6fa4fdbe93b706931be937700551c01346fa4cdbe92b6fa49dbe1606cd599b346e6ccd21bc1416ccd15bb1336ccd11ba1416cc915b81336e00e9b80366cc911b31496da4d9b393b6d64d9b39336d0929b41466ce4adb314800314db21616bf155afa556be565af85a6be15800b5f6ad1b9ae0166b6585ab3666acd59ac1316ac8d5ab139002d6da3c6d68ed79a3a6d6a2059a396369056da41576904eda41376924e9a485a692159a401668e58400b5768a159a236c67b1999eb6e6825459eb5667e4c59ea3567a4e400b5366f1b99d16166f1999ba4566e52400b4f65d1999736e65cd999915165cd599813165c8d597139002d2d8d56e6355a99426c650585941606355998d562634da98d3666349758d15363c5ad8f16763c4ed8f1376345458e0516341798d052002d1d89b6e62e58589b6662a4c589a356264e400b4362258581c55606db58757c606d9d81b65606d558516161119184149606d3d82a5860a5618245f60656400a5f5d31b574b6d5ff5f174b5f5d2d7574b555f65257c5705f25f17c1515d2d1d74a5e5d258d792605e45b1791605d515d7515b5d455d7514b5d451d7585a5d6159750165d258400a575b71b9731615b7199721615c5191711695b6dbd6db555b6d156ea685ba5a16e46f5b652400a4f5815b96056a5aadb16a9615aa581605665815896914959f5c16816c59e5c560367580d756034d580d156026658054d6327058c5f16317058319d6096b58259d6094b58251d6015100291d5f1695175bd5d67e5755d95d1595175ad5156e544df95127e5689f15a17c5445f958b7c5629f1511725445c554d6e552515549395524d5552445524a55117054a9f15287c54a1c15107e5465c15107251759d4fd7c53e5c14ce765335f94c9595344e54d12953256145d63516db94b01652a58545b6652654545b565195bd4656b51e9c14656751a961465635164e400a3f5111a5441693e55bd41e7e5075d941c59506564f956b4c75b931c7e4c71c931c714fa4e531c704f4df13d3704c65f93bc7c4ef1c1319724ea571319714d75b93594d4d6525359454d65053593d4d64d5361344d6495319704cedc13387c4ce1c13187e4c91c1321704c61c8f95674c15f1301704af9d92bd7e4af1652e1394af1612b9594b05252c1414ae560f95634aa560f946e4a19e5286714a0d99281393e51ad271393e51a9261613e519922e7948b9c52416048ad9922b5d48a4e4f94633e51891cd7a47f1e11fc6847e5a11cb7e47a4e11cb7a472dd91cb724724e4f945b46e4e4f945a4655a119560464545191503e5159184644555c91537e4591c116460454dd9151393e514d0fd7a43f5c90fd6a43f5891247843e5f91146043e5d91045043e598f914343a9a0f9d6f3e75ad0c2704305f10c1703e759d0a2584285610a1543e758cf996f4209f10813c3e65acf996741a5b1042744105b1051644105910413c3e658cf995f4089b10213c3e656cf9957402570fe2643f85f0ff1543f85d0fe13c3e654cfa06e3e81a8fa0663ee150fa0623e8168fa0563e6058f91410028dcf82403ded14ee45b3dadb4ee4573d71b4ee3573b8d3cf12523ca5b4f29653ca058f12503c4578f11523b8d1cefa3f3be8dcee1563b8518ee13600256cec3453b20d8ec1443391aceb37d33919ce9b553a6550ce45f3a2530e7b4539e510ce45339b1f4ce367395154e5154338d7ce4145338d3ce115e384574e115c386590e1152338d1ce0245374d34df345374934dd23f377180dd237338558dbb5536ed14ce14f366d74d9b4d366d14ce147338518d545a35e570d5456354d58d6244354558d50463384dcce13634ad3cd315c34ad1cce12d346110ceb4f342170ceb4733c8f4cf23533a118ce01600254cba56e2e9588cc3452e91accb37d2e919cca47d2e8d9cc8e7e3239c8ba34f3199f8c6672318578c61522e8d1cc4b4f312d1cba26a30a8fcc346830a8dcba16e302d3cc115c302d1cba16a2fc8fcbf2372e8598bd34f2f6570bd3472e8588ba1462e84d8bab4f2ead1cba01600252c9e56e2e0d94b81642791bcb6a402da530b53452d60f8b514427918cb34652ce178b3164278dbcb267e278d3cace7e2c2590aca522b95b8ae1552ba150ae0162b2940ac95e2b25709e3472aad3cab25c2aad1c9e2622a48fca92372785b8a825527ed74a735527e9749fa3f2951c0a514027e8dca023f2808dca013f28a930a01372864d0a01332804aca012727e5809e1662785189e13600250c88d6f2729c09c5762235ac962722685349a1452589c0991702585f89617225a5c09687c25a1c09607e22359c94b5425296088d6324e9c093565222dbc9257d222d9c912702435d888b5f23f9e888b572225b88896a22259888962222568889562255bc8956b22a5c089567226560895632224d80093b1db5bc86a7021a5f0865761db5ac7fa722109148412e1fe9c0831701fe5f8819622061b87f97c2005c08007c1fe1f876d671f51507d2581f65287d1541db58c7696e1da598769561dd5bc7756b1e4dc0791701dd59c77b581de560775631da4d80093315f5bc752701d35d857d6b1be9c8731351be9c0721701be5f86f9721c05c07007c1be1f857d671b91506e25815f58c6d2701b359457c6f1af5f457c671aa9c06a57615f17c6967a15f15c65d6f1975ac6727019759c6625819758c57b4e18d5bc6356b18d59c6356315e9285796e15e5a85796615e5885795a15e5585bd6f16f5ac5da701765f05bd671709605c15416f58c5794a1615bc5856b1665c0585671625605856315e5180092b11f17c47c5b1484fc5213b1509305404c1484dc5293414a050521331445805106c11f15c4e348138d104e2441385204e04411f14c4d05411ed7c4c03411ed6c47b5711ed4c47b4f11ed2c4905c11ed1c4803411ed0c0082a11a1640145f1155b84546600516c3845e0e0dbc3836310ad84382620e09804126d0e01b8403700e018c3e36d0f8d843e2600e0188380610e31783883f0e20ec3aa400ea530388370e40f0390240e20cc3806000515c36c6c0da180335660cd1b8333480ccd10332480cc5103304800514c320610c315430a580c21640135f0b91b82e3560b88e02e039004d6c2c46d0b05b02c061004d5c2b36c0a31982a0510a2d58289340a20e40135309b1b826c6609a5100134f0911982436e090d9824039004d2c2156a0855882136a08494021051004d1c1f36e07cd981f238004d0c1d45b07515c1d05600416c1c04405b1ac1b27c05b19c1685605a13c1925c05a11c1804e05a0f41683c05a074010530495b81246b0529f0124670485a81206a0481881203c00412c0b56e0421900b46f03e0f00ea4403a1100b46302c5880b06e030d740c06002c1980b02400410c07d6f0265c007d6701e1b80786601e1580103b0075bc059700161f001d670061b8018660061580245f00a180024570060f0010330020980003f 11 11
set_option maxHeartbeats 0 in
theorem rc_39 : dagCheckRootsV4 fullMask g_39 ep_39 1065 bds_39 (dagTraceF fullMask rootStock 10 f_39) (cur_39 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_22 : treeBlockF 704 736 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_23 : treeBlockF 736 768 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_24 : treeBlockF 768 800 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_25 : treeBlockF 800 832 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_26 : treeBlockF 832 864 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_27 : treeBlockF 864 896 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_28 : treeBlockF 896 928 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_29 : treeBlockF 928 960 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_30 : treeBlockF 960 992 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_31 : treeBlockF 992 1024 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_32 : treeBlockF 1024 1056 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_33 : treeBlockF 1056 1065 (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) = true := by decide +kernel
theorem nj_39_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_39_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_39_1 h1 h2)
theorem nj_39_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_1 (fun _ h1 h2 => treeBlockF_at nb_39_2 h1 h2)
theorem nj_39_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_2 (fun _ h1 h2 => treeBlockF_at nb_39_3 h1 h2)
theorem nj_39_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_3 (fun _ h1 h2 => treeBlockF_at nb_39_4 h1 h2)
theorem nj_39_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_4 (fun _ h1 h2 => treeBlockF_at nb_39_5 h1 h2)
theorem nj_39_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_5 (fun _ h1 h2 => treeBlockF_at nb_39_6 h1 h2)
theorem nj_39_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_6 (fun _ h1 h2 => treeBlockF_at nb_39_7 h1 h2)
theorem nj_39_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_7 (fun _ h1 h2 => treeBlockF_at nb_39_8 h1 h2)
theorem nj_39_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_8 (fun _ h1 h2 => treeBlockF_at nb_39_9 h1 h2)
theorem nj_39_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_9 (fun _ h1 h2 => treeBlockF_at nb_39_10 h1 h2)
theorem nj_39_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_10 (fun _ h1 h2 => treeBlockF_at nb_39_11 h1 h2)
theorem nj_39_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_11 (fun _ h1 h2 => treeBlockF_at nb_39_12 h1 h2)
theorem nj_39_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_12 (fun _ h1 h2 => treeBlockF_at nb_39_13 h1 h2)
theorem nj_39_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_13 (fun _ h1 h2 => treeBlockF_at nb_39_14 h1 h2)
theorem nj_39_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_14 (fun _ h1 h2 => treeBlockF_at nb_39_15 h1 h2)
theorem nj_39_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_15 (fun _ h1 h2 => treeBlockF_at nb_39_16 h1 h2)
theorem nj_39_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_16 (fun _ h1 h2 => treeBlockF_at nb_39_17 h1 h2)
theorem nj_39_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_17 (fun _ h1 h2 => treeBlockF_at nb_39_18 h1 h2)
theorem nj_39_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_18 (fun _ h1 h2 => treeBlockF_at nb_39_19 h1 h2)
theorem nj_39_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_19 (fun _ h1 h2 => treeBlockF_at nb_39_20 h1 h2)
theorem nj_39_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_20 (fun _ h1 h2 => treeBlockF_at nb_39_21 h1 h2)
theorem nj_39_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_21 (fun _ h1 h2 => treeBlockF_at nb_39_22 h1 h2)
theorem nj_39_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_22 (fun _ h1 h2 => treeBlockF_at nb_39_23 h1 h2)
theorem nj_39_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_23 (fun _ h1 h2 => treeBlockF_at nb_39_24 h1 h2)
theorem nj_39_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_24 (fun _ h1 h2 => treeBlockF_at nb_39_25 h1 h2)
theorem nj_39_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_25 (fun _ h1 h2 => treeBlockF_at nb_39_26 h1 h2)
theorem nj_39_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_26 (fun _ h1 h2 => treeBlockF_at nb_39_27 h1 h2)
theorem nj_39_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_27 (fun _ h1 h2 => treeBlockF_at nb_39_28 h1 h2)
theorem nj_39_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_28 (fun _ h1 h2 => treeBlockF_at nb_39_29 h1 h2)
theorem nj_39_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_29 (fun _ h1 h2 => treeBlockF_at nb_39_30 h1 h2)
theorem nj_39_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_30 (fun _ h1 h2 => treeBlockF_at nb_39_31 h1 h2)
theorem nj_39_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_31 (fun _ h1 h2 => treeBlockF_at nb_39_32 h1 h2)
theorem nj_39_33 : ∀ i, 0 ≤ i → i < 1065 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := block_join nj_39_32 (fun _ h1 h2 => treeBlockF_at nb_39_33 h1 h2)
theorem nc_39 : ∀ i, 0 ≤ i → i < 1065 → (dagCheckNodeV4 fullMask g_39 ep_39 bds_39 1065 (dagTraceF fullMask rootStock 10 f_39) cur_39) i = true := nj_39_33
theorem lb_39 : LowerBin fullMask rootStock g_39 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_39 kn_39 sub_39 gl_39 rc_39 nc_39

def wg : List Gate := [⟨GateOp.or, [1, 0]⟩, ⟨GateOp.or, [1, 5]⟩, ⟨GateOp.or, [5, 0]⟩, ⟨GateOp.and, [3, 2]⟩, ⟨GateOp.and, [8, 3]⟩, ⟨GateOp.and, [0, 1]⟩, ⟨GateOp.and, [7, 9]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [4, 12]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.and, [15, 6]⟩, ⟨GateOp.and, [16, 13]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4007716992 * 2 ^ 32 + 3940599936) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4007716992 * 2 ^ 32 + 3940599936)) (12 - 1) := by
  rw [show canon fullMask (4007716992 * 2 ^ 32 + 3940599936) = g_39 by decide]
  exact lb_39

end PEqualNP.Outside.L_meta_87981

theorem PEqualNP.Outside.L_meta_87981 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4007716992 * 2 ^ 32 + 3940599936) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4007716992 * 2 ^ 32 + 3940599936) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_87981.table2_from_lowerBin (4007716992 * 2 ^ 32 + 3940599936) 12 PEqualNP.Outside.L_meta_87981.root_lb PEqualNP.Outside.L_meta_87981.wg 17 rfl PEqualNP.Outside.L_meta_87981.wfits PEqualNP.Outside.L_meta_87981.weval
