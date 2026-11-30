import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88297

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

def m_0 : Nat := 0x22222222
def s_0 : List Nat := [0x2020202, 0x220022, 0x2222]
def g_0 : Nat := 0x20222
def ep_0 : Nat := 0x2200000000000020020000000000002020000000000000000000000000000000000
theorem epk_0 : ep_0 = edgePack 0x22222222 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0x22222222 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_2 : Nat := 0xc0c0c0c00000000
def s_2 : List Nat := [0x404040400000000, 0xc000c00000000, 0xc0c00000000]
def g_2 : Nat := 0x4040c00000000
def ep_2 : Nat := 0x408000000000004000800000000000000000000000000000000000000000004040000000000
theorem epk_2 : ep_2 = edgePack 0xc0c0c0c00000000 g_2 := by decide +kernel
def bds_2 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_2 : KnownBin bds_2 := by intro b hb; simp [bds_2] at hb
theorem sub_2 : ∀ b ∈ bds_2, 0xc0c0c0c00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_2] at hb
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

def m_3 : Nat := 0xaa00aa
def s_3 : List Nat := [0x220022, 0xa000a, 0xaa]
def g_3 : Nat := 0x2002a
def ep_3 : Nat := 0x280000000000000000000000000002000800000000000200200000000000000000
theorem epk_3 : ep_3 = edgePack 0xaa00aa g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xaa00aa &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xaa00aa00000000
def s_4 : List Nat := [0x22002200000000, 0xa000a00000000, 0xaa00000000]
def g_4 : Nat := 0x2002a00000000
def ep_4 : Nat := 0x28000000000000000000000000000200080000000000020020000000000000000000000000
theorem epk_4 : ep_4 = edgePack 0xaa00aa00000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xaa00aa00000000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_5 : Nat := 0xaaaa
def s_5 : List Nat := [0x2222, 0xa0a, 0xaa]
def g_5 : Nat := 0x22a
def ep_5 : Nat := 0x28000000000000020800000000000002200000000000000000
theorem epk_5 : ep_5 = edgePack 0xaaaa g_5 := by decide +kernel
def bds_5 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_5 : KnownBin bds_5 := by intro b hb; simp [bds_5] at hb
theorem sub_5 : ∀ b ∈ bds_5, 0xaaaa &&& b.1 = b.1 := by intro b hb; simp [bds_5] at hb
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

def m_7 : Nat := 0xff00
def s_7 : List Nat := [0x5500, 0x3300, 0xf00]
def g_7 : Nat := 0x1700
def ep_7 : Nat := 0x60000000000000012000000000000001400
theorem epk_7 : ep_7 = edgePack 0xff00 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_7 : KnownBin bds_7 := by intro b hb; simp [bds_7] at hb
theorem sub_7 : ∀ b ∈ bds_7, 0xff00 &&& b.1 = b.1 := by intro b hb; simp [bds_7] at hb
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

def m_8 : Nat := 0xff0000
def s_8 : List Nat := [0x550000, 0x330000, 0xf0000]
def g_8 : Nat := 0x170000
def ep_8 : Nat := 0x6000000000000001200000000000000140000
theorem epk_8 : ep_8 = edgePack 0xff0000 g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_8 : KnownBin bds_8 := by intro b hb; simp [bds_8] at hb
theorem sub_8 : ∀ b ∈ bds_8, 0xff0000 &&& b.1 = b.1 := by intro b hb; simp [bds_8] at hb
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

def m_9 : Nat := 0xff000000000000
def s_9 : List Nat := [0x55000000000000, 0x33000000000000, 0xf000000000000]
def g_9 : Nat := 0x17000000000000
def ep_9 : Nat := 0x600000000000000120000000000000014000000000000
theorem epk_9 : ep_9 = edgePack 0xff000000000000 g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0xff000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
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
def g_10 : Nat := 0x2002200020222
def ep_10 : Nat := 0x20000000020000002200002002200020020000200000002020000000000000000000000000000000000
theorem epk_10 : ep_10 = edgePack 0x2222222222222222 g_10 := by decide +kernel
def bds_10 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_10 : KnownBin bds_10 := by
  intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_10 : ∀ b ∈ bds_10, 0x2222222222222222 &&& b.1 = b.1 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_10 : ∀ b ∈ bds_10, canon b.1 g_10 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_10, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_10 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_10 : dagCheckRootsV4 m_10 g_10 ep_10 0 bds_10 (dagTraceF m_10 s_10 4 f_10) (cur_10 0) s_10 4 = true := by decide +kernel
theorem nc_10 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_10 g_10 ep_10 bds_10 0 (dagTraceF m_10 s_10 4 f_10) cur_10 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_10 : LowerBin m_10 s_10 g_10 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_10 kn_10 sub_10 gl_10 rc_10 nc_10

def m_11 : Nat := 0xa0a0a0a0a0a0a0a
def s_11 : List Nat := [0x202020202020202, 0xa000a000a000a, 0xa0a00000a0a, 0xa0a0a0a]
def g_11 : Nat := 0x2000a0002020a
def ep_11 : Nat := 0x20000000008000002080002000a00020008000000000000000000020000000202000000000000000000
theorem epk_11 : ep_11 = edgePack 0xa0a0a0a0a0a0a0a g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_11 : ∀ b ∈ bds_11, 0xa0a0a0a0a0a0a0a &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0xc0c0c0c0c0c0c0c
def s_12 : List Nat := [0x404040404040404, 0xc000c000c000c, 0xc0c00000c0c, 0xc0c0c0c]
def g_12 : Nat := 0x4040c0404040c
def ep_12 : Nat := 0x400000000000408000000080004000800000008000000000000000000000000000000000004040004040400
theorem epk_12 : ep_12 = edgePack 0xc0c0c0c0c0c0c0c g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_12 : ∀ b ∈ bds_12, 0xc0c0c0c0c0c0c0c &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xf000f000f000f00
def s_13 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_13 : Nat := 0x100050005000700
def ep_13 : Nat := 0x400020000000400000002000000000000000000000000000000000001000000000002000100050005000400
theorem epk_13 : ep_13 = edgePack 0xf000f000f000f00 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_13 : KnownBin bds_13 := by intro b hb; simp [bds_13] at hb
theorem sub_13 : ∀ b ∈ bds_13, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp [bds_13] at hb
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

def m_14 : Nat := 0xaaaa0000aaaa
def s_14 : List Nat := [0x222200002222, 0xa0a00000a0a, 0xaa000000aa, 0xaaaa]
def g_14 : Nat := 0x2a0000022a
def ep_14 : Nat := 0x20000000000000000000000002a00000028000000080000020800000020000002200000000000000000
theorem epk_14 : ep_14 = edgePack 0xaaaa0000aaaa g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_14 : ∀ b ∈ bds_14, 0xaaaa0000aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xf0f00000f0f0000
def s_15 : List Nat := [0x505000005050000, 0x303000003030000, 0xf0000000f0000, 0xf0f0000]
def g_15 : Nat := 0x107000005070000
def ep_15 : Nat := 0x400000000000000000000000006000000020000000000000000000001020000000200000104000005040000
theorem epk_15 : ep_15 = edgePack 0xf0f00000f0f0000 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_15 : ∀ b ∈ bds_15, 0xf0f00000f0f0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xff000000ff00
def s_16 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_16 : Nat := 0x150000001700
def ep_16 : Nat := 0x20000000000000000000000000000000000000004000000060000001000000012000000150000001400
theorem epk_16 : ep_16 = edgePack 0xff000000ff00 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_16 : ∀ b ∈ bds_16, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0xaaaaaaaa
def s_17 : List Nat := [0x22222222, 0xa0a0a0a, 0xaa00aa, 0xaaaa]
def g_17 : Nat := 0x2022a
def ep_17 : Nat := 0x2280000000000020028000000000002020800000000000202200000000000000000
theorem epk_17 : ep_17 = edgePack 0xaaaaaaaa g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_1, s_1, 4, g_1), (m_3, s_3, 4, g_3), (m_5, s_5, 4, g_5)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_0
  · exact lb_1
  · exact lb_3
  · exact lb_5
theorem sub_17 : ∀ b ∈ bds_17, 0xaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_17_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0158025f32648f247823c0ed97223711ac6ce46703381944ca04cca4111088233d21d0cd886c03601a08d006803210ce4070001 0x1f0301c1407a746d082c9d0a420b1e838e81c6c0e35071a405380a94054678a1034f82a7a0d2e0696830e550621429301087075d0321c150808a85003a680c44061a164c03a4814340a1201d25b68206496920875340a94054602a2815103a7c99320e9714488089c1c4d641f030e8186c80326017050a8284c2822020f0107542801d340222010d092601d240a1a050901a680434020a28d001a680444020a220b028480f4e59a1038e554621d4e4ca1074f41a740d36069a834d03a5c4122482701128088c8042061f070f4f05c142a0a1304088183c0c1d2ca0074900888042424980749018680c240a920109008285a400a92011100828152406120305094601524061a0305060780c340c26011102c9c6a420b1f188c83a9c51420e9f104c83a5a152a0a93054942a48384e0225011185084203e061d030d82064142e0e1685078283a0e3f031d818de8466153f029d814de4266152f06958349dc2461c3f021d810dd70661c2f06158309ce0461c1f0a0d8505c1026000f 13 8191 5 31 10 1023 17 131071
def cc_17_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8208205194844804801790e4083004000000 0xf4d03a501d180e8a07440327039340c7c063d02a4ce5041a7319310a96d44a42a4af1210224b61041872b0310e16d20a4384a80218920058d01a880d3403a4ced042c9a064a0323019140c88163e8519015382a9b313e069d034d9e264052e029681125a082142934108707650321c151408c49002c680544029a038d00a68052489a0038d00a880524 12 4095 5 31 10 1023 17 131071
def cur_17 : Nat → List (Nat × Nat) := fun p => Bool.rec (cc_17_1 (Nat.sub p 32)) (cc_17_0 p) (Nat.blt p 32)
def f_17 : Nat → Nat × Nat := unpackForestF 0xa529a42906339741953e9419053377428b407642754e7c1875427419052363416241603e602e04333f423e3153403d423c4e442c3c423c2e04230a420a322e40094226300932084e183c0842083e0c4c08320413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 43 bds_17 (dagTraceF m_17 s_17 6 f_17) (cur_17 0) s_17 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_0 : treeBlockF 0 32 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 43 (dagTraceF m_17 s_17 6 f_17) cur_17) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_17_1 : treeBlockF 32 43 (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 43 (dagTraceF m_17 s_17 6 f_17) cur_17) = true := by decide +kernel
theorem nj_17_1 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 43 (dagTraceF m_17 s_17 6 f_17) cur_17) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_17_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_17_1 h1 h2)
theorem nc_17 : ∀ i, 0 ≤ i → i < 43 → (dagCheckNodeV4 m_17 g_17 ep_17 bds_17 43 (dagTraceF m_17 s_17 6 f_17) cur_17) i = true := nj_17_1
theorem lb_17 : LowerBin m_17 s_17 g_17 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xaaaaaaaa00000000
def s_18 : List Nat := [0x2222222200000000, 0xa0a0a0a00000000, 0xaa00aa00000000, 0xaaaa00000000]
def g_18 : Nat := 0x2002a00000000
def ep_18 : Nat := 0x28000000000002002a00000000000200080000000000020020000000000000000000000000
theorem epk_18 : ep_18 = edgePack 0xaaaaaaaa00000000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_18 : ∀ b ∈ bds_18, 0xaaaaaaaa00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0x33333333
def s_19 : List Nat := [0x11111111, 0x3030303, 0x330033, 0x3333]
def g_19 : Nat := 0x11131333
def ep_19 : Nat := 0x2200000000000020020000000000002020000000000000000000000000011101000
theorem epk_19 : ep_19 = edgePack 0x33333333 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_19 : ∀ b ∈ bds_19, 0x33333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xcccccccc00000000
def s_20 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_20 : Nat := 0x4040c00000000
def ep_20 : Nat := 0x4080000000000040008000000000004040c0000000000000000000000000004040000000000
theorem epk_20 : ep_20 = edgePack 0xcccccccc00000000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_20 : ∀ b ∈ bds_20, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xf0f0f0f
def s_21 : List Nat := [0x5050505, 0x3030303, 0xf000f, 0xf0f]
def g_21 : Nat := 0x507070f
def ep_21 : Nat := 0x2080000000000020008000000000000000000000000000202000000000005040400
theorem epk_21 : ep_21 = edgePack 0xf0f0f0f g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_21 : ∀ b ∈ bds_21, 0xf0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xf0f0f0f00000000
def s_22 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_22 : Nat := 0x107050f00000000
def ep_22 : Nat := 0x408000000000006000a00000000000000000000000001020000000000000104050000000000
theorem epk_22 : ep_22 = edgePack 0xf0f0f0f00000000 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_22 : KnownBin bds_22 := by
  intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_22 : ∀ b ∈ bds_22, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_22, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_22 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 0 bds_22 (dagTraceF m_22 s_22 4 f_22) (cur_22 0) s_22 4 = true := by decide +kernel
theorem nc_22 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_22 g_22 ep_22 bds_22 0 (dagTraceF m_22 s_22 4 f_22) cur_22 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_22 : LowerBin m_22 s_22 g_22 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xff00ff00
def s_23 : List Nat := [0x55005500, 0x33003300, 0xf000f00, 0xff00]
def g_23 : Nat := 0x15001700
def ep_23 : Nat := 0x2000000000000000000000000000400060000000000100012000000000015001400
theorem epk_23 : ep_23 = edgePack 0xff00ff00 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 4, g_7)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_23 : ∀ b ∈ bds_23, 0xff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xff00ff00000000
def s_24 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_24 : Nat := 0x17003f00000000
def ep_24 : Nat := 0x280000000000000000000000000006000c0000000000120030000000000014000000000000
theorem epk_24 : ep_24 = edgePack 0xff00ff00000000 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_24 : ∀ b ∈ bds_24, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 4 f_24) (cur_24 0) s_24 4 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 4 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0xffff
def s_25 : List Nat := [0x5555, 0x3333, 0xf0f, 0xff]
def g_25 : Nat := 0x173f
def ep_25 : Nat := 0x28000000000000060c00000000000012300000000000001400
theorem epk_25 : ep_25 = edgePack 0xffff g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_25 : ∀ b ∈ bds_25, 0xffff &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 4 f_25) (cur_25 0) s_25 4 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 4 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xffff0000
def s_26 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_26 : Nat := 0x15170000
def ep_26 : Nat := 0x20000000000000406000000000000101200000000000015140000
theorem epk_26 : ep_26 = edgePack 0xffff0000 g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 4, g_8)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_8
theorem sub_26 : ∀ b ∈ bds_26, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_26 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_26 : dagCheckRootsV4 m_26 g_26 ep_26 0 bds_26 (dagTraceF m_26 s_26 4 f_26) (cur_26 0) s_26 4 = true := by decide +kernel
theorem nc_26 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_26 g_26 ep_26 bds_26 0 (dagTraceF m_26 s_26 4 f_26) cur_26 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_26 : LowerBin m_26 s_26 g_26 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_26 kn_26 sub_26 gl_26 rc_26 nc_26

def m_27 : Nat := 0xffff000000000000
def s_27 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_27 : Nat := 0x1117000000000000
def ep_27 : Nat := 0x6000000000000000600000000000011120000000000001114000000000000
theorem epk_27 : ep_27 = edgePack 0xffff000000000000 g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_27 : ∀ b ∈ bds_27, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_27 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 0 bds_27 (dagTraceF m_27 s_27 4 f_27) (cur_27 0) s_27 4 = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_27 g_27 ep_27 bds_27 0 (dagTraceF m_27 s_27 4 f_27) cur_27 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_27 : LowerBin m_27 s_27 g_27 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xaaaaaaaaaaaaaaaa
def s_28 : List Nat := [0x2222222222222222, 0xa0a0a0a0a0a0a0a, 0xaa00aa00aa00aa, 0xaaaa0000aaaa, 0xaaaaaaaa]
def g_28 : Nat := 0x2002a0002022a
def ep_28 : Nat := 0x20000000028000002280002002a00020028000200080002020800020020000202200000000000000000
theorem epk_28 : ep_28 = edgePack 0xaaaaaaaaaaaaaaaa g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 7, g_17)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_17
theorem sub_28 : ∀ b ∈ bds_28, 0xaaaaaaaaaaaaaaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_28 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_28 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_28 : dagCheckRootsV4 m_28 g_28 ep_28 0 bds_28 (dagTraceF m_28 s_28 7 f_28) (cur_28 0) s_28 7 = true := by decide +kernel
theorem nc_28 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_28 g_28 ep_28 bds_28 0 (dagTraceF m_28 s_28 7 f_28) cur_28 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_28 : LowerBin m_28 s_28 g_28 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_28 kn_28 sub_28 gl_28 rc_28 nc_28

def m_29 : Nat := 0x3333333333333333
def s_29 : List Nat := [0x1111111111111111, 0x303030303030303, 0x33003300330033, 0x333300003333, 0x33333333]
def g_29 : Nat := 0x1113113311131333
def ep_29 : Nat := 0x20000000020000002200002002200020020000200000002020000000000000000001110110011101000
theorem epk_29 : ep_29 = edgePack 0x3333333333333333 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_10
theorem sub_29 : ∀ b ∈ bds_29, 0x3333333333333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_29 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 0 bds_29 (dagTraceF m_29 s_29 5 f_29) (cur_29 0) s_29 5 = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_29 g_29 ep_29 bds_29 0 (dagTraceF m_29 s_29 5 f_29) cur_29 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_29 : LowerBin m_29 s_29 g_29 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xf0f0f0f0f0f0f0f
def s_30 : List Nat := [0x505050505050505, 0x303030303030303, 0xf000f000f000f, 0xf0f00000f0f, 0xf0f0f0f]
def g_30 : Nat := 0x107050f0507070f
def ep_30 : Nat := 0x400020000000408000002080006000a00020008000000000000000001020000000202000104050005040400
theorem epk_30 : ep_30 = edgePack 0xf0f0f0f0f0f0f0f g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 6, g_13), (m_12, s_12, 5, g_12), (m_11, s_11, 5, g_11), (m_22, s_22, 5, g_22), (m_15, s_15, 5, g_15), (m_21, s_21, 5, g_21), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_6, s_6, 4, g_6)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_13
  · exact lb_12
  · exact lb_11
  · exact lb_22
  · exact lb_15
  · exact lb_21
  · exact lb_1
  · exact lb_2
  · exact lb_6
theorem sub_30 : ∀ b ∈ bds_30, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c01ea27a01622580160054114434e0cae301a8001 0x1c5e1c5d2b5e1b5d2b4e1b491b421b410a5d0a590a550a510a4d0a450a3d0a35a15d495941554951193d3135685e585d585c38595855785238513850183d5835082a08264c5e2c5d835d1b5943551b510a5d0a590a550a510a4d0a45295e295d294e494929422941493a2136092a0926685e585d585c38595855885238513850082a0826481d5815525c0a50585c38502b50495038501b501a5038502c5e645a44562c521b5a33564b4e1b4d0a4d0a490a450a410a3d0a35495a2156194e194d193e4939193219311930092a0926584d38495845384138391831082a0826381938112b4f1b4b93471b430a4f0a4b0a470a430a3f0a3b0a370a33294f494b71472943193f493b11371933092f092b09270923284f384b58472843183f383b58371833082f082b082a082708260823481f381b58173813001f 14 16383 6 63 11 2047 16 65535
def f_30 : Nat → Nat × Nat := unpackForestF 0x145745a3c35d128e516952e145626ac455849b801f 4 11
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 11 bds_30 (dagTraceF m_30 s_30 7 f_30) (cur_30 0) s_30 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30 : treeBlockF 0 11 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 11 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 11 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 11 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := fun _ h1 h2 => treeBlockF_at nb_30 h1 h2
theorem lb_30 : LowerBin m_30 s_30 g_30 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xff00ff00ff00ff00
def s_31 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_31 : Nat := 0x1100150015001700
def ep_31 : Nat := 0x400020000000400000002000000000000000000000004000400060011001000100012001100150015001400
theorem epk_31 : ep_31 = edgePack 0xff00ff00ff00ff00 g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_13, s_13, 6, g_13), (m_16, s_16, 5, g_16), (m_23, s_23, 5, g_23), (m_7, s_7, 4, g_7)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_13
  · exact lb_16
  · exact lb_23
  · exact lb_7
theorem sub_31 : ∀ b ∈ bds_31, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_31_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x910a3c28d0a3018c023008716181860210283060c08301f465b896c05a05602580160058016005801486520148052013454b08b5e01b0001 0x28441302c029441202c0192404014040481a03c008341902c018240801c02b5c1602c01824018241334e123420092e009220082e008221e45e1d45200a3e00a321c15a029560294e0294d02945021420093e009320292e039221b05e1805a170561505202846028450083e0083a00836008320382e1402d1102c0182a018260382501824038220281e0201d02844019240801402b5000a5c0a2500195c09150080500603c008340502c018240401c01924008140f45e0e45200a3e00a320295e0d1520294d0214a02946029450093e009320192a019260c05e0b05a07056030520284e0284d0083e0083a00836008320382e0182a01826038220281e0201d9e34f9334b763475334300a4f00a4b00a4700a4300a3f00a3b00a3700a330194f4e14b01947481430193f3913b019372a1330092f0092e0092b0092700923009220284f2504b028471f0430283f1003b02837010330082f0082e0082b0082700823008220281f0181b01817038130001f 14 16383 6 63 11 2047 20 1048575
def cc_31_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00a7c19f027c09919de27701d817409d007401d007401d006e19b806e01b8069159c2497924049011054400a1c28009c126048842008020 0x1f80c0281405028f0d39d9a10092e01244020b804114745e8c8a5149680d2b01a4e0349a06915592100a3e014651057a08ad401567c2a4065180ca28093e01274024d804990192e5625a020f8041901829070420a075e80d03819740300e058140a828140702206511909202824036a002971992832150050b8c4141789e009345c258b4060140a0092405048e1179ba2901a5e6c4a406935592501a460348a028f805193515e682b4c055960a90194e0329a024f8049d0093601264064b958968083e010640a0b40c128281d070320a0541c08a923801468a04e00c9a040380147c028c814af0295d052aa80548e0a5029460127c024c80c9501926050ac0a15538271804a4c08c2c108041f0083a0106c020c81c170182a0304c0e088140f2001d10080060900497009220105c020881c12008140147c028c814aea015a052ac0a55414a70d1420127c024c8149703922050bc0a17520271504a4608c0c108041f0083a0106c020c81c172202d42058060a80c1303825030480e088140f2001d 14 16383 6 63 11 2047 19 524287
def cc_31_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x9502405900240090022c58b021c487021c082155ac560158051154403570d403404c823104b440d802c209081c2060418006000450004000 0x2e23cbc25002492d01403824b8470028d2d89c5a13405068024b804910082e01044108f2b09400924aa0500e093622eea45ae28adb915769af6c35dd669da8d34052c80a510149202904051ee923a014738c8e0051b00a3501468028c630a4b71410327b844eb009cdf138ba26c064d40c9a2c1310125c02488e8248e0410507b640eac01cd7038a806c0a0d4141a030310105c0208a911c00a345c271440e0141a01a5e034ba0695659294524a0348c028f8051901956032ab4053a08a54f14668284024f8049d0093601264064ba58968083e010640a0b40c128281d070320a0541c08b2140012480e050140a0092e01244020b8041101a5d964b4069580d2a81a4e6c484028f805190195e032bb34539f0a54c14658284024f8049d0093601264064ba58968083e01064060a41c108281d940340e066480c038160502a0a0501c08819447803006911d80c2e12405048b8522189e009346425908060140a01b5c 14 16383 6 63 11 2047 19 524287
def cc_31_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x982cc026013008c346023010063921c00e007003801810c006002c11600a825402808f147803811c00e006822441200414200004 0x845c0095c801500385c7f0507835c00a5c7d2507c15c7b1500285c7834e723420092e009220082e008229145e6b45d9235e6d35d9234e91349713426e34100a5e00a5d00a5c00a5900a559025200a51882508615e0195d0195c41159019558415283151811500092e009227e05e0285d0285c18059028557a05279051770500082e008227535c7425073150720507035c6f25000b5400b4400a34621385e1345c0385603465020651206812e671226602e640226223800a34019345b038550340092e009220082e00822 13 8191 6 63 11 2047 20 1048575
def cc_31_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xa9ea61a41a409869808c68c088288084251a4844423673603603603413403403212282201851800c60c00c0006000000 0x9845e6c45d9d35a9c359923566c351923469a34500a4d00a4900a4500a4100a3900a310194da0149019453e14147139381310092e009220284d9f04902845150411e0390f0310082e00822753447035400a5c9b2500195c321500285c080509923800a342e13801934040380283497018028149502c018249d45e9c45d914556a4529a356913559834e6a34d00a5900a5100a3d00a3900a3500a310193d9613901935341310092e009220283d94039028350b0310082e0082200b5c8f250821507805000b5c8e2508e45c8f35c00a5c8715c851508005c7d0508a0208a1208f34e8e349743426f3418d12e8c1228b02e890223245c0095c871500385c7c0508235c00a5c852500195c7f05c7b0508234e733420092e009220082e00822 12 4095 5 31 11 2047 20 1048575
def cc_31_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_31 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_31_5 (Nat.sub p 160)) (cc_31_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_31_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_31_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_31_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_31_0 p) (Nat.blt p 32)
def f_31 : Nat → Nat × Nat := unpackForestF 0x4f9499f09202d3e522f4a45d9b4a128d5a651c4a34e97031284e654164a03901696eed39dda4bba528969d12d262497449228905d1448224113ba50872a0ee57a15283b952772a304d39dca83f9507f0a0ee179ed283d95c7b2a0ee149dc28bc34e770a002d1dc9ae39250722a0e4141522b37b5c6f4a0a915551af2a35d5469ca8d35511d3212e64244c80b994903202254470c48e1509d2a13954270bc4a1509b2d2385a270b44d1501d2a03954070aa4a154142a03601686a28e1441c2794e4f28c0252d24a7249464925a92069240c009433a8bc75148e92d1d15e4227884060e8ad1d1563f03074548e80d1db4e3b68474060049d95c5e2b8a456948acaf1595a314a062540c428159562d2785a4b0b40c159522b25a024cca11c141382609c4c11804259004e2008c400b480161001d010862317846290895a110bc320f064160885a110ac2c0b044290882d1269c24d0844160083b028bc0514808a90105e020b41094020a804050020ac080f010160201c020a40407404198001f 8 11
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 161 bds_31 (dagTraceF m_31 s_31 7 f_31) (cur_31 0) s_31 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_0 : treeBlockF 0 32 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 161 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_1 : treeBlockF 32 64 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 161 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_2 : treeBlockF 64 96 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 161 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_3 : treeBlockF 96 128 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 161 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_4 : treeBlockF 128 160 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 161 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_31_5 : treeBlockF 160 161 (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 161 (dagTraceF m_31 s_31 7 f_31) cur_31) = true := by decide +kernel
theorem nj_31_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 161 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_31_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_31_1 h1 h2)
theorem nj_31_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 161 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_1 (fun _ h1 h2 => treeBlockF_at nb_31_2 h1 h2)
theorem nj_31_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 161 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_2 (fun _ h1 h2 => treeBlockF_at nb_31_3 h1 h2)
theorem nj_31_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 161 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_3 (fun _ h1 h2 => treeBlockF_at nb_31_4 h1 h2)
theorem nj_31_5 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 161 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := block_join nj_31_4 (fun _ h1 h2 => treeBlockF_at nb_31_5 h1 h2)
theorem nc_31 : ∀ i, 0 ≤ i → i < 161 → (dagCheckNodeV4 m_31 g_31 ep_31 bds_31 161 (dagTraceF m_31 s_31 7 f_31) cur_31) i = true := nj_31_5
theorem lb_31 : LowerBin m_31 s_31 g_31 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xffff0000ffff
def s_32 : List Nat := [0x555500005555, 0x333300003333, 0xf0f00000f0f, 0xff000000ff, 0xffff]
def g_32 : Nat := 0x153f0000173f
def ep_32 : Nat := 0x20000000000000000000000002a000000280000040c0000060c00001030000012300000150000001400
theorem epk_32 : ep_32 = edgePack 0xffff0000ffff g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_14, s_14, 5, g_14)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_14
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
def bds_33 : List (Nat × List Nat × Nat × Nat) := [(m_15, s_15, 5, g_15), (m_26, s_26, 5, g_26), (m_8, s_8, 4, g_8), (m_27, s_27, 5, g_27)]
theorem kn_33 : KnownBin bds_33 := by
  intro b hb; simp only [bds_33, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_15
  · exact lb_26
  · exact lb_8
  · exact lb_27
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
def g_34 : Nat := 0x1517173f
def ep_34 : Nat := 0x2280000000000020028000000000406060c00000000101212300000000015141400
theorem epk_34 : ep_34 = edgePack 0xffffffff g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 7, g_17)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_17
theorem sub_34 : ∀ b ∈ bds_34, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_34 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_34 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 0 bds_34 (dagTraceF m_34 s_34 7 f_34) (cur_34 0) s_34 7 = true := by decide +kernel
theorem nc_34 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_34 g_34 ep_34 bds_34 0 (dagTraceF m_34 s_34 7 f_34) cur_34 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_34 : LowerBin m_34 s_34 g_34 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0xffffffff00000000
def s_35 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_35 : Nat := 0x1117153f00000000
def ep_35 : Nat := 0x428000000000006002a000000000006040c0000000011121030000000001114150000000000
theorem epk_35 : ep_35 = edgePack 0xffffffff00000000 g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := [(m_18, s_18, 5, g_18), (m_20, s_20, 5, g_20), (m_22, s_22, 5, g_22), (m_24, s_24, 5, g_24), (m_27, s_27, 5, g_27), (m_4, s_4, 4, g_4), (m_2, s_2, 4, g_2), (m_6, s_6, 4, g_6), (m_9, s_9, 4, g_9)]
theorem kn_35 : KnownBin bds_35 := by
  intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_18
  · exact lb_20
  · exact lb_22
  · exact lb_24
  · exact lb_27
  · exact lb_4
  · exact lb_2
  · exact lb_6
  · exact lb_9
theorem sub_35 : ∀ b ∈ bds_35, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_35, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_35 : Nat → List (Nat × Nat) := unpackCursorV4 0x3300b8528188861a20680131c4c013004c01204450ca5c01a0001 0x1c5e0c5d0b5e0b5d0b4e1b490b420b412a5d6a592a556a51395d595939555951d05d4859305548511c590c510b5e0b5d2b550b526b4a2b460a562a551a4e6a4a6a461a420a3e0a3d392d592939255921782d4829782548210c5e0c525a5a3a561a4e1a4d3a451a42095e595a5956095219463945693e293a29366932192e192d881d4819881548110b5e0b526b4a2b465a5a3a561a4e1a423a3d2a3a2a362a35095e595a59560952194e694a69461942293e393d292e292d2839483138294821781d4819781548114c5e0c5d835d1b5933551b512a5d7a592a557a51395d595939555951094d3945085e085d084e484908420841483a2036782e4822381a38162a5c5250395c41500b500b401a500c5e645a34560c524b4e1b4d2a4d6a492a456a411a3d2a35394d894939458941485a2056184e184d183e483918321831282a2826881e48120b4f1b4bc3470b430a4fb24b2a470a431a3f6a3b2a371a33094f594b39470943193fa13b39371933392f292b29279123084f484b70470843183f483b10371833782f282b28274823881f381b38174813001f 14 16383 6 63 11 2047 16 65535
def f_35 : Nat → Nat × Nat := unpackForestF 0x342e8b47149624ec491c35d108e5169128215028ac415841b801f 4 11
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 14 bds_35 (dagTraceF m_35 s_35 7 f_35) (cur_35 0) s_35 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35 : treeBlockF 0 14 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 14 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
theorem nc_35 : ∀ i, 0 ≤ i → i < 14 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 14 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := fun _ h1 h2 => treeBlockF_at nb_35 h1 h2
theorem lb_35 : LowerBin m_35 s_35 g_35 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def m_36 : Nat := 0x6666666666666666
def s_36 : List Nat := [0x2222222222222222, 0x606060606060606, 0x66006600660066, 0x666600006666, 0x66666666]
def g_36 : Nat := 0x6042604060626
def ep_36 : Nat := 0x400020000000420000002200006002200020020000604040406060400000000000000000000000000000000
theorem epk_36 : ep_36 = edgePack 0x6666666666666666 g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_0, s_0, 4, g_0)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_10
  · exact lb_0
theorem sub_36 : ∀ b ∈ bds_36, 0x6666666666666666 &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_36_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xfa07d03d85ec0f01de6af016c3b60580ec01582ac05506a814c2a6053029813c49e04d0a6812c2960490a4812018e0ad680d8001 0xc3407414036170008a80501c006af00354801a9c149420a09d0034d801a5c00d2d00692804488018bc0045a0022b0031482609c1104a084230401081f07c0f03a0701b0340c80184c00c250060f004074182480a04c0400a02c4900606805014050200030f01203800c4c0402001c170008a80683c0301a0140a0018480405c0022a0030d0060500201c0020a00156800aac00d4e05ca102a4e801a6c00d2d0089500349801a4a00c5e0022d001158018a40984e0442501e1180b0840483e01c1d00a0d80306400c2e006168030780203b4fb4f003a5801d1e9768747a4f0032580191e824873a23f9991dc868de164670594f002a580151dfe286fa13f78c9db724dda3266c292f5ac95a9a49d2824600c4f0022580111c0188600c3f4301f20c0ec0186e7f8332c0190030bca20563202a0061387a0982a04600c1f0640d80305c010260001f 13 8191 6 63 10 1023 21 2097151
def cc_36_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8139adb06d80661b301902c806013001800c006002b15580ac0540aa015009841eb8d085842c012109004802400828208100002 0x80491f83c03d3c074b01d1c0f430393c064b0191c0e43038fc0e3e038ec0e37038cf1a320353c0d4e0152c05470350c0d42c24fef93bb04de9933034bc0d2e564b40c4f0112c04470310e903f9e0ee50378c0cc0c2f030ac0c270308e181f8406e08177c04dd84c58071b814761000c3c580c1c81c03131b8406a1700454680b198246407004145a0f96032030980c2503539e142034f5713a034d80d3503178045a011580c5274139c04a6c1198842030f80c3d600b8d02a5e098182203079701d56071394c24050e934080513840030f1285c01151203c460d0801c031309040080a00c24 13 8191 6 63 10 1023 18 262143
def cc_36_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xf8f8eae8e8e1afa8a8a8a8858080806b686868683e3838382320200b08010000 0x2d22d0185a230018b1791400d265d240b84616c132c8205715c012a9584f2a80c54014a2681400f00c1a00c589c8a00693269204c14c9628124d024016470248a2b802552209e40010 8 255 3 7 11 2047 19 524287
def cc_36_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xb60d90ab85581ac0560280d400a005002801286920c9023851c08e043121810818403f0df02f807a0b91085210c080010c080001 0x4402801160061200d3401868de100b11f37a3d7a27af24d4069680d25770b801151d81a3a82c7404858070b4263794c710685a0f9bc1eae8266e04a3a0d0032c3525068020ce1319c0a34124660b801150181a4fb4f00e9601d1e79a1cea4f00c960191e7121cda3f9a4772c8de4919c794f00a960151e38a1c693f8a277084de0c99c092f80256fe49df891be84f008960111df021bd83f7807ce60edc81bb80336d0640309c061300c256c03ed606da40bb281300e9401d18072700e426247ab88d4069f00d3d2c254ba499441ca483162480038f0b1183013c 13 8191 6 63 10 1023 19 524287
def cc_36_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x803e5d4d364b2190c84ba412090369a0d05a2c160b058251209048241203c180c00c0000 0x182401834018247a04c0183c2c0305602400c58994509814c971400184c2c0407903c9525c00a5494128931246002491048900448c0188b01400c58894508824c872408604c850408225c00a543f024 9 511 3 7 11 2047 20 1048575
def cc_36_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xee0770388dc40e00f003687ac2d606a07501a80d20e319d52dc36623301806c00600300158aa4252028054009040510200100002 0x17e170022a1d84cbe0597a090b00e1384c00cb172942dc085b04cb30496c052cc0a5b924b50b80115050265a03cb2069fcd3c03a580747fd687f493c032580647f7487ec8ffd11df7a37eb467ce53c02a580547e4287c64ff849dee137db267ae4bf5895e9927d02479e13c022580447ce086030fc061f00c3dcd05f980adb41565827c004d7808eec0fdd01bb802f6204dd81a1601c320295a531c41a1c8142c0215a100061e19038ab0b801152a816548243703803130e4200201800cb14894028100b01001abc0156802ab00d5201a9d5e52806a35714201a7c034f4069b00d3501a685c4c806971412a01a4c2a488062f0045a008ac0314ab0275404aa708d4c108061b00c35a505c3c0aa8c13038220183c5c076842450044 13 8191 6 63 10 1023 19 524287
def cc_36_6 : Nat → List (Nat × Nat) := unpackCursorV4 0x902407d5f0785e07819564190641635816050931485113c8e1380d1340d0340d02c8b0284a002800 0xc58e0450df24cde240dd04cc3024da25c00a54c2034d9028d8024d5348d4340c1024d2018d1014008580184c5d0246e134ad04c6e028ca238c614cc5014c314c01a3e01a32c914ec8142c713ec41326e12e2c12dc201dc1015 10 1023 4 15 11 2047 20 1048575
def cc_36_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xf9f8f1f0dbd8d8c3aba8a1a0a0a0a07d717069373029281a18180a0808010000 0x1844ca024fc348fb344c9024c8034f9028f80240183c2c030c7024f502400c58f3450f214cf1140f004cc6024c5024ee25c00a54ed128ec124c40342c02801824ea024e9048e8044e614ce5144e2014 8 255 3 7 11 2047 20 1048575
def cc_36_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x881e2008802086820204181020408101f057c01f007c01e047801e007801d824da52c2480d20048011042d5cac2280c9c127008c42204022 0x4708d2422b80095400c9e0b44d2400311f0141611c8b48c40327c0193d8e897470489ba06800c588c2283889322e29916140898ae002550032791213400c1e4380d00369e00b4b005a3806d0c0349e00a4b0052380690c0347f0723e00d1e80653c012960094700ca1c9c4fe4c277221378f0998064bc0325a0192b00c93c6c494032460184f0042580211c030871a03f8c81dc540de280660182f00c1580609c030471101f8800dc3c05e1a0263202800c120b00e0030687602800c1f0060f4580545d02600ca70065340328b001425789d0064d8030bc0085a0042b0061480308c018458581f2a00ea1406c38032848170880aa1004c1102200c0f4000760e0383902800c120060d06e060710280900c002962044a0100200c008002050032bc0095a004ab0065480329c0194d00ca64005280328c0194500c9f2b84e80326c3c13200c970a44a80324c1712200c2f002168010ac0185200c270061360a07ca603a8201b0c40ca0605c2002a8081302c0880303d0001d 14 16383 6 63 11 2047 21 2097151
def cc_36_9 : Nat → List (Nat × Nat) := unpackCursorV4 0x84142020050008004002000e867403a01d00d456a03111802c005e0ae05700b8054229044c01830a085002801400028000000000 0xc1e3480c27a030018140062c4ed142744813914000c264e01026c2b8009549a8964d0060030293225c0052a0280a00304800934004920060525607cd203200c15006098080394c34ea59a152493a904853023d9711d5188da8846b4315e004ad00255a7e2a53e14e9e0a54dc51a662853113e9809ecbc4ba5c25b0d04e680211f80e87c06c0181d9680d4b0066540312901600c0a806050060222c23800d184744d1e026800c5892a283d49324809923040 13 8191 6 63 11 2047 21 2097151
def cc_36_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xd8da0b21640c05802f0de0b83702e05c0ac758291501a00578a0121240404708e01442804088010020040004 0x62c589142c24996014c00c2657c102a8248d404000524564540014b000a48ac92e55c4f2aa8a154240a98a0544570012780093cb39af002d68016ad66352b29a758cd2abc68d5d342ae12f56c94a9e47d2f23dad0af56054aac29552146a809f4c44f6a025d4f129a30915104861e09cd304200c1e8780e40306b4e0313f81510409a742694a1349c89251c4f0800494513ca10a65045128003001814 11 2047 5 31 11 2047 21 2097151
def cc_36_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xe01c0351ea0cc590720602c01786f05e0a8b50271ce09c128a500fe1c0380700640c01803000300000000000 0xbf2285f4902942997b25ca38925144d2f0090018449a89c5d0570012a93912cb980c006052c24980184cb8820010060030298434ec11a160497b004a57f24abe1235e88faf247b4f235971195dc578012b400956bb0a95d453ae429570146b78a15b84da9e26b6d12e97096c40139ac0848003a2101b006076d80320181503808da8d22d26896804800c22354102c805001824 11 2047 5 31 11 2047 21 2097151
def cc_36_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x964480e4011438614302180f857c03b0dd80ec06c2b601a04d006413201900bc35e02f01588ac050184901820c00408200082001 0xc893ec7932bd92aa89268983e6d0324102a228269925cc602800c249925cce02800c2400c3c6c830cca5c006549d23ccc02800c24b014c00c4ccb040ca25c00654aa124c982800c24c895cb0134c7a5cab924c6a5cc625400c24c483e6c83200c2a00c26c395c00d540512cd135ed0b52d025ecfa5dcf25c0065a00656cea5500654cda52cd24ecba4acaa46c9242b6a3e9823dc814ec7142bd13abc939a813698131a8126b71258884e6b8424083a2183600c2dc582ac5029c4028c302600c2500c240d021b0934c1a34005249a924 13 8191 6 63 10 1023 20 1048575
def cc_36_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xca06017001800b823699b00d806813401a00d00621b101802c005e0ad09680b40580ac014869c24a1240520021c0c10408200004 0x1c1458e02286fc9337c4800184c00c1f0060c90a055bb026efa2f00316bba8b200c580062b77114bb68a3da450e31a7698d37ae49dd624de992665c926bc48bd0242e7120f289038e29dab14de389f7184e764265b0131be09554849b8409c0184d00c260881240308bbd042de020ee81022a07cdc0324201512809b6e48800924daa286d090366299b114cd78126b812003088009442401a6a40a00304939130238120480600302800924dc12f6d894b5449ba524ad91236c09171c47d48232d68af002568012adac152d58a76a85375027d6f13ad389b4cc4cb4c25da512d8a02736c109060744603600c0ee900640302a0b0110052a00609001468018340052a5444931a05187024 13 8191 6 63 11 2047 21 2097151
def cc_36_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xf8395e4336ae2b0ac26589220881e4781e06198045d1044110260902406314450140500140000000 0x3bc6b9d925ce9128006173820a000b5cec12e744943922b9c505ce002872453b6a2857e12aaa893460139c00848902a27013765163b08a13a24ce20266fc1000307885030440141300922e07cdf032ea81775008ba48b1d1450b092672053386099be040be89c54c4d2a8248870382581a73c0a003049c813eda0995f44ab9a24d1603e6f0197300ab9604dc9450005267205000129801c58e2a28040d3388299c3140 10 1023 4 15 11 2047 21 2097151
def cc_36_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xbb25d02e816c2b60590ac03582ac05601d38e41700b801c00d826033001800ac55212901402a00500241118215e0a00500280005 0xc598291460935d002d560725d00296800a56002955f624e6d89098023a5608d80095e81c5760614e7bc52a021466b050a0013e5d84e9ff1364fc4c80092e0024b4008590061440184e3901088e03a0060d80182d0060940181d00606401815006045fc0380060d1fa0280060916014c00295000a447f4d7800b5a002d59fb3527a4d39aa34d5948f5f92397e08d5922317dc579f61527cc529f214971c519aa14171c4d9ee1356404b949122468138e30420060f5f50390060d4200312340a8520266cc4d1b11447c006001814003161de4505849313a240006130100407b497000a544d44a1ec0280060908c0380060d0018140060f8018322300a9e6026048071f324e7c8935c62456949097f23a5588d9f115e002568009567bc549ee146718515eb13e5c84e9ea1364f04c9e912e6944b51904e3841088a03a13c0d80181d7a0069e7019794061e401600605401814044045de45c788921e124478012001844 13 8191 6 63 11 2047 22 4194303
def cc_36_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xfe07a17d01d84ec07603b01c45934470a381103880410df84f427a03d01a904e22408f0c7803421808c006003000840400008000 0x22125c8809521f128878490018240b40f82c0320060a801826868570019540c84b2190188600524235e904d4a3034d8b8d2a3d3468ecd163a25e8e49763825c00296800a568dc95400a548c894a3124e8c09362f23e8b88f58213952c4c59212d8ac4aa2a1298a44a226126894496221244cc4851e04e3ac1089203a14c0d80182d8740aa1c02986c0a217026006094018240c40840183c3a40c00095c0061721405000249212028006090910580061520845c006110009498205060e03e3a40c89102a8340980181d00205400c5e81d175df34d854d26133457ecd056724d8449261024566c9040095a0025640095681c54400946002515f713e6e04c98112a5684980184d83c1280184983012001846006114018440061040183e39c0c88f02a0060980181d006055de1445648d1321540060d000954820160e60407791420524c810900009406dc4c00184c80c100e50304c8970009288040a001824 13 8191 6 63 11 2047 22 4194303
def cc_36_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xd4323c8311c42c5a12358c2308c230795c26c59260580601354c0f43c0f029482200800200000000 0x2404508fc9323e1408f093000a548b44a2281248840a21a0244840f8ee0322540a8570268d89722c12889c492200280060923625c8d44a2341248cc0a0018240060f02c0300029103902800609000a348b49722c2545504921f0288640912003e3b40c89402a15409a2815c89c5513512c878062180144e88c18313889093a2324260c4a5cd12147c0f8ec03224c0a854026 10 1023 4 15 11 2047 22 4194303
def cc_36_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xae3511a8813839a0cd0268120590044122011007c33e01f00e067003801c00cc56603301980cc05c2ae015081a4061800c000000 0xb5c9709725815c94c5424e05c9241425c24e9009092504e3cc1089902a17809a5c45000293250140002932594589611413934c934132480404900b8f20222600685b016951162534509409316014c930132470409408fa3e23248c0f8f103225c0a8590260071624e4500dcd324d04c9301024a4589251424814c91c5000184c0060f8018320b00a85d02698917800c5a98116400c5800315a5f4529791465d450968d3a2f34d96c93a3124d96c8fa5a2398f48ca3b23195c53a5614d95453172149578516521429445064f14092c1380184d006130a804900611646042914106440404880f8ef0322580a8580260029522412400609000a3488c49001824 13 8191 6 63 11 2047 22 4194303
def cc_36_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xd616a07501a02d00680318b803be0dc0de40ec1740ba01d00e026432c19600b00560ab0138898114e0a005002800a2850000a000 0xa440060b00183c9f006001814002d627a3505848f00183c9e40c06224c0b08f11d1240b00707a04c0060f0c7024a00d7800b5a002d5a7f3529b4d3a3034d9f897a7d2529cc92a7224996c91a3024196c8da6e2355944f67b1399e04d56f1316104a54c12149c138f60429dc0f80183d0060f2760390060d6750322980c46d03026c0a8610268fc8d23c2449c00a0018240031626145058053139140006130370408d897000a544d44a1541240c80a0018240060900183e0060c80182a0060983912c9ccd3a7234d968d162e3429c497800a5a00295a6f2529b891a5a2459b48fa2e23d65c4b66c1299ac4953c121498138f40422680e85f0360060b66a02a9a40a66802899c098018250060903802198517265148990512630480061126135c964572541500061724a050 13 8191 6 63 11 2047 22 4194303
def cc_36_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x8d063408b0a2818a022028705adc69099c267018c463018035f04f233a08e023608d803600d803018bc12f00b422d009c602940800008000 0x2d529d02800609261350a6806001814778d429e45d00316800c5600315400b5ea78d7400b4e002d3400a59a389467f23da708e69b2358c88c400959828545fb13da644e6981356b04c40184e3f41080183d0060e4018350060c49e02a00609a364540060923635c3f010000a5c006172940503ec0c000934a48060018144c914000c5ea351769635d002d566234da54d26933459fcd0400a5a00296400a56a3494400a460029167e23e9088c8009598245456714da44526901455d8505a212d5704940184d006124018450061040183e3e80c80182d2740a8018260060940182498491001834002950018340060f0f903098514000a40a2c5328a140006132890400024f0018340060928403e3e40c80082d0020a80182600609400c59a391468d35d002d6800b56002d567d34e904d0800a5ea349768c24e9bc92a882468c890800a3e0028f5a113d56c4d59b12da1c4a6861254fc4840184e3dc1080183d2700e8018360060d4018340060b68502a0060a6830280060980182500609001821a0412001844 14 16383 6 63 11 2047 22 4194303
def cc_36_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x1502a054094b18a30460883101e201e 0x8d8972a9128aa0492a7028006090a1048006110018440060f8008322840aaa102600317a9e45d002d6800b59002d5a9e351002d1800b45a5897400a55988936a6249a949166f24177c536a4149a8c515ef141006136a204a006126a004800611801845006110018410060f8fe03227c0a801826 11 2047 5 31 11 2047 22 4194303
def cur_36 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_36_21 (Nat.sub p 672)) (cc_36_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_36_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_36_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_36_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_36_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_36_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_36_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_36_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_36_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_36_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_36_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_36_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_36_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_36_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_36_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_36_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_36_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_36_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_36_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_36_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_36_0 p) (Nat.blt p 32)
def f_36 : Nat → Nat × Nat := unpackForestF 0x2a725153924a9c14540926a048b50149a80a2d4012aa104d50048005a7d30d769d0514c239a611ad34062982734c135005a1d20d76906934a050a41a2d24062902934814500527d07146834bb41a4ea24a65125028908141a46a0c94d06496830554203ea0c1400290e810913ab5e9d5a94ea97a754a53e0189d49ccf2d42790613a9359d41f4ea0e67506400a3f99da74ced36674bd3802899d294ce91a6747d3392999c92cce0aa670533382899c130028ee632913194498c2448917a616b92245991229489146448a12e4509111f4888e6588b12c450910a74885364429929c5894e2848850a442832823e910a04991424c099260409102748f162478a12394c91ca048810a44083220400051bc2ed7a176a51f4508f92647c5021768d1e24c85da2c2e97a174bb0ba5c85d2ac6697233251199248cc1442e94a1749d0ba4d85d1f42e8f62c4b91625485c9542e4a6172511395c89caa42e49a1724b11a4e88d2142e4921e4b90f2548789443c492170550b82985c14430572180310c01485c130028ce0c6930a050831a2c240a20c493062458302541a0fa0d04d06048004a7bff145ff6bb040587fcaebfe53a0349901a4080c203fe51a01050ff93e7fc9b00250df56bcfe0387d5a93f40a1f5472faa357d4af3ea549f50720093f791273c8935e42bcf8018790a93c8519ec4b8f60287909f3c84d9e425cf201a7900cbcc099e4030f20160049dbc0921e0488f00486ea2f3bcd71ba8b2dd4526ea28b75141d88b0ec4506e927374935d405cea0226e9263a3161d18a0dd24273c14374905cb24ce582a72c13374901c88a0e41406e89f3744e5c38a0e194c70ca0374139be8b0df4506f92637c901ba084dd0416ec133741000126ed225e6dd22348949b38a0d9a406cca6348919b1298d22456bc1235c121a42bcd2152690a7348535a9050d213e6909b3484b9a425ad201900499b0cd79866a4c325e6192eb0c971864aace0286192930c939984b8cc0286192532c1018648cc9a5c64c1430c909912b8c314e63d2e30c5098c4b8c62546181530c0a58907cc302861cae30c0980125eb634e60d1a2d8d096c4bcb62525b1252fb1417d480b62465ed2e2d88f96c47abc0485b0af2d85496c29cb995c5cc0c2d852971080b61465b0a12d84d96c25cb601900495ad0d2168688b4048539af29cd494e69cb2028539a52bf1415f498af94c57c2029cd194e684a725e5392929c579594b8a715255c9e29c529538a0a9a4054ca029c519512b8a712e53894a9c0c40124e94b4e4a5a12944d12949c94a4251c9e2528d94527894a354a4af28053140288a00184a4a92525393d0309494a4e228270901382809c0404a4a3268571342589a0184a4a12649712927c9493d4a4972524b529034948194ac1f2520612902c009234349fa1a4ed238a09184c48c2021a4dd1f2b88f81847c0a21a4cd1c25c8e12243492a1a0fd0d0768b450458a622c5010d06e86833448ae2244d10d03e8681b4340ba1c0d10d0260083e41c1f20e0d90705c8382641c0e0020ed0007c80036400172049410004c8001d00419962d3cb16867db483eda216293cf80507c0242c5219628fcf504858a3b3c2281e0530f02807804c2c51b9d8970ec250761242c5199d4090e8090740442c4a79ca530e5288589432c49f9c4050b12766ec50375261ba900dd098589372c4999b0970d80506c0242c4979624acd46906a3402c4939a2060d1028589232c42796210cb105e5882b2c4139948e0c129c609423049f18a530c50286093230ca6182074c102a588262f42e17a0b0bd048588232c40f96206cb94a0588172c89216c050b20b85903c2cc0a1640d0b10260083228ca5146508ad0805184e2a42e1520b0a90485184a28c23146108a305c5225028c130020aca009050044195a78cad0c6549e32a431951f8ca8ec978a04b94c25ca00ca8dc934b84992824c920ca8cc9009048044194a78ca50c6527e4581822c0a0ca4ec858a042a4c2152010a1308508032937194999049706525e3292b194938ca48c6509e328431941f8f24f47926a3283e1d02e0e80d0740583a0241941d8ca0dc71068328331b81e8dc094650643281f1940d8d49406502e3312419c0a0cc170650260082a0f9190c49003e27e3013c0f89d8b3140594802ca30164260b48c0590801f137150ae0a84f0540302a0140f89987c0fc506802803c0f81d8971404b4802594c12ca007c0dc476802382c11c1207c0cc442b82213c0f80f87c06c3e02e1f9240fc1e07c04c0104c159420ec20056138390381584a0dc20056118320b81902c0c8120640702b0841582e0ac130560742c07c160320ac0e00208c1a2840d13a09c20034138230b81183c08c1a0341281a08c0d0420681f0340e81d0500d03606c2e0340c8010360c124008a102c490022740a040008270240700209408040008230181700c07806034008210140a00207c0405c0081d00c0a00206c0201c00819004074010260001f 10 11
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 m_36 g_36 ep_36 682 bds_36 (dagTraceF m_36 s_36 7 f_36) (cur_36 0) s_36 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_0 : treeBlockF 0 32 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_1 : treeBlockF 32 64 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_2 : treeBlockF 64 96 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_3 : treeBlockF 96 128 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_4 : treeBlockF 128 160 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_5 : treeBlockF 160 192 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_6 : treeBlockF 192 224 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_7 : treeBlockF 224 256 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_8 : treeBlockF 256 288 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_9 : treeBlockF 288 320 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_10 : treeBlockF 320 352 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_11 : treeBlockF 352 384 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_12 : treeBlockF 384 416 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_13 : treeBlockF 416 448 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_14 : treeBlockF 448 480 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_15 : treeBlockF 480 512 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_16 : treeBlockF 512 544 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_17 : treeBlockF 544 576 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_18 : treeBlockF 576 608 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_19 : treeBlockF 608 640 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_20 : treeBlockF 640 672 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_21 : treeBlockF 672 682 (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) = true := by decide +kernel
theorem nj_36_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_36_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_36_1 h1 h2)
theorem nj_36_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_1 (fun _ h1 h2 => treeBlockF_at nb_36_2 h1 h2)
theorem nj_36_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_2 (fun _ h1 h2 => treeBlockF_at nb_36_3 h1 h2)
theorem nj_36_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_3 (fun _ h1 h2 => treeBlockF_at nb_36_4 h1 h2)
theorem nj_36_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_4 (fun _ h1 h2 => treeBlockF_at nb_36_5 h1 h2)
theorem nj_36_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_5 (fun _ h1 h2 => treeBlockF_at nb_36_6 h1 h2)
theorem nj_36_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_6 (fun _ h1 h2 => treeBlockF_at nb_36_7 h1 h2)
theorem nj_36_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_7 (fun _ h1 h2 => treeBlockF_at nb_36_8 h1 h2)
theorem nj_36_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_8 (fun _ h1 h2 => treeBlockF_at nb_36_9 h1 h2)
theorem nj_36_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_9 (fun _ h1 h2 => treeBlockF_at nb_36_10 h1 h2)
theorem nj_36_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_10 (fun _ h1 h2 => treeBlockF_at nb_36_11 h1 h2)
theorem nj_36_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_11 (fun _ h1 h2 => treeBlockF_at nb_36_12 h1 h2)
theorem nj_36_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_12 (fun _ h1 h2 => treeBlockF_at nb_36_13 h1 h2)
theorem nj_36_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_13 (fun _ h1 h2 => treeBlockF_at nb_36_14 h1 h2)
theorem nj_36_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_14 (fun _ h1 h2 => treeBlockF_at nb_36_15 h1 h2)
theorem nj_36_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_15 (fun _ h1 h2 => treeBlockF_at nb_36_16 h1 h2)
theorem nj_36_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_16 (fun _ h1 h2 => treeBlockF_at nb_36_17 h1 h2)
theorem nj_36_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_17 (fun _ h1 h2 => treeBlockF_at nb_36_18 h1 h2)
theorem nj_36_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_18 (fun _ h1 h2 => treeBlockF_at nb_36_19 h1 h2)
theorem nj_36_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_19 (fun _ h1 h2 => treeBlockF_at nb_36_20 h1 h2)
theorem nj_36_21 : ∀ i, 0 ≤ i → i < 682 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := block_join nj_36_20 (fun _ h1 h2 => treeBlockF_at nb_36_21 h1 h2)
theorem nc_36 : ∀ i, 0 ≤ i → i < 682 → (dagCheckNodeV4 m_36 g_36 ep_36 bds_36 682 (dagTraceF m_36 s_36 7 f_36) cur_36) i = true := nj_36_21
theorem lb_36 : LowerBin m_36 s_36 g_36 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def m_37 : Nat := 0xa5a5a5a5a5a5a5a5
def s_37 : List Nat := [0x505050505050505, 0x2121212121212121, 0xa500a500a500a5, 0xa5a50000a5a5, 0xa5a5a5a5]
def g_37 : Nat := 0x105052505050525
def ep_37 : Nat := 0x400000000000420000000200004002000000020000000000000000001000020000000200000000000000000
theorem epk_37 : ep_37 = edgePack 0xa5a5a5a5a5a5a5a5 g_37 := by decide +kernel
def bds_37 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_37 : KnownBin bds_37 := by intro b hb; simp [bds_37] at hb
theorem sub_37 : ∀ b ∈ bds_37, 0xa5a5a5a5a5a5a5a5 &&& b.1 = b.1 := by intro b hb; simp [bds_37] at hb
theorem gl_37 : ∀ b ∈ bds_37, canon b.1 g_37 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_37] at hb
def cc_37_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa605302981403a004e0a6833409a04b0a5812819404a025012808e1c7023811428a044062011008413439a00d0064131040e0001 0xe8440e024078140d04406014050100b9380b0380a14408b4008130078300694c06018051240404c0382c1014a0f9460f13e0d9320c92a0c1260a84e098420903a070360582e048220301e0101d02044018240101c9d34f9cb4b9934795b439324f90a4b902478da438d23f8aa3b8723783a338114f7e94b7e1477b9437b13f7893b75137719336f12f6c92b6c127699236904f6684b5f84a5f04754846538435303f4d83e4c83b4c037488333a8323a02f3782b2e02a2d827208261f0231e81f1c01b1181a1101702816008130001f 13 8191 6 63 10 1023 20 1048575
def cc_37_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb46c1ac6b0a86a095623881f37c1d2741d0741d068da05cd7050d4050140489204804e0c43004801 0xfc1c901420141c141924f05cec54e83ce4341044a02420141044d8245814b42c9c24c044bc243c14b4440c241c14ac440c243014a04c9c44dc4dd44ad046cc45c844c43eb832b02da82aa42698259424901618151818842458145030 10 1023 4 15 9 511 16 65535
def cc_37_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8b2093a318c212806008020074dd0741b26c1a1681a0681a05cd705c152541324c1124042e08002 0xc0132f844dc137604ad611b5045d2113403eca0cb20268e097101d5406b0816bc056e8148e0a29924b40528130ac5126124aa0529938a40e282449ad026130960c2484c90072314406492204c060b05124b292ac246ae8faa232a253a79429c4ea51368e4b9f92d8a0b4c025860661011801106014 10 1023 4 15 10 1023 18 262143
def cc_37_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xb8158eb0560ac1582b04e49c0b4550a81500985301c52c658081900184300600c018018c3006000600000000 0x7f111f8240f051ec4c7a111e42c78092404d8c12a2c468a1162444880fa1c3d850b5942a8409a042580091f41d2e069f01677055d814640912424480911d3473171c854710b1c02440111242460051004453091b414630717c14671113024660518c44480903014 11 2047 5 31 9 511 18 262143
def cc_37_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x9c270949d868d916058060180601806011738ce0380e02ccb01d0701c0701c043100401000400000 0x13cd22749e52a4aa248d348fa1d1eab92d9f24a3c0b67012c78444c0481e052680e4404c872992e172582a4a83c94069260b248124784483048f60523c22470248d0290c0b208123f81c7a0290c11130123c8148309904111f80e3c014 10 1023 4 15 10 1023 19 524287
def cc_37_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0680a0262982608ce308c23080e00789e0709b16c192641725848e1885110440100400882008002 0x5d848bd059780723d225d124b90491ed02d8a05a84040689660d100a6588185048808d12b89a0204cac05828512eda75434da549370906dd1eda235b229ab0516c09cd7931ad09a3e116ac1cd5031530482c052a00e43840a42994613285a45003c 10 1023 4 15 10 1023 19 524287
def cc_37_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xc5701c02f1bc2a59ce6198251942057c5e1781d1741856018054d504c9304c10340100400e23800e 0x3892e70a54e0051be0902c0a2202403049ba57370aa21834db031b40535c9015038180681409358226ba344206812093540c6a014cc0897a112f0225d954d1079a00d33c1667024bd088a60930c0a6301cc20297811318120b014c30598409330235d845cb07d180cb2816b602ac904d900971c126281d350358805b040ae0014 10 1023 4 15 10 1023 19 524287
def cc_37_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xa047606f97c3c5e0cd5d2e170aa5424d2089442050079239008040201008016048200200 0x8089e4004d1560a8ff0187f00a3ec5006a0b01f0540a0223e8091f64a8aa054098123e4061f00281e03c170183d4111e8048120247980c3c805022028100140780a3c1161de8a0ee24c769203b0131d60800e014748ae3a0551ce278e61347280c3900501a0280c014 9 511 3 7 11 2047 21 2097151
def cc_37_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x984a65105793c1e0e27032d90c1602e570b13f9e0f0783c1e0f04e2090072380a8241001 0x23c0291f3545782a13c0d23a0511c0242b81e1940c232089180142701a45c0a22c0484d02425812130092288b113450890a6444502200990f04025012434972184a90b128850924240a210048170140b00a4189220a48904048818220540515808804044 9 511 3 7 11 2047 21 2097151
def cc_37_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xa4522753891c4a21098440600f963b0180c060301809644a2102802e944a049240941601 0x9f0249e8145b8549e0489d8445283c460305b0445a844478449c25c9ba509b15c9a9509a05c998505a04498a38982349793897134968389603429024298249514894944940489384428824588442004492928921245805491828910248fa40360582c05428044 9 511 3 7 10 1023 20 1048575
def cur_37 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_37_9 (Nat.sub p 288)) (cc_37_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_37_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_37_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_37_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_37_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_37_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_37_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_37_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_37_0 p) (Nat.blt p 32)
def f_37 : Nat → Nat × Nat := unpackForestF 0x9e8249e8149d8489d84400b4f00b4b99a5c99a509995c999509985c9985000b4796238962349613896134960389603400b439394893944938489384400a4f9112891124910289102400a4b00a478e3548f0148e0288e02400a4300a3f8c0448c0148b0288b02400a3b87c5887c508794c879408784c8784000a378425c842548412884124840288402400a3381a4881a4481848818440094f7f13c7f1347f0187f0140094b009477c2547d0247c0187c014009430093f7a0447a02479018790140093b75c5875c5075a4c75a407584c75840009377215c721547213c721347201872014009336fa5c6fa546f8286f8240092f6d15c6d1546d0186d0140092b009276a2346b0446a0186a014009230084f6703c670346702c670240084b600466003e6002d600266002560024630246001d600166102c6102460015600140084a008475e02c5e01c5534e5c9245c824552415523d5a9405a84055235598345514d588185513955131571345504d5602c5503955031008465401c008430083f4e24a5194c5184c4e246503485003c4e1254eb484e93c4e0250083e4d01c0083b008374905c490544903c490344902c49024008333b04d4684446824468143b04a3b0463b0453b0443b03e3b03d430443b02d3b0264104c410443b0253b0243f0443f0243b01d3b0163c04c3c0443c02c3c0243b0153b014008320082f3805c380543802c380240082b2e84d368142e84a2e8462e8452e8442e83e33044330142e8322e826318442e81d2e8162f84c2f8442e8152e8140082a008272d0142124a212462123e2a9442a8142123229138290382114e28244211422113a25b402593025830211362404c2401c2112e231442102d2204c210192101100826200441f81c008230081f1c85c1c8541c83c1c8340081b1204d1b0241204a1204612045120441203e178441782412032168441202d158441202a120261384c138441202512024120160081a00817108240314a031460313e0e0440e024031320d0440312a031260b1380b0380304e0a144030420303a07b400793007830030360614c060180302e05124030220384c0382c0301e0081601844018240101c008130001f 9 11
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

def m_38 : Nat := 0xcccc3333cccc3333
def s_38 : List Nat := [0x4444111144441111, 0x333300003333, 0xc0c03030c0c0303, 0xcc003300cc0033, 0xcccc3333]
def g_38 : Nat := 0x4113304041333
def ep_38 : Nat := 0x400020000000000000000000004002200000020000400000404020000000000000000000004110004041000
theorem epk_38 : ep_38 = edgePack 0xcccc3333cccc3333 g_38 := by decide +kernel
def bds_38 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_38 : KnownBin bds_38 := by intro b hb; simp [bds_38] at hb
theorem sub_38 : ∀ b ∈ bds_38, 0xcccc3333cccc3333 &&& b.1 = b.1 := by intro b hb; simp [bds_38] at hb
theorem gl_38 : ∀ b ∈ bds_38, canon b.1 g_38 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_38] at hb
def cc_38_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e0cd0a681301960cb0250320290047063811c08c0c40a2010c18604205f86c8d6403105880c405e12f01780b425a02d000d8001 0x1f240408c0789a0e120194683248069180c14416260268c0401a07024102401c4804518078440d0684e8f8951c9223223462428c074a50d946172742a4d850970512d1203218044280e0414c072880a0f0101a50b4fa069738d1e6da1cd24f954972891e4121c7a3f8a4770e8de1119c194f82296f651dd0a1b993f6f276d04dd9c99b192f62256c249d6891ac84f58096aa11d4821a883f4f07c9a0ed301ba483331064600bcbc159582a2804e1609824118301f030360405c04098001f 13 8191 6 63 10 1023 19 524287
def cc_38_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0300bc6d2b42c1b02c0ac6b0ac2928d96d5454150131484e4380e02cca1280911c8701c01600400 0x2c09132306c4e0f9286e4f1a2301c481ca3e708c9b12944485a82d660963b4e8cd0a2239868c6113d7e4d5f03e7a0f5e02d5a0a9d82674095902458090a1342c09132305c0f9683258098a02554d214b40280a1323c4c4f0d2382c491023a388d8d12d44494982922084f924 10 1023 4 15 10 1023 18 262143
def cc_38_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x94486412077ba1d0e874369b0d86530580a44ca451288441ccd25a289247431148843203 0x6824c0572f954bc532e944180d2e018b6052bb5cacd42a03ca60d1e8409c8f9ea3d4e4b681252c092701c7c131e94c960f250343e092423872091c0246e0922a4c6c0d130246a091a0241c0920b40808c19824 9 511 3 7 10 1023 18 262143
def cc_38_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xf0f0f0c6c0c0c0c0c0c09689888180727069686160602f282828211209080801 0x8135c803507f25c7e2507d05c7c0507a14c791447813c7713476018750144204072024710187001441040400306e4586d4506c24c6b2406a04c690403f030651306602864024120340f024 8 255 3 7 11 2047 20 1048575
def cc_38_4 : Nat → List (Nat × Nat) := unpackCursorV4 0x803e5d4e170381b2d86c2d552a85428524823c9c4e070231007223100640600000000000 0x9e0493e1727428230401e0493293261220e834970512c0906c124913093051220909c1e168304506030092392e46a54440802e0d2301445824160491213220200a8242626086102181442824 9 511 3 7 10 1023 19 524287
def cc_38_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x29a28a05000 0x1201852a48a448946122882223830 6 63 3 7 10 1023 19 524287
def cur_38 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_38_5 (Nat.sub p 160)) (cc_38_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_38_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_38_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_38_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_38_0 p) (Nat.blt p 32)
def f_38 : Nat → Nat × Nat := unpackForestF 0x2892451244a20914411005a780b4b9d0b93c092742800b47016860293e59264b244960512c090052580a4791051244c2441200a430147f169722d2a458288b048028ee2026440400146f0a0a2141200a330129e0252df1ae3e3507c4b8f8941f02e3e0500128eea531d4a23a93c75268ea061d40a009430127ee4091c00c3801401276d3161a62834a4c69480d2131a4200093701266c80a19498320240125e024ac0493ad95c5b2a8b65316ca22d8185b0280248c04278084b566b8acd400423a983c530680210c041fa81250107c9c070041d808374a078940d00419a42383269c64d0915261923932462644f501a0202303226a640f8c81e9902d3204c64094cd1f19a3237278664a4cc169a2303304a6409004190082f01056580f8b019160260105452d20a5a0008270c47c4c4f0311c862320c4624449431180f2301f2403c4d030a50e1200c28c308c064900c1440c2742c4c0309b0612e13460180643518081200d0881c480341a060110104c1407004118394c072880207c101e02034010360205c04098001f 8 11
set_option maxHeartbeats 0 in
theorem rc_38 : dagCheckRootsV4 m_38 g_38 ep_38 166 bds_38 (dagTraceF m_38 s_38 6 f_38) (cur_38 0) s_38 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_0 : treeBlockF 0 32 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 166 (dagTraceF m_38 s_38 6 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_1 : treeBlockF 32 64 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 166 (dagTraceF m_38 s_38 6 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_2 : treeBlockF 64 96 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 166 (dagTraceF m_38 s_38 6 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_3 : treeBlockF 96 128 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 166 (dagTraceF m_38 s_38 6 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_4 : treeBlockF 128 160 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 166 (dagTraceF m_38 s_38 6 f_38) cur_38) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_38_5 : treeBlockF 160 166 (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 166 (dagTraceF m_38 s_38 6 f_38) cur_38) = true := by decide +kernel
theorem nj_38_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 166 (dagTraceF m_38 s_38 6 f_38) cur_38) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_38_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_38_1 h1 h2)
theorem nj_38_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 166 (dagTraceF m_38 s_38 6 f_38) cur_38) i = true := block_join nj_38_1 (fun _ h1 h2 => treeBlockF_at nb_38_2 h1 h2)
theorem nj_38_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 166 (dagTraceF m_38 s_38 6 f_38) cur_38) i = true := block_join nj_38_2 (fun _ h1 h2 => treeBlockF_at nb_38_3 h1 h2)
theorem nj_38_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 166 (dagTraceF m_38 s_38 6 f_38) cur_38) i = true := block_join nj_38_3 (fun _ h1 h2 => treeBlockF_at nb_38_4 h1 h2)
theorem nj_38_5 : ∀ i, 0 ≤ i → i < 166 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 166 (dagTraceF m_38 s_38 6 f_38) cur_38) i = true := block_join nj_38_4 (fun _ h1 h2 => treeBlockF_at nb_38_5 h1 h2)
theorem nc_38 : ∀ i, 0 ≤ i → i < 166 → (dagCheckNodeV4 m_38 g_38 ep_38 bds_38 166 (dagTraceF m_38 s_38 6 f_38) cur_38) i = true := nj_38_5
theorem lb_38 : LowerBin m_38 s_38 g_38 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_38 kn_38 sub_38 gl_38 rc_38 nc_38

def m_39 : Nat := 0xcccccccc33333333
def s_39 : List Nat := [0x4444444411111111, 0x33333333, 0xc0c0c0c03030303, 0xcc00cc00330033, 0xcccc00003333]
def g_39 : Nat := 0x4040c11131333
def ep_39 : Nat := 0x4080000022000040008000200200004040c0002020000000000000000000004040011101000
theorem epk_39 : ep_39 = edgePack 0xcccccccc33333333 g_39 := by decide +kernel
def bds_39 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0), (m_2, s_2, 4, g_2)]
theorem kn_39 : KnownBin bds_39 := by
  intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_0
  · exact lb_2
theorem sub_39 : ∀ b ∈ bds_39, 0xcccccccc33333333 &&& b.1 = b.1 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_39 : ∀ b ∈ bds_39, canon b.1 g_39 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_39, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cc_39_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xda16c07583a81d0168033839c0cc0e507203900c806402f8b589ac05602909480a20ce0e7013419614b025032418c1a9740d0001 0x384c07c920a92c052480a48071180d924194602e8c014960292c1525c284a44c910912111240408f879190e93e1a264144b40c950c1261624a2049002ae0695401830010501092032340a2a8014d0149a03a30042880a480109203234032a80149109a7203423f49c78908251e8123a3946c6c8d4b91a0055e2b2ba015709cad12156212aa1e55002a90714e01a940351830a10593e0927a104b808968041d018320105406088074fa769603d1c03a18064fa34973c91c0321cba3f01c76038de3d198054f8b2970a51c02a1bf13f01a76034ddd499b612f5f2568649c04918044f008960111c02218043f01876010dc06198042f018560109c06118041f018360105c06098001f 13 8191 6 63 10 1023 19 524287
def cc_39_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xe4b72cd321c82f3b86e0ace929ca61946058020053131448f2384c22c492240811c4701842404401 0xe8d1c2883a306ca27cd03d468d154069232513b680c154e89e2e5138680b154dc9e0e8f152883a3c50a2265112289693da89d4c4da326a8934d51f688e734659231c518585369295294688a2a0513025d792d149a5a8c042896234a0aa0a4d2a46021441092528d282a931209492468c22468055c289e064b152582920 10 1023 4 15 10 1023 17 131071
def cc_39_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xc20c20ba4b62b41b02ae1a649499218e28a28818427c47a17627227016c26a16625e45c15635414e315d1020c2044002 0xf5cbad40045c03142d34c6a4803930b4931a130664c22b4c03932394c644c2ab4aa6d1a794a9a51a393e8a4e5d932704c58930544c2ab40524829140944d02934a48c02144019429a30a25424944544c27b40524826240948d02a34988c021440a8c023409448006509a8c25950925103a3c8ed00053c0c4b0392c8ad00053c0c4b0075ebcd6ae35601d4adb4e03d2acb4903d200f46b0d0abb41acd02a25aa095a223e108f6715a9055a313e164f6312e884a5c9226c4857120010f40c39010d40c316a8f101540e8c0f9447c9020a343c5500d346a8f0e954 12 4095 5 31 10 1023 18 262143
def cc_39_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xc1abc2b82b80b80b80b61b60b0379c7617607607607607607417404584214204014003e13c13c03c03c03c0363303018 0x3af4235a836ac01d4807a73c34d5b47b048e6051ab7a31802b4fe55806a500d4901a8cf0504069b00d356e25c7e488021e80c390086a030c4060c80c113e480b44d007220052400a88b4d0006981e92001e92fad05f12d3da567849a03928072300e456d47c788c802af3d15a792ac0154806a73c14d7727cc44e9d89b0613201a5c034b4061480c210083a03064020a80c1100c68034d1d1ad39b5600cbce4969c52b006527049c03928072337a426047c128f5b8a73694267274cc4e5189b049314624cc2494021680c290084a03084069a005243a2486e4d007a42d340062400c8d002ae141546b69cd4d09a52d342566747ccc8f5111a8123200abcca56990ab005526329c0352806a3311426126c884d580970112d0083a03064020a80c11 12 4095 5 31 10 1023 19 524287
def cc_39_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xffcfe0fe0fe0fa2fa0f81c5ac02c00c00c00be1be0b8381c8007e17e04ba4a04a04434023e107c060060060041040002 0xa145e00c5d01b5d9d35901b55a235100a5e00a5d00a4ea124900a4200a419a23e95232a015d651595c1559f1510094d871457312d501250085d0085900855008510082d0082500a5c00a4c01a3c00b5e9d35a9c35600b5201b4e9234d9b25a9a25601a4a01a4901a469224101a3601a355b13d9913998135621316b129421210083d018390083501831018290182101b4400a3400a445a24001a30411309635a953569234d01b4a01b4601b4500a5e9425a9325600a5201a4e9224d01a3e01a3d019497d1416a139401316f12d91129901250c12101839018310082d0182900825018210092800a5e00a5d8625500a528024e7c2426923a4e23600956861558e14e0194a019467a1428d13e6513a8c136271320092e0092d0082d008250081d008190081500811282544b1340092428450491240095c8645e00c5d01b5d8435901b558a3518925d722595c2558825100a4d872450095e0095d0094e8614900942009417f13e7b1326812a481260085d0085900855008510081d008150194c00a5c00a4c 12 4095 5 31 11 2047 20 1048575
def cc_39_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x6e0dc1b83703f87c0f05e009a10018430003 0xc5e00c5d01c5500c5200b5601b5500b4e00b4d9d23dab239aa235942318413da9139a81357a13100859008510084d008450083d0083900835008310093c00b5e00b5da135500b529b34e9634200a56a1255a624e01a4a01a469424200a3e00a3d7413d541357212da5129a4125271210083d008350082d00829008250082100a5c512342815400934 11 2047 5 31 11 2047 20 1048575
def cur_39 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_39_5 (Nat.sub p 160)) (cc_39_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_39_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_39_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_39_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_39_0 p) (Nat.blt p 32)
def f_39 : Nat → Nat × Nat := unpackForestF 0xa88e6a235a84e6a13501d2e924ea44a691250192e7f519f9267d5d9f544064798d6a63569896a6256984e66135018fe435a90d5a425a9095a424d904a64125018ce314e8c4fa31360152e1b51869761a518691619490151dff5a7fd59fe397f8d5fd5a7f558053f76d05da5a76959d95a76559d94d764f9d936014cdb75a6dd59b65a6d959b64e6d909b54e6d508052f60d398342609698256608f9823d605698156605398142604d9812e014ad135a5dd41135644d396a4c44d25134244d05134055d01125a518c14a305154112564fd01115a498c1323049541292049511115647d01112e45d0111290149c0b4e418d00b4202938f7403d8d00a423ad00e93c028d8df40374f00a352f8f8be392f8c8be312f8c0bd2e2f4b40a342d8c0b23402574aa30288d0a154025689920254900956238c08a3402554423e1f4904232104f86e301b4904132198c04126178c04125114b8452911488452111480412402550094e0d5500942024f82954024f4092e078c00e3405480112403550092d0148c001f 8 10
set_option maxHeartbeats 0 in
theorem rc_39 : dagCheckRootsV4 m_39 g_39 ep_39 172 bds_39 (dagTraceF m_39 s_39 7 f_39) (cur_39 0) s_39 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_0 : treeBlockF 0 32 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 172 (dagTraceF m_39 s_39 7 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_1 : treeBlockF 32 64 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 172 (dagTraceF m_39 s_39 7 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_2 : treeBlockF 64 96 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 172 (dagTraceF m_39 s_39 7 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_3 : treeBlockF 96 128 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 172 (dagTraceF m_39 s_39 7 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_4 : treeBlockF 128 160 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 172 (dagTraceF m_39 s_39 7 f_39) cur_39) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_39_5 : treeBlockF 160 172 (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 172 (dagTraceF m_39 s_39 7 f_39) cur_39) = true := by decide +kernel
theorem nj_39_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 172 (dagTraceF m_39 s_39 7 f_39) cur_39) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_39_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_39_1 h1 h2)
theorem nj_39_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 172 (dagTraceF m_39 s_39 7 f_39) cur_39) i = true := block_join nj_39_1 (fun _ h1 h2 => treeBlockF_at nb_39_2 h1 h2)
theorem nj_39_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 172 (dagTraceF m_39 s_39 7 f_39) cur_39) i = true := block_join nj_39_2 (fun _ h1 h2 => treeBlockF_at nb_39_3 h1 h2)
theorem nj_39_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 172 (dagTraceF m_39 s_39 7 f_39) cur_39) i = true := block_join nj_39_3 (fun _ h1 h2 => treeBlockF_at nb_39_4 h1 h2)
theorem nj_39_5 : ∀ i, 0 ≤ i → i < 172 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 172 (dagTraceF m_39 s_39 7 f_39) cur_39) i = true := block_join nj_39_4 (fun _ h1 h2 => treeBlockF_at nb_39_5 h1 h2)
theorem nc_39 : ∀ i, 0 ≤ i → i < 172 → (dagCheckNodeV4 m_39 g_39 ep_39 bds_39 172 (dagTraceF m_39 s_39 7 f_39) cur_39) i = true := nj_39_5
theorem lb_39 : LowerBin m_39 s_39 g_39 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_39 kn_39 sub_39 gl_39 rc_39 nc_39

def m_40 : Nat := 0x33333333cccccccc
def s_40 : List Nat := [0x1111111144444444, 0xcccccccc, 0x30303030c0c0c0c, 0x33003300cc00cc, 0x33330000cccc]
def g_40 : Nat := 0x111311330404040c
def ep_40 : Nat := 0x20000000080002002200000008000200000404040c00000000000000001110110004040400
theorem epk_40 : ep_40 = edgePack 0x33333333cccccccc g_40 := by decide +kernel
def bds_40 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_40 : KnownBin bds_40 := by intro b hb; simp [bds_40] at hb
theorem sub_40 : ∀ b ∈ bds_40, 0x33333333cccccccc &&& b.1 = b.1 := by intro b hb; simp [bds_40] at hb
theorem gl_40 : ∀ b ∈ bds_40, canon b.1 g_40 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_40] at hb
def cur_40 : Nat → List (Nat × Nat) := unpackCursorV4 0x284991220c080e4701 0x149a293422890929d23314a428c64b8491001f 7 127 3 7 10 1023 15 32767
def f_40 : Nat → Nat × Nat := unpackForestF 0x64a323152aa685462972510a4401f 3 10
set_option maxHeartbeats 0 in
theorem rc_40 : dagCheckRootsV4 m_40 g_40 ep_40 9 bds_40 (dagTraceF m_40 s_40 5 f_40) (cur_40 0) s_40 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_40 : treeBlockF 0 9 (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 9 (dagTraceF m_40 s_40 5 f_40) cur_40) = true := by decide +kernel
theorem nc_40 : ∀ i, 0 ≤ i → i < 9 → (dagCheckNodeV4 m_40 g_40 ep_40 bds_40 9 (dagTraceF m_40 s_40 5 f_40) cur_40) i = true := fun _ h1 h2 => treeBlockF_at nb_40 h1 h2
theorem lb_40 : LowerBin m_40 s_40 g_40 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_40 kn_40 sub_40 gl_40 rc_40 nc_40

def g_41 : Nat := 0x1117153f1517173f
def ep_41 : Nat := 0x400020000000428000002280006002a000200280006040c0406060c11121030101212301114150015141400
theorem epk_41 : ep_41 = edgePack fullMask g_41 := by decide +kernel
def bds_41 : List (Nat × List Nat × Nat × Nat) := [(m_28, s_28, 8, g_28), (m_30, s_30, 8, g_30), (m_31, s_31, 8, g_31), (m_34, s_34, 8, g_34), (m_35, s_35, 8, g_35), (m_33, s_33, 7, g_33), (m_29, s_29, 6, g_29), (m_32, s_32, 6, g_32), (m_12, s_12, 5, g_12), (m_17, s_17, 7, g_17), (m_36, s_36, 8, g_36), (m_16, s_16, 5, g_16), (m_10, s_10, 5, g_10), (m_8, s_8, 4, g_8), (m_38, s_38, 7, g_38), (m_14, s_14, 5, g_14), (m_37, s_37, 7, g_37), (m_13, s_13, 6, g_13), (m_20, s_20, 5, g_20), (m_24, s_24, 5, g_24), (m_3, s_3, 4, g_3), (m_21, s_21, 5, g_21), (m_4, s_4, 4, g_4), (m_19, s_19, 5, g_19), (m_2, s_2, 4, g_2), (m_11, s_11, 5, g_11), (m_15, s_15, 5, g_15), (m_6, s_6, 4, g_6), (m_23, s_23, 5, g_23), (m_9, s_9, 4, g_9), (m_25, s_25, 5, g_25), (m_7, s_7, 4, g_7), (m_1, s_1, 4, g_1), (m_40, s_40, 6, g_40), (m_39, s_39, 8, g_39)]
theorem kn_41 : KnownBin bds_41 := by
  intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_28
  · exact lb_30
  · exact lb_31
  · exact lb_34
  · exact lb_35
  · exact lb_33
  · exact lb_29
  · exact lb_32
  · exact lb_12
  · exact lb_17
  · exact lb_36
  · exact lb_16
  · exact lb_10
  · exact lb_8
  · exact lb_38
  · exact lb_14
  · exact lb_37
  · exact lb_13
  · exact lb_20
  · exact lb_24
  · exact lb_3
  · exact lb_21
  · exact lb_4
  · exact lb_19
  · exact lb_2
  · exact lb_11
  · exact lb_15
  · exact lb_6
  · exact lb_23
  · exact lb_9
  · exact lb_25
  · exact lb_7
  · exact lb_1
  · exact lb_40
  · exact lb_39
theorem sub_41 : ∀ b ∈ bds_41, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_41 : ∀ b ∈ bds_41, canon b.1 g_41 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_41, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_41_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xa6ec286aaa062a60c28a3c2132b82c420a817cac1eb8e7231990f06400579ad5ca395f274a9a91a2043c58d77035214d1072ab34a78628238929c23a2079aa101cc20bf003000001 0xc6e00318806c5a00715802b6a026d9802b4d006d1401a4e00e93402a3a0068d80596a0265980895e01657405955016548019490165040086e0161a8098660021880b8560161540184e0061280184900612001846006108058410161000283e00a0e80283600a0c81f02e0160b41c02c0160a815826016094158240160880581e01607406c5a00715800b6e026da809b66002d8801b5e01ad6801b56006d4801b4e016d3401a4e00690803a3e00e8f403a3c00e8e403a3506a8c803a310708c00296a0265980293d00a4e40293500a4c40392e00a4b40586a0261980885e016148018490161040183d0060e4018350160c40382e00e08806b4a006d1802a5a0269580193e0364f40292a00a498018390160c400c5f02716c06c5700314c00b5f026d6c01b57002d4c01b4f01ad2c01b4705ed0c00a5f00a96c02a5a00a95c09a5600294c02a4f00a92c02a4700a90c02a3f0068ec01a3700a8cc0095f02656c0995700254c0394f01a52c0394700e50c0d93f0364f80193b0064dc0d9330704c80292f00a4ac0292a00a49c0292600a48c0085f01616c0585700214c0584f00a12c0584701610c0583f0060ec018370160cc0282f00a0ac0282700a08c0381f00e06c0381701604c00d6f0275ac06d6700358c00c6f0271ac01c6700318c01c5f01b16c01c5705f14c00b6f00edac03b67002d8c03b5f00ed6c03b5700ed4c03b4f00ed3801b4b006d1c03b43078d0800a6f00a9ac02a6a00a99c09a6600298c02a5f00a96c02a5700a94c02a4f00692c01a4700a90c02a3f00e8f802a3d0025bc0596b0165a8059670265980096301657c0e95e01657405957016554059530165480594f00652c0194701650c0393f00e4f80393b00e4dc0393300e4c80292f00a4ac0292700a48c0086f0021b80586b0161a805867026198008630021880585702e1580585501613c1d04e00612c0184a00611c0184601610c0584200e0fc0383e0160f41b03c00e0ec0383a00e0dc0383600e0d40383400e0cc0383200a0bc0282e00a0ac0282a00a09c0282600a08c0282201607c0581e01607400c6e00318806c5a00715800b6e026da809b66002d8801b5e016d6801b56006d4801b4e01ad3401a4e00692401a4200e9041824000e8f403a3900e8d403a3100a5a80996600a4f40293900a4d40293100e4b80292d0261a8098660221780885201e1340184501e0f4018390060d40183100e0b803822002d7800b52016d2801b4600a96809a5600a8f402a3500e4f40393502616809856022138088420060e40183105e53000d6e0275a809d6600358805c5e01717400b6e002d8801b5e006d7401b5c006d6401b5502ed4801b51060d4006b4a006d1802a6a0269980ba5e00a9741525c00a96402a5500a94802a5100a94002a3d0068d41595d02e5640b95505c5440193e00e4f40292a0064980986a0261980885e0221740884e01612408842016104018390160c409b5a026d5800a5e00294806a4a00691801a3e02e8c80192e00e4b40985a0261580182901608400c5f02716c06c5700314c00b5f026d6c09b5a026d5c09b56002d4c02b4f016d2c02b4700ad0c00a5f02696c01a5700294c01a4f01a92c01a4705e90c01a3f02e8ec01a3702e8cc0095f00e56c0395700254c0394f00e52c0394700e50c0393f00e4ec0393900e4dc0393300e4c40392f00e4b80192b00649c039230544880085f01616c0985a01e15c0985600214c0784f01612c0284701610c0783f00a0ec0283700a0cc0782f0060ac0182701608c0381f00e0780381b00e05c0381300e04800d6f0035b809d6b0275a806d6702759800d6300358800c6f0271ac06c6700318c05c5f01717805c5d002dbc09b6b006d9c00b63006d7c01b5d01ad6c0bb59006d5c01b5502ed4c19351006d3c06b4b006d1c17b430029bc03a6b00e99c00a6300e97c03a5d00e96c03a5900e95c03a5500e94c03a5100e93c03a4b00e91c03a4300e8fc03a3e0068ec01a3700e8cc162320025bc0296b00a5a8029670265980096300a57c0b95e00a5741415c00a56c0295900a55c0295500a54c0295200a5440295000a53c0294b00a51c0294300a4fc0193b0064dc0293300a4bc0392e00a4b40086f0161ac0986a01e19c0986600218c0785f02e1780b85d01e13c0b84e01612c0584901610c178420161040783f0060ec018370160cc0382f00e0b80382b00e09c0382300e0880281f00a06c0281700a04c0d94c0031b800c6202316801c5600ada809b6600ad3401b4500693803a4d00a8e801a360165740595a0225580595500653801949006508059410165000086e0161a8098660021880885e0161740184e0161341004c00612801846006114018440061080283e00a0e80283600a0c81202e0160a8158260160880581e01607400b5e002d4801b4a006d1802a5a02695802a3d00a8d40393d00e4d40292a006498018390160c409c6a00719801c5e02314800b6e026da808b66002d8801b5e006d6801b5601ed4801b4e016d3401a4e00692401a4200e9041024000e8f403a3900e8d403a3100a5a80996600a5340194500a4f40293900a4d40293100e4b80292d006124058410060f4018390060d4058310035bc08d6b02759c00d630031bc09c6b00719c00c6300717c08c5b00715c08c53002dbc03b6b00ed9c00b6300ed7c03b5b00ed5c03b5300ed3c03b4e006d2c01b4700ed0c113420029bc02a6b00a9a802a6702699800a6300a97c02a5b00a95c02a5300a93c01a4b00691c02a4300a8fc03a3e00a8f40096f0165ac0596700258c0595f0165740595b0165680595705e5580595501653c0c14e00652c0194701650c0594200e4fc0393b00e4dc0393300a4bc0292b00a49c029230021bc0086e0161ac0586a01619c0986600218c0086201617c0b85e0161740584f03c1380184b00612801847006118058430161080383f00e0f80383b00e0e80383700e0d80383300e0c80282f00a0b80282b00a0a80282700a0980282300a0880581f0160780581d0031b808c6a02719800c6201f17807c5d006d6401b51006d3401b49006d1401b4100e93403a4900e91403a410068f801a3200a5a80996600a5340294900a5140294100e4b80292d01e17407855006134058490061140184101ad6806b56006d3805b4d00693801a4200a5a80996600e4b80292d0161a80986601e1780585d0061280184602e0d80583500e0b80382200a078028120035bc09d6b02759c00d630031bc01c6b00719c00c6300717c01c5b00715c01c53002dbc00b6e01edac09b6a026d9c09b66002d8c00b6202ed7c0d35e01ed6c0bb5a02ed5c17b5601ed4c0bb52006d3c01b4e016d3400a6f00e9ac03a6700298c03a5f00e96c03a5700e94c01a4f00693801a4b00691c01a4300690803a3f00e8f403a3b00e8e403a3700e8d403a3300e8c40096f00a5ac0296a00a59c0996600258c0295f00a56c0295700a54c0194f00652c0194700650c0293f00a4f40293b00a4e40293700a4d40293300a4c40292f00e4b80292d0021bc0586b0261a8078670261980086301e17c0b85e01616c0785701614c0c05200612c0184a0061240184700611801843016104018370060d80183500e0bc0382e00e0ac0382700e08c0382200a07c0281e00a06c0281700a04c028120164a00b92401a1500582802e09015b540164a00b92405e150038340160a00b82400317c09c5b02715c00c53002d7c02b5b00ad6802b57026d5800b5300ad3c02b4b00ad1c02b4300297c09a5b02695c00a5305693c0a24b05691c092430068fc02a3b0068dc01a3300257c0595b016568059570265580095301653c0614e01652c0594701650c0594200a4fc0293e00a4ec0293700a4cc029320164bc0592b0164a8059270564980392300217c0085e01616c0585700214c0085201613c0584b0161280584705e1180584300a0fc0283b00a0e80283700a0d8028330160bc0382b00e0a80382700e0980382300607c0181e00607402a5a0269580584a01a1180183e0160f408b5a026d5805b4e016d3402a5a02695802a3900a8c40893d0564d40584a01a118088360160d408c6a02719805c5e01717401b4d006d1408a4a00e9240724800e91803a410068f801a390068c803a310188c00296a0265980294900a5040392e00a4b40585a01a158088460161140183e0160f402a5a02695802a4d00a9140193e0064c80292a00a49808d6a02759800c6e0231a809c6600318805c5e01717401b59006d4401b4d006d2401b45006d0403a5900e94403a4d02292803a4901092003a4600e91403a4400e90401a3e0068c80296a0265980295d00a5540294d00a5240294500a5040392e00a4b4058590161440184d0061240584500610400d6f0275ac09d6700358c00c6f0071ac01c6700318c01c5f00716c01c5700714c00b6f00edac03b67002d8c03b5f00ed6c03b5700ed4c01b4f006d3801b4b006d2401b47006d0c01b4200ed04083400029bc02a6b00a9a802a6702699800a6300a97c02a5b00a95c02a5300693c01a4b00691c01a4300a8fc03a3e00a8f40096f0165ac0596a01659c0996600258c0595f0145780595b01655c059530165480194f0165340194b006528019470065180194500e4fc0393e00e4ec0393700e4cc0393200a4bc0292e00a4ac0292700a48c029220021bc0086e0161ac0586a01619c0986600218c0086201617c0305e01616c0585a01615c1785601614c0585200613c0184e0161340383f00e0f80383b00e0e80383700e0d80383300e0c80282f00a0b80282b00a0a80282700a0980282300a0880181f0060780181d00317c09c5b02715c00c53002d7c09b5b006d5c00b53006d3c3734b006d1c3234300297c03a5b00e95c00a5300e93c03a4b00e91c03a4300e8fc03a3e0068ec01a3700e8cc2723200257c0295b00a568029570265580095300a53c0294b00a51c0294300a4fc0193b0064dc0293300a4bc0392e00a4b40085f02616c0985700214c2004f06812c1304703810c0b03f0060ec018370080cc0382f00e0ac0382700e08c0281f00a06c0281700a04c00c5fcd116f1b45700314c00b5fc54d6c01b57002d4c01b4fc40d2c01b47b8cd0c00a5f00a96ea225700294e9924f00a92e8824700a90e8023f0068ec01a3700a8cc0095f9c456e1415700254dfd14f79c52dc41476d850d9b13f0064ec019375e44cc0292f55c4acd612700a48c0085f01216c0385700214c0384f01212c0384701210c0383f3280f80183b0060dc048331d80c80282f0120ac3802a00e09c0102600a08c0381f01206c0381701204c0003f 18 262143 7 127 11 2047 22 4194303
def cc_41_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x92a9a34ac7f7b9fa8679e99c83f6a6f5736d5cc0170855c2016e054e9a116c743e38fb29398a8e38538a08ce2932e14ca822d6a892471f2ac59c614e3053011401837b1003b80001 0x175b806b686c6d118d21b194463080b6d036d202d9405b081b59016a20a9b4153482a65054c202974152a8096d032d20259404b085959012a2fc1b824369c86c090d212194243104861090c0060f80c19028260704a12074240a80d6e15ad41b59806b10cc6a0d8cc171782e2e81b5d036b206d540da881b49036820a974152c82a55054a20a93415228596a192cc1a5782cae81959032aa065480ca8819500d29c165242ca1059410b28012174242c84855090a21212424208183e030640a0981c1280d6f31ad70959c06b180c6f038d60719c063181c5f038b60715c0e2980b6f056d60ad9c05b182b5f056b60ad5c15a981b4f0369606d1c0da180a6f0b4d6169a82d33c0266014c61697cc52f05a5b0b4ae1694c2d2901a4f0b49a0692c0d2501a470348c06914151f82a3e054760a8dc151982a32012de025b82cb58596a0b2cef859804b1809620b2be4a5782cad8595a0b2aef45582ca9859520329e065382ca68293f0527c0a4ec149d029370526c0a4cc14990192f0325c064b404378486b090ce0218c242f8485b090ae1214c0c278184e030960611c0c21818420506e0a0d81c1a8482f0905a120ac241384825090461207c240e8481b090321205c240a848130902223164062884a3a0946c0a4b4149288d6e01ada031b8063680c5e118b203148062881b6e036da06db00db481b65156c406d85d9b00aa6e314da629b055348aa65154c462984e53001a3e0947a0a5b414b482965052c20a4f40c9a8292d0324a2e1b42c348a8650b0c20317cc62dba457018a602d7c0dad81b57016a606d3c0da581b47036860297ce52d98a57014a66293cc52598a4731486068fc0d1f04a3d012be0a56c14ab809530529e0a52c14a3829430327e0a4f40c9d819370326a064cc14978292d032560649c0c9281923010be6e16cfc2b808533109e6e12cfc23988430307e060ec0c1b818333705e620acc4139b8230503e0a06c140b82813018bfd516f7a2b80c53016bfb4d6c0dab80b530369facd2c0da3e8343014be0a96c152b80a530549e0a92c152382a430547e068ec0d1b82a33012bf9856ec0ab80953aa29f4452e50a3c71438a27e064ec0c9bbc1330525e0a4ac149382923010be1216c242b808530909e1212c2423848430907ee40f80c1d8183709066120c81413828260704a1207c240d8481709026035bc46b586d6701ac6031bc0e3589c6a038ce07198063181c5f038bc071740e2b81c55038a65f14805b780b6e0d6d626da845b389b66016c602d880dab81b56036aa06d3c0da717b4d014de0e9ac1d3380a63074be0e96c1d2b83a530349e069380d2581a490348e0690c0d2103a41624800e8fc1d1e83a3b074720e8dc1d1a83a3307462025bc14b58296a052ce2659804b18295f052b60a55c14a98194f032960651c0ca18293f0527a0a4ec149c829370526a0a4cc14988292f0725c0a4b404378986b130ce0218c442f8685b0d0ae2214c0c278184b0308e0610c341f8b83d11076160e4441b8b8350d066160c41c178382b0704e0e08c140f8281b0502e0a04c44a6059400f088d80f01c1a05b4c682980a5003c1e0883001ade235ac4eb380d63018de071ac0e3380c63038be071740e2d97c5a038ae071580e2a80b6f016dc22dac4db509b67136cc02d8c05b101b5f036bc06d740da781b4e2f69a029bc1d3583a67014c60e97c1d2d83a57074a60693c0d2701a4b0348e0690c0d2103a3f0747a0e8ec1d1c83a370746a0e8cc1d188096f052d60a5a814b389966012c60a57c14ad82957052a60653c0ca581947032860a4fc149e8293b052720a4dc149a82933052620a4bc1c970292d010de261ac4c3380863110be5e16cbc2b888530309e0612c0c23818431107e2e0f5a81d858396606e2e0d44419858310705e0e0ac1c13838230503e0a06c140b82813018be2316c362b80c53016be02d7835ad88b57016a602d480da381b460368a0297c152d82a5a054ae26958052982a4f054960a91c152182a3f0547a0a8ec151b82a35054660257c4cad89957012a62253caca68394b0d28e5651444a18393f0727a224ec1c9b8393507266064bc149581927032460217c4c2d89857010a62213c342586847110861a0fc441d858391106e1a0cc2c188282f050560a09c1411ad01f2b0365605d500980b5e016a40ed280da302a5a134ac0a8f4151a9594d2b28a064f4049a858390b062031b8063103c5a038ac0ada84db302b4d0368a269a84d3308a5e2b4ba56954452901a4e0749a0a8e80d1b0096e132d42659804b1159562b2aa06538bca6b014c0527c0a4e8149b029321125c224b40c248a0412b052a40845c0e858191702a16044063700c62118b40715815b509b660569a06d14053700a62114ba22968452b15a552b4a8069381d2682a3a0346c025b844b509966012c42257844ae8194e1129a5e530149f0293a0526c0a4c8ac970892d03092241056016958251103a160645c0a85811074882257034aa0694c112885e9506c9200c6e018c4b51680e2b02b6a136cc0ad340da289a6a134cc56979612901a4e0749a0a8e80d1b0096e132d42659804b10895e172b45e55844a90194e1729a36530149f0293a0526c0a4c82c970592d0309216104ac15058291704c160845c0b0b8152b24822170342a0684c110882e490c41200c6e018c4a91680e2b02b6a136cc0ad340da280a6e014c4a4968ad2b01a4e0749a0a8e80d1b0194907282164b42c95159260b24a5649004370586a130cc02188442f0585a2f0ac161480c270584d3d0980a0f8141d02836050642e0b82c168581e0b03a0317c4e2d89c57018a602d7c05af01b5b036ae02d4c05a901b4f03696c4d280da381b46036860297c152d82a5a054ae26958052982a4f054960a91c152181a3f0547a068ec0d1b81a35034660257c4cad89957012a65653d78a5959475c286064fc0c9f0393d0325e0a4ac1495019270324c0648c042f8985b130ae0214d08279e04b2c08e4410c0c1f8183b03072060dc0c19880310505e0a0ac1413828235603e5606cac0ba8013138d4071980e2f08c52016dc26da845b300b62036bc06d680dab05b520369c1ed340d2701a49034840e905212003a3e0747a0e8f01d1c83a35114640e8c511180296a132cc0652414a08293d052720a4d414988392e0525a1e1340c228683d03072060d40c1880c5f118b62715c062980b5f136b606d5c05a981b4f1169606d1c45a180a5f054b60a968152b89a56014a60a93c152582a47054860a8fc0d1d81a37054660257c4cad89957012a60e53c1ca5839470b2867a4fcf49f0193b0326e7a4cd10990292f052560a4a8149382926052460217c2c2d87857010a60a13c2c258e84a0f08e2e1182c218783f1707c060ec0c1b858330e0640a0bc141582827050461e07c1c0d838170702602d7805a901b4a0368c0a9684d2b02a3d0546a0e4f41c9a81839030627a530152d09a560327c7a4f4149502926018dc231a84e3300c620b8bc1717405b700b62116b406d580da688b4a0369290d200da301b450368806d04153509a660549a0a924152282a410547a068d444a68894a462928852044a3159452b288225040c9f0393d0525406498442d05859110ac1614444230b8450307c060e40c19058310c060035bc46b589d6701ac6031bc063707c6b138d42719c4e3300c63018c41717c2e2f05c5d016de26dac0db380b63036be22d6c0dab88b530369e06d3445a5a63490368e06d143da18bb41014de0e9ac1d3380a63074be0e96c1d2b83a530749e0e9341d258ba4a07492949201d2383a460748a0e9101d2183a410747e0e8f80d1d81a3707466848c804b78296b052d40a59c4cb300963052be0a56c14ab829530529e0a53414a5829490528e0a51414a1829410527e064ec0c9b829330525e0e4b814968086f0b0d61e19c04318585b1d0b4161643c2b8b8560b0a6161443c238b8461708a1e0fc5c1f0183b0306e160cc28190382f070560e09c1c118281f050360a05c14098d94c 18 262143 7 127 11 2047 19 524287
def cc_41_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x91632428690a024201908021f46795d1d3246c9097b6e5b66d5ca24eb1104ec3d280f4013c418ef8337690d39427fa09f01228a8556a144201a6e06408190004c3010060027c0001 0x1855f046b801c7cc08e17cdf03dbc07b74116e0164e03c9a5a07c090e170d280da301a3e3947a0a4b41492dc368018be0316c062b80c53396be72d6ce5ab9cb530169e02d2c05a380b43034be7296ee92c81a57394a672944052780a4b0148e0290c0d1fdb23b0346f688cc14af8295d052b60a55c14aa829530129e0253404a5809470528a0250c149f8293b0526e0a4cc14978192b0324e0a48c042f8485b010ae0214c04278084b0108e0210c3c1f8583b0f06e160cc3c178b82e030560609c2c11c10220503e0a06c140d028170502c0a04c06b785d6e01ada2f1bf223687c6b178d21f19c56328bc63258c20317c062d80c57018a606dbc0db687b6b176d206d9c0db28bb63c66c202d7c05ad80b57016a606d3f11a581b47bc6860a9bc153682a6b054d20a99c153282a63054c20297c052e80a5b014ae0a954052982a4f054960a91c152182a3f03476068dc15198096f012dc025b404af8095e012b61656404a980952012a21e53c2ca5d414a0f28e2e5182ca18793f1727c064ec0c9b85933802640a4bc14958292a0524e0a49814918486f170dc121b6c8360486b090d21219c243284863090c41218424300085f010b60215c04298484f090961211c24218483f3f07c060ec0c1b84833090640a09c1413038250903e12074240d848170902a1204c3eb700d6d018da171a4063280c61118b2031440db690b69036ca3ed84153682a69054ca0a98404b6809690d2ca0258404ae87955192942e5185c9f18932090da121a42432848613107c120c81413038250903a12054062f88c5b258ae0314c05af92b5b256ae02d4c2da784b4b0968e12d0c052f98a5b034ae0294c0d2788a4b0348e2290c0d1f92a3b31472068dc951992a31012be0a56c14ab809530529e0a52c14a3829430527e0a4f4149d829370526a0a4cc14978192b0324e0a48c042f8585b0f0ae0214c14278584b0f08e1610c241f8483b0f06e120cc3c178b82e030560609c2c11988220503e0a06c140b8281301ade235ac96b380d63018de031b83e358bc6a178cf5d198063180c620b8be171782e2e80b6f316d606d9c05b181b5f116b606d5c45a981b4f0369a22d2cc5a481b470368a1ed0c5da080a6f054d60a99c053182a5f054b60a95c152982a4f0549a0a92c152482a470548a0a90c152082a3f03476068dc15198096f0b2d61e59c04b18595b1d2b4165643cab8b9560b2a6165443ca38b9461728a1e4fc5c9f0193b0326e164ccc4990292f052560a49c14918086f090d61219c04318485f090b61215c24298484f0909a1212c242504849090901211c5c2304845ac0881210c24208483f3107c060ec0c1b84833090640a09c1413038250903e12074240d848170902a1204c2eb700d6d118d223184052e82a55172dc165b404af009520f28c16514dc9f05932052540a4985c37048623707c120c81413038250903a120682c0b048153f028175b806b680c6d018d21b194063080c5d0d8aa06db485b481b65196c26ed6405a882a6d054d20a994153080a5d054aa025b42cb480965012c21656404a88486d090d21219424309b83e090640a0981c1280c5f198b61b15c062980b5f376b606d5c05a981b4f0d69606d1c95a180a5f054b60a95c052982a4f054960a91c152182a3f03476068dc15198095f0b2b6165682cab9f956012a61653c74a70294b0b28e1650c2ca10593f03276064dc2c998292f052560a49c14918085f1b0b63615c04298484f090961a11c24218d83f3707c060ec0c1b8d8331b0640a0bc14158282a0504e0a09814118581f090361205c240980d6f19ad61b59c06b180c6f378d60719c063181c5f0d8b60715c962980b6f056d60ad9c05b182b5f056b60ad5c15a982b4f0369606d1c15a180a6f0b4d6169a82d33d4266014c61697c752f05a5d0b4ae169542d2985a520b49e0692c0d2385a430547e0a8ec151b82a33012de025b82cb58596a0b2cf4c59804b1809620b2ae2e5582caa8594f3729c0652c0ca5019470328c1650c2ca10293f0527c0a4ec149d029370526c0a4cc14990592f0b25c164b404378486b090ce0218c242f8485b090ae1214c24279b84e030960611c2421848420506e0a0d81c1a8482f090561209c24118481f0903a1206c240d04819090301205c2c0b04815a40281204c240880d6d0daca03198363280c5e0b8b40315806294f369016c206d3465a481b45216820a934152482a4505482025b43cb28794d012920251404a08484d090921211424209f83e090640a0981c1281b549ecf0039c0cdb606b680d6c842d8005b01c86c090c0031b8063106c5a038ac02db885b54d366016c406d782dad01b56036a406d3835a682a3d054720a8d415189b96a172cc2257844a90794d0328a1e4f40c9c8193503262061380c210483d09072120d42418828260704a035b806b105c5e0b8ba2ed64dda882a5d054aa025982cb28b95e0b2ba225382ca10485d090aa6e0f82419028260704a035bc06b70bd6ba0ad41b59c56b300d6301ac4031bc663586c67018c61717c2e2f05c5d016df38dac0db380b63036be06d7435ad8bb59036ae06d545da9cc3510369e1ad2c0da392b43014de0a9ac153380a63054be0a974152d82a59054ae0a954152982a510549e0a92c152382a430547e068ec0d1b82a33012de165ae58b507967172cc0258c3caf8b95e172ba1e53c5ca70594b0b2921650c94a1059410f27e064ec0c9b859330525e0a4ac149382923010de121ac243380863090be12174242d84859090ae121542429848510909e1212c2423848430907e7e0f80c1d8183709066120c81413828260704a1207c240d8481709026135b02eb700d6d018da1f1a4063280c61118b2031440db690b69036ca62d84153682a69054ca0a984052e82a55012da165a404b2809610b2b2025442ca50c9463127c164ca48370486d390d8121a4243284862090c212180c41f048320504c0e094240e8481501ade235ac96b380d63018de631ac0e3380c63038be2316c0e2b88c53016de0adac15b380b63056be0ad6c15ab82b530569e06d2c0da382b43014de169ac2d3380a630b4be169742d2d85a5a0b4ae4a9582d2a85a4f3149c0692c0d2385a430b4840a8fc151d82a3705466025bc04b70596b0b2d41659e40b300963012c41657c5caf0595d0b29e625380ca58194a0328e065182ca1859420527e0a4f8149d8293a0526e0a4d81499829320b25e164b82c968086f090d61219c04318485f090b61215c24298484f3109c0612c0c2384843090840a0dc141b038350905e120b42415848270904a1208c240f8481d0903612064240b848150902612044d5be06b780d6e81edc03cbe059703f0f8121c006b798d6b8cace0358c063781c6b038ce0318c0e2f81c5b038ae0714c05b780b6e0f6d62eda85db39bb66016c602d885daf92b5e0f6b62ed685dab9bb560f6a62ed480da781b4e0b69a029bc153582a67014c60a97c152d82a57054a60693c0d2581a47034860a8fc151e82a3b054720a8dc151a82a3305462025bc2cb59b96a0f2ce2e59804b18795f172bc1656c3cab85953312a40652c0ca5019490328e065180ca1859410326e064d80c9a8292f0525c0a4ac14938292305244021bc243584867010c61217c242d84857090a60613c0c270184b0308e0610c0c210483f0907a120ec241c848370906a120cc2418828270504c0e094240f8481d090361205c240a848130d2a81a5100e3e44470174f8169c218be059780d2e8165c094ae069543f0f8121c004a6829450305c160b4140d028160badc035b4463488c61036da06d94153482a61014ba0a9545cb70596d012bc025482ca50c9460327c164f4149502926170dc121b6083604865090c4060f80c19028260704a12074240a84d6c 18 262143 7 127 11 2047 19 524287
def cc_41_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x994524daf93602478c8d29a338287ea1ff41782f5ace86b201ab82658ad94045d1013f6a4b68cf8ea3b854ba682e604a6a61cf98649e0b7b82d8006e90062b004280100000080000 0xa5d00a5a00a5602a5501a3e01a320193e019320292a029260085e008520d84a0b8460183e018320282a028260d81a0081605d6e00d6d7f46d08c690ac6508c6101b6d01b6901b6501b610ba6e0da6d0da6c0ba690ba650ba620da617e26001a3e01a320296d0296902965029610095d0095a00956029550d9540193e019320492e0292d0086e0086d0085e0585900852008510d84a0b8460183e018320d82a0b8260281a0281602a5a0da5601a3e01a320193e019320292a029260884a088460183e0183200c6e08c6a7c46600c6205c5e05c5d01b4d01b4901b4501b4108a4d08a4a0da497b24808a460da450da4408a4101a3e01a320296a0d9660294d0294902945029410193e019320492e0292d0885a058590885605851088460b8450183e018320d94c0294000d6e7956a0ad6600d6205c5e05c5d01b5d01b5901b5501b510da5d0ba590ba550da5101a3e01a320296a0d9660b95e0295d0d95c02959029550295202951029500193e019320492e0292d0d86a0b8660885e0885d0884e0584908842058410b82e0d82200c5f8f45b8d45700c5300b5f01b5b01b5700b5301b4f01b4b01b4701b4300a5f14a5b0da5700a530da4f8c24b0da478b24301a3f01a3e01a3b01a3701a3301a320095f0295b0295a0295780156009530294f0294b02947029430193f0193e0193b0193701933019320292f0492e0292d0085f0d85b7d057008537a04f0d84b780470d8430183f0183b01837018330d82f0d82b0d8270d8230281f0281b028170281300c5fc845bc545700c5300b5f01b5b01b5700b5301b4f01b4b01b4701b4300a5f02a5bbb25700a53b924f02a4bb824702a4301a3f01a3b01a3701a330095fb615bac15700953a914fa214b9e1479a1430193f0193b01937019330292f9812b90127029230085f0485b04857008530484f0484b04847048430183f0183e0383d0282f0482b0482a0482777026028230481f0481b048170481300d6f00d6e00d6d00d670ad6500d6300d6200c6700c660ac6500c5f00c5e00c5d00b6f00b6b18b6900b6700b6300b6101b5f08b5b01b5708b5301b4f01b4d08b4b18b4901b4701b4508b4312b4100a6f00a6b00a6700a6302a5f02a5b02a5702a5302a4f02a4d02a4b02a4902a4702a4502a4302a4102a3f01a3b01a3702a330096f0096b00967009630895f0c95b0c957089530894f0b94d0c94b059490c9470b94508943059411893f0193b01937189330292f0292b02927029230086f0086b00867008630485f0485b04857048530484f0484d0484b04849048470484504843048410483f1883e0183b0183704833048320282702826038250481f0481b04817048137424c04a3c08d6900d6100c6a00c6606c5a01c5600b6e00b6a00b6600b6201b5e00b5a00b5600b5201b4e06b4d01a4902a4102a3d02a3902a3502a3101949441410793d0593907935059310184e0484d3b04c01845018427303e0483d1c83c0483904835048320483104830028260382501a3e1ca3d0292d0292500c5f00c5b00c5700c5300b5f04b5b00b5700b5300b4f00b4b00b4700b4301a5f1ca5b7125901a571ca531ca5100a4f00a4b00a4700a4301a3f06a3b01a3712a330295f0295d0295b0295702955029530094f0094b00947009430293f0293b02937029330292f0192b01927029231c85f1c85b1c8571c8530084f0084b00847008431283f0683b06837128331f82f0182b018271f8230281f0281b028170281300d6f0ad6e00d6d00c6f00c6e00c6d00c5f00c5e00c5b0ac5900c5300c5200c5101b6f01b6d06b6b0ab6901b6701b650ab637236100b5f00b5b00b5700b5301b4f06b4b01b4712b4302a6f02a6d02a6b02a6902a6702a6502a6302a6100a5f00a5b00a5700a5302a4f02a4b02a4702a4302a3f01a3b01a3702a330a96f0b96d0696b05969069670a9650a963059610095f0095b00957009531294f0694b06947129434613f0193b01937421330292f0292b02927029230486f0a86e0486d7006c0486b048690486704865048630486204861048600085f0085b00857008530484f0484b04847048430483f3a03e0183b0183704833048320282702826038250481f0481b048170481300d6e00d6a01d6901d6800d6600d6200d6100c6a06c6900c6600c6106c5e06c5d01b5d00b5900b5500b5101b4901b4102a5d02a5902a5502a510795d0595906955059510485d0485904855048510183e01832028260382500d6f00d6b18d6900d6700d6300d6100c6f00c6e00c6d00c6701c6500c6300c6201c5f01c5b6c45a01c5701c5601c5300b6700b6601b6518b5f12b5e10b5b0ab5a19b576e35610b5312b5200b4f00b4e00b4d00a6f00a6b00a6700a6302a5f02a5b02a5702a5301a4f01a4b01a4701a4302a3f02a3d02a3b02a3902a3702a3502a3302a310096f0096b00967009631895f1b95b4e157189530194f0194b01947019431093f0b93d1993b05939199370b93510933059310292f0292b02927029230086f0086b00867008630485f0485b04857048530184f0184e0184b0184701843018420483f0483d0483b04839048370483504833048310282702826038250481f0481b048170481308d6900d6100c6e00c6d08c6500c6201c5601c5500b6601b6508b5e18b5d0cb5508b5200b4d08b4a00b4600b4500b44028260382500d6f08d6b06d6700d6300c6f01c6b6c46a01c6701c6600c6301c5f01c5e01c5d01c5701c5501c5312c5200b6f00b6e06b6b0ab6a08b6718b6600b6300b6201b5701b5601b5501b4f01b4e12b4d00a6f02a6b02a6700a6302a5f02a5b02a5702a5301a4f01a4b01a4701a4302a3f02a3d02a3b02a3902a3702a3502a3302a310096f1b96b62167009630895f0695b06957089530194f0194b01947019430693f0b93d0893b05939089370b93506933059310292f0292b02927029230086f0486b04867008630485f0485b04857048530184f0184e0184b0184701843018420483f0483d0483b04839048370483504833048310282702826038250481f0481b048170481304d6c08d6e00d6d00c6d01c6900c6500c6108c5900c5100b6d01b6900b6500b6101b5900b510cb4a01b4602a6d02a6902a6502a6100a5d02a550796d0596907965059616a06e0486d1c86c04869048650486204861048600183e01832028260382500d6f08d6b12d6700d6300c6f01c6b01c6700c6301c5f01c5d01c5b12c5a01c5701c5601c5500b6f00b6e08b6b12b6a12b676936600b6300b6201b5f01b5e01b5d01b4f01b4e12b4d00a6f02a6b02a6700a6302a5f02a5b02a5702a5301a4f01a4b01a4701a4302a3f02a3d02a3b02a3902a3702a3502a3302a310096f1b96b5e167009630895f1295b12957089530194f0194b01947019430893f0b93d1293b05939129370b93508933059310292f0292b02927029230086f0486b04867008630485f0485b04857048530184f0184e0184b0184701843018420483f0483d0483b04839048370483504833048310282702826038250481f0481b048170481300d6e00d6a00d6600d6200c6a00c6605c5e05c5d01b5d06b5901b551bb5102a5d02a5902a5502a510595d00959009550095105949059410485d0485904855048511b83e04832028260382500d6f00d6b00d6700d6300c6f00c6b00c6700c6301c5f1bc5b01c571bc5300b6f00b6b00b6700b6302b5f02b5b02b5702b5302b4f01b4b01b4702b4300a6f00a6e00a6d00a6705a6500a6300a6205a5f05a5b05a5a05a574b25605a5305a4f1ba4e01a4b01a4705a4305a4202a3f02a3b02a3a02a3702a3602a330096700966059650595f1295e0595b0595a059576715605953059520594f1b94e0194b0194a019470194605943059420293f0293e0293b0293a029370293602933029320092f0092e0092d0086f0086b00867008630485f0485b04857048530484f1b84e0184b0184704843048420283702836038350482f0482d0482b0482704825048230481f0481d0481b048190481704815048130481100d6e00d6a00d6600d6200c6a00c6606c5606c5501b5d6535901b5506b5106b496134102a5d02a5902a5502a5102a4902a410095d0595900955009510794d069450485d0485904855048510484d048451f83e04832028260382500c6a00c6601c5e6045200b6e00b6a00b6600b6208b5e06b5a06b5608b5201b4e07b4d01a4902a4102a3d02a3902a3502a310794d019450093d0193900935009310184e0484d1f84c01845018421f83e0483d1c83c048390483504832048310483002826038250481d0481506d7c08d7008b7c06b7807b7406b700793c059305b07c0487006b4407934 18 262143 7 127 11 2047 20 1048575
def cc_41_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xdab46d2073f557fc0a4f64e68209d4efaa77413b609d60aeb0074c1b17211ddc7da23c4519a90a5503e291f000f8007c003e001f000ec1876003b001c03090a000900000 0xd6f00d6e0cd6ba156a06d670ad6600d6300d6200c6f08c6b06c6700c6305c5f05c5e05c5d00b6f01b6b01b6700b6301b5f01b5d01b5b01b5901b5701b5501b5301b5101b4f01b4b01b4701b4300a6f02a6b1da6700a630ba5f13a5d02a5b02a5906a5713a5502a5302a5108a4f02a4b06a4702a4301a3f01a3b01a3701a330096f0596ba016a079679f166009630795f0895e0895d0794f0894e0594b059490594308942059410193f0193b01937019330292f0592b07927029230086f0486b04867008630485f0485d0485b04859048570485504853048510484f0484b04847048430183f0183e0383d0282f0482b0482a0482778026028230481f0481b048170481304d6c05d6e00d6d00c6d07c6900c6500c6108c5900c5101b6d01b6901b6501b610da6d02a690da6502a6100a5d0da550096d05969009650096105959009510594a089460193e019329d06e0486d1586c04869048650486204861048600085d048550183e0383d0482a0d82600c5f08c5b08c5700c5300b5f08b5b08b5700b5301b4f01b4b01b4708b4300a5f02a5b0da5700a5308a4f02a4b08a4702a4308a3f02a3b08a3702a330095f0595b05957009530594f0594b05947019430193f0193b01937059330292f0592b05927029230085f0485b04857008530484f0484b04847048430383f0383d0483b0483703835048330282f0482b0482a048270d826028230481f0481b048170481300d6f08d6b08d6700d6300c6f01c6b01c6700c6301c5f01c5b01c5701c5300b6f02b6b0db6700b6308b5f02b5b08b5702b5301b4f01b4b01b4701b4300a6f05a6b05a6700a6305a5f05a5d05a5b05a5a05a5708a5605a5501a4f01a4e01a4b01a4701a4301a4202a3f05a3b05a3702a330096f0096e0596b0596a059679c16600963009620595f0895e0595d0194f0194e0594d9b14c0194b0194a0194701946019450194401943019420293f0293e0593b0593a059371393602933029320592f0592e0592d0086f0486b04867008630485f0485b04857048530184f0184e0384d0283f0483b0483a048370d836028330482f0482b04827048230481f0481d0481b048190481704815048130481100d6e0ad6a06d6600d6205c5e05c5d01b5d01b5901b5501b5102a5d02a5902a5502a5102a4d02a450596a0b9660595d02959029550295105949059410485d0485904855048510183e0383d0282a0282600d6f16d6b16d6700d6300c6f01c6b01c6700c6301c5f01c5b01c5701c5300b6f02b6b02b6700b6302b5f02b5b02b5702b5301b4f01b4e01b4b01b4701b4301b4200a6f05a6b05a6a05a6716a6600a6305a5f05a5b05a5705a5301a4f01a4b01a4701a4302a3f02a3e02a3d02a3705a3502a3302a320096f0096e0596b0596a059671696600963009620595f0895e0595b0595a059579915605953059520194f0194e0194b0194a019470194601943019420293702936059350292f0292e0292d0086f0486b04867008630485f0485b04857048530184f0184e0384d0283f0283b0283a0283702836028330482f0482b04827048230481f0481d0481b048190481704815048130481100d6e00d6202b6a0cb6602b5d02b5500a6e06a6a0aa6600a6206a5606a5501a4e01a4a01a4601a4202a3e02a3a02a3602a320c96a0c9660795d069550292d0592902925029210485d048550184e0384d0283a028360482d0482a048290482806826048251582404821048482284404828038240db5c01b50932400795c0195093354059280292400c5f16c5b16c5700c5300b5f02b5b02b5a02b5713b5600b5302b4f02b4b02b4702b4300a5f16a5b16a5700a539624f9524b942479224301a3f02a3b01a3701a330095f0595b1695a0795716956009530794f0594b07947059430293f0293e0293b05939019370293302932029310292f0192b01927019230085f0485b04857008530484f0484b04847048430283f0283b0283a0283702836028330382f0382d0482b0482703825048230481f0481b048170481300d6f16d6b16d6700d6300c6f01c6b01c6700c6301c5f01c5b01c5701c5300b6f00b6e0fb6b16b6a07b6713b6600b6300b6207b5f08b5e13b5b9735a07b5713b5613b5308b5201b4f01b4e01b4b01b4a01b4901b4801b4701b4601b4301b4213b419134000a6f02a6b02a6a02a6713a6600a6302a5f02a5b02a5702a5301a4f01a4b01a4701a4302a3f05a3e02a3d0096f0596b1696a0796716966009630795f0595b07957059530194f0194b01947019430293f0293e0293d0292f0292e0292b059290292302922029210086f0486b04867008630485f0485b04857048530184f0184e0384d0483f0483d0483b04839048370483504833048310282f0282b0282a0282702826028230481f0481b048170481300d6e00d6d08d6500d6200c6608c6500c5e00c5d01b6900b6101b4d01b4901b4501b4108a4d14a490da4508a4101a3e01a320096a009660294d0294902945029410193e019320492e0292d0884d058490b8450584100c5e00c5200a5a00a5601a3e01a320193e019320292a0292608d6e00d6d00c6e00c6d00c5e08c5900c5200c5101b6d01b6901b6501b610aa6e0da6d0da6c0aa690aa650aa6214a618e26001a3e01a320296d0296902965029610095a009560193e019320492e0292d0b86d058690a8650586100d6e00d6214b6a0db6608b5e0db5d0db5508b5201b4e01b4202a6a0da6602a5d02a5501a4e01a4204a3e02a3d0096e0a96a14966009620d9560d9550194e0194a01946019420893e0893d0292e0292a02926029220d8390d8310b81d058190b8150581100d6e00d6200b6e00b6208b5d08b5a08b560db550db5401b4e01b4202a6a0da6602a5d02a5501a4e01a4204a3e02a3d0096e0896a14966009620895e0895d0194e0194a01946019420d93e0893d0292e0292a02926029220d83d0d8350881d058190b815058118845800c500d94c871408604c0d84000a5c02a5484128009240d8288302400b4f00b4b00b4700b4300a4f00a4b00a4700a438a23f8923b85237822330094f0094b00947009430d93f0d93b0d9370d9330092f0d92b00927009230084f0084b00847008430d83f0d83b0d8370d8330d82f0d82b0d8270d8230d81f0d81b0d8170d81300c5f02c5e00c5d0db5f0db5b0db570db5300b4f00b4b00b4700b4301a5f01a5e01a5b01a5901a5701a530da5201a518125000a4f00a4b00a4700a4301a3f01a3b01a3701a330095f0495b049590095700953009510094f0094b0d9490094700943009410d93f0d93b0d9370d9330192f0192e0192b0192701923019220d85f0d85b0d8570d8530084f0084d0084b008470d845008430d83f0d83b0d8370d8330182f0182b01827018230d81f0d81b0d8170d813 17 131071 7 127 11 2047 20 1048575
def cc_41_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xb4a06ce09ab30e7275949021c6c7a1a1d91e689b99e08634898c0261c29870061c0185045ca9551c245fd106a239708afec2bc04ae812846c90222047860420a9b01a20040500020 0x8301400b6c02b6402a3800a340d938be13404838038348202400c5f00c5b00c5700c5300b5f00b5b00b5700b53c334fc234bbf347bd34300a5f00a5b00a5700a5302a4f02a4b02a4702a4300a3f01a3b00a3700a330095f0095b00957009531d94f0d94b1d9470d9431d93f0d93b1d9370d9330292f0292b02927029230085f0085b00857008530484f0484b04847048430383f0383d0483b0483703835048330282f0282d0282b0282a02827028260482581024028230481f0481b048170481300d6f02d6e00d6d13c6fc446d0dc6b08c690dc670ac6513c6308c6100c5f00c5b00c5700c5301b6f01b6e01b6d01b6c01b6b01b6901b6701b6501b6313b6201b61bc36000b5f00b5b00b5700b5301b4f01b4b01b4701b4300a6f00a6e00a6d00a5f00a5e00a5b02a5900a5300a5200a5102a4f02a4b02a4a02a4713a4602a4301a3f01a3e01a3b01a3701a3301a320d96f1d96d0d96b059690d967139650d963059610095f0095d0095b009571d955009531d94f0d94b1d9470d9430193f0193b01937019330292f0292d0292b0292713925029230486f0486d0486b04869048670486504863048610085f0085b00857008530484f0484b04847048430183f0183e0383d0282f0282d0282b0282a02827028260482580024028230481f0481b048170481300c5f08c5b08c5700c5300b5f08b5b08b5700b5301b4f01b4b01b4702b4300a5f02a5b02a5700a5301a4f02a4b02a4702a4302a3f01a3b01a3701a330095f0d95b16957009530894f0894b08947089430893f0893b08937089330292f0292b02927029230085f0485b04857008530484f0484b04847048430383f0383d0483b0483703835048330282f0282b0282a0282702826028230481f0481b048170481300d6f08d6b08d6700d6300c6f00c6e08c6b08c6a08c6716c6600c6300c6202c5f02c5e02c5d00b6f01b6b01b6700b6301b5f01b5b01b5701b5301b4f01b4d01b4b08b4a01b49ba34801b4701b4601b4501b4401b4301b4100a6f02a6b02a6700a6302a5b02a5a02a5902a5708a5602a5302a5102a4708a4602a4501a3f01a3e01a3b01a3701a3301a320096f0d96b16967009630895f0895b08957089530894f0894d0894b05949089471d94508943059410193f0193b01937019330292f0292b02927029230086f0486b04867008630485f0485b04857048530484f0484d0484b04849048470484504843048410183f0183e0383d0282f0282b0282a0282702826028230481f0481b048170481300d6f00d6e0cd6b16d6a06d670ad6600d6300d6200c6f08c6b06c6700c6302c5f02c5e02c5d00b6f01b6b01b6700b6301b5f01b5d01b5b01b5901b5701b5501b5301b5101b4f01b4b01b4701b4300a6f02a6b02a6a02a6713a6600a6302a5f08a5e02a5d02a4f08a4e02a4b02a4902a4302a4202a4101a3f01a3b01a3701a330096f0d96b16967009630d95f1d95d0695b0595906957139550d953059510894f0694b06947089430193f0193b01937019330292f0292b02927029230086f0486b04867008630485f0485d0485b04859048570485504853048510484f0484b04847048430183f0183e0383d0282f0282b0282a0282702826028230481f0481b048170481300d6e00d6a00d6600d6200c6a00c6605c5e05c5d01b5d01b5901b5501b510da5d02a5906a5502a510595d00959009550095105949059410485d0485904855048510183e0383d0482a0d82600d6f00d6b00d6700d6300c6f00c6b00c6700c6301c5f01c5b01c5701c5300b6f00b6b00b6700b630db5f02b5b0db5702b5301b4f01b4b01b4701b4300a6f00a6e00a6d00a6705a6500a6300a6205a5f05a5b05a5a05a57a025605a5301a4f01a4e01a4b01a4701a4301a4202a3f05a3b05a3a05a3716a3602a330096700966059650595f0895e0595b0595a05957b715605953059520194f0194e0194b0194a019470194601943019420293f0293e0593b0593a059371393602933029320092f0092e0092d0086f0086b00867008630485f0485b04857048530184f0184e0384d0283f0483b0483a048370d836028330482f0482d0482b0482704825048230481f0481d0481b048190481704815048130481108d7c07c7806c740095c0095007944b107c0487000d6e00d6a00d6600d6200c6a00c6606c5606c5501b5d01b5901b5501b5101b4901b4106a5d02a590da5502a5102a4902a410095d0595900955009510794d069450485d0485904855048510183e0383d0482a7f026b006c0486007d7807d7406c7cb334801b44079540594800944af07c04870b023801a34078440083404d6e04d6d04d6c05c6e00c6db136d07b6907b65af36101a6d01a6901a6501a6101a5901a510b96d0296907965029610b95d0b9550094d0b9450086e0086d0085e008520084e058490084200841a703a078360182e018220b81a0781600c5f00c5b00c5700c5315b5f15b5b15b5715b5300b4f00b4b00b4700b4301a5f01a5b01a5901a5701a5301a5100a4f00a4b00a4700a4301a3f01a3b01a3701a331595f0d95d0295b159570d955029530094f0094b00947009431693f0293b16937029330192f0192b01927019230085f0485b00857008530084f0084b00847008430783f0583b07837058330182f0182e0182b0182701823018220281f0581b078170281300d6f05d6e00d6db546fb446d07c6b08c6907c670ac65b246308c6100c5f00c5b00c5700c5301b6f01b6d01b6b01b6901b6701b6501b6301b6100b5f00b5b00b5700b5301b4f01b4b01b4701b430ba6f13a6d02a6b02a6907a6713a6502a6302a6100a5f00a5d00a5b00a571da5500a5316a4f02a4b16a4702a4301a3f01a3b01a3701a330096f0096e0096d0095f0095e0095b059590095300952009510794f0594ba614a079479f146059430193f0193e0193b0193701933019320292f0592b1692a0792716926029230486fae06e0486dad06c0486b048690486704865048630486204861048600085f0085b00857008530484f0484b04847048430183f0183e0383d0282f0482b0482a048277d026028230481f0481d0481b04817048150481307d6e00d6d00c6d05c6900c6500c6108c5900c5101b6d01b6901b6501b610da6d02a690da6502a610096d0096906965009610095d079550894a089460193e019320486d0486904865048610183e0383d0482a7c02600c5f08c5b08c5700c5300b5f12b5b12b5700b5305b4f04b4b04b4704b4300a5f01a5b01a5700a5301a4f01a4b01a4701a4301a3f01a3b01a3901a3701a3301a310095f0295b1d957009530894f0294b08947029431293f0d93d0293b129370d935029330192f0192b01927019230085f0585b07857008530184f0584b07847058430483f0483b07837048330182f0182e0182b0182701823018220281f0581b078170281300d6f08d6b08d6700d6300c6f00c6e07c6b08c6a08c67ab46600c6300c6205c5f05c5e05c5d00b6f01b6b01b6700b6301b5f01b5b01b5701b5301b4f01b4d01b4b01b4901b4701b4501b4301b4100a6f02a6b1da6700a6308a5f02a5b08a5702a5307a4f08a4d02a4b02a4908a4713a4502a4302a4101a3f01a3b01a3701a330096f0596b07967009630595b0895a05959079570895605953059510794708946a41450193f0193e0193b0193701933019320292f0592b07927029230086f0486b04867008630485f0485b04857048530484f0484d0484b0484a0484904848048470884604845aa04404843048410183f0183e0383d0282f0482b0482a048277a026028230481f0481b04817048131584c1585c05d6e00d6d08c6908c6100a5d0da55a816e0596d0095e0095207946059450193e019320592a13926a706e048620183e0383d0482a0d8260481d0481a05816048152081405d6e00d6d00c6d00c6906c6500c6100c5d06c5501b6d01b6901b6501b6101b5900b510ca6d02a690da6502a6100a5d0da550096d05969009650096105959009510486d0486904865048610183e0383d0482a0d82600d6e0ad6a06d6600d6201c5e01c5d01b5d01b5901b5501b510ba5d02a5906a5502a510596a079660695e0595d0694e0194905942059410485d0485904855048510183e0383d0482a0b82600c5f08c5b06c5700c5300b5f01b5b01b5700b5301b4f01b4b01b4701b4300a5f02a5b0da5700a5308a4f02a4b06a4702a4301a3f01a3b01a3701a330095f0595b0595a0595720956009530594f0194b05947059430193f0193b01937019330292f0592b05927029230085f1585b15857008530484f0484b06847048430183f0183e0183b0183701833018320282f0d82b0d82a0d8270d826028230581f0481b048170481300d6f08d6b06d6700d6300c6f01c6b01c6700c6301c5f01c5b01c5701c5300b6f02b6b0db6700b6308b5f02b5b06b5702b5301b4f01b4b01b4701b4300a6f05a6b05a6a05a67a626600a6305a5f08a5e05a5d05a5705a5505a5305a5201a4f01a4b01a4701a4302a3f05a3b05a3702a330096f0096e0596b0596a05967a5166009630096205957a4156059550194f0194e0194b0194a019470194601943019420293f0293e0593b0593a059371393602933029320592f0592e0592d0086f0486b04867008630485f0485b04857048530184f0184e0384d0283f0483b0483a048370d836028330482f0482b04827048230481f0481d0481b0481a0481904818048170581604815a3014048130481100d6d06d6500c6606c6500c5e05c5a00c5600c5201b6900b6101b4d01b4901b4501b410da4d02a490ca4502a410096d079650794d0094900945009410484d0484904845048410183e0383d0482a7902600d6e00d6205c5e05c5d01b5901b510da5d0ca5500966059650c95e0595d0894e059420485d048550183e0383d0482a0d82605d6e00d6d00c6e07c6900c6200c6100c6000c5e07c5900c5200c5107b6e07b6907b6208b6108b6005b4e05b4d01a4901a410095d0b9550b94d079450786e048620484d048450182e0382d0481a0b816 18 262143 7 127 11 2047 20 1048575
def cc_41_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xe580f9600e56079384e4e03861bd754b2570bbbb6bae8a1ba2673f915120e6e7b509b66e601b14c6845da8e26a30ef4b49e1ffa86ea213b0018ec01a900601016040501012040009 0x3684c00d2580692001c0a3749700f4a8dc12803c9200b1780b8b202c52016288069781b4a401a4e03d213688e80346c0d95e06ca901e538052840693a0349b0064b80f25a0784e03c210060b803052018220241084e0800703a038150162f80b1780b8b605c590062b80b14c058a402c5106daf836d6c1b6ae0db5303da781ed2c0f68e07b4300d2f83696c034ae0da5300d2781e92c0348e07a4300d1fb788ec0346edb233004af8025780b2b605959004ab80254c012a400951004a78025380529602949004a380250c012840094103c9f81e4ec192740793703c9b01e4cc0f25e0792e00c9580649c0f246d912201c2f81216c070ae0485301c2781e13809096038470242181e1080707e0483b01c1b8120cc0705e0982e00c1580609c090461382201c0f80e074090360381701c0a81204c01ade05d6e006b681f1bc0f8d607c6703e3180317c018b600c5700629806dbc0f6d601b6703db1802d7c016b600b57005a9806d3dc869601b47709a18029bc014dc02a6b0153480299c014c600a6200530802980014be00a5e0052d81e964014ae00a53005290029440f49e07a4b0652501e91c0f48c07a4303d1f81e8f80347601a3703d19b7c8c8052de0796e014b580a5a4012ce02963014b100a584012be0095d004ad802568012ae00956014aab60550012a60294f014a580a51c052860293f00c9d8064dc052660292f02c9700a4b4070de0786e0243580e19c090c6078620042f80216c010ae0085301c2781212c0708e0484301c1f8260f803076018370241985a0c80705e0382d0241580e09c0704a048230140f80a06c05034028170140b00a04c01adf5556ba82b380358c018df4a46b00e3380318c038bf4645b00e2bcd514c016de00b6e07db5cc4da80f6cf23366005b1802d880f6bf2135e8f9adc70d680f6af1a3568b9a9c54d480f69f1434e00da5806d280368e01b46849a1bc8d08014de02a6b0153500a99dd64cc00a630152f80a96c054ae02a530152780692c0348e02a430151f8168f80547a0096f02cb5b945a80f2ced7166004b181e57c0b2b60795702ca981e53c032960194702ca180a4fc0527c0293d0149780a4b805256059290149180a488052420086f0243580e19c010c60385f0242d80e15c090a60384f6582700612c0308e048434802100e0fc0707a0483b0241c80e0dc0706a048330241880a0bc050560282a0141380a098050460381f0240d80e05c0902600d6f046b582359c01ac600c6f006370231ac118d408c6704e3300318c018c402c5f0162f00b174016de01b6b00db3802d8c036be01b5b00dab806d4c0369e01b4d00da5806d240368e01b4500da1806d04014de03a6b01d3380298c074be03a5b01d2b80e94c0749e03a4d01d2580e9240748e03a4501d2180e9040347e01a3e01d1e8025bc052d602967004b180a56c052b402959014ab822558052a602951014a38225180528a0193f00c9f0064ec0326e0193300c9900a4bc0525a0292b0149380a494052460086f04c3582619c010c60885f0442d82215c110a60884f0442682212c0b0920884706c2282210c0b0820183f00c1d8060dc030660382f01c1580e09c070460281f0140d80a05c0502600d6f006b70275ac13ad406d6704eb300358c01ac400c6f0463581b19c018c602c5f0162f00b174016de01b6b00db3802d8c036be01b5d00dad806d64036ae01b5500da9806d440369e01b4b00da3806d0c014de03a6b01d3380298c074be03a5d01d2d80e964074ae03a5501d2980e9440749e03a4b01d2380e90c0347e01a3e01d1e8025bc052d60296a014b3826598012c60295f044af00a5740529e0894e014a580a5240528602942014a08064fc032760193700c9980a4bc0525a0292b0149380a494052460086f04c3582619c010c60d85f06c2e81a16c0b0b20685706c2a83614c0b0a20884f0342581a11c110860183f00c1d8060dc030660382f01c1580e09c070460281f0140d80a05c0502600c5f04e2d82715c018a600b5f04dad826d5c016a60db4f0c5a5836d1c3168600a5f00d2d80695c014a601a4f00d2580691c0348601a3f00d1d8068e40346e01a3300d1880257c052b602957004a980a53c0529602947014a180a4fc0727c0293d00c978064b8032560192700c91806488010be0985b04c2b80214c3109e0d84b0fc2383610c1b07e0d83b06c1b8360cc0305e0182b00c1380608c0503e0281b0140b80a04c018be09c5b04e2b80314c016be08b5b045ab802d4c0769e05b4b01da380ed0c014be01a5b00d2b80294c0349e01a4b00d2480691c0348601a4100d1f8068ec0346e01a33004af80a56c132ae0095306ca7836534052960d94706ca280a50c1127e0293b0449b80a4cc0325e0192b00c9380648c010be0585b03c2b80214c0709e0384b03c2380e10c0307e0583b0441d01e0dc1106c0583300c178060b8030560182700c118060880503e0581b03c0b80a04c01ade08d6b046b380358c018de00c6e03e358231a8118ce09c66006318031880b8be05c5e02e2e802dbc036d601b67005b1806d7c036b601b5700da9806d3c0369a01b4b00da4806d1c0368a01b4300da08029bc074d603a670053180e97c074ba03a5b01d2b80e954074a603a4f01d2680e92c0749403a4901d2400e91c1148c03a456912200e90c0748201a3f00d1f00e8f4012de0296b04cb380258c112be0295b044ab80a54c0f29e0894d014a580a5241128e0d945014a180a5040327e0193b00c9b8064cc0725e0392d0149580e49c3124a02923004378161ac0f0ce0086302c2d8221680b0b2078570442b01614c0b0a2078470442305e1140307e0183e00c1d8060dc030660183201c1780e0ac0704e038230140f81606c0f02e028130062f82316c0d8ae00c53005af826d6c136ae00b5301da780ed2c0d68e03b430052f80696c034ae00a5300d2780692c0348e01a4300d1f8068ec0347201a3700d198068c4012be0295b04cab80254c1129e0294b034a380a50c1b27e0d93d0149d8364dc1b26a0293300c978064ac0324e019230042f81616c0b0ae0085302c27816134030960584702c2281610c0707e0583b01c1b80e0cc0305e0182b00c1380608c0503e0581b02c0b80a04c01ade08d6b036b380358c018de01c6b00e3380318c038be01c5b00e2b80714c016de03b6b01db3802d8c076be03b5b01dab80ed4c0369e01b4e01da68029bc054d609a670053182297c054b606a570152980693c0349601a4700d2180e8fc0747a02a3b01d1b8368d4054660096f02cb58165a80b2ce09966004b181657c112bc0595d02cab8165540b2a60595200ca780652c0328e0194301c9f80e4ec072740393701c9b00e4cc0525e0592b02c9380a48c010de0086e02c358161a80b0ce09866004318021880b0ae1785602c2a80613c0309c0184b00c2500611c0308c0184300c2100e0fc0707c0383d01c1e00e0ec070740383701c1b0160d5a00680383301c1900a0bc0505c0582b02c1501609c1b04c028230141101607c0b03c0581d006b78035b813ad609d6a036b382759801ac600d62006378231ac0d8ce00c6302e2f8171780b8ba00b6f00db5806d9c016c601b5f00dae806d6c036b201b5700daa806d4c036a201b4f00da5806d1c0368600a6f01d3580e99c014c603a5f01d2e80e96c074b203a5701d2a80e94c074a203a4f01d2680e92c0748e03a4501d218068fc0347c03a3d004b780a5ac132ce0096305caf836574052b602959034ab836554052a602951044a780a52c0d28e0294300c9f8064ec0326e0193301c9780e4b405256039270fc9280a48c010de0586b04c3501e19c130cc0086303c2f822178110ba0784f0442701612c0b09205843044210161040307e0183b00c1b8060cc0705e0382b01c1500e09c0704c038230140f81606c0f02e02813006b78235ac11ace00d63006378071ac038ce00c6300e2f80716c038ae01c53005b780edac076ce00b6301daf80ed6c076ae03b5300da7806d380769a00a6f0153582699c014c608a5f0152d82295c054a601a4f00d2580691c0348603a3f01d1e80a8ec0746e0da35015198025bc0b2d605967004b181657c0b2ba0595b02cad01655c112ac0595500ca7806538032960194700ca18065080727e0393b01c9b80e4cc0525e0592b02c9380a48c010de0086e02c358161a80b0ce09866004318021880b0be0885e02c2e80613c0309c0184b00c2500611c0308c0184300c2100e0fc0707c0383b01c1d00e0dc0706c0383301c1900a0bc0505c0582b02c1501609c1b04c028230141101607c0b03c0581d006b78275ac13ace00d63006378071ac038ce00c6300e2f80716c038ae01c53005b780edac076ce00b6301daf80ed6c076ae03b5300da7806d380769a00a6f0153580a99c014c602a5f0152d80a95c054a601a4f00d2700692c0348e01a4300d2100a8fc0547a02a3b0151b80a8d4054660096f02cb58165a80b2ce09966004b181657c0b2b60595702ca980653c032960194700ca180e4fc072760393701c9980a4bc0525c0292d014938164940524602922004378021b80b0d60586a02c33826198010c60086202c2f8221780b0b60585a02c2b85e1580b0a60585200c27806138030960184a00c23806118030860184201c1f80e0f8070760383a01c1b80e0d807066038320141380a0980b04a0281f0140f00a07401ade09d6b04eb380358c018de01c6b00e3380318c038be01c5b00e2b80714c016de03b6b01db3802d8c076be03b5b01dab80ed4c0369e01b4e01da68029bc014dc09a6b04d3501e99c134cc00a630053101e97c114bc0da5b0bd2d01e95c1b4ac0da530452900693c0349c01a4b00d2500691c0348c01a4300d2100e8fc0747c03a3b01d1d00e8dc0746c03a3301d190025bc052d60296a014b3826598012c60295f014ad80a55c052a60194f00ca580651c032860293f0149e80a4ec0526e029350149980a4bc0b25c0292d004378161ac130d40786704c3300218c0f0be0585b03c2b81614c0309e0184b00c2380610c0707e0383b01c1b80e0cc0505e0282e0141680a07c0503c0281b02c0c80a04c05024028110062f82716c138ae00c53005af806d6c036ae00b5300da7806d2c0368e01b430052f80e96c074ae00a5301d2780e92c0748e03a4300d1f8068f80747a0095f014ad82655c012a6d514f014a5b5051c052860193f00c9d8064dc032660392f01c9680a4ac0724ed31250149180217c130b60985700429b4413d9e096ce047668218060fc030760183700c1980e0bc070560382701c1180a07d98036cb017014098031b8018d400c66006310031780b8b400c5600629006d340369201b4500da082e9340549207a45015208025a8012cc0795e044a901e5380f29a0484d02424812114090820183e01c1e8120a81704c00d6f006b70035b401ace08d65006b1803588018ce00c660463280317c018bc00c5d005b7802dac036d200b67005b1802d84036be01b5b00dab806d4c0369e01b4d00da5806d240368e01b4500da1806d04014de00a6b0053380298c114be02a5b0452b80a94c1149e08a4d0152580a9241148e13a450152180a9040347e01a3b00d1b8068cc012de0096b004b380258c112be0895b044ab82254c1129e0894d044a58165241128ec9145044a18165040327e0193b00c9b8064cc0525e1692b0b49380a48c010de0086b0043380218c090be0485d0242d81215c090aa0485302427812134090960484902423812114090860484100c1f8060f80707a0282f024158120a80904e8f0260141181207c0903604817024098035b401ad200d65006b08031b40b8d200c6500630806db4036d201b6500db081e9b4054d20ba650153081a5980d2ca0095a004ab01a5280d28c0193e00c9900a4b8052440486d02434812194090c20183e01c1e8120a81704c00c5f0062d80315c018a600b5f025ad802d5c016a600b4f005a5802d1c0168601a5f00d2d806964034ae01a5300d2880293c0149600a47005218068fc0347601a3700d1985657c1b2ba0295b0acab836554052a60094f004a580251c012860893f0149d81a4dc052660192f00c9580649c032461585f0ac2d85615c2b0a60084f0042580211c010860883f0341d81a0dc110660182f00c1580609c030460281f0b40d85a05c0502600d6f046b70035b4018de00c6e0063680317c018bc00c5b0462c80314c018a400c5100db7806db4036d601b6900db3806d94036c601b61005af802d6c016ae00b5300da7806d2c0368e01b430553784e9b4054d602a690353382a994054c602a610052f80296c014ae00a530452780a92c0d48e02a4300d1f8068ec0346e01a33054b7b1c5b40d2d605969034b382a594152c605961004af80256c012ae00953044a781a52c0d28e0894300c9f8064ec0326e019330149785a4ac2d24e029230243782a1b8090dac606c024358121a4090ce0486502431812188090c2048600042f80216c010ae008530242781213409096048470242281210c0307e0183e01c1e80a0bc090560482a02413a34098050460481f0240d81205c0902600d6e006b500359801ac400c6a0063301b1580d8aa01b5d00dac806d54036a201b4900da0802974054b200a550052880a9340548a0695d02cac81e5540b2a20694906ca0812174090b20485502428812124090820183e01c1e80a0a80504c8a024448122200910c028c1568006b0036970034a0c015c06ca8082170090a085024 18 262143 7 127 11 2047 21 2097151
def cc_41_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x8353c1a02041301818001bf21df900f70b7b803d809eb02f20759bf2c2156002af0255842aa05314862ec308198204bd085e80269186f8c320a18810bc10521828020028 0x86b70035b40d8da08c6903632823184016dc00b6d00db4802d94016c400b61005b0002d78036b200b52005a8bfcd280368c02a6d00d34806994034c20796d00cb4806594032c20986e01c3680e1b0090d2038650b431012184090c00183e00c1900a0a80504cfd46803e2c007151f64d008a600352a012160070a8960407b12a01a95001488048407d9b601ad91f44b808a3c4a8280120a00704807c6800e323e11601b6d801b600453601a961ea4a00796c00cb0250101ec4b89304000522022db1ea6c8f425c0351e0164a00524892050006b7c1d5ae06ace00d63006378031b8038d601c6700631803188038be01c5b8122d00715c038ac01c53005b780adac056d402b67761b3002d8c056be02b5b015ab80ad4c0369e02b4d00da5806d1c0368a01b43005378029ba024d610a6a80133bf8998014c600a627e12f822979f24b606a5a7b92b81a959e64a608a5200d278069380f49a01a3f00d1f00a8ec0547401a3700d1b0068cc034640096f02cb5b985a80f2cedf166004b181e57c0b2b60795702ca980653c0f29a0194b00ca3806514032860293f0149f00a4ec0b272019370149980a4c8052620292f014968064ac032520192700c9280648c032420086f0243580e19c010c60385f0242d80e15c090a60184f00c2700612c030920184700c2180610809082910400141f80a0ec05074028370141b00a0cc0705e0382d024158120a40704e03825024118120840703e0481b01c0b81204c014e0ed2400351e01a8c1bc2c8079646e0aa00e090016d8f0364005383bc8e00f468db16402c9c01e4d1b42a802d6e006b6806db81b6c400b5e005a93b4d280368c0da6e06d31002978014a406a4a035230068f80f47a0d96e02cb48365880b2c20095d004ad0025580f2aad915403c9e8064d40525a0192500c1f0060e4030640483109c1800e0b40704a00d6f016b70035b41b8de0dc6b06e3383718c018be00c5b0062b80314c036de0db6b00db3836d8c016be00b5b005ab802d4c0369ef134b00da3bb8d0c014de00a6e02d358169a4014ce00a6300531002984014c000a5f0052f00296c1b4b200a5700529802948014a207a4f06d258329280f48e0ca4606d2181e8fc1b47c01a3b00d1b8368cdd84640796f06cb70165ac0b2d20096702cb18365880b2c20095f004ae80256c012b400957004ab01e555b02a80095303ca781652c0f28e0594303c9f8064ec0326e059330149780a4b80525a0386f0243580e19c090c60085f0042d80215c010a60384f0242580e11c090860383f04c1f0060ec0306e0483309c1900e0bc0705a0482b01c1380e094090460381f0240d80e05c09026e7350035a601ad0007048e934803da20165201f28800c6e0063139d168038ac00b6a005b300ad340368a00a6e0053101a9680d4ac01a4e03d2680a8e80346c0096602cb28165340328a0293e02c9c80a4c8052620592d00c9280613803092018420242085a100050740283601c1680e09401ade00d6b006b380358c018de00c6b0063380318c038beea45b00e2bba114c016de00b6e005b5802d9c016c600b6203daf836d6c196b407b57065ab036d4c0f69e0db4e00da5806d1c1b686e6342005378029ac014d400a670053300298c054be02a5b0152b80a94c0549e01a4b00d2380a90c0547e05a3e0151e80259c012cc0596502caf81656c0b2ae0595302ca780652c0328e0594302c9f8364f80b27a0292f0149700a4ac0b252009270149180a488052420086f0043580219c010c60385f0242d80e15c090a60384f04c2700612c0308e048430b42100e0fc0707a0483b01c1b80e0d4090660282f0141580a0a80504e028260141180e07c0903603817024098029c1c048006a3c03518378591ba2c8dc25401c0a38cdf00f6e800a707111c01e8d1b62c8da25402eb70035b4036dc07b62005af002d49c069401b4603d3700a9a4054c402a610052e802968014ac02a556c92a00a8f40346a0796e014b1002578012a40694a034a30064f80f27a0292a00c9301e1b80f0c40183e00c1c8060c809062168300141500a0980703a03815 17 131071 7 127 11 2047 21 2097151
def cc_41_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xcf4163292a0f33ba984b2c181a070ae2c26812a5fc4c6d260062d4595824ac00518928019400096144a0224418912447021e8a0e81874003804168b038f8121400120000 0x5e1300707806c5a00e2b002db8196d40cb66005b1006d780d6b401b5600da9006d380d69a02a6a0653300a8f40547202a35015188325a8192cc0793d02c9c81e4d40b2620184e00c2105e0f80707a0383c0241c80e0d63c064048310241800a0a80504c00d6f006b701b5ac0dace00d63006b10031bc198d601c670063180717c0d8b601c5703629802dbc056d602b6a015b3832d98016c602b5f015ae80ad6c056ae02b55015a980ad3c0369601b47015a18029bc014dc06a6b0353501a99c154cc00a630053101a95c0d4ac06a5503527c749380349601a4a00d238069180d48606a420151f80a8f80547602a3a0151b80a8d80546602a32004b78165ac192d407967064b300258c0d2be0795d014ad81a55c0d2aa0595303ca780652c0328e059430149f80a4ec0526e029330149780a4b40b256059290149380a4940524602921004378121ac070ce0086301c2f81216c070ae0485301c2785e138030960184702421a5c1080507e0283b0141d00a0dc0506c0283301c1780e0b4090560682a024148120a00704e0682601c1280e090090460482101c0f81206c0702e04813006370031880d8b401c56005b7032da8196cc00b6200daf01ad68036ac01b5200da701ad34054d40ca66015268069140547a01a3900d1a8068c4192d40796603ca68065140f27a0193900c9a8064c40309c0184900c21012104270800383d0241c80e0d4090620282a014130035bc01adc06d6b056b501b59c0dacc00d63006b10031bc0d8d606c670063181b17c0d8bc06c5d005b7832dac036ce00b6300daf806d740d6b606b5900dab806d540d6a71b35100da781ad2c0368e06b430053780a9ac054d402a670653300298c054be06a5e0152e80a93c0549602a470152180a8fc0347601a37015198025bc0b2d60c96a03cb381e598012c60695f034af01e5740d29e0594b014a381650c0f27e0193b00c9b8164cc0525e0292b0149380a48c010de0486b01c3380218c070be0385d0242d812164070ae03855024298121440709e0484b01c2381210c0707e0d83e00c1d8060dc09066138320141780a0ac05054028270141300a08c0703e0481b01c0b81204c036b0f435000da6006d200368806b4003db201e9b0054680483801c1a0039f801ce400c7e07e3d01f1d8018e407c6e03e3681f1b2308d407c6603e3281f1900f8bc01c5a00e2b445148056f40db76015b680ad940b69c02b4d0053f03e9e81f4ec00a7203d3701e9b6324bc01a5a00d2b4289480f49d1824d0352600a8f80547402a36015190365e80f2ec0796d03cb280a5380529a0293e02c9c80a4c8052620292d02c9480a494052420d85e09c2900e13409092038450242080a0e80506c0382d0241480e0940904208d6e006b68031b8018da07c6900632803188018c200c600062f023164018a400c5100db6822da4036ca08b610153680a9a4054ca02a6103cb68165a40f2ca0596104c3700e1b4070d80486901c3284a188090c2048600441f0220c80505402826006b78035b811ad608d67006b1803588018de08c6b00e3380318c038be08c5b00e2b82314c016de02b6b015b3802d8c056be02b5d015ad80ad5c056aa02b53015a7806d2c0368e02b43005378029b8114d608a6a04533c58998014c600a6203d2f81e9780f4ba08a4f0452700692c0349401a4700d2302290c1148402a3f0151f00a8ec0547402a370151b00a8cc054640096f02cb581e59c012c60795f03cae81656c0f2ae07955014a981e53c032960194702ca180a4fc05276029370149980a4bc0525a0592b02c9480a49c0524a02923014908021bc090d6038670043180e17c090b6038570242980e13c1109c0184b00c2381210c110840283f0141d80a0e80506e028360141980e0bc0705a0482b0241480e09c0704a048230241080e07c0903603817024098035bc1fad60fd67006b18031bc038d601c670063180717c038b601c5700e29802dbc016dc07b6b03db501ed9c1f6cc00b63005b101ed7c116bc07b5b035ad01ed5c0d6ac07b5303da9006d3c0369c07b4d0053780a9ac054d402a6706d3300298c054be02a5b0152b80a94c0349e01a4b00d2380690c0546e07a360151a8025bc0b2d60d96a03cb381e598012c60795f02cad81e55c0b2a60194f00ca580651c032860793703c9b01e4d40525e0292e014958164a40324e029230149100a484010de0486b01c3380218c070be0485b01c2b81214c0309e0184e00c2580611c030860184201c1f80e0f4090760483901c1b80e0d409066048310141780a0ac05054028270141300a08c0703e0481b01c0b81204c0f8b807c5402da601e950034980294c7d1ae006d52204d806a6400d1e0228e00346801a3009c280120e007068f435c00daa0229b21a4c801a3c0351c0068d0034601385003e2c440da0116c001b5c00dac01ad50036a00485801c2a022930090500382403db6006da0036c801b60035ac434d401b4d801a6003cb60065800905003824859260164a00524800d7e006b944d5a803acc00c7e07e3d01f1d8018e407c6e8923501f19a228c401c5e03e2e81f170038b401c5600e2a807150056f40db76015ae806d540b69c02b4d02da60029f81f4f40fa760053943c9ba1c4d50c266851310069780f4ba01a4e00d268069300347c02a3a00d1b0068c81b2f40797603cae8065540529c0294d014a600a4f80b272029320149880a4b4032520192500c90806178030b2018520242884e1400709a0484901c22812104050740283601c168120a40704a0482103d220031c2108b001c540453601a990114b80ca580652a0229402d08006a5403522012100014a80292400e3e4191c20a4f806a780353a4109c0114b806a5401c3e0121c02d08000c6e00631007158038aa02b6a769b300ad340568a10a6a7f933022979fa4baf82550452901e9341149408a4603d2281e911ce2d4e016603ca681e5140527c059390149900a4c409092048410141d00a0d8016f810b7407d2e0028f02d0a000c7c00638003180014f810a680053000e1f0090e016840 17 131071 7 127 11 2047 21 2097151
def cc_41_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xcec06720b38039c00cd816209b0f038603c1c2d7f22b90d5b82ac43485be0280e734730139801cc00e2087081305018102bb8a5d01ae40966187ced2e600a1a446140046 0x1b1b0036d8038249d9200124b27c8b401c56015b53bcd98014dd3326a9e933002988034bc01a5a0352b0069480349c01a4a00d230069080547c02a3a0151b00a8c9d22d4e2166014968164a40524a0292100c27006108050740283601c16cf00a809052048289d01300e0940704804821859a6022d30116800794402da600a9000f47808a30014a00075b682ad401d6600eb28031fa888f542476006390071b8038da01c5ea0a2e802dfa646f524376005b9022db80d6d406b66045b1006d78036b401b5600da9022d380f69a07b4ca01a54fcd26726913834603da281ed10116850a341045a000a9e9dc4ec02a4d0152480a9140548205a3e0151eba05e9c22ec0794d9b8a50165240b2913614603ca281e5100b2820293e0149e80a4b80b2520292201490806178030a40384d0242480e114090820383d0241c80e0d4090620282a01413006960214a006a4c045240229100d4800482801c12022932664900fa44045200165200f28800d6f006b580359c01ac600c6f0063580319c018c601c5f9a22d80715e648a600b6f005b6802dac016ce02b65005b180ad7c056b602b57015a980ad3c0369601b47015a180299c014cc07a6507d2f8229781f4b606a5a07d2b81a9581f4a608a5207d2783e9380349601a4a00d238069181f48610a420051f8028f80547602a3a0051b8028d80146600a32004b78025b4012d60096703cb280258c0f2be0595b03cab81654c0f29e0194b00ca381650c0527e0293b0049b80a4cc0525e0292d004958024a40124e0092500491802484010de0086b0043380218c070be0485b01c2b81214c0709e0984e00c2580611c09086168420141f80a0ec05074028370141b00a0cc0705e0382d024158120a40704e03825024118120840703e0481b01c0b81204c018be00c5b0062b80314c016be00b5b005ab802d4c0369e08b4b00da3822d0c014be00a5b0052b80294c0549e02a4b0152380a90c0547e01a3b00d1b80a8cc012be0095b004ab80254c0f29e0594b03ca381650c0f27e0193b00c9b8164cc0525e0292b0049380a48c010be0085b0042b80214c0709e0484b01c2381210c0707e0883e00c1d8060dc09066088320141780a0ac05054028270141300a08c0703e0481b01c0b81204c018dc00c6a00633003188038bd2845a00e2b499148016dc00b6a005b3002d88116bc06b5a035ab022d480369c07b4d015268069240348a02a410151e8068e40346a01a3103ca68065240328a0594103c9e8064e40326a0193100c2700e134130980184900c22806108090821384004c1f00e0f4070780483901c1a84e0c809062048300141500a0980909003844962b40035801b4b801a5003cae006540070b80485002c9c01e4d0018be00c5b0062b80314c016be00b5b005ab802d4e5c69f2d34b959a3ca8d0c014be00a5b0052b80294c0549e02a4b0152380a90c0547e01a3b0151b80a8cc012be0095b004ab80254c0f29e0594b03ca381650c0f27e0193b03c9b8164cc0525e0292b0049380a48c010be0085b0042b80214c0709e0484b01c2381210c0707e0983e0241d80e0dc09066138320141780a0ac05054028270141300a08c0703e0481b01c0b81204c0f68806d7c046b80071f2508e008b7c035bc01edd00d6e00387c0243801ad100b2700793400e2e006d700daf808d7000e3e4991c24a6f807b7803dba022dc00b2700793401c3e0121c001ade07d6e006b681f1bc0f8dc06c6d0563601f1ac0f8d207c670363281f18c0f8c408c619823000317c018b600c5700629806dbc0f6dc01b6d00db601edac0f6d201b6700db281ed8c0f6c52f361949b0002d7c016b600b57005a9806d3e4e69601b47921a180a9bc0f4dc02a6d0052f80296c014ae00a530152780a92c0548e02a430151f8068ec0346e02a3303cb781e5b80f2da0095f004ad80255c012a60794f02ca581e51c0b2860793f00c9d8064dc0b2660292f0149580249c052460386f03c3700e1b4070d80486b0243480e19c070ca0486303c31012184090c00085f0042d80215c010a60384f0242580e11c090860383f04c1f0060ec0306e0483309c1900a0bc050560282a0141380a098050460381f0240d80e05c0902600c5f0462d82315c018a600b5f045ad822d5c016a608b4f045a5806d1c1168600a5f0152d80a95c014a602a4f0152580a91c0548602a3f00d1d80a8dc054660095f02cad81e55c012a60294f02ca581e51c0b2860793f00c9d81e4dc0b2660292f0149580a49c052460085f0242d80e15c010a60384f0242580e11c090860383f0441f0120ec0706e048330441900a0bc050560282a0141380a098050460381f0240d80e05c0902600d6f046b582359c01ac600c6f0063701f1ac0f8d407c6707e3300318c018c407c5f0462f01f174016de08b6b00db3802d8c036be08b5b00dab822d4c0369e01b4d03da581ed28116932234800da381ed180368a01b4403da181ed04014de02a6b0153380298c054be02a5b0152b80a94c0548e07a460152280a8fc0347601a37015198025bc0b2d607967004b180a57c0b2b60795702ca981e51c0f28c0794503c9f8064ec0326e059330149780a4ac0524e02923004378121ac070ce0086301c2f81216c070ae0485301c2780e134090960784a024248121200708e0784601c2280e110090860484101c1f8220f80307601837024198220c80505e0282b0141500a09c0504c0282301c0f81206c0702e0481300dac3e8d400369801b4800da2022d000b2900794401c2601210001cfc00e720063f03f1e80f8ec00c7203e3701f1b40f8d806c6603e3281b192308c407c5e00e2d00715a248a402b7a06dbb00adb4056ca05b4e015a68029f8154f40fa760053901e9980f4cb2025e00d2d00695a1c4a407a4e8c1268229300547c02a3a0151b00a8c81b2f40797603cb681e5940529c0294d0149f0164e40526402931014968164a40524a0292106c2f04e1480709a0484901c22812104050740283601c1684e0a8090520482806c1300e0940704804821 17 131071 7 127 11 2047 21 2097151
def cc_41_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xc47ade67a82e33f049f40ce62a00e6c9ed634328f1945049d8a4ec022a98cd906601330018624c3005c0b1c240da0c6908340107a503808160c0a8103048120c05080005 0x1ade08d6b046b380358c018de00c6e046358231a8118cf5f466006318031880b8be05c5e02e2e802dbc116d601b67005b1806d7c116b601b57045a9806d3c0369a08b4b045a4806d1c0368a08b43045a08029bc054d602a670053180a97c054ba02a5b0152b80a954054a602a4f0152680a92c0549202a470152280a90c0548202a3f0451f0068ec0346e02a33015190025bc0b2d605967004b180a57c0b2b60595902cab81654c0b2a20294f014a680a52c052920594702ca280a50c052820593f00c9d8064dc0b2660292f0149580a49c052460086f0243580e19c010c60385f0242d80e15c090a60384f01c2681212c11094048490242400e11c1108c0384501c2201210c090820383f0441f0060ec0306e048330441900a0bc050560282a0141380a098050460381f0240d80e05c0902606c5a00e2b002db8196d40cb66005b1006d780b6b401b5600da9006d380d69a02a3d0151c80a8d4054620596a05cb30164f40b2720593502c98806138030840383d0241c80e0d4090620282a014130035bc01adc06d6b056b501b59c0dacc00d63006b10031bc0d8d606c670063181717c0b8bc05c5d005b7832dac036ce00b6300daf806d740d6b606b5900dab806d540d6a75d35100da781ad2c0368e06b430053780a9ac054ce00a630152f80a974054b602a590152b80a954054a602a510152780a9340549602a470152280a90c0547e01a3b00d1b80a8cc012de0596b02cb501659c172cc0096302caf816574052b602959014ab80a554052a60295102ca781652c0b2920294702ca18165040b27e0193b00c9b8164cc0525e0292b0149380a48c010de0486b01c3380218c070be0385d0242d812164070ae03855024298121440709e0484b01c2381210c0707e1783e00c1d8060dc09066990320141780a0ac05054028270141300a08c0703e0481b01c0b81204c116b80bb58065aa022d400b68801c7cad23806adf00d6f006b7405db80369f0054e00387c024380035beb6ad759567006b18031bc038d601c670063180717c038b601c5700e29802dbc016dc0bb6b05db502ed9c356cc00b63005b102ed7c116bc0bb5b035ad02ed5c0d6ac0bb53045a9006d3c0369c05b4d0053780a9ac054ce00a630152f80a96c054ae02a5300d2780a9340349601a4700d2280690c0547e02a3d00d1d8068e40346e01a3500d198068c4012de0596b02cb501659c172cc0096302caf81656c0b2ae0595300ca780652c032920194700ca18165040327e0193d00c9d8064e40326e019350149980a4c40525e0292e00c9580a49c0524602922004378121ac070ce0086301c2f81216c070ae0485300c27806138030960184700c218061080707e0383d0241d8120e40706e03835024198120c40505e0282b0141500a09c0504c0282301c0f81206c0702e04813006b7ddd5aeeaace00d6300637dc51ac038ce00c6300e2fdb916c038af68453005b780adac056ce00b63015af80ad6c056ae02b53015a7d9cd380369601b47015a180ad08014de05a6b02d3501699ec64cc00a6302d2f81696c0b4ae05a5302d2780692c0348e05a430151f80a8f80547a02a3702d1a80a8cc054640096f004b70165ac0b2d405967b00b300258c012c40595faf0af01656c0b2b405957ae0ab01654c0b2a40594fac0a700652c032940194700ca301650c0b284029370149b0164d40525e0292e014968021bc090d6038670043180e17c090b6038570242980e13d9809c0184b00c2381210d300840283f0141d80a0e80506e028360141980e0bc09056038270241180e07c0703a0481b0240c80e05c0702a0481302408806d62106a007b4c045a401ed101968000e7e0073e82b9d401ce400d76056ba8035b801adb4f47900638807176ac8b201c55a2228802df8016f400b76005b9022db80d6d406b66045b1022d780f6ba07b5c065ad03ed64196b00cb5603daa81ed50116a40fb51045a803ed380369401b46839a10029e8014ec02a5d0152c80a954054a205a3e0151e8025e8012ec0795d02cac81e5540b2a20293e0149e80a4b80b252029220149080e174090b203855024288261382d0840383d0241c80e0d4090620282a014130120a00704801b58831a801ed32a869007b44821a00165200f2880384c024200035b801ac400b6a005b30029b8014d400a660053101e978014b400a56005295489380349401a468212100a8f80547402a36015190025a8012cc0293e02c9c80a4c8052620292d02c9480a494052420984e0b42100a0e80506c0382d0241480e094090420ae7e0073e8035f801afa00d6e056b480358801ac201c7d0563c8071d6a68e20ab7e03dbe81edf00d6f40ab79035bc01add80f6ea06b74055b903edc6a26e000b6e005b5002d98016c408b5e035ad01ad58116a40fb4e00da5006d1a0668402a7d0153c80a9d4054e200a6a005330168f80547a0797d02cbc81e5d40b2e20096a004b300a4f80527a0292e02c9480a488052420987e01c3e80e1f0090f203875054390121c4090e00984e0b42100e0f409072038350241880a0a80504c01c640062c032da0116c007b5ca71ac01ed50116a00485801c2a0079e00f6d806b68035b2530d800d6b008b5006d3600a9800f2d805960a7b3c8039c401afc00d7d00eba8035ca92ad401d660063b0071d69a8dc0ac6aa5a33511188018bc00c5d005bf002de8016ec00b72045b7032da8196cc08b6200daf006d68036ac01b5207da701ed340f69819b4a07da4866d201f68c07b4503da2042d081f68210b400053d0029d80549a02a490152280a9040b47c02a3d004bd0025d80f29a0594903ca28165040527c0293d014970164a4052440292100c2f0061480709a0484901c228121040707a0483901c1a8120c405054028260062a066d202168007b7c045bc01edd0196e006a4ca4abd0075d803adc01d6d00eb2d05588018fc0ac7aa423b0031c8038cc01c6500e2f505174016fd3437a939bb002dc8116dc06b6a035b3022d88036bc01b5a00dac806d60036ac01b52899a8c08d400d69c07b4d035a6022d2a8e69208b48045a301ed140f68806b42871a081ad00054f4f12760152680a9240548a02a4102d1f00a8f5d42f4e417603ca68165240f28a059410149f00a4f40525c059290149100a484030bc0185201c268121240708a0484101c1e8120e40706a048310141500a098090500382403da6514d200f68808b4002ca401e5100524807b7c999bc01edd2866e0f026402cbc01e5d0070f8048700062a4f8d20116813e45c03d220120a00704808a4c0149600a4800905003824 17 131071 7 127 11 2047 21 2097151
def cc_41_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xa305e7e1c907e6037d71de18fef636116ac6590353e4c4f60539094d61d11c8444050f043b118e90639028e3813880ce1812f72089692200888002181052e713e184b88041dc0020 0x235b801ada0ac6e04636803178018a401b6900db08369b4154ca0596902cb08261b8090d20a86202430812180110940884600c1f0060c82505409826046b70035b4018da05c6900632803184118b200c5100db6806da4036ca01b6106d3680a9a41b4ca02a6102cb68165a40b2ca0596101c368121a4070ca0486100c1f0060c82505409826006b78235ac11ad408d67bf2b300358c018de00c6e046358231a8118cf7d466006318031880b8be05c5e02e2e802dbc036d601b67005b1806d7c036b601b5900dab806d4c036a201b4f00da6806d2c0369201b4700da2806d0c0368200a6f0153583699c014c608a5f0452e80a96c114ae0da550152982293c1149a02a4b0152482291c1b48a02a43015208068fc0347601a3700d198025bc0b2d605967004b180657c0b2b60595902cab81654c0b2a20194f00ca680652c032920594702ca280650c032820193f00c9d8064dc032660292f02c9581649c052460086f0243580e19c010c60385f0242d812164070ae048530242880e13c0709a0484b0442501212409090038470442300e1140708804843024208060fc0307c0183b00c1b8060cc030640282f0241584a0a80704e030260141180e07c0903603817024098035bc01adc06d6b056b501b59c0dacc00d63006b10031bc0d8d60cc6a0363381b198018c605c5f02e2f017174016de01b6b00db3802d8c036be01b5d00dad806d64036ae01b5500da9806d440369e01b4b00da4806d1c0368601b410053780a9ac194ce00a630352f836974054b602a590352b81a954054a602a51035278369340549606a470352280a90c0347e01a3b00d1b8068cc012de0596b02cb501659c192cc0096302caf81a5780b2ba0195b00cac80655c032aa0195300ca9006544032a00594f034a701652c0b2920194702ca18165080b2820594000c9f8064ec0326e01933014978164ac0b24e02923004378121ac070ce0086301c2f80e174090b60485901c2b80e154090a60485101c2781212c0909203847024218121040307e0183e00c1d8060dc0306601832014178120ac7a054038270bc1300a08c0703e0481b01c0b81204c01ade14d6b0a6b380358c018de01c6b00e3380318c038be01c5b00e2b80714c016de00b6e06db5852da81b6ce0db66005b1802d881b6be08b5e06dad81ad681b6ae06b5606da9822d480369e01b4e00da5806d280368e01b4600da1806d08014de02a6b0153500a99c1b4cc00a630152f80a96c054ae02a5300d278069380349601a4700d218069080547e05a3e0151e8025bc0b2d60596a02cb3852598012c60595f02cad81655c0b2a60194f00ca580651c032860293f0149f00a4f4032760193900c9b8064d4032660193200c988064c00525e0292e014958164a40324e029230149100a484010de0486b01c3380218c070be0485b01c2b81214c0309e0184e00c2580611c030860184201c1f80e0f4090760483901c1b80e0d409066048310141780a0ac05054028270141300a08c0703e0481b01c0b81204c01adf9a56bca2b380358c018de01c6b00e3380318c038be01c5b00e2b80714c016de02b6b06db3802d8c1b6be02b5b06dab80ad4c0369e01b4b00da3806d0c014de05a6b02d3501699f1e4cc00a6302d2fe349780b4b605a5702d298169480349e05a4d00d258069280348e01a4600d2280a8fc0547c05a3b02d1b80a8cc054640096f004b70165ac0b2d405967bf8b300258c012c40595fbe0af01656c0b2b405957bd8ab01654c0b2a40194f00ca70165340527e0293e02c9d8164e80b26f7a1360149980a4c80325e0192e00c968021bc090d6038670043180e17c090b6038570242980613c0309c0184b00c2380610c030840283f0241d8f00e80706e020360141980e0bc09056038270241180e07c0703a0481b0240c80e05c0702a048130240882e5300b2900894402ca00039f801cfa0ae75007390035d815aea00d6e006b6dd11e4018e201c5dbc22c807156da8a202b5d015ac80ad54056a214b4e015a10029e8014ec05a5d02d2c8169540b4a202a3e0151e8168d4054640097e004bd0025d8012e40896e02cb501a5980b2c40895e02cae8225700b2b40595902cac0325580b2aa0b95402ca90165440b2a15b14e00ca50065180b2840293602c9a80a4b80525a0385d0242c80e154090a20984e0b42100a0e80506c0381d0240c80e0540902202b5006da600ad000b49007a44ad0ae006550172980594805ca201650007098048400573f0039f401afc00d7d006b702b5a401ac400d6100e3e82b1e4038eb76471055bf00adf41b6f802b79015ba80adc8056e202b700a5a700ad080b4fa05a7902d3a8169c4014d400a660151f00a8f40b46a02a32054bf0165f4172f80597a02cbc8165e00d2ec05975034ba0165c80b2e205970004b70025a8012cc00962044af0165680d2ac05952ac8a70065280328c059420149b0164d40525c0292d04c3f00e1f4070f80487901c3a82a1c8090e20487004c2705a108050740283601c0e8120640702a0481100e32003160056b00db54044ae016560172a8059500242c00e15003cf007a6c02d3002e5b00b2d00696402cb05d19e401ce200d7e006be8075d401ae57056a00eb30031d8038eb7346e056355c919ada8c400c5e0062e806d78036a402b4d015a480ad140568200a7a0053b0169340b49205a4502d2080a8f80547a05a35015190025f8012f400976004b90225b80b2d40c96602cb1006578032b40195600ca90425380b29a0b94c02ca50165240b2901994602ca282e5100b2840594102ca000a4d80b26a0292e01496806178030a40384d0242480e114090820283a0141b00e074090320381502408803150172f805978044ba0165c2e0af401d7600eb70075b403acb6b5620063f02b1eade8ec00c7200e33007194038bd6b45d00daf006d480569a02b49015a280ad040b4f56627602d268169240b48a05a410151f00a8f40b46a02a32004bf0165eac42ec00972044b70165a80d2cc0596200caf006568032ac01952034a70165340d2980594a02ca48165201128c05945044a20165080b282059400149b0164d40525c0292d00c2f0061480709a0484901c22812104050740283601c0e8120640702a0481102d2401e910112980594805ca20165001b6f802b7002d3c01e9d0172f80597805cba0165c0070f8048700062a016d30112780593002da60075b6d6ad401d6600eb28031fada8f56c476006390071b8038da01c5eb5a2e806d78036a402b4d015a480ad140568205a7ab213b0169340b49405a4902d245a89180b48a0ba4402d2080a8f80547a05a35015190025f80b2f561176004b90225b80b2d40696602cb1006578032b40195600ca90225380b29a0894c02ca50165240b2916914602ca282e5100b2840594102ca000a4d80b26a0292e01496806178030a40384d0242480e114090820283a0141b00e0740903203815024088035bc29ad614d67006b18031bc038d601c670063180717c038b601c5700e29802dbc1b6d60db67005b1836d7c1b6b60db5706da9806d3c0369c02b4d005378169ac0b4d405a670a53300298c0b4be05a5b02d2b81694c0349e01a4b00d2380690c0b47e05a3d02d1d8168e80b46e0da3602d1a8068cc012de0596b02cb501659c292cc0096302caf8225780b2b60595702ca98165480329e0594d00ca58065280328e0194600ca280650c0b27e0593d00c9d8064e80326e0193600c9a8064d0032660292f0149700a4b4010de0486b01c3380218c070be0485b01c2b81214c0309e0184e00c2580611c030860184201c1f8360f80907603837024198360c80705e0482b01c1381208c0703e0481b01c0b81204c0d27805930b29be01edd00b2700b934006b78175b801ada0bc6f03e3581f19c178c600c5f0062d80315c018a601b6f03db5806d9c176c600b5f005ad802d5c016a601b4fb31a5806d1ec868600a6f0153580a9a4054ce02a630153080297c014ba00a5b0052b80a954014a602a4f0152580a91c0548602a3f0a51f0068ec0346e02a33015190165bc172dc0596d004af802578012b605959004ab80254c012a40095102ca781652c0b2940594705ca301650c0b27e0b93e00c9d8064dc0b266059320149380a4980b24a0386f04c370121ac070ce0486305c3100217c010b6008570042980e13c09096038470242180e0fc1307c0183b00c1b8120cc2d0640282f0141580a0a80504e028260141180e07c0703a0481b01c0b80e0540902608b7c035bc022dd00d6e00387c02438052df0116f00bb74045b80164e0172680387c024380035bc0badc00d6d05e3781b1b4178d608c6905e3381b194178c608c610062f80316c018ae00c5300db7806db4176d60bb6900db3806d94176c614b61005af802d6c016ae00b5300da7d88d2c0368f61343005378029b4014d600a690153380a994014c600a610052f802974014b600a570152a80294c0549e02a4b0152380a90c0547e14a3e00d1d8068dc0546602a32004b78025b4052d602969004b3802594012c600961004af80256c0b2b200957004a98025440b29e0594b02ca381650c0b27e0193b00c9b8164cc0525e0292d0049580a49c0b24a0292301c378261b8070da0386c024358121a4070ce038650243182e188090c2048600042f80216c010ae0085301c2781212c0708e0484301c1f8260f803076018370241985a0c80505e0282b0141500a09c0504c0282301c0f81206c0702e04813046b70035b4018da05c6900632803184118b200c5100db6822da4036ca08b610153680a9a4054ca02a610451f00a8c80b2da0596902cb2816584012ba0595501c368121a4070ca048610441f0220c80505402826 18 262143 7 127 11 2047 21 2097151
def cc_41_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xed34f346b3dbb676f9fa84fa067b052da090cc44681cdace484724038025a4389ee7490c98b7cc00a5f812f8096c20b502538e29c014a08a4024d8926c012c1475420075 0xd6f046b582359c01ac600c6f03e3581f1a80f8ce0fc660063181717c0b8bc05c5d005b7806dac036ce00b6300daf806d6c036ae01b5300da7806d340369607b4a00da3806d180368a01b430053781e9ac0f4ce00a6303d2f81e9740f4b606a5a03d2b81a9580f4aa01a5300d278069340f49606a4a00d238069180348a01a4400d218068fc0347c05a3d004b780a5ac172ce00963044af80a56c112ae0295303ca780a52c0529207947014a180a5040327e0193b00c9b8064cc0f25e0292b03c9380a48c010de0486b01c3380218c070be0485b01c2b81214c0709e0484b03c2500e11c0f08c0484300c1f8060f8030760183700c198060c80705e0482b01c1381208c0503e0481b05c0d00e05c1702c0281302eb70035b40f8d200c610462c803144036da01b650053683e994014ba0fa550352501a9180347c05a3d014b480a584012ba0d95504c370621880307c018320c40d02605801ade08d6b046b380358c018de01c6b00e3380318c038be01c5b00e2b80714c016de07b6b07db3802d8c036be07b5b035ad022d5c0d6ac07b5300da7806d380b69a00a6f0153583699c014c608a5f0152d82295c054a601a4f00d2580691c0348607a3f0151d82e8dc054660096f02cb58165a80b2cf9d166004b181657c0f2bc0595d00ca780652c032940194700ca300650c0b26e1a93602c9a80a4bc0525c0592b02c9380a48c052440086f0243580e19c010c60385f0242d80e15c090a60184f00c2700612c0308e0184300c2100e0fc09076038370241980a0bc090561882a01c13830098050460381f0240d80e05c0902600d6fdaab5ed159c01ac600c6f00e3580719c018c601c5f00e2d80715c038a600b6f005b701edaf666d40fb67d91b3002d8c016c41ab5fd81af01ed6f5e6b41ab57d71ab01ed4f5a6a401b4f00da7016d34014de02a6bd413380298f4a4be02a5bd112b80a94c0349e01a4b00d2380690c0f47f1423d0151d80a8e41746fa12350151980a8c4012de0596bd00b501e59f3e2cc0096303cafe785780b2b60795702ca9e70548032960194a00ca480651c0328c0194302ca08064dc0326c019350149780a4b80b256079270149180a488010de0486b01c3380218c070be0485b01c2b81214c0309e0184e00c2580611c030860184201c1f80e0f4090760483901c1b80e0d40906604831014178120ac8a054038270581300a08c0703e0481b01c0b81204c01cfc00e7d0473a8039c801aec08d75006b70035b4038f200c7100e2e807164038aa01c51045ae80ad641b6aa02b510053d0029d8114dc05a620452f016974114b805a5902d2a8169480b4a205a5002d268069280348c01a450151f00a8c8012fc0097a004bb0025c8112dc0596d044b60165a80d2cc05965064b2016588112bc0595d044ae0165680b2b205958044ab016554192a80595202ca88165400329c0594d0149f0164e82926c0293200c970064b4070ba0485901c2a8121440309c018420c41d0260d80703a0481901c0a8120440548006954034a20235a401ac200a6a005330229780b4a405a4d02d256649180b48a02a3e015190025a8012cc0595d02cad01a5580b2aa0695402ca68165280d28c05945034a200a4f8052640192e00c9682613b300844403a04c1b0035b401aca05c6900630806db8036da01b6503db100a9a4054c20796602cb2802568012ac0594a034a30064f80b27a0292e014910060f8030640b82a04c130035b401ad200d65006b08031b40b8d200c6500630806db4036d201b6500db08369b4054d20da65015308065b4032d20596500cb0802568012ac0292e0149100e1b4090d203865024308060f8030644302a04c130239f801cfa00d7e006be8035b811ad200d62006b08071f8038fa01c7c00e3c8071d4158e401c71cba38036df4056f20ab75015b882a9f80b4fb9627c02d3c8169d40b4e405a7102d380029a8014cc08a5e02d290169340349401a4600d2280a8f8054640a97e02cbee545f00b2f40597902cbc01a5d80b2ea0697402cb90165c40b2e00096e004b5002598012c40895e02caedf85700b2b40695602caa81a5500b2a40194e02ca680a4f80b27414936014990064b80325a0987e01c3e80e1f0090f203875054390121c4090e00184e00c211080e81306c0381d0240c80e0540902208d7c034ae0165400d28807d7803eba648d20036880c95402ca4032510130f81287002eb70035b40f8d212c6100db6806d94054d202a610052e82e9540f2dc0596d004af0025480b2940c94600c9f0164f40b2540b92601c3700e1b40307c018320241502e0980703a04815006b78175b801adb9346f03e358231a40f8cf914630463080317c018b600c5700629806dbc036da01b6b00db3806d94016c600b5f005ad802d5c016a601b4f00da5806d1c036860ba6f0153580a9a40f4ce02a630153080297c014ba00a5b0052b836954014a60da4f0152583691c0548601a3f00d1d8068dc034660596f0ccb70165b4012be0095e004ad80255c012a60095202ca781652c0b29405947064a301650c0327e0193e02c9e80a4bc0b2560592a02c93852498052460386f04c370121ac070ce04863c803100217c010b6008570042980e13c0909603847024218060fc0307c0183b00c1b8060cc030640282f024159000a80704e098260141180e07c0703a0481b01c0b80e0540902607d6e006b68171a4018c208c5900628806db8036da01b6c00db283ed88054d202a61004b6816594012ba0595502ca501a5180327c0593d00c1f0060c83105409826006b78235ac11ace00d630063781f1ac118d408c67c723300318c0b8be05c5e02e2e802dbc036d601b67005b1806d7c036b601b5700da9806d3c0369a01b4b00da3806d140368600a6f0153583699c014c608a5f0152d82295c054a607a4f0152580a9241148e02a43015208068fc0347601a3700d198025bc0b2d605967004b180657c0b2b60595a02cab81a5580b2a605947044a30165140327e0193e02c9e80a4bc0b25605927014918021bc090d6038670043180e17c090b6038570242980e13c090960884a01c23822118090860183f00c1f0060ec0306e0183300c1900a0bc090561882a01c13814098050460381f0240d80e05c0902608d7cc5a3c01b1d0130f982070c322a00358316af808d700363a629190130f8128700242400e110018d808e7cc42be01b1b30a8c001b7c07db80369f0054e00f97c00cb800e1f0090e00986cc08306191b0054c012860046bc6155d00d8f984348005a2016520012880987c0943803ed801b4d802a6000cb00861b00badc00d6dc123684b1a7028ca12c61005b6806da4016ca00b6100dac802d441b4da02a6906d3280a984014ba0da55004b68065a4012ca0096102cac802544070dc0386d01c360060f8010640482a06c130120740102a00d6f02eb70035b7188de06c6dc4a358231a70e8ce06c65c1a31823184018be00c5b0062b80314c016de00b6d00db5806da4016ce00b65005b1802d84016be00b5b00dac802d5c016a600b5100da7806d2c0368e01b4306d378369b4054d602a6906d33836994054c602a610052f802974014b600a5706d2a80294c1b49e02a4b06d2380a90c0347e01a3b00d1b8068cc012de0096d00cb58065a4012ce00965004b1802584012be0095b02cac80255c012a60095102ca781652c0b28e0594300c9f8064ec0326e00933014978164ac0b24e0292301c378261b8070da0386c024358121a4070ce0386502431e00188090c2048600042f80216c010ae0085301c2781212c0708e0484300c1f8060f8030760183700c198060c80505e0482b1f01500e09c1304c0282301c0f81206c0702e04813 17 131071 7 127 11 2047 21 2097151
def cc_41_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x8484904695eabcb9def72232d59d9a19330af15aad6abd314427255e543cde83880eb779a4652cef44d394980493000260004aa2c7ead8f9081ec0c3413066830cb0414a981a9d81c7180071 0x46b4803584018d400c66005b7002da8016cc00b62045af002d68016ac00b5200da7042d340349202a4106d1e80a8e41b46a02a310049e8164e40126a0093100c270061081307c0383d01c1e0120e40706a18832024188120c0310540982602eb70035b4018da08c6900632803184118b200c5100db6862da4036ca18b6106d3680a9a41b4ca02a610052e836954012da05969004b28025840b2b20095102ca50325183127c0593201c3700e1b4070d81883e024190120a81b04c0481d0040a8035bc0badc00d6d006378031b4118d607c6900633803194018c600c610062f80316c118b200c5700629803144036de01b6de01b5842da4036ce01b65df9b1ef8d84016be00b5b005ab802d4c0369e08b4b00da3822d0c1b4de0da6d0153580a9a41b4ce0da650153180a984014be00a5d0052d80295c1b4aa00a530452780a92c1948e02a4306d1f8068ec0346e02a33004b78025b40b2d605969004b3802594012c600961004af80256c0b2b200957004a98025440b29e0594b02ca501651c1928c0094302c9fe744f8032760193702c998164c80525e0592b02c9380a48c070de0986e01c3680e1b0090d60486901c3380e194090c7bd06202430812180010be0085b0042b80214c0709e0484b01c2381210c0707e0983e00c1d8060dc090669c032014178120ac900540382704c1300a08c0703e0481b01c0b81204c01ade08d6b036b380358c018de00c6e03e3581f1a80f8ce0fc66006318031880b8be05c5e02e2e802dbc116d601b67005b1806d7c0d6b601b57045a9806d3c0369a07b4b045a4806d1c0368a07b4303da08029bc054d60ba670053182297c054b606a570152981e93c0f49a02a4b0152481e91c1748a02a43015208228fc0347601a37015198025bc0b2d605967004b181656c0b2b40595902cab81a5580b2a60595102ca381a5180b28a0593f03c9f0064ec0326e0593302c9900a4bc0b25605927014918021bc090d6038670043180e17c090b6038570242980e13c0709a0484b03c25012124090900384703c2300e11407088048430242080e0fc1107c0183b00c1b8120cc110640282f0241582e0a80704e0b8260141180e07c0903603817024098235a401ac200c6e00636823194018c401c5a00e2b002d98036ca08b5e045a9002d340b69400b46005a2802d101b47a0da3502c9c8164c409072048310c41502609801ade08d6b046b380358c018de01c6bdd23500719c038cc00c6300e2f807178038b601c5700e29823148016de00b6e045b5842da8116ce08b66005b1802d88036be01b5e00dad806d68036ae01b56045a981ed480369e01b4e02da68029bc054d60da670053182297c054b608a570152980693c1b49a01a4b00d238069140348608a3f06d1e80a8ec0547208a370451a80a8cc054620096f02cb581659c012c60595f02cad81655c032a60194f00ca58065240328e0194302ca08064fc0327a0193b00c9c8064dc0326a0593302c9880a4bc0b25605927014918021bc090d6038670043180e17c090b6038570242980613c0309c0184b00c2480611c030860184202420a6c1000707e0383d0241d8120e40706e03835024198120c40505e0482b0c41500e09c1e04c0282301c0f81206c0702e0481300637003188118b401c56015b5036d98116bc02b52015a6806d14014dc10a6a08533002988114bc02a5a0152b00a9480349c0da4d00d1f00a8e80346c01a3202c9c80a4c40525a059290149280a4840309c018420141d00a0d80705a0482901c1281208401ade08d6b0a6b380358c018de14c6b00e3380318c038be08c5b00e2b82314c016de00b6e06db5852da81b6ce0db66005b1802d88116be07b5e015ad80ad68056ae02b56015a980ad481b69e0db4e00da5806d280368e01b4606da1ee0d08014de02a6b0153500a99c1b4cc00a630152f822978054b602a570152980a9480549e01a4b00d2380a90c0547e05a3e0151e8025bc0b2d605967004b181657c0b2b605957014a981653c032960194702ca180a4fc0527a0593b02c9c80a4dc0526a029330149880a4bc05256059290149380a48c052420086f0243580e19c010c60385f0242d80e15c090a60384f06c2700612c0308e0484309c2100e0fc0707a0483b0241c80e0dc0706a048330241880a0bc050560282a0141380a098050460381f0240d80e05c0902600d6f046b5f0d59c01ac600c6fe123580719c018c601c5f0462d80715c118a600b6f015b5836d9c016c608b5f015ad836d5c056a60db4f00da5806d1c0568600a6f02d3581699c014c605a5f02d2e81696c0b4b405a57e092b0169540b49f9c24e00d2580691c0b48605a420151f8168ec0b46e02a33004b78025b80b2d60596a02cb3ef0598012c60096202cafeec5780b2ba0594fdc8a700652c032940194700ca301650c0b2840293f0149f0164ec0b27405937db89b00a4cc052640592f02c970164b4010de0486b01c3380218c070be0485b01c2b81214c0709ecd04e00c2580611c090869a0420141f8120ec8e074038370701b00a0cc0705e0482b01c1381208c0703e0381d0240d8120640702e038150240981204401cfc00e7d0473a8039c801aec08d75006b70035b4038f200c7100e2e807164038aa01c51005bf002de8016ec00b72045b701ada80d6cc08b62045af022d74116b808b5a03dac81ed60116ac0fb55065aa022d480f6a207b5000da7016d34114ba02a5906d2a80a9441f47a02a390a51a80a8c4012f400976044b7022588112bc0795d03cae0165640f2aa0895202ca8816540032940194900ca30165040326c019350149700a488070ba0485901c2a8121440309c0184201c1e8120e40706a048310c41502609811cfc00e7d006bf0035f401adc08d69006b1003584038fa01c7900e3a8071c4156fc0fb7d0d5be01ade80f6f206b78035bb02add40d6e80ab7203db881edc0016dc00b6a005b3002d88116bc06b5a035ab022d480369c05b4d06d3e80a9e4154ea02a7107d1e80a8e42946a02a31054bf01e5f40f2f80597903cba82a5c80b2e205970004b5002598112bc0895200ca50065240328c0594100c9b0064d40525c0292204c3f00e1f4070f80487901c3a82a1c8090e20487000c270061080707a0483901c1a8120c48c05409826006b78035ac01ace00d63006378031ac018ce00c6300e2f80716c038ae01c53005b3802d980f6ca07b5f045af01ed6c0d6b407b57035ab01ed4c0f6a401b4f00da701ed34014de00a6b0053380298c174be02a5b05d2b80a94c0349e01a4b00d2380690c0f47e07a3d0151d80a8e40f46e0ba350151980a8c4012de0096b004b380258c0f2be0595b03cab81654c0129e0194b00ca380650c0f26e0793603c9a80a4bc0b25607927014918021bc010d6008670043180e17c090b6038570242980613c0309c0184b00c2380610c030840383f01c1e8120ec0f074048390241c00e0dc0f06c0383501c1a0120cc090620282f0241582e0a80704e098260141180e07c0903603817024098035bc0fadc00d6d07e3781b1b41f8d608c6907e3381b1941f8c608c610062f80316c018ae00c53005b7802db4036d601b69005b3802d94016c600b61005af802d6c036b200b57005a9802d440369e01b4b00da3806d0c1f4de0da6d0153580a9a41f4ce0da650153180a984014be00a5b0052b80294f4c49e02a4bd192380a90c0347e01a3b00d1b8068cc012de0096d004b58025a4032ce01965004b1802584012be0095d004ad80255c0f2aa0095303ca781652c0f28e059430049f8064ec0326e01933014978164ac0f24e0292301c3780e1b4090d60486901c3380e194090c6048610042f80216c010ae0085301c2781212c0708e0484300c1f8060f8030760183700c198060c80505e0482b0dc1500e09c1304c0282301c0f81206c0702e04813046b70035b4018da07c6900632803184118b200c5100db6806da4036ca01b6106d3680a9a41b4ca02a6103cb68165a40f2ca0596104c3700e1b4070d80486901c3284a188090c20486000c1f0060c82505409826006b78235ac11ace00d63006378031b8118d608c6a04633ec5198018c600c6203e2f81f1780f8ba00b6f00db5806d9c016c601b5f00dad806d64036ae01b5300da8806d3c0369a01b4b00da4806d1c0368a01b4300da08029bc054d7a92670053182297c054b608a570152982293c1149a02a4b0152482291c1b48a02a43015208068fc0347601a3700d198025bc0b2d607967004b181e57c0f2ba0595b03cab81e554032a60194f00ca681652c0b2920194700ca280650c032820193f00c9d8064dc032660292f02c9581e49c052460086f0243580e19c010c60385f0242d80e15c090a60384f01c2681212c090920384701c2281210c090820183f00c1f0060ec0306e0183300c1900a0bc090561282a01c13834098050460381f0240d80e05c0902600d6f036b581b59c01ac600c6f00e3580719c018c601c5f00e2d80715c038a600b6f005b701adac0d6d406b67055b3002d8c016c406b57035ab01ad540369e01b4e035a68029bc054d60ba670053181a97c054b606a570152980693c0349601a4700d2181a8fc0d47a02a3b0151c81a8dc1746a02a33015188025bc0b2d60c96a03cb381e598012c60695f034af01656c032ae05953034a900653c032960194700ca181a4dc0d26c07935014978164ac0f24e02923004378121ac070ce0086301c2f81216c070ae0485300c27806138030960184700c218061080707e0383d0241d8120e40706e03835024198120c40505e0482b05c1500e09c1704c0282301c0f81206c0702e04813006b78035b80dad60ad6a036b381b59801ac600d620063781b1ac0d8ce00c630362f81b1780d8ba00b6f00db5806d9c016c601b5f00dae806d6c036b201b5700daa806d4c036a201b4f00da5806d240368e01b4300da08029bc054d60ca670053181a97c1b4ba02a5b0152c81a95c0d4aa02a530152881a93c0549606a47015218068fc0347601a3700d198025bc0b2d60c96a03cb3832598012c60195f00caf006574032b80195b00cac80655c032aa05953034a90165440d29e0694e03ca680652c0d28e0694502ca181a5080327e0193b00c9b8064cc0525e0592b03c9380a48c010de0486b01c3380218c070be0685e01c2e80e170090b60485901c2b80e154090a606852024288121400709e0484b01c2381210c0307e0183e00c1d8060dc0306601832014178120ac37054038270bc1300a08c0703e0481b01c0b81204c01ade08d6b046b380358c018de01c6b00e3380318c038be01c5b00e2b80714c016de00b6e03db581eda80f6ce0fb66005b1802d880f6be08b5e03dae806d3c0369c07b4d0053780a9ac174ce00a630452f80a96c114ae02a5300d2780692c0348e01a4303d1f81e8f40547602a3903d1b82e8d40546602a31004b78165ac0f2ce0096300caf81656c0f2ae0595300ca780652c0328e0194303c9b81e4d80f26a0292f02c9581e49c052460086f0243580e19c010c60385f0242d80e15c090a60184f00c2700612c0308e0184300c2100e0fc0707a0483b03c1d0120e4090700383703c1b00e0d407068048330241880a0bc090560b82a01c1382e098050460381f0240d80e05c0902606b6c03db406ad900d6c1ab35c035aa0165a00f2c80d950d5abe0235c3548f808c7806e3a0231c0054900da4403cbe0165c01304802e7e0073eeb15f411af20ad75046b88071f4038f201c7500e38836df8176fa1ab7c05dbd01ede40f6f00db7605dba836dd0176e407b7103db8002db8016d400b66005b16a4d78176b40cb5605da9006d380b69a00a7e0053e8029b8054d200a620053080a9681b4ac01a4e00d2101e8f80547a0da3c0151c80a8d40546402a310151802e5f80f2fa0797c02cbc81e5d41b2e40597102cb80025b4012d40096603cb282e590172bc0d95200ca50065240328c0594100c9b0064d40525c0292d0149601e494052440387d0243c80e1d4090e20184e00c2100e0f409072038350241880a0b4050540282601c12826090296f807b780d5ba01edc00b2f00797401c3e0121c01f8f808c780d63a0231c00b29007944006bf0235eb4eaec00d72016b700b5b4038ba01c5900e2a807144016fc0bb7ad31bb002dc8116dc06b6a035b3022d88116bc08b5d045ae022d680f6b207b58045ab02ed54356a808b5203da881ed400369c05b4d0153500a9a4114cc02a610452b00a9540349c01a420151e80a8e40546a02a3106cbd02e5d8112dc0896203cae8225680b2b205958044ab01e5540f2a80595100ca50065240328c0594100c9b0064d40525c0292201c2e812164070aa0485100c270061080707a0483901c1a8120c405054028260d5ae01ed60196a807b5003cae0165400daf81ad78036ba03f5c001cfda467a0573b0039c805adc02d6d00e368071a4038ca01c61005bf02edeb466ec00b7206db702edb4356d806b6a03db481ada00d6cc0bb65035b202ed880f6c207b60045af01ad680d6ac08b5200da7016d34054f40da760453700a9b4114bc02a590152900a9440547a02a390151a80a8c41b2f40b97605cb701e5b40f2d80596903cb28365880b2c205960044af022548032940194900ca30165040326c019350149700a488070da0486901c328121840309c0184201c1e8120e40706a048310141500a09801ade14d6b0a6b380358c018de00c6e05e3582f1a8178ce0dc6600631803188178be08c5e05e2d81b168178ae06c5605e29823148016de01b6b00db3802d8c036be01b5b00dab806d4c0369e01b4d00da5806d240368e01b4500da1806d04014de02a6b0153380298c054be02a5b0152b80a94c0549e07a4e015268068fc0347c01a3b00d1b8068cc034640096f02cb58365a80f2ce0b966004b181e57c0b2b60795702ca980653c0329c0194d00ca600652c032920194700ca280a50c052840294100c9f8064ec0326e019330149780a4b80525a0192b0149381e4940524602922004378121ac070ce0086301c2f81216c070ae0485301c2780e134090960484901c2380e114090860484100c1f8060f8030760183700c198060c80505e0282b0141500a09c0504c0282301c0f81206c0702e04813006b78035ac01ace00d63006378031ac018ce00c6300e2f80716c038ae01c53005b7802db8016d600b67005b1802d881f6be07b5b065ad03ed5c196ac07b5300da7806d380b69a00a6f0053580299c014c60da5f0152d83695c054a601a4f00d2580691c0348607a3f06d1e80a8ec1746e0da350151980259c012cc0596502caf8225780b2b60595702ca98165480129e0194b00ca500651c0328c0194302c9b83e4d80b26a0292f014970164ac0b24e02923014910021bc010d6008670043180e17c090b6038570242980613c0309c0184b00c2380610c030840383f01c1e8120ec0706e038350241980a0bc090561b82a01c13826098050460381f0240d80e05c0902600d6f02eb70035b40f8de07c6b03e3481f19c0f8c608c610062f80316c018ae00c5300db7806db8036da00b6b00db3806d94036c607b62005af802d6c016ae00b5300da7806d2c0368e01b43005378029b8014da00a6c0053580699c034ca00a630053100297c014bc00a5d0052d80295c0f4aa00a530052901e93c0f49607a4a03d238329180f48601a3f00d1f0168f40f2de0296b014b481e59c052c602961004af802574012b60095705caa80254c1729e0294b05ca380a50c0327e0193b00c9b8064cc0f25e0792d0149581e49c1724a0292301c3781e1b8090d6038670243181e188010be0085b0042b80214c0709e0484b01c2381210c0307e0183e00c1d8060dc030660183201c1780e0b4090560382701c1281208c0503e0481b05c0d00e05c1302c02813 19 524287 7 127 11 2047 21 2097151
def cc_41_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xb3e12cd05a4bd675ba9d20a59b696602540b94e0653809421a4f829263220d287221e0f8732a1ae3d6a82182505d46945df4950514a1377b8afdc1e9ac5bbd0db2807de00e200007 0x2ed700569802a4806d2200ad301b47802a3003ca600650001ade08d6b036b380358c018de00c6e00e3580719c018c600c6200e2f80716c0d8b401c5700e2b00714c016de00b6ef11b5842dabc26cfdf366005b1802d88036be01b5e02dad816d68036ae01b5600da9806d480369e01b4e035a68029bc054d7d22670053182297c054b606a570152980693c0349601a4700d21f788fc1b47a02a3b0151cf748dc1b46a02a33015188025bc0b2d7ca16a03cb3f1c598012c60795f044af01656c032ae05953044a900653c0f29a0194b00ca3806514032860793f03c9e8064ec032720193700c9a8064cc032620292f02c9581e49c052460086f0243580e19c010c60385f0242d80e15c090a60184f00c2700612c0308e0184300c2100e0fc0707a0483b0241c80e0dc0706a048330241880a0bc090564c02a01c13864098050460381f0240d80e05c0902600e7e0673d01b9d801ce405d6e02eb68071b4038d201c6500e308071740d8b401c5600e2a807150016fc08b7a065bb002dc80d6dc08b6d0d5b6006d78036ba01b4e035a6f409b4054d206a65015308228f4054720da35015188325e8192ec0696e044b681a5780b2b20695202ca881e4f40b2720193502c9880e1b4090d20386502430806138030840383d0241c80e0d4090621282a0bc1300e0f00906000c6e00635003198018c408c5e02e2d017158118a401b4ded1a4806d17a868200a6e0053100a9680d4ac00a4d0152500a9240148c00a45005220029041b47c02a32004b68025a8012cc0796505caf016564192a40595103ca68165240f28a059410149681e4940709a1d84a024248121201308c0384501c220121041307c1d8320141680a0a80504c0382504c120071b3ac8c1d836c035b401ad93a86c008b5c035aa0164e00f2681d840035a200ad900b6a800a3403c9a0120e00706802d6004c120071f3ac8e1d537c06dbc036dd3a86e000b6ce99b200a8e01b4680b96404c1200b9f801cfa0bd7e036be81b5f01baf40bd7906ebc02b5d80daea06d7406eb902f5c7b2ae000d6e006b500359801ac406c7d0463c81b1d4118e205c5e02e2e806df41b6f201b75eb9b8806d74176b201b55e91a88029f8014fa00a6e01534802988014c202a5d0152d00a964054b006a560152a832950054a202a4a035230368f8054640797d02cbc81e5d40b2e20096d004b50025980f2ca0b96405caf02e5741729c05949064a10165040525a0792501c3e8121e4070ea0487101c2e812164070aa0485104c1f0760c80505a0282a0141300e0941304801c6406dae00ad60056a802b500151c0368d02f04800d6f066b581b59c01ac600c6f0063702f1ac1b8d40bc6705e3300318c018c402c5f0162f01716c0b8b402c570162b00b14c058a400b6f0a5b5806d9c016c601b5f035ad806d5fa06a601b4f00da682ed2c1769201b4700da282ed0c1b68200a6f0053700a9ac054ce00a630053100a97c054b602a5a0152b81a958054a602a470352300a9140547e0da3e00d1d8068dc0546602a32004b78165ac1b2d40796705cb300258c0f2be0595b014ab81654c0f29e0794d014a580a5240528e02945014a180a5040f27e0193b00c9b8164cc0525e0292d0149580a49c0f24a02923004378121ac070ce0086301c2f81216c070ae0485301c2780e134090960484901c2380e114090860484101c1f8360f803076018370241984e0c80505e0282d0141580a0a80504e0282601c12850090050460381f0240d80e05c0902602b5a035ab022d380568400a6e06535032998014c402a5e0152d00a958054a408a4e00d250069181148402a3e0151d00a8d8054640c96a05cb301a5780d2a40292d02c9480a494052420884e0442100a0e80506c0382d094150120a4090500d82601c1280e0900904200e7e0673d01b9d801ce405d6e02eb68031f8118f40cc760063901b1b8118dbce46c0162f00b174036da06b6900db2822d84036ba01b5500da6822d240368a08b410153680a9a4054ca02a610152d00a9640d4ac02a510352300a9141147c02a32064bd02e5d80d2dc0896d034af0165640d2a40595103ca68165240528a0594101c368121a4070ca0486101c268121240708a048410441f0220c8050540282608dae032d60196a80db5006d2e00a94007078048300073f7319e815cec00e7202eb70175b4038da01c6900e32807184016fc0db7a08dbb002dc8176dc0db6d08db601ada8176d206b68035b302ed940d6c80bb6206db0836d80116bc06b5a035ab022d480369c02b4d0153d0369d8174dc02a6d06d3600a9a4054ca02a620153080a980114bc02a5200d250069240348c02a4100d1b0068d41b2f40b976044b70225b4112bc05959044a90165440f27a0593903c9a8164c40b2520292101c368121a4070ca0486100c270061081b07c0383d01c1e0120e40706a0d832024188120c00505402826006370031880d8b401c56005b7002d880b6b401b5600da701ad341b47a0da35004b3016594112bc0595202ca68065140b27a0193500c270061080707a038350dc1502609801ade00d6e006b580359c01ac600d62006378031ac018ce00c6302e2f8171780b8ba00b6f005b5802d9c016c601b5f035ad832d64036ae0cb53e51a8806d3c0d69601b47065a18029bc014d600a670053182e97c1b4ba02a5b0352b832954054a60ca4f0152581a91c054860da3f00d1d8068dc0546600967004b30165940b2be0c95e02cae81653c1129c0594b004a381650c0b2840593f00c9d8064dc0b2660292f02c9581649c052460086f0043580219c010c60385f01c2e81216c070ae038550242980e13c09096038470242180e0fc1307c0183b00c1b8120cd400640282f0241592c0a80704e098260141180e07c09036038170240980317c018b600c5700629802d7c016b600b57005a981ed3c0f69c08b4d0052f80296c014ae00a5300d2781a92c0f49201a4703d218229040347e08a3b00d1b8228cc012be0095b004ab80254c0f29e0294b034a380a50c1127e0293b0449b80a4cc1125e0192b00c9380a48c010be0085b0042b80214c0709e0484b01c2381210c0707e0483b01c1b8120cc0705e0882e00c1580609c09046088220140f81206c170340381704c0b00a04c0badc00d6d03e3701f1a40f8c408c6104630006db80f6c400b5e005a901ad280368c07a6e03d31002978014a405a4a00d230068f80d47a0095d05caa82e4b41724a0786e03c310060f8030640382d01c1282e0681302c00d6f02eb70035b4018de00c6e03e3581f1a4018ce00c6300631003184018c000c5f0062f00316c0f8b200c5700629803148018a206b6f03db701edac0f6d200b6703db181ed88116c3c8360005af802d6c016ae00b5302da7816d380b69a01a6f03d3580699c0f4c600a5f0052d80295c014a601a4f0352581e9240348e07a43e39208068fc0d47601a370651981e5bc052d607967014b180257c012ba0095b004ab82e554012a60794f05ca680a52c0d28e07945014a182e4fc05276069370149982e4bc03256019270149180e1bc0f0dc0486b01c3381218c0f0c40085f0042d80215c010a60384f01c2681212c0708e038450242180e0fc09076038370241980e0bc1305c0182b00c1381208d3e0440281f0240d82e0680702e09816014098035bc0dad606d67006b18031bc0d8d606c670063181717c0b8bc05c5d005b781edac0f6d407b67065b3002d8c0b6be00b5e005ae802d700b69e05b4e02da68029bc114d601a670053180697c0d4b606a5900d2b81a94c114a201a4f0352580691c0d48601a3f03d1d8068dc0f4660096f014b582e59c012c60695f014ad81a55c052a60694f014a581a51c052860793f0149d81e4dc052660892f00c9580649c052460086f0243580e19c010c60385f0242d80e15c090a60384f0242580e11c090860383f0241d81e0e80706e078360241980e0bc1105c0182b00c1381208c110440281f0240d82e0680702e0b816014098035bc01adc0cd6bf32b501b59c15acc00d63006b10031bc198d606c670063181717c0b8bc05c5d005b7f90dac036ce00b6300daf806d740d6b7af35900dab806d57c66a7dc35100da781ad2c0368fdb3430053780a9afa24ce00a6305d2ff3c974054b602a590352bc68954054a602a51e692780a92c0d48e02a43e591f8068ec0346e02a33004b78165af922d407967e30b300258c0f2bfc515edd8ae81e53f8a29c0594b02ca481650f822840594103c9f8064ec0326e05933014978164ac0f24e02923004378121ac070ce0086301c2f80e174090b60485901c2b80e154090a60485101c2781212c0708e0484301c1fb380f8030760183702419a780c80505e0482b2501500e09c2604c0282301c0f81206c0702e048130373f0039f401afc00d7d006b701b5a401ac400d6100e3e81b1e4038ea08c7106dbe80ade40d6ea02b7102d3e8169e40b4ea00a7102d2e8169680d4ac05a55045270169080d2fc0597d07cbe0025b8012d400966004b101a5780b2ba0894e00ca50065180b2840293e02c9d0524d8052640592e02c9681a1f8070fa0387c0243c80e1d40d0e40487102438022138110841283a04c1b00e0740903203815024088239e401ce200d7e006be8075d401ae408d6a00eb30031d8038ea08c6e0363501b198118c400c5e0062e836d34056920db45015a08169b40b4d408a6602d32806978034a405a4d02d248169140b4820097e004bd0025d8012e40896e02cb68065780b2bbba15c00cad006558032aa0195400ca90425380b29a1094c02ca50165240b2901994602ca28665100b2840594102ca000a4f80b27414936014990164b80b25a0185e00c2900e1340909203845024208620e81306c0381d0240c80e0540902200d6f036b581b59c01ac600c6f0063701b1ac0d8ce00c630063101717c0b8bc05c5d005b7822dac036ce00b6300daf81ad6c0d6b201b57035a9822d440369e01b4d035a5806d1c0368a06b430053780a9ac194ce00a630352f80a96c0d4ae02a530352780a92c0d48e02a430451f8068ec0346e02a33004b78165ac0b2d405967064b300258c0b2be0695e02cae83a5700b29e0694e02ca68164fc032760193702c9980a4bc0b25605927014918021bc090d6038670043180e17c090b6038570242980e13c09096038470242180e0fc1107c0183b00c1b8120cc110640282f0241584a0a80704e178260141180e07c0903603817024098071f0218e001b74045b20261f0310e00483801c1a0431e0038e801b7c04c3e0621c00707804830 18 262143 7 127 11 2047 21 2097151
def cc_41_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc59eb9efa4b3a81a2988fe5e08978025d819720a4d1f8f67e0ae67f865c4f36ca917d6b5f4017c815b47d31f74b6211929373e4a56f1b3c461170f1281bc1066101588052080029 0xd6f0235ac08d6700358c00c6f00f1ac03c6700318c03c5f00f16c03c5700f14c00b6f002db807b6b01eda807b67026d9800b63002d8805b5f016d7805b5d00ed3c03b4e012d3404b4c0029bc08a6b00699c00a6300697c08a5b00695c08a5300693c03a4b00e92401a4700e90c08a410068fc01a3d01e8ec08a390068dc01a3501e8cc07a310025bc0296b02659c0096302257c0295b02255c0295300e53c0b94d00a52c0394700e5140294301e4fc0793d00a4ec0293901e4dc0b93500a4cc029310224bc0192b00649c029230021bc0586b01e19c0086301616c0885a0161640785701e158058530161440384f00e12c0384700e10c0783701e0d80783501e0bc0782e0060ac0182701608c0882200a07c0581b01e05c028130035bc08d6b84959c00d630031bc00c6e01f1ae1146a03f19e1046600318c00c6201717c05c5e01717400b6f83cdac01b67002d8c01b5f022d6c01b57022d4c01b4f006d3408b4b834d2401b47006d1407b436b4d0400a6f00a9ae0526700298c08a5f00a96e0325700a94c07a4f48493402a4b00a9240ba4780891402a4300a9060023f0068ec01a3700a8cc0096f0165ac0796700258c0595b03a5680595901e55dc515601654c0595101e51dc51467bc5140793f6784f80193b0064dc059336344c80292f0164ac0792700a48c0086f0121ac0386700218c0385f01216c0385701214c0384f00e1340484b7fc12804849012120038477f81180384500e110048430121040383f3440f80183b0060dc048332a40c80282f0120ac5502a00e09c2002600a08c0381f01206c0381701204c08e790039c400d7e0035f401d750035c806d6a00759800c760071d408c6e01b1a806c6602318800c5e0031740db4d00ad240db4500ad0400a7a0029d808a6e0169b405a6501698805a4d01692405a450169040097e0025f40097c0025e8009760165d5f21740025c80c9660165940195e006568019560065481094e0165341094c016528059490165201994601651419944016508059410165000293e0164e81493600a4c80592e0164b40185e0061480384d012124038450121041b83a0260d80381d016068048190120600581600e0540381401204406c5a00715800b6e032da80cb66002d8801b5e006d6801b56006d4801b4e006d2801b46006d080da3d00a8e40da3500a8c40596a0325980695e0165480593d0064e4019350064c40184e0061080383d0120e4038350120c41282a05e09800e7e0039c801d6d01b5a801d6600759400c7e0231e80cc760031c801c6e0071b401c5e01b17408b4d00ad240db4500ad0405a7a0329d806a6e0169b405a6501698805a4d00692405a450169040097e0165e80c9760025c8069660165940195e0065680195600654808946016515fb14400a4f80593a7a84d8029320164b80592d0061780185200e1340484900e1140484104a0e81783600e0740581a012064048180160580381500e050048110071d1f817c7b8531ed13c0064c00383c0120c00381400e0900986c00e13005d6e0035b400c6e0031b400c5e00314800b6d01ad9400b4d002d1407a697e0985f72497b49040296900a5840095d02e5540b94d02e5140786e01e1880984e00e1340384c00e115f60420260b8a802202e068098160175b800d6d01f1a40cc61006db401b6500a9a402a610029740ba5501e5b80596d0025780095201e5180594506e4f8059320164a80b92600e1b80386d06e0f8048320120a80b82600e0740481a0160580481502605000d6f0175b800d6d0031bc07c6b0231a406c6703318c08c6100317c00c5b00315c00c53006dbc07b6b006d9df9363002d7c00b5b002d5c00b53006d3c06b4b006d1c0cb4302e9bc02a6b01e99c02a6300297c00a5d00296c00a5703695400a5303293c02a4b01a91c02a430368fc01a3b0068dc02a330165bdf516e0165b40095f0025780095b00255c009530025480594701e518059450164fdec13e0064ec019370164cc0593200a4bc0592b0164a8059270524980292300e1bc0986e0121ac0386701218df406200217c0085b00215c0085300e13c0484b00e11c0484300e0fc0983e0060ec018370120cca603200a0bc0482b1500a8038270260980282300e07c0381d01206c0581a00e05c0581600e0540381401204c00d6900358401c6e0071b401c6503318806c5a00715801b6e006db401b6c006d9405b6201ad6806b56002d3800b4d0368f40da350164e4059310061380184206e0a8098260035bc05d6e0035b400c6f0031b400c6b0031a406c6701b19400c6300318400c5f00317400c5b00315c06c5500314c01b6f006db40cb6b042da401b67006d940cb63032d8400b5f002d6df2359002d5c00b53002d4401b4f01ad2c01b47032d0c0ca6f0329b402a6b00a9a40ca6703699402a6300a98400a5f00297400a5b00295c0da5500294c0ca4f00a92c06a4700a90c0da3f0068ec01a3700a8cc0096f0025b40596b0165a400967002594009630025840095f00256c0595900255c009530025440594f00252c0594701650c0593f0064ec019370164cc0292f0164ac0592700a48c0386f00e1b40486b0121a40386700e194048630121840085f00216c0085700214c0384f01212c0384701210c0383f0260f80183b0060dc048332940c80282f0120ac5302a00e09c0982600a08c0381f01206c0381701204c00c6e00318806c5a00715800b6e032da80cb66002d8801b5e006d6801b56006d4801b4e01ad340ba3d00a8e40ba3500a8c40596a01e5980695e0165480594d0065140593d0064e4019350064c40184e0061080383d0120e4038350120c40b82a02e09800d6f0035b806d6b02b5a806d6701b59800d6300358800c6f01b1ac06c6700318c05c5f01717805c5d002dbc0cb6b006d9c00b63006d7c01b5d01ad6c06b59006d5c01b5501ad4df0351006d3c06b4b006d1c06b430029bc02a6b02e99c00a6301a97c0ba5d00a96c02a5901a95c06a5500a94c02a5101a93c02a4b01a91c02a4302e8fc01a3b0068dc02a330025bc0596b0165a80596701e5980096301657c0695e0165740594f01a5380594b01652405943016508059410164fc0193b0064dc0593300a4bc0592b01649c029230021bc0486b00e19c0086300e17c0385d01216c0485900e15c0385501214c0485100e13c0484b00e11c0484300e0fc1783e0060ec018370120cca403200a0bc0482b02e0a80382702e0980282300e07c0481b00e05c0481300e0b005d6e0035b408c6902318401b6e7b8d8806b4a006d1801a6e7b498800a5e00294806a4a00691801a3e0168f40095d0365540d92d0364940986e06e1880183e0060c80982e00e0b40382c00e0941a82206e068098160035bc08d6b01b59c00d630031bc01c6b00719c00c6300717c01c5b01b16801c5700715801c53002dbc00b6e06adac10b6a06ad9c1ab66002d8c00b62006d7c01b5e01ad6c06b5a006d5c01b56006d4c01b52006d3c01b4e016d3400a6f00a9ac0da6700298c08a5f00a96c06a5700a94c01a4f00692c01a4700690c0da3f0368f402a3b00a8e40da370368d402a3300a8c40096f0165ac0596a01659dec16600258c0595f0225780195b01655c059530165480194f00652c0194900651c019430165040193f0064f40193b0064e4019370064d4059330164c40292f0164ac0592700a48c0086f0121ac0386700218c0385f01216c0385701214c0184f0061380184b00611c018430061080383f06a0f80383d00e0f00483b0120e40383700e0d40483306a0c8048310120c00282f0120ac1b82a00e09c1d02600a08c0381f01206c0381701204c02b4c00ad200db4400ad0002a480369100483800e0d002b6a036d9802b4d006d1400a6e0429a810a6600298802a5e00a96806a5600a94801a4e03693401a3e00a8e801a360068c80596a0525980593900a4c40292d0164a40292500a4840184e006124018420121041384000a0e80283600e0b41382a0120a4048280360980382500e090048210035bc0cd6b01b59c00d630031bc14c6b00719c00c6300717c06c5b00715dea453002dbc00b6e036dac14b6a036d9c0db66002d8c00b6200ad7c02b5e00ad6c02b5a01ad5c06b5600ad4c02b52036d3c0db4e006d2c01b4a006d1c01b46036d0de93420029bc02a6b00a9a802a6703699800a6300a97c02a5b00a96802a5701a95802a5300a93c0da4e00692c01a4700a90c02a4200a8fc05a3e00a8f40096f0165ac0596a01659c1496600258c0595f00a56c0595701654c0594f00652c0194701650c0293f00a4f40593b0164e40293700a4d40293300a4c40292f00a4ac0592900a49c0292300a4840086f0121ac0386700218c0385f01216c0385701214c0384f0361380184b00611c0484304e1080383f00e0f40483b0360e8048390120e0038370360d80383500e0d0048330120c40282f00a0ac0282a00a09c0282600a08c0381f01206c0381701204c00d6f0335ac06d6700358c00c6f7f11ac01c6700318c01c5f01b16c01c577e914c00b6f00adac0db67002d8c0db5f00ad6c06b5700ad4c0db4f006d2c01b4700ad0c00a6f0169ac05a6a01699df326600298c05a5f03a97805a5d01695c05a5501694c05a5201693c01a4b00691c05a4300a8fc05a3b0168dc02a330025bc0096e0165ac0596a01659df116600258c0096201655def1560165540594f7ac5380194b00652801947006518059430165080293f00a4f80593b0164e8059377a04d80293300a4c80592f0164b80592d0021bc0486b00e19c0086300e17c0485b00e15c0485300e13ccf04e00612c0184701210ca204200a0fc0483b1440e8038370680d80283300e0bc0482b00e09c0482300e07c0381d01206c0581a0120640481800e05c0581600e0540381401204c048110035bc00d6d0035ac00d6701b59400d6300319c00c6601b19400c5f00317805c5b01716800c5700315800c5300314800b6f002dade5369002d9c00b63002d8401b5f01ad6c01b57032d4c01b4f006d340cb4b032d2401b47006d140cb43042d0400a6f0029ac00a6700298c0ca5f00a96c06a5700a94c0ca4f03693402a4b00a9240ca4703291402a4300a905cc23f0068ec01a3700a8cc0096f0025b40096b00259c0796500258c0795f01656c0095701654c0794f01e5340094b00252400947002514009430025040793f0064ec019370164cc0292f0164ac0792700a48c0086f0021ac0086700218c0385f01216c0385701214c0384f00e1340484b0121240384700e114048430121040383f0260f80183b0060dc048332840c80282f0120ac5002a00e09c0982600a08c0381f01206c0381701204c00d6e00358806c6a00719801c5d03316801c5600715406b6a01ad9801b5d01ad6801b56006d5401b54002d3800b4d01e4f4079350061380184213c0a8098260039f800e7a0339e5e56780039d800e720039c400e700235e400d710175b805d6d0031f800c7d0071d400c720071b401c6900719401c6101b16801c56002dd801b75032db819b6d066db006b6a02ada406b6801ad980cb6501ad900cb62042d8410b60022d7806b5a01ad5808b52002d3800b4d0529b402a6903299402a610368f402a390368d402a310025e8009760225b80896d022578059590225480595101e4f40593901e4d40593100e1b40486900e194048610061380184200e0f40483900e0d4048311380a8098260039f80ce7a01b9d800e720175b805d6d0031f800c720071b406c6a0071a406c6800719801c6500719006c5a00715800b7e032de80cb76002dc801b6e006db401b6c006d7805b5a006d5801b52006d3806b4d02e9b402a6901a99402a6102e8f402a3902e8d402a310325e80797601a5b80796d0225b00695e016564069520165440794d0065140793d0064e4019350064c40386d0121a4038650121840184e0061080383d0120e4038350120c40b82a02e09800c7c0431d00cb5c002d3000c7c0031c000c60002df010b68002d800387c0121c000b6000e1b010d6e0035b406c6d0071a401c6500718400b6e002db401b69002d9400b62002d8400b60002d7801b59002d4800b5101ad2801b460369b402a6903699402a61002975d325501e5b401969006594019610261b80386d00e1b00486900e195e0062012184048600060f8018321340a809826 18 262143 7 127 11 2047 22 4194303
def cc_41_16 : Nat → List (Nat × Nat) := unpackCursorV4 0xb678ad901b189ab0abab026ab81aaa0aaa01a922e6d6f8c7de1ea67f50dc8e963dcd684e56e652077480010d2643205049040e0903013f038cfd92f6909d41187dc5d880cf500067 0x5e7e0039f61f57d0235e40ad750235c401c7d0071e401c750071c40bb7e036df411b7c01ede80bb7901ede007b7602edd407b7402edc80db71036dc000b6e002da800b66002d8811b5e032d680cb56036d4801b4e00ad340ba7e00a9f40da7c00a9e402a7500a9c802a7100a9c000a6d0029a800a6600a9940da6403697802a5200692801a4900691802a410068d801a350025f80097d0025b805969002588009610365680b9560065380194202e4f80793d01e4f00593901e4d40d9320164c40593000a4a8059290524a00292600a4840987e00e1f40387c0121e40387502e1c8048710121c00184e0061080983e00e0f40383c0120e4038350360c8048310120c00282a00a0980381d00e054059380035b800d6a00359800d620031a800c6601f15807c55006d761d359006d540cb51032d261934102e97402a5902e95402a5100a92402a41002574059590025540095101e5340794500e17404859012154048510121340484507a0f8048320120a80b82600e074008150031a800c6600717a18452002db800b6a002d9800b6204ad780cb5a032d5812b52006d3807b4d00692402a4102e8f402a3902e8d402a3101e534019450024f4019390024d4009310061380484d07a130018450061080383e00e0f40383c0060e4018350060c8018310060c00482a02e0980381d0020540cd7c04b5c018b7c01ede007b74032dc00793c0164c00387c01e4d007b4401e4d0009508655f012d700071f21847085cdf007b7801edd012b700164e00793400e1f000d6f0175b800d6d01f1be1c46d01f1ac07c6901f19c07c6501f18c12c6100317c00c5b00315c00c53006dbc01b6d01edac07b69006d9c01b6501ed8e1b361002d7c00b5b002d5c00b53006d3e1a34b006d1e1634301e9bc0ba6d00a9ac02a6901e99c07a6500a98c02a6100297c00a5d00296c00a5702e95400a5302e93c02a4b02e91c02a4302e8fc01a3b0068dc02a330025bc0096e0025b40095f0025780095b016564009530025480095101e53c0594b7d05280794701e5180594301e4fc0793e0064ec019370164cd9013200a4bc0592b02e4a80792701e4980292300e1bc0386e00e1b40386c00217c0085b00215c0085301213c0484b01211c048430120fc1e83e0060ec018370120cc0483200a0bc0482b0120a80482702e0980282300e07c0381d00206c00817002054008130035bc05d6e0035b66f46f9b51b407c6b8451a407c6702b1966b4639a918400c5f00316c00c5700314c01b6f006db407b6b6ccda401b67006d9664363948d8400b5f002d6c00b57002d4c01b4f93cd2c01b478e0d0c0ba6f8d49b402a6b00a9a407a6748c99402a6300a98400a5f00297400a5b00295e3125500294e2924f00a92e2024700a90e1e23f0068ec01a3700a8cc0096f0025b80096d00257c0095e00256c0595900254c009520025440794f01652df314a01e51dc614601650c0793f67c4f80193b0064dc0593363c4c80292f0164ad6312a01e49cd712600a48c0386f0261b80386d00e1b00486b0121a40386700e19404863854188048610121800085f00216c0085700214c0384f01212c0384701210c0383f0260f80183b0060dc048332b00c80282f0120ac5802a00e09c0982600a08c0381f00e0740481b00e05c0381501204c00d6e0035a800d6600358806c6900318400c5d00316400c5500314401b5d022d6401b55022d440da5d00a9640da5500a9440095d016564009550025440694a01a5180893e0224c80985e00e1740385c0121640385504a148048510121400883e0220c81282a02609806e7e0039f400d7e0035f400d6e01b5a400d6200358406c7e0231f61347c0031b800c6a00319800c6201717805c5d006df406b79006dd408b71006d7401b55006d3408b49006d1408b410369f402a7901a9d402a7102293402a4905291402a410025f40597901a5d40597101a5680595901a5580595101a518069450224f80893201a1f80387d00e1f00487900e1d4068720121c40487000e1340884a012124048480221180384500e110048410220f80883204a0a8098260035bc00d6b00359c00d6300319c00c6601f19407c5f02317807c5d002dbc00b6b002d9c00b63006d7c08b5b006d5c08b53006d3c01b4d01ed2c08b49006d1c01b4501ed0c07b410029bc00a6b00299c00a6302297c02a5b02295c02a5301e93c07a4d00a92c02a4901e91c0ba4500a90c02a410228fc01a3b0068dc02a330025bc0096b00259c0096300257c0595b0225680795701e5580595301e51c0794601e5140793f01e4f80193b0064dc059330224c80292f0164ac0792700a48c0086f0021ac0086700218c0385f01216c0385701214c0384f00e1340484b01e128048490121200384701e1180384500e110048430121040383f0220f80183b0060dc048330220c80282f0120ac0b82a00e09c0982600a08c0381f01206c0381701204c00d6f01f5b800d6d0031bc00c6d0171ac05c6900319c00c6500318c00c6100317c00c5b02316400c5700314c00c51006dbc01b6d03edac10b69006d9c01b6503ed8c0fb61002d7c00b5b002d5c00b53006d3c08b4b006d1c08b4303e9bc0da6d00a9ac02a6903e99c0da6500a98c02a6100297c00a5b00295c00a5302293c02a4b03291c02a438048fc01a3b0068dc02a330025bc0096d0025ac0096901e59c0696500258c0096100257c0095d00256c0095701e5540095300253c0594b032528079470325180594301e4fc0f93e0064ec019370164cd8e13200a4bc0592b01e49c0292300e1bc0386d0121ac0486900e19c0386501218c0486100217c0085b00215c0085300e13c0484b00e11c0484300e0fc0983e0060ec018370120ccab03200a0bc0482b15c0a8038270260980282300e07c0481b00e05c048130239e400e710035f800d7a0035d800d720175b805d6d0031f800c7d0071d400c720231a801c6600717408c5a0071660e45800715801c5500715001c51002dd801b75022db806b6a01ad9808b6201ed7808b5d01ed7008b5a042d6410b58022d5819b55066d5007b52022d4407b50002d3800b4d02297402a5905295402a510368f402a390368d402a310225a805969022598059610225580c9550065380194201e4f40593901e4d40593100e1740885a012164048580221580385500e150048510061380184200e0f40483900e0d4048310620a8098260235a400d610031b800c6d02319400c6200716801c56002d9801b65022d7808b52002d3407b4a002d1800b45002d1002a3900a8c40793d01e4d40884e0221081882a02609800d6f0235ac08d6700358c00c6f0071ae0e46a00719c01c6600318c01c5f00717801c5b00715c01c5302314800b6f002db808b6b042da808b67022d9800b63002d8801b5f006d7801b5b006d6801b57006d5805b53016d4801b4f006d3807b4d0029bc02a6b81899c00a6302297c02a5b02295c02a5300693c01a4b00692401a4700690c02a410228fc0da3d00a8ec02a390228dc08a3500a8cc02a310025bc0596b01e59c0096300657c0595b01e55c0595300653c0794d00652c019470065140194301e4fc0693d0064ec019390064dc019350064cc0193100a4bc0592b01e49c029230021bc0486b00e19c0086300e17c0485b00e15c0485300613c0184e00612c0184700610c0184200e0fc0883e00e0f40383c0120ec0483900e0dc038350120cc088320120c40483000a0bc0482b0620a8038270980980282300e07c0481b00e05c048130035b800d6a00359800d6201b17405c5901b15405c51006d760c359006d560735100297402a5900295400a510368f802a320025b40796501a5740595901a554059510165240594102e4f80d93200a4b40792500e1740485900e154048510260f81d83200a0a80282601a5720845800715008b6c01ad9007b5c81cd620a35401ed4002a580369500d94001e4f0059300121600385407610007b4401210005b5c0071f208470022df00db78022dd20737000a9000da3c00a8c00797c0165c00383c0120c00982400b9f800e7d01b5f408d7901b5d408d710371f80bc7d82d1f00bc7a01f1e407c780371d80bc750371d00bc7201f1c407c700031b800c6a00319800c6201717805c5d006df40db79006dd609371006d3606349006d140bb410029f800a7d0029b802a6900298800a6100a9680ca5600a93402a4a00a92402a4802e91802a4503691002a410368f802a3202e5f80797d01e5f00597901e5d40d9720165c4059700025b4079650325680595902e5580595102e5180b94502e4f80d93200a4b40792500e1f40487900e1d40487100e1340b84a012124048480261180384500e110048410260f81d83200a0b40282a00a0980382502609002b6a032d9806b5e00ad4800a6e0329a80ca6600298802a5e00a96802a5600a94808a4e00692801a4602290802a3e00a8e802a3600a8c80695a01a5580894e0225080292d0164a40292500a4840884e0221080283a00a0d80382d0120a40382501208400e7e0339e806e760039c802d6e00b5b400c7e0231e80cc760031c806c6e0231b60446c01717805c5d006db406b69006d9408b61006d7401b55006d3408b49006d1408b4100a9e80ca7601a9b802a6d01a97802a5900a94802a5100a93402a4900a91402a4100a5b40596901a5940596101a5680595901a5580595101a518069450224f80893200e1b40486900e1940486100e1340884a012124048480221180384500e110048410220f80883200a0a8028260035bc00d6e02f5ac0bd6a02f59c0dd6600358c00d620031bc08c6b05319c00c6300b17c02c5d01716c05c5900b15c02c5500b14c02c51002dbc14b6b006d9c00b63006d7c01b5d02ed6c0db59006d5c01b5502ed4c0bb51006d3c08b4b006d1c08b430029bc02a6b00a9a802a6703699800a6300a97c07a5e00a97402a4f02293802a4b00a91c02a4300a90802a3f0368f801a3b0068dc02a3300a8c80096f0165ac0796700258c0295f00a5740295b00a5640795701a5540295300a5440294f01652c0794701650c0793f0064ec019370164cc0292f00a4b40292b00a49c0792500a48c0086f0121ac0386700218c0385f00e1740485b02e168048590121600385702e1580385500e150048530121440384f01212c0384701210c0383f0360f80183b0060dc0483304e0c80282f00a0ac0282a00a09c0282600a08c0381f01206c0381701204c0fb7c036de011b74036dc002a780369d00383c0120c000d7e0235ea015760035c805d6e0175b401c5d00716401c5500714400b7e036de811b76002dc808b6e01ada806b66022d8807b5e022d7407b5c022d680db59036d6008b56036d5411b5401ed4808b5101ed4001b4e00ad3402a7a0369d808a6e00a98802a5d00a96802a5900a96008a5600a9540da5400a94401a4a00692401a4600a90401a360068d40896a0165a4089660165840895602e5540194e0065080793d0164e4079350164c40592900a4840385d022168048590121600885600e154038540121440184e0061080d83e00e0f40383c0120e4038350360c8048310120c00282a00a09800d6f0235ac08d6700358c00c6f0031b807c6b01f1a807c6703f19800c6300318805c5f01717805c5d002dbc08b6b006d9c00b63006d7c08b5b006d5c08b53006d3c01b4d01ed2c08b49006d1c01b4501ed0c07b410029bc02a6b02e99c00a6302297c02a5b02295c02a5301e93c07a4d00a92c02a4901e91c0ba4500a90c02a410228fc01a3b0068dc02a330025bc0596b01e59c0096301656c0895a0165640795701e558059530165440794701e5180794501e4fc0793e0064ec019370164cc0893200a4bc0592b01e49c029230021bc0486b01219c0086301217c0485b00e15c0485300e11c0384600e114038440120fc0883e0060ec018370120cc0483200a0bc0482b0120a80482702e0980282300e07c0481b01205c04813 18 262143 7 127 11 2047 22 4194303
def cc_41_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xb34059016c7036007b0005721e5fb52b8893453adddcf0ee6827104a9bdd4d0093a64901a2a3d13048901410715960ac003db11e410de286d0436801ac10c02c0baa000b 0x23e37c0164e0009340261f01287001e4d008d708f11c008b78022dc0079340121c0038140235c23a470002dc007a780229c005a3c0121c005e7e0039f64e57e01b5f64c57c0235e406d7592d5c808d710235c001c7e0071f401c7c0071e401c759211c801c719111c001c5d03316801c560071564337e908df64137c01ede808b7901ede007b768fcdd407b748f4dc808b71022dc000b6e002da800b66002d8801b5e006d7401b4e032d363627d00a9e52427500a9c400a6d8c89940da3d00a8e40da3500a8c40097e0025f40096e0165a4009620025840c95a0325580194e0065080793d8ec4e8059390164e23913601e4d4079340164c56412a3844980987e00e1f40387c0121e4038758581c8048710121c00184e0061080383d0120e4038350120c45e02a0260980381d00e05408b6c01ada008b6401ad8002a380368d00386c0121800db6c022da00bb64022d800da3c00a8c00593801e4d00386c01218000d6f0035b800d6b0035a800d6700359800d6300358800c6f0031ac00c6700318c0bc5f01b1740bc5b0231640bc5701b1540bc5302314400b6f002dac00b67002d8c01b5f006d740bb5b02ed6401b57006d540bb53036d4401b4f8dcd2c01b478d8d0c00a6f0029ac00a6a00299c00a6600298c02a5701e95802a5500a93c0da4e00a92c02a4700a90c02a4200a8fc0da3e0068ec01a3700a8cc02a320025bc0096b00259c0096300257c0095d00a56c0295900255c0095500254c0095101e53c0594b01e51c0594301e4fc0193b0064dc0593300a4bc0292d0024ac0292701e494029230021bc0086b00219c0086300e17c0985e00e1740385c01216c0485900e15c0385501214c0b8520121440485000e13c0484b00e11c0484300e0fc0983e0060ec018370120cc1383200a0bc0282b00a0a80282700a0980282300e07c0481b00e05c0481300b9c00ca3c00a8c00793c0164c0de124026090dd12402609002e708ccdb007b6400a8e00da340164e00793436c4900982400b5bc02d6e0175ac05d6900b59c02d6300b58802d6100b5800dc6f0371ac0dc6703718c0bc5f01f16c07c5702f14c01b6f036dac01b67036d8c01b5f01ed6c01b5702ed4c01b4f8d0d2c01b478c8d0c00a6f0029b800a6d00a97c0ba5e00a96c02a5900a95c02a5300a94802a5100a93c02a4b00a92802a4703691802a4300a8fc0da3e0068ec01a3700a8cc02a3201e5bc0b96e0165ac0596900a59c059630365880596100257c0095e0025740794f01652c0d94a01e51c0b94601650c0793f02e4f80193b0064dc059330364c80292f00a4b40292b00a4a80292700a498079253604900292300e1bc0486b00e19c0486300e17c0985e01216c0385701214c0b85200e13c0484b00e11c0484300e0fc0983e0060ec018370120cc1d83200a0bc0282d00a0ac0282a00a09c0282600e0940982400a08c0381f00e0740481b00e05c0381501204c00d6e0035a800d6600358802c5d00b16406c5500b14401b5d8c0d6401b558acd4400a6d00a99402a5d00a96402a5500a94402a4900a9040da3e00a8c80095d016564009550025440b93e0364c80292a00a4980385d012164038550121440983e05a0c80282a00a09806a5c00e170048508b116001c54022db006b64022d722b3588b8d5008b5000a9000da3c00a8c00595801e5500383c0120c007b440120c002b5c0071f22c470022df007b7801edd22b3700369f002a700365000793c0164c00387c0121c0168400179f800e7d01b5f408d7901b5d408d7102f1f80dc7d8bd1f007c7a0231e407c7801f1d80bc7501f1d00bc720231c408c700031b800c6a00319800c6200b17802c5d006df40bb79006dd62d371006d362a349006d140db4102e9f802a7d0369f002a7900a9d402a7200a9c402a700029b402a6500a96802a5903295802a5103291802a450368f802a320025f80097d0025b805969002588009610325680b95601e5340d94a0165240594802e5180794501e5100594102e4f80d93200a4a8029260261f80387d00e1f00487900e1d40b8720121c40487000e1340484900e114048410260f81683200a0a80282600e074038150031b800c6a00319800c6201f17802c5a00b15802c52006d3628349006d16223410029b400a6a00299802a6503297802a5900a94802a5100a93402a4900a91402a410025b80096201a568069560025340694a01652400946002514009440025040b93e0364c80292a00a4980384d012124038450121040983e05a0c80282a00a0980381d00e0540484800e11001c6c8911822636c01ada006b64888d8008b5c01ad500383c0120c006b4401e4d002b540024d001c7c8911c22337c01ede007b74888dc00da640164e00793400e1f0048700179f800e7d02f5f806d7d01b5f007d7a02f5e407d7801f5d806d7501b5d00bd720335c6275700035b800d6a00359800d6201b1f408c7901b1d408c7100b17802c5d006df40bb79006dd625371006d740cb59006d562135100a9f402a7900a9d402a710029b400a6a00299802a650369900ca5e00a9740ca4e00a92402a4200a9040097e0025f40096e0165a4009620025840795d01a568059590165600695601e554079540165440694a01a5180b93e0364c80292a00a4980987e00e1f40387c0121e40387502e1c8048710121c00385d012164038550121440983e05a0c80282a00a0980381d00e05406b6c036da011b6401ad8011b5c01ad5002a6803699002a5000e0f004830 17 131071 7 127 11 2047 22 4194303
def cc_41_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc82d490d480d401d302cf08cb08c50cc500c206bf06ad2471f76e866c0540583c083c0033122e892d822c8228092800278126821a981805158504a204800009 0x982c04e0825f6780039c001c6c01f18246450022db006b5896cd425e26c00a9800796c0065800386c0121800983c9540c25c35c002d10128300231b25b464968d7006b4c0164e0009340261301284002ed7002b4c00a9200da440261301384000e0f00483000716002c5000ad3002a500368f002a3001e5300194000e130048400260f01383000358007b5004e97002a500065402185c00a90003a3c00a8c0029400364f0029300031a800c6600717a45452002db800b6a002d9800b6204ad7a5635a954d5812b52006d3807b4d00692402a4104e8f402a3904e8d402a3101e534019450024f4019390024d4009310061380484d07a1300383e00e0f40383c0120aa54026012074008150035bc00d6b00359c00d630031bc00c6b0031a800c6700319800c6300717c01c5e00716c01c5700714e44452002dbc00b6e002dac00b6a002d9c00b66002d8c00b6298cd7c08b5e980d6c06b5a974d5c06b56964d4c08b52006d3c01b4e01ed3400a6f0029ac00a6700298e2d25f00a96e2525700a94c01a4f00692c01a4900691c01a4300a9065823f0368f402a3b00a8e6572370368d402a3300a8c40096f0025ac0096700258c0795f01656c0795701654c0194f01e5340194b00651c0194500250c0093f0024f40193b0064e4009370024d4009330024c40292f0164ac0792700a48c0086f0021ac0086700218c0385f01216c0385701214c0184f0061380184b00611c018430061080383f0260f80383d00e0f00483b0120e40383700e0d40483394c0c8048310120c00282f0120ac6302a00e09c0982600a08c0381f01206c0381701204c06d7c01ede007b7401e4f00987c04a1c006d7c016560009540261f0188700179f800e7d0335f806d7d01b5f008d7901b5d6515720235c408d700071f401c790071d401c710031a800c6600717801c5d0071540cc52940df808b7d022df007b7a01ade406b7801edd808b7501edd00cb7201adc406b70002db800b6a002d9800b62006d5801b55006d380cb4d8dc9f402a7949c9d402a710029b6342650328f402a390368d402a310025f80097d0025b8059690025880096101a568069560065380194201a4f80793d01e4f00593901e4d4069320164c4059305984a8e41260261f80387d00e1f00487900e1d61a0720121c4048700061380184200e0f40483900e0d4048311880a80982600e074038150235f001c7c9291c007b7801edd0079340261f21907000717801c5d00715406c52002da800b6601ad5a4d355006d3806b4d00a8e402a3101e4f407935006138018421840a80982601b5f001c7c9251c007b7801edd001b5401e4d00987c04a1c006b4401e4d001b5401ed124a57c9255c001c7c01ede007b7401ed10079340261f21807002613007b4401e4d24745d01b16806c5691915400b6a002d9801b5e006d7406b4d01ed2807b4601ad1406b4400a8e402a3101e4f63c13a8e84d80793501e4d00984e9141086002a02609808d7c002570009500261f2170700075b001d600071b006c6001ed9000d6e0035a800d6600358801c5d00716406c5500714401b5d006d6401b55006d4400a6d8cc9940da5d00a9640da5500a9440095d016564009550025440193e0064c96512a38c4980385d012164038550121440183e0060c85f02a02609806d7c0075c001c7c01b1c23e37c9009f002a7000e1f004870 16 65535 7 127 11 2047 22 4194303
def cc_41_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xa6e0e9b019d532387a8a479f1ef6e9bdb7066d809b3066ca05a0a45a1c52ff14aa2901533cc70b9f32ce308a53133ec470b0fe3c3f800e63035090275c048a010040302000180000 0x16d300893c0164c005b4c0075b40cd6a00759801d650031f800c7a0031d800c720071b801c6d0071780cc5d036d3402b49036d1402b410029f800a7d0169d400a720169a80ca6600697801a5201693405a4a01692405a489f891805a4503e91005a410168e8e82360025d8059750225b80596a01a598059620065780195a006558019520225380594d0225300594a016524059489f45180594503e510059420165040594000a4f80593a9d44d8029320024b80092d0061780185200e1340484900e1140484106e0e80983600e0b40382500e0740481900e054048110035bc00d6b0035a800d6700359800d630031bc00c6e0031ac00c6a00319c00c6600318c00c6201717c05c5e01717400b6f002dac00b67002d8c01b5f022d6c01b57022d4c01b4f006d3408b4b022d2401b47006d1408b43022d0400a6f0029ac00a6700298c08a5f00a96c08a5700a94c08a4f02293402a4b00a92408a4703691402a4300a90408a3f0068ec01a3700a8cc0096f0025ac0096700258c0095f01656c0595a01656405957022558059530165440094f0025340094b00252800949002520059470225180594500250c009410164fc0893e0064ec019370164cc0593200a4bc0592b01649c029230021bc0086b00219c0086300e17c0485b00e15c0485300e13c0384d01212c0884a0121240484800e11c0884600e1140384401210c0484100e0fc0883e0060ec018370120cc0883200a0bc0482b04a0a8038270260980282300e07c0481b00e05c048130031b800c6201b16801c56002db800b6a002d9800b62006d7805b5a006d5801b52006d3806b4d0368f402a390368d402a310164f4059390164d4059310061380184200e0f40483900e0d40483106e0a8098260035bc00d6e0035ac00d6a00359c00d6600358c00d620031bc00c6b0031a800c6700319800c6301717c05c5e01717400b6f002dac00b67002d8c01b5f006d7406b5b01ad6401b57006d5406b539e8d4401b4f01ad2c01b4701ad0c00a6f0029ac00a6700298c06a5f03697402a5b00a96406a5701a95402a5300a94406a4f00a92c06a4700a90c0da3f0068ec01a3700a8cc0096f0025ac0096700258c0595f0165740095b00256400957002554009530025440594f01652c0594900251c059430165040593f0064ec019370164cc0292f0164ac0592700a48c0086f0021ac0086700218c0385f00e1740485b0121640385700e154048530121440384f01212c0384701210c0383f0260f80183b0060dc048332dc0c80282f0120ac6702a00e09c0982600a08c0381f01206c0381701204c00d6f0035ac00d6700358c00c6f0031ac00c6a00319c00c6600318c01c5f00716c01c5700714c00b6f002db800b6b002da800b67002d9800b63002d880fb5f022d780fb5b01ad680fb5701ad580fb53022d4801b4f006d3805b4d0029bc00a6b00299c00a6303697c02a5b03695c02a5300693c01a4b00691c01a430368fc0da3d00a8ec02a390368dc0da3500a8cc02a310025bc0096b00259c0096301657c0595b01655c0595300253c0194b0065240194700650c059410024fc0093d0024ec009390064dc019350024cc0093100a4bc0592b01649c029230021bc0086b00219c0086300e17c0485b00e15c0485300613c0184e00612c0184700610c0184200e0fc0383d0120ec0483900e0dc038350120cc0483100a0bc0482b06e0a8038270260980282300e07c0481b00e05c04813006d627435001ad3008b48022d1006b400120a003824022d3276348036d1008b400165200b94402291000c6e00318a7445a00715800b6a002d9802b4d006d1400a6e0029a800a6600298808a5e01a96806a5602294801a4e03693401a3e00a8e801a360068c80593900a4c40292d0164a40292500a4840184e0061080283a00a0d80382d0120a40382501208400d6f0035ac00d6700358c00c6f0031ac00c6700318c01c5f9dd16c01c579d514c00b6f002db800b6b002da800b67002d9800b63002d880db5f022d780db5b01ad680db5701ad580db53022d480db4f036d3801b4b006d2801b47006d180db439ccd0800a6f0029ac00a6a00299c00a6600298c02a5f00a96c02a5700a94c02a4f00692c01a4700a90c02a3f0168f802a3d0025bc0096d0025ac009670165940096301657c0595b01655c0595301653c0194b00651c0594300a4fc0293d0024ec009390024dc009350024cc0093100a4bc0292b0164a40092700a48c029210021bc0086b00219c0086300e17c0485b00e15c0485300e13c0984e00612c0184701210c1384200e0fc0383d0120ec0483900e0dc038350120cc0483100a0bc0282b00a0a80282700a0980282300e07c0481b00e05c048130035bc00d6b00359c00d630031bc00c6b00319c00c6300717e7f45b00715e7c453002dbc00b6b002d9c00b63036d7c02b5b036d5c02b53036d3c01b4b006d1c02b430029bc00a6e0029b400a6701699400a6300298805a5f01696c05a5a01695dc925601694c05a4f68093801a4b00691c05a4301690802a3f0168ec05a3a0168dce523600a8cc009670025980596501657e7b15e01656c0595a01655e7915601654c0595201653e7814e00652c0194a00651c0194601650c0594200a4fc0293e0164ec0593a0164de7213600a4cc029320024bc0092e0024b40086f0021ac0086700218c0385f01216c0385701214c0384f0261380184b00611c048432d81080283f0120ec6603a00e0dc0983600a0cc0382f00e0b40482b00e09c0382501208c0381f00e0740481b0120640381700e0540481301204401c7c9851c001b7c006de001b74022dc00593801e4d00987c8741c005e7e0039f407d7e0335f408d7c0035b800d6a00359800d6201f1e807c7901f1e007c7601b1d406c740331c400c6a00319807c5601f15401b7d01ede401b759a4dc401b5d9c0d6401b55032d440cb49938d040ba7d00a9e407a7500a9c400a6d02e9940ba5d00a9640ba5500a94402a4900a9040097e0025f40096e0165a4009620025840095e0025740095c01656400955002548009510025400794d0025280694601e5140794401e4f99313202e4a80792601e1f80387d0261f00487900e1d4078720121c61c07000e1740485900e154048510260f8b503202e0a80982600e0740381501b16801c56002db800b6a002d9800b62006d7806b5a006d5801b52006d3806b4d0368f402a390368d402a3101e4f40593901e4d4059310061380184200e0f40483900e0d4048311940a8098260035bc00d6e0035ac00d6a00359c00d6600358c00d620031bc00c6b0031a800c6700319800c6301b15c06c5601b15400b6f002dac00b67002d8c01b5f006d7406b5b9b8d6401b57006d5406b5301ad4401b4f01ad2c06b49006d1c06b43930d0400a6f0029ac00a6700298c06a5f01a97402a5b00a96406a5703695402a5300a94406a4f00a92c02a4901a91c02a4300a9061f23f0068ec01a3700a8cc0096f0025ac0096700258c0095f0025740595b01656400957002554009530025440694f01e5340094b01a51c0694501650c0793f0064ec019370164cc0292f0164ac0792700a48c0086f0021ac0086700218c0385f00e1740485b0121640385700e154048530121440384f01212c0384701210c0383f0260f80183b0060dc048332d00c80282f0120ac6402a00e09c0982600a08c0381f01206c0381701204c01c7c9691c001b7c006de001b7401adc19214001e4f0059300261f0128702cc10005e7e0039f40cd7d01f5e807d7901f5e007d7601f5d407d740035a800d6601f1f80cc7d01b1f000c6e0031a800c6600318807c5e01f17401b7d01ede401b759a0dc65135992cd4401b4d9b0d2401b458f4d040ba7d00a9e407a7500a9c400a6d02e99402a5900a9440ba4d00a9240ba4500a9040097e0025f40096e0165a4009620025840795d0325680795601e554079540025340c94a01652405948002518009450025100094101e4f99113202e4a80792601e1f80387d0261f00487900e1d4078720121c41287000e1340484900e114048410260f8b203202e0a80982600e074038150035bc00d6b0035a800d6700359800d630031bc00c6e0031ac00c6a00319c00c6600318c00c6201f17c07c5e01f17400b6f002dac00b67002d8c01b5f022d6c08b59006d5c08b53022d4401b4f006d3408b4b022d2401b47006d1408b43022d0400a6f0029ac00a6700298c08a5f00a96c02a5902295c02a5300a94408a4f02293402a4b00a92408a4703691402a4300a90408a3f0068ec01a3700a8cc0096f0025ac0096700258c0795f01e5740595b02256807957022558079557205500095300253c0094d01652c0894a0165240094700251800945002510009430025040793f0224f80193b0064dc059330224c80292f0164ac0792700a48c0086f0021ac0086700218c0385f01216c0385701214c0384f00e1340484b0121240384700e114048430121040383f0220f80183b0060dc048330220c80282f0120ac1282a00e09c0982600a08c0381f01206c0381701204e614680071924a450006db008b68006d9001b6099cd7006b5400e0f0048309251825a45800715008b6c032d9001b5c01ad6001b54006d40079640025500794c0024c00383c0120c26757c0235c001c7c0071e006c740071c00194801e5100987c04a1c00484800e11007c780071d001b7c01e5300093c0024c02087c07a1300383c0179f800e7d9a55f407d7901f5d6685710071f407c7a0071e407c780071d801c750071d000c6a00319801c5e92114801b7e006df401b7c002db800b6a002d9800b62998d780cb5a032d5a3d352006d3807b4d02e9f402a7901e9d402a710029b40ba6500692402a4102e8f402a3902e8d402a310025f80097d0025b805969002588009617e4568079560065380794d01e530019450025080093e0024f40093c0064e4009350024c8009310024c00b92a01e4980787e00e1f40987c0121e40387501e1c80487186c1c00184e0061080983e00e0f40383c0120e4038359940c8048310120c00b82a0260980381d00e0564746000717007c50988da008b6001ad500485800e1500983c04a0c25c354002d10079449891b006c64984d7008b4c02613256040 18 262143 7 127 11 2047 22 4194303
def cc_41_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e6ef1392a20ccc06f6798eae5badaf38b529765b94c35058582307085e74ebc2197702ab3f552d74a22712a34a285844712799ecd875988d02bfa44bd847e728cc61128e01839c13b98004e 0xd6f0235b800d6d0031bc00c6d00b1ac02c6900319c00c6500318c00c6100317c00c5b02316400c5700314c00c51006dbc01b6d052dac10b69006d9c01b65052d8c14b61002d7c00b5b002d5c00b53006d3c08b4b006d1c08b430029bc00a6d0029ac00a6900a99c02a6500298c00a6100297c00a5d00296c00a5700a95400a5300293c02a4b00a92802a4703291802a4300a8fc14a3e0068ec01a3700a8cc02a320525bc0796d0365ac0596905259c0796503658c0596100257c0095b00255c0095302253c0c94b03251c0894369c4fc0193b0064dc0d93300a4bc0292b00a49c0292300e1bc0986e00e1b40386c0121ac0486900e19c0386501218c148620121840486000217c0085b00215c0085300e13c0484b00e11c0484300e0fc0983e0060ec018370120cc1683200a0bc0282b00a0a80282700a0980282300e07c0481b00e05c048130239e400e710035f800d7a0035d800d7200b5b802d6d0031f800c7d0071d400c720231a801c6600717408c5a0071669c45800715801c5500715001c51002dd801b75022db806b6a01ad9808b62022d7808b5d022d7008b5a042d6410b58022d5819b55066d5008b52022d4408b50002d3800b4d00a9a802a6902299802a6102295802a5500693801a4200a8f402a3900a8d402a310225740595903e5540595102e4f40593902e4d40593100e1740485900e154048510061380184200e0f40483900e0d40483100a0a8028260235a400d610031b800c6d02319400c6200716801c56002d9801b65022d7808b52002d3408b4a002d1800b45002d1002a3d00a8d4059390164c4048390120c40282a00a09800d6f0235ac08d6700358c00c6f0071ae9c46a00719c01c6600318c01c5f00717801c5b00715c01c5302314800b6f002db808b6b042da808b67022d9800b63002d8801b5f006d7801b5b006d6801b57006d5802b5300ad4801b4f006d3808b4d0029bc02a6b00a99c00a6300697c02a5b00a95c02a5300693c02a4d00692c01a4700691401a4300a8fc02a3d0068ec01a390068dc01a350068cc01a310025bc0d96b8a859c0096302257c0895b02255c0895300653c0194b0065240194700650c0d9410224fc0793d0224ec059390224dc079350224cc0593100a4bc0292b00a49c029230021bc0486b00e19c0086300e17c0485b00e15c0485300613c0184e00612c0184900611c01843006108048412e81000383f00e0f40483b0120e40383700e0d4048330120c40282f00a0ac0282a00a09c0282600a08c0381f01206c0381701204c00d6f0235ac0fd6700358c00c6f0031b807c6b0371a807c6701f19800c6300318802c5f00b17805c5b01716802c5700b15802c5300b14800b6f03edac01b67002d8c01b5f022d6c01b57022d4c01b4f006d3407b4b01ed2401b47006d1407b43036d0400a6f00a9ac02a6700298c02a5f00a96c02a5700a94c02a4f00a93402a4b00a92402a4700a91402a4300a90402a3f0068ec01a3700a8cc0096f0165ac0d96a01e59c0796600258c0795f01e5780595b00a55c059530225480794f01e5380794d01e4fc0793e0064ec019370164cc0d93200a4bc0292b00a4a80292700a498029230021bc0486b00e19c0086300e17c0485b00e15c0485300e13c0384d01212c0484900e11c0384501210c0484100e0fc0d83e0060ec018370120cc1d83200a0bc0282b00a0a80282700a0980282300e07c0481b0120640381701204c048110035bc08d6ba8159c00d630031bc00c6e0231ae9f46a05319e9e46600318c00c6200b17c02c5e00b17400b6fa74dac01b67002d8c01b5f022d6c01b57022d4c01b4f006d3408b4ba6cd2401b47006d1408b43a0cd0400a6f00a9ac02a6700298c02a5b00a96802a5900a95e8b25600a94c02a5100a91e8b24600a91402a3fa048f801a3b0068dc02a3300a8c80096f0365ae2916700258c0895f03656dcd15702254c0894f4845340d94b0165240d947a6851408943016505a513f0064ec019370364cc0292f00a4ac0292700a48c0086f0121ac0386700218c0385f01216c0385701214c0384f00e1340484b0121240384700e114048430121040383f3540f80183b0060dc048332e40c80282f00a0ac0282a00a09c0282600a08c0381f01206c0381701204c00d6f0035b400d6b00359c06d6500358c00c6700319806c6500317c00c5e00b16c02c5a00315c00c5600314c00c52002dbc00b6ba5cda400b67002d8c00b61006d7c06b5b006d5c0cb53006d3c01b4d032d2c0cb49006d1c01b45032d0c10b410029bc00a6d0029ac00a6700a99400a6300a97c02a5b00295c02a5300a93c02a4d00292c00a4900291c00a4500290c00a4100a8fc01a3b0068dc02a330025bc0096b00259c0096303257c0695b01a55c0c95303253c0794d03252c0594903251c0794503250c059416904fc0193b0064dc0d93300a4bc0292b00a49c029230021bc0086b00219c0086300e17c0485b00e15c0485300e13c0384d01212c0484900e11c0384501210c0484100e0fc0983e0060ec018370120cc1683200a0bc0282b00a0a80282700a0980282300e07c0481b00e05c048130035b800d6201b1a801c660071740cc5a00715801c5501ada806b66006d7406b5a006d5801b55006d5000b4e002d3402a3d00a8d40184e0061080282a00a09800e7e0039e80ce79a5d9e000e760039c800e710039c008d790035c402d6e00b5b400c7e0031f401c750031c801c6d0071a401c6500718406c5a00715800b76006dd40cb6e066db419b6c01ada80ab6901ada006b66032d9406b64032d8810b61042d8008b5e01ad6806b56022d4800b4e002d3400a7a0029d808a6e00a9b408a5e00a96402a5200a94402a3d00a8e402a3500a8c40f96d0165a40c9650165840b93d0164e40b9350164c40386d0121a4038650121840184e0061080383d0120e4038350120c40282a00a09800e7e0339e806e760039c802d6e00b5b400c7e0031c801c6d01b1a801c6901b1a001c6600719401c6401b16801c56002df80cb7a032dd800b72006db801b6d006db001b5e00ad6801b56006d4801b4e01ad3402a7a0329d806a6e00a9b408a6c01a97802a5900a94802a5100a93401a4500a8f401a390068d401a310365b40696901a5940d96102e4f40593902e4d40593100e1b40486900e194048610061380184200e0f40483900e0d40483100a0a8028260031f010c74032d7000b4c0031f000c7000318000b7c042da000b6000e1f0048700435b800d6d01b1b401c6900719401c61002db800b6d006da400b65002d8800b61002d8000b5e006d6400b52002d4406b4a006d1802a6d0069a401a650069840796d0165a4079650165840986e00e1b40386c0121a40386505a188048610121800183e0060c80282a00a0980db5c016d300d94801e5100483800e0d005b4c03693001a4001e4f00d9300035bc08d6b01b59c00d630031bc00c6e0071ac01c6700318c00c6200717c01c5b01b16801c5700715801c53002dbc00b6ea50dac10b6aa4cd9e92366002d8c00b62006d7c01b5e00ad6c02b5a006d5c01b56006d4c01b52006d3c01b4e01ad3400a6f00a9ac02a6a00a99e8d26600298c02a5f02297802a5b00695c02a5300a94801a4f00a93401a4b00691c01a4500690c02a3f00a8f401a3b0068e401a370068d401a330068c40096f0365ae2116700258c0895f01a56c0695702254c0194f00652c0194700650e9113f01e4f40d93b0164e69013701e4d40d9330164c40292f00a4ac0292700a48c0086f0121ac0386700218c0385f01216c0385701214c0184f0061380184b00611c018430061080383f00e0f40483b0120e40383700e0d4048330120c40282f00a0ac0282a00a09c0282600a08c0381f01206c0381701204c00e7e0339e806e760039c802d6e00b5b401c6d0071a401c6500718401c5d01b16801c5600715401c54002df808b7a032dd800b7201adb808b6d046db001b5e006d7401b4e01ad3402a7a0329d806a6e00a9b406a5e00a96402a5200a94402a3d00a8e401a3500a8c68a16d0165a4069650165840893d0164e40b9350164c40386d0121a4038650121840184e0061080383d0120e4038350120c40282a00a09802d6e0035b40cc6e0231a40dc6202318401b6e036d8800b5e002d4806b4a006d180da6e03698800a5e00294802a4a00691801a3e01a8f40095d0365540792d01e4940183e0060c80382d00e09400d6f00b5b800d6d0031bc00c6e0331ac08c6900319c00c6300318800c6100318000c5f00317800c5b03316400c5700314c00c5200314406b6f032db80cb6b022da400b67032d8c0db62022d8400b5f002d6c00b57002d4c02b4f00ad3802b4d0069bc0da6b00699c0da6300297c00a5b00295c00a5300693c06a4b03292401a4703290e8d2410068fc06a3b0068dc0ca330365bc0d96b03659c0d96300257c0095d00256c009570365540095303253c0d94d01a52c069470325140c9430324fc0693b01a4dc0c9330364bc0192b00649c0d92300e1bc0486b00e19c0486300217c0085b00215c0085300e13c0384d01212c0384700e1140484300e0fc0483b00e0dc0483300e0bc0982e0060ac0182701208c1382200e07c0481b00e05c048130035bc06d6b01b59c00d630031bc06c6b01b19c00c6300b17c02c5e00b17400b6f022dac08b6a022d9c0cb66002d8c02b5f002d7800b5d002d7002b4f00ad3802b4d0029bc08a6b00699c00a6300697c06a5b01a96401a5701a94c08a5100693c06a4b00691c06a430068fc08a3b0068dc08a330025bc0c96b03259c0096301a57c0695b01a55c0695301a53c0694b01a51c069430224fc0893b0224dc089330224bc0192b00649c089230021bc0486b00e19c0086300e17c0485b00e15c0485300e13c0484b00e11c0484300e0fc0483b00e0dc0483300e0bc0882e0060ac0182701208c0882200e07c0481b00e05c0481300715007b6c016da00db6401ed800593801e4d00486800e19000d6f0035b807d6b01f5a807d6703759800d6300358800c6f0331ac06c6700318c02c5f00b17405c5b01716402c5700b15402c5300b14400b6f03edac01b67002d8c01b5f006d7407b5b036d6401b57006d5407b5301ed4401b4f01ad2c01b47a28d0c00a6f00a9ac02a6a00a99c0da6600298c02a5f00a97402a5b00a96402a5700a95402a5300a94402a4f00a92c02a4700a90c02a3f0068ec01a3700a8cc0096f0025b80596b01e59c009630025880695701a5580695500a53c0594b01a5280694701a5180594301e4fc0793e0064ec019370164cc0d93200a4bc0292b00a4a80292700a498029230021bc0486b00e19c0086300e17c0385d01216c0785a0121640485800e15c0785600e1540385401214c0485100e13c0484b00e11c0484300e0fc0d83e0060ec018370120cc1d83200a0bc0282b00a0a80282700a0980282300e07c0381d01206c0381700e054048130035bc00d6e0335ae9856a01b59c0ad6600358c00d620031bc0cc6b01b19c00c6300b17c02c5e00b17400b6fa58dac01b67002d8c01b5f006d7406b5ba10d6401b57006d5695353a3cd4401b4f01ad2c01b47a38d0c00a6f00a9ac02a6a00a99e8c26600298c02a5fa2c97802a5d00a93e8b24e00a92c02a4900a90c02a4200a90402a3f0068ec01a3700a8cc0096f0365ae2016700258c0d95fa245740695b016564069574685540d9530165460314f01a52c0694703650da213f0064ec019370364cc0292f00a4ac0292700a48c0086f0121ac0386700218c0385f00e1740485b0121640385700e154048530121440384f01212c0384701210c0383f3500f80183b0060dc048332e00c80282f00a0ac0282a00a09c0282600a08c0381f01206c0381701204c00e7e0039f408e750039c800d760235d400d6e0035b401c790031c401c5d00716401c5500714400b7e002de800b76002dc808b6e01ada806b66022d8808b5e022d7408b5c022d680db59032d6008b56046d540cb54022d4808b51022d4001b4e00ad3400a7a0029d808a6e00a98808a5e00a97408a5c00a96402a5500a94802a5100a94001a4a00692401a4600a90401a360068d40895d0165640b9550165440f93d0164e40f9350164c41492900a4840385d012164038550121440184e0061080983e00e0f40383c0120e4038350460c8048310120c00282a00a09808e7e0039f400d7e0035f400d6e0235a400d6200358401c7d0071e401c750071c40ab7e046df411b7c01ade80ab7901ade006b7602add406b7402adc80db71036dc000b6e002da800b66002d8808b5e01ad6806b56022d4801b4e00ad340aa7e00a9f40da7c00a9e402a7500a9c802a7100a9c000a6a00299808a5e00a94801a4a00692401a4600a90401a360068d40b97d0165e40a9750165c40f93d0164e40f9350164c41492900a4840987e00e1f40387c0121e40387502a1c8048710121c00184e0061080983e00e0f40383c0120e4038350460c8048310120c00282a00a09800d6f0035ac00d6700358c00c6f0031ac00c6700318c01c5f00716c01c5700714c00b67002d980db65036d7c08b5e036d6c06b5a036d5c06b56036d4c08b52006d3c01b4e036d3400a6f0029ac00a6700298c02a5f00a96c02a5700a94c00a4f00692c01a4700690c02a370368d802a350025bc0096b00259c0096303657c0d95b03655c0d95300653c0194b00651c019430364fc0793d0364ec059390364dc079350364cc0593100a4bc0292b00a49c029230021bc0086b00219c0086300e17c0485b00e15c0485300613c0184e00612c0184700610c0184200e0fc0383d0120ec0483900e0dc038350120cc0483100a0bc0282b00a0a80282700a0980282300e07c0481b00e05c048130035bc06d6b01b59c00d630031bc01c6b00719c00c6300717c01c5b00715c01c53002dbc00b6e01adac06b6a01ad9c0ab66002d8c00b6201ad5c06b5601ad5401b4f006d3806b4d0029bc02a6b00a9a802a6703299800a6300a97c06a5e00a96c01a5700a94c02a5200693c01a4b00691c01a4300a8dc06a3600a8d40096f0325ac0c96700258c0695f01a56c0695701a54c0194f00652c0194700650c0693f01a4f40693b0164e40693701e4d4069330164c40292f00a4ac0292700a48c0086f0121ac0386700218c0385f01216c0385701214c0184f0061380184b00611c018430061080383f00e0f40483b0120e40383700e0d4048330120c40282f00a0ac0282a00a09c0282600a08c0381f01206c0381701204c00d6f0235ac08d6700358c00c6f0071ac01c6700318c01c5f00716c01c5700714c00b6f002db808b6b022da808b67052d9800b63002d8808b5f022d7808b5d006d3c01b4e022d3400a6f00a9ac02a6700298c01a5f00a96c02a5700a94c01a4f00692c01a4700690c02a370228d802a350025bc0d96b03659c0096302257c0895b02255c0895300653c0194b00651c019430224fc0793d0224ec059390224dc079350224cc0593100a4bc0292b00a49c029230021bc0486b00e19c0086300e17c0485b00e15c0485300613c0184e00612c0184700610c0184200e0fc0383d0120ec0483900e0dc038350120cc0483100a0bc0282b00a0a80282700a0980282300e07c0481b00e05c048130035bc02d6e0035b40dc6f0371ac08c6903719c0dc6302318400c5f00316c00c5700314c01b6f006db801b6d002dac01b67006d9401b63036d8800b5f002d6c00b57002d4c01b4f006d2c01b47006d0c00a6f0029b800a6d0029b000a6b00699c01a6500298c00a6200297c00a5e00297400a5b00295c0da5500294c00a5203693c0da4b0329280da470329180da430068fc01a3e00a8f40d96f0365ac0596903659c0d9630165840095f0025740095b00255c0d95500254c0d94f03652c0d94703650c0193f0064ec019370064cc0d92f0364b40d92b03649c0d92503648c0386f0121ac0386701218c0085f00216c0085700214c0384f01212c0384701210c0183f0060f80183b0060dc018330060c80382f0260b80382d00e0b00482b00e09c0382501208c0d82200e07c0481b00e05c048130035bc08d6b02359c00d630031bc08c6b0231a808c6705319800c6300b17c02c5e00b17400b6f006dac01b67002d8c01b5f006d6c01b57006d4c01b4f006d3401b4b022d2801b47006d1801b45006d0c00a6f0369ac0da6700298c08a5f02297408a5b01a96808a5701a9580da5500694c01a4f00693408a4b01a92801a4700691801a4500691001a430068fc01a3e00a8f40096f0365ac0d96700258c0895f02256c0895702254c0894f02252c0594902251c089430165040193f0064ec019370064cc0d92f0364ac0d92703648c0086f0121ac0386700218c0385f01216c0385701214c0384f01212c0384701210c0183f0060f80183b0060dc018330060c80382f0360b80482b00e09c048230360880381f01206c0381701204c00d6fa1d5ae8656700358c00c6f0071ac01c6700318c01c5f00716c01c5700714c00b6f002db80db6ba14da811b67046d9800b63002d8811b5f046d780db5ba10d6811b57046d580db53a0cd4801b4f006d3802b4d0029bc02a6b00a9a802a67a0899800a6300a97e8125e00a96c02a5700a94c02a5200692c01a4a00692401a4700691801a4300a90401a370068d801a350025bc0d96b87859c0096380057c0d95b72c55c0d95300653c0194b00651c019430364fd1413d0364ec059390364dc119350364cc0593100a4bc0292b59c4a40292700a48c029210021bc0486b00e19c0086300e17c0485b00e15c0485300613c0184e00612c0184700610c0184200e0fc1183e00e0f40383c0120ec0483900e0dc038350120cc118320120c40483000a0bc0282b00a0a80282700a0980282300e07c0481b00e05c048130035e800d760075b801d6d0075940cd620031f800c7a0031d800c7200719801c650071780cc5d032d3402b49036d1402b410029f800a7d0169d400a720169a806a6600697801a5201a93805a4d03293005a4901691405a4201690405a400168e8ea2360025d8059750225b80596a01a598059620065780195a0065580195201a5380594d01a5300594a0165240594802251805945022510059420165040594000a4f80593a9dc4d8029320024b80092d0061780185200e1340484900e1140484106e0e80983600e0b40382500e0740481900e05404811 19 524287 7 127 11 2047 22 4194303
def cc_41_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xad41d5826ac015600a4ccd1a1a880b351e9a804c22661012b8a95c049a2a4c0325819280c9206480323028813440021e050b086eedb6a19af0c9d7531ba14888657e0065 0x6d500ab44026092bf57caf95c001c7c036de00db74ab8d900ab440368d009824af117406c5a01b15abb455002db400b6a002d9ab2365006d7801b5d01ad340db4a036d1806b4501ad1002a3d00a8eaa923600a8d4059390164c4048390120c40282a00a09808d7c00b5a000d6000297000a5002609001d6c00758001c6c01b1800db640035b800d6a00359800d6200717401c5901b15401c51006d7401b59006d5401b5100297402a5900295400a510068f801a3201e5740595901e5540595100e1740485900e154048510060f80183200a0a80282601b5f001d700071f006c70ad0df2b617c0165c00387c0121c2b437c002db002b6400a8e000a340164e00b9340120e00383402609002e70023582b2460002df008b68022d800cb4c00a8e2a8234026090098240260900982400e17002c5000b582ac0240235b802d6900b58802d6100b582b045e023166af45202314401b5e006d66ae352006d440cb4a006d1aad26e00a9a402a6200a98400a5e00297402a4a03291801a3e0068c80796d01e5940292d3c04940986eaac1880183e0060c80282d00a0a80282600e0940982400b58000a500235c2a9470002dc008a780229c000a6caa099002a3c00b9f800e7db0d5f806d7db055f008d7901b5d6c05720235c408d700071f801c7d0071f001c790071d6bd4720071c6ba4700071740cc5a00715801c55ae4dfab837dadcdf00db7a022de408b78036ddab5375036dd2b3372022dc408b70002db800b6d002db000b6a002d9ab1365aa8d9000b62006d7801b5d006d380cb4d0029f800a7d0029b802a6900298800a6100a9680ca5600693801a4200a8f402a3a00a8e402a38a9c8d802a350368d002a31a905f4059794905d4059710025b63216502e4f40593902e4d40593100a4b4ee12500e1f40487900e1d4048710061380184200e0f40483900e0d40483100a0b40282a00a0980382502609007b7c01ade008b7401adc00593801e4d007b7c022de00db7401edc00793c0164c000d6f0035b400d6b0035a400d6700359400d6300358407c6f01b1b407c6b0231a407c6701b19407c6301f18400c5f00316c00c5700314c01b6f006db407b6b036da401b67006d9407b6301ed8400b5f002d6c00b57002d4c01b4fa94d2c01b47a90d0c00a6f0029b402a6b00a9a400a6700299400a6300298400a5f00296c00a5700294c02a4f00a92c02a4700a90c02a3f0068ec01a3700a8cc0796701e5980796500257c0095b002568009570025580095301e53c0794e01652c0794701650c0d94201e4fc0793e0064ec019370164cc0d9320024bc0292b00a4a80292700a4980292300e1bc0386d0121ac0486900e19c0386501218c0486100217c0085b00215c0085300e13c0484b00e11c0484300e0fc0983e0060ec018370120cc1d83200a0bc0282b00a0a80282700a0980282300e07c0481b0120640381701204c048110035bc02d6e0035b6e146fb7d1b40dc6ba7d1a40dc6702b196dd463b7118400c5f00316c00c5700314c01b6f006db40db6ba14da401b67006d96d7363b1cd8400b5f002d6c00b57002d4c01b4fb10d2c01b47a98d0c00a6f0029b800a6d00297c00a5e00296c02a5900294c00a5200294402a4f00a92c02a4a00a91e8c24600a90c02a3fa088f801a3b0068dc02a3300a8c80d96fa8c5b40d96b0165a40d96748c5940d9630165840095f0025740095b00255e3115500254e0514f03652dd114703650da813f0064ec019370364cc0292f00a4b40292b00a49ceb12500a48c0386f00e1b40486b0121a40386700e194048630121840085f00216c0085700214c0384f01212c0384701210c0383f0260f80183b0060dc048332ec0c80282f00a0b40282b00a0a80282700a098038250260900282300e07c0481b00e05c048130035b800d6a00359800d6201b1a400c6100317400c5900315400c51006d7408b59006d5408b5100297402a5900295400a5100a92806a460228f802a3201e5740595901e5540595100e1740485900e154048510220f80883200a0a80282601b9f800e7d0035f800d7d0035b806d6900358800d6101b1f808c7da851f000c6e0031a800c6600318802c5e00b17401b7d01ade401b75022dc401b5d006d5401b4d022d2401b45022d0400a7d00a9e402a7500a9c402a5a00a96406a5600a94406a4600a91408a3e00a8c80b97d0165e4069750165c40894d0165240f9450165040687e00e1f40387c0121e40387501a1c8048710121c00384d012124038450121040883e0220c80282a00a09800d6f0035ac00d6700358c00c6700319808c6502317c08c5e02317400b6f002dac00b67002d8c01b5f022d6c01b57022d4c01b4f006d3408b4b022d2401b47006d1408b43022d0400a6f0029ac00a6700298c00a5f00a96c02a5a00a95c08a5600a94c02a4702291802a4500a8fc08a3e0068ec01a3700a8cc02a320025bc0096b00259c0096302257c0895b02255c0895302253c0794d02252c0594902251c0794502250c059410224fc0193b0064dc0893300a4bc0292b00a49c029230021bc0086b00219c0086300e17c0485b00e15c0485300e13c0384d01212c0484900e11c0384501210c0484100e0fc0883e0060ec018370120cc0883200a0bc0282b00a0a80282700a0980282300e07c0481b00e05c04813 17 131071 7 127 11 2047 22 4194303
def cc_41_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xa303236566da01ac0a66c459b00648253f534e01d37014d80531054c0052f014803d2000478091c024700119034303507053f02c8676204147b06099541e08078000a14004240001 0x71f2cd470006df001b78006dd006b7000a9000da3c00a8c00383c0120c00982400b9f800e7d0335f40dd7a0235e408d780375d80cd750375d000d6a0035980cc7e0331f406c7c0031b800c6a00319800c620371780dc5d006df40db79006dd6da371b18d66c0351006d36de349006d16b33410029f800a7d0029b802a6900298800a6100a97402a5a03295802a5503695000a4d00a92802a4900a92000a4600291400a440029040da3e00a8c80d97d0365e40d9750365c40096d0365940d9590365440b94d0165240b9450165040292d0364940387d0121e4038750121c4048590121440384d04e128048490121200984600e114038440121040983e04e0c80282d00a0a80282600e094098240035bc00d6b0035a800d6700359800d630031bc00c6e0031ac00c6a00319c00c6600318c00c6202317c08c5e02317400b6f002dac00b67002d8c01b5f022d6c08b59006d5c08b53022d4401b4f006d3408b4b022d2401b47006d1408b43022d0400a6f0029ac00a6700298c02a5f00a97402a5b00a96802a5702295802a5500294c00a4f00293402a4b00a92802a4900291c00a4600291400a4400290c00a4100a8fc08a3e0068ec01a3700a8cc02a320025bc0096b00259c0096302257c0895b0365640895702254c0895102253c0794d02252c0594902251c0794502250c059410224fc0193b0064dc0893300a4bc0292b00a49c029230021bc0086b00219c0086300e17c0485b0121640385701214c0485100e13c0384d01212c0884a0121240484800e11c0884600e1140384401210c0484100e0fc0883e0060ec018370120cc0883200a0bc0282b00a0a80282700a0980282300e07c0481b00e05c04813b511a001c64afd14001b6c022da001b64006d82d935c01ad5013840af9182cd45800715008b6c032d9001b5c01ad6001b54006d400da640029500da4c0028c00485800e15013840026092d957c0235c001c7c0071e006c740071c001a480329100982400b9f800e7db6d5f40dd790375d6da5710071f40dc7a0071e40dc780071d801c750071d000c6a00319801c5eaf514801b7e006df401b7c002db800b6a002d9800b62b60d780cb5a032d5ab3352006d380db4d0029f800a7d0029b802a6900298800a6100a9680da5600693802a4d03693001a4500290800a3e0028f400a3c0068e400a350028c800a310028c00d97d0365e40d9750365c40096d036594019490365040b93d0164e40b9350164c40292d0364940387d0121e4038750121c40184e006124018420121041384000e0f40483900e0d40483100a0b40282a00a09803825026092bc4600071700dc50b54da008b6001ad50c3040b3cd5000b44b551b006c64b50d7008b4c308140c10403000c2d26780039c001c6c037182bb450022db006b58b38d400da6c006982d116c0365800386c012180bf040b3cd72cc134002d1004840022d72cc3542f810008c6cb3919000b7c00add2cd35c01ad3002a380028d00d938b2c4d0bd0500120e003834036d7005b4c0365200794407614001c5803714005b4c03693001a400365400793c0364c01d85000e130048400035bc00d6b00359c00d630031bc00c6b0031a800c6700319800c6300717c01c5e00716c01c5700714eba452002dbc00b6e002dac00b6a002d9c00b66002d8c00b62b58d7c08b5eb4cd6c06b5ab40d5c06b56b28d4c08b52006d3c01b4e036d3400a6f0029ac00a6700298c02a5f00a96c02a5700a94c01a4f00a93401a4b00691c01a4500290c00a3f0028f401a3b0068e400a370028d400a330028c40096f0025ac0096700258e0915f03656dd715703654c0194f00652c0194900651c01943036506c913f01e4f40d93b0164e6c813701e4d40d9330164c40292f00a4ac0292700a48c0086f0021ac0086700218c0385f01216c0385701214c0184f0061380184b0061240184700610c01842012104bc04000e0fc0383d0120ec0483900e0dc038350120cc0483100a0bc0282b00a0a80282700a0980282300e07c0481b00e05c0481301b5f00ab78022dd00ca3c02609006d7c00a96000a540121600385402609002e7e0039f40cd7e01b5f406d7c0235e406d75b195c808d710235c001c7d0071e401c750071c400c6a00319801c5e00717401c5503314ac537e022df408b7c02ade806b7901ade00db76022dd408b74032dc806b7101adc000b6e002da800b66002d8801b56006d5401b4e032d3400a7e0029f400a6e00a9a400a6200298402a5a01a95801a4e00690806a3e00a8f40ca3c00a8e402a3500a8c802a3100a8c2a517d0165e5271750165c40096d8d05940b93d0164e40b9350164c40292d3c44940387d0121e4038750121c40184e0061080383d0120e4038350120c40282d00a0a80282600e094098240235f001c7cafd1c00db78036dd2b03640368d00982400717801c5d00715406c52002da800b6601ad5ac2355006d3806b4d00a8f402a350164e405931006138018420120e40483100a0a80282601b5f001c7caf91c008b78036dd2af364006d500da3402609006b44 18 262143 8 255 11 2047 22 4194303
def cc_41_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b20a2a058a80227858941614a1765ddae566ac19aa816942da108608f949f152601438c50c053e0a4e821174645019138143a290b0741c20e6422afd477691c62c48d20ea700075 0x2a60bfc5b005a78bf89d00797c0261f01b8700071800cb6004e9b002a600361b003a6c00a9800d96c00a582ac1540235b800d6d0031b401c6900319400c6102316400c51002db401b69002d9400b61006d6400b51032d2801b4604e9b402a6904e99402a61002976ab255bf05b41b969bec5941b96100e1b80386d00e1b00183e0020c80482abe809800d6f0235b800d6d0031bc00c6d0071ac01c6900319c00c6500318c00c6100317c00c5b02316400c5700314c00c51002dbc00b6d006dac01b69002d9c00b65002d8c00b61002d7c00b5b006d6400b57002d4c00b51006d3c01b4b032d2801b47006d1800b43c209bc0da6d00a9ac02a69c1499c0da6500a98c02a6100297c00a5d00296c00a57aa895400a5302293c02a4b03291c02a430068fc01a3b0068dc01a33c105bc0796dc085ac05969c0059c07965bf458c0596100257c0095b00255c0095302253c0c94b03251c089430064fc0193b0064dc0193300a4bd6c12b50849c0292300e1bc0986e00e1b40386c0121ac0486900e19c0386501218ef90620121840486000217c0085b00215c0085300e13c0484b00e11c048430060fc0183e0060ec018370060cc0183200a0bc0482b1a40a8038270260980282300e07c0481b00e05c048130035bc06d6b01b59c00d630031bc06c6b01b19c00c6300715c01c5600715400b6f022dac08b6a022d9c0cb66002d8c01b5f006d7801b5d006d1c01b46002d1400b440029bc02a6b03299c00a6301a97c02a5b01a95c02a5301a93c02a4b01a91c02a430228fc02a3b0228dc02a330025bc0c96b03259c0096301a57c0695b01a55c0695301a53c0694b01a51c069430224fc0893b0224dc0893300a4bd6b12b50449c029230021bc0486b00e19c0086300e17c0485b00e15c0485300e13c0484b00e11c0484300e0fc0483b00e0dc0483300a0bc0482b04a0a80382705e0980282300e07c0481b00e05c048130031f2f5474002d3002b48002d1000b40002db000b7c00ade000b74002dc2f5368002d800da7c00a9c2a826400e1f00487000ad3005b4800ad1002b400364e007934012120038440075b408d6a00759801d650031faf647aad51d800c720071b802c6a00719801c6200717801c5a00715801c52002df808b7abd0dd800b72006db801b6d006d7808b5d00ad3802b4d00ad3002a7aa9c9d808a6e00a98801a5e00694808a4e00a93408a3e00a8f408a3c00a8e402a3200a8c402a30bcc534059494e0514059410224f40d939b984d4089310061780185200e1340484900e1140484100e0f40483900e0d40483100a0a8028260035bc08d6b05359c00d630031bc01c6b00719c00c6300717c01c5b00715c01c53002dbc00b6e036dac14b6a036d9c0db66002d8c00b62006d7c01b5e00ad6c02b5a006d5c01b56006d4c01b52006d3c01b4e006d2c01b4a006d1c01b46006d0c01b420029bc02a6b00a9a802a6703699800a6300a97c08a5e00a96c01a5700a94c02a5200693c01a4e00692c01a4700690c01a4200a8fc08a3e00a8f40096f0365ac0d96700258c0895f03656c0d95702254c0194f00652c0194700650c0d93f01e4f40d93b0164e40d93701e4d40d9330164c40292f00a4ac0292700a48c0086f0121ac0386700218c0385f01216c0385701214c0184f0061380184b00611c018430061080383f00e0f40483b0120e40383700e0d4048330120c40282f00a0ac0282a00a09c0282600a08c0381f01206c0381701204ef027c0169c00097c0025e0079740025c00096cbb85900387c0121c00481800e05000d6001b5f008d700071f00cc70002df000b7801edd000b70002db2ee36400ad3002b4801ed1002b4000a9200da440120e0038340075b408d6a00759801d650031f808c7abbd1d800c720071b801c6d00717808c5d022d3402b49036d1402b410169ea3b2760229b805a6200697801a5202293805a4d02293005a4501690805a4101690005a3a4dc8d80097e0165eaed1760025c80196e0065a8069660065880195e00656801956006548089460165140794400a4f80593abb04d8029320164b80592d0061780185200e1340484900e1140484104a0e8350360120a40482100e0740581a012064048180160580381500e050048110031f2e9474002d3005b48002d1000b40002db000b7c016de000b74002dc2e9368002d800797c0165c00387c0121c002b4c016d2002b4400ad0002a480369103402400ad3005b4800ad1002b400368f002a3001e530059400075b408d6a00759801d650031faea47a8fd1d800c720071b805c6a00719801c6200717801c5a00715801c52002df808b7aba0dd800b72006db801b6d006d7808b5d016d3805b4d016d32e724d00a9253824500a90408a3d00a8e6e623500a8c67e17a8e45d80896e0225880195e0065480894e0225340893e01e4f40793c0164e4089320164c4089305a84a9361260061780185200e1340484900e1140484100e0f40483900e0d40483104a0a833026012064048110035bc08d6b03f59c00d630031bc01c6b00719c00c6300717c01c5b00715c01c53002dbc00b6e01edac0fb6a01ed9c07b66002d8c00b62006d7c01b5e016d6c05b5a006d5c01b56006d4c01b52006d3c01b4e006d2c01b4a006d1c01b46006d0c01b420029bc02a6b02e99c00a6302297c02a5b02e95c02a5300693c01a4b00691c01a4301e8fc0ba3d00a8ec02a3901e8dc07a3500a8cc02a310025bc0596b03e5a80796701e5980096301e57c0795e01656c0195701654c0895200653c0194e00652c0194700650c0194201e4fc0793e01e4f40292f0164ac0b92a01e49c0792600a48c0086f0121ac0386700218c0385f01216c0385701214c0184f0061380184b00611c018430061080383f00e0f40483b0120e40383700e0d4048330120c40282f0120ac0b82a00e09c0b82600a08c0381f01206c0481900e05c0481301204400d6f0235af0d56700358c00c6f0071ac01c6700318c01c5f00717401c5bbdd16801c5700715801c55002dbc00b6e022daf0c36ac24d9ef8366002d8c00b62006d7c01b5e006d7401b4f006d3af734d0029bc02a6ba9899c00a6302297c02a5ba3895c02a5300693c01a4b00691c01a430228fe8323d00a8ec02a39bc88def123500a8cc02a310025be7c16b8e059c0096302257dfa15b76c55c0895300653c0194b00651c019430224fdad13dbac4ec05939b944dee41350224cc0593100a4bd6812b4d449c029230021bc0486b00e19c0086300e17c0485b00e15c0485300613c0184e00612c0184700610c0184200e0fc0383d0120ec0483900e0dc038350120cc0483100a0bc0482b1a00a8038270c80980282300e07c0481b00e05c048130071f2d4470006df001b78006dd008b70002db011b6400a8e00da3402609002e7e0039f40dd7e0335f408d7c0035b800d6a00359800d620371e80cc790371e00ac7601b1d406c740331c400c6a0031980ac5602b15401b7d036de401b75b6cdc401b5db88d6401b55032d440cb49b0cd0400a7e0029f400a6e00a9a400a6200298400a5e00297400a5c00a96400a5500294800a5100294002a4d00292806a4600a9140ca440368f802a320365f40d9790365d40d9710025b40d96502e5740595902e554059510325240d94100a4b40d92500e1f40487900e1d40487100e1740485900e15404851012124048410260f81383200a0b40282a00a0980382502609006c5a00715800b6e002da800b66002d8801b5e01ad6801b56006d4801b4e01ad3402a3d00a8e402a3500a8c40793d0164e4079350164c40184e0061080383d0120e4038350120c40282a00a09800d6f0035b800d6b0035a800d6700359800d6300358800c6f0031ac00c6a00319c00c6600318c06c5701b15806c55002dbc00b6b002d9c00b63006d7c01b5d01ad6ee0359006d5c01b5501ad4c06b51006d3c06b4b01ad2401b4701ad0ec13410029bc00a6b00299c00a6300297c00a5d00a96c02a5900295c00a5500294c00a5100a93c02a4d00292c02a4700a91402a4300a8fc01a3b0068dc02a330025bc0096b00259c0096301a57c0695d01a56c0595901a55c0795501a54c0595101a53c0694b01a5240694701a50c0d9416b04fc0193b0064dc0d93300a4bc0292b00a49c029230021bc0086b00219c0086300e17c0385d01216c0485900e15c0385501214c0485100e13c0484b0121240384701210c0484100e0fc0983e0060ec018370120ccc403200a0bc0282b00a0a80282700a0980282300e07c0481b00e05c04813 18 262143 7 127 11 2047 22 4194303
def cc_41_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xde9df6a20cc3cefa6db1f968bf8947d21a6f78bbdac6d5eb8d436f42fbcd273273ac988825618783b11b8c42880fe181e43064281802058100f0e032140c01020200702000380000 0xd6f0035b400d6b0035a400d6700359400d6300358400c6f0031b402c6b00b1a400c6700319400c6300318400c5f00316c00c5700314c01b6f006db40db6bc7cda401b67006d940db63036d8400b5f002d6c00b57002d4c01b4f01ad2c01b47c3cd0c02a6701a99802a6500297c00a5b00296800a5700295800a5300293c02a4b00a92802a4701a91802a4300a8fc0da3e0068ec01a3700a8cc02a320365bc0796d0365ac0596903659c0796503658c0596100257c0095b00255c0095303653c0694b01a51c0d9430364fc0193b0064dc0d93300a4bc0292b0364a40292700a48c0292100e1bc0986e00e1b40386c0121ac0486900e19c0386501218c0d8620121840486000217c0085b00215c0085300e13c0484b00e11c0484300e0fc0983e0060ec018370120cc1383200a0bc0282b00a0a80282700a0980282300e07c0481b00e05c04813002db800b6a002d9800b62016d7806b5a01ad5805b52006d3807b4d02e8f402a3902e8d402a310025a80096601e5340194501a4f4019390064d40193100a4b8029220061380184200e0f40483900e0d40483102e0a8098260035bc00d6d0035ac00d6900359c00d6500358c00d610031bc00c6d0171ac05c6900319c00c6500318c00c6100317c00c5b00315c00c53006dbc01b6d01edaf1d369006d9c01b6501ed8c07b61002d7c00b5b002d5c00b53006d3c06b4b006d1f0e34301e9bc07a6d00a9ac02a6901e99c0ba6500a98c02a6100297c00a5b00295c00a5302e93c02a4b01a91c02a4302e8fc01a3b0068dc02a3301a59c0696601a5940095f00256c0095a00255c0095600254c0094f01652c0694a01a51c0694601650c0793f01e4f80193b0064dc059336584c80292f00a4b80592b01e49c0292300a4880386f00e1b40486b0121a40386700e194048630121840085f00216c0085700214c0384f01212c0384701210c0383f0260f80183b0060dc0483331c0c80282f0120ac0b82a00e09c0982600a08c0381f01206c0381701204c00d6f02b5b800d6d0031bc00c6e0031b400c5f00317800c5b02b16400c5300314800c51006dbc01b6d01adac0ab69006d9c01b6502ad8f20361002d7c00b5b002d5c00b53006d3c06b4b006d1f0d34302a9bf1e26d00a9ac02a6901a99c0aa6500a98c02a6100297c00a5b00295c00a53a8093c02a4b01a91c02a43a188fc01a3b0068dc02a3302a5bf1c16d01a5ac0596901a59c0a96502a58c0596100257c0095b00255c0095384853c0694b01a51dc31436d04fc0193b0064dd9413300a4bd7512b54049c0292300e1bc0986e00e1b40386c0121ac0486900e19c0386501218c0a8620121840486000217c0085b00215c0085300e13c0484b00e11c0484300e0fc0983e0060ec018370120ccc503200a0bc0482b1bc0a8038270260980282300e07c0481b00e05c048130035bc00d6e0035b401c6f0071ac08c6a00719c01c6600718c01c5f00717401c5b02316801c5700715801c5500714c08b6f022db408b6b01ada808b6701ad9819b65006d8c01b5f006d7408b5b01ad6801b57006d5801b55006d5001b53002d3c00b4e002d3408a6f00a9ac08a6700a98c08a5f00a96c08a5700a94c01a4f00692c01a4700690c10a3f00a8ec19a3700a8cc0896f0225ac0896702258c0895f02256c0895702254c0194f00652c0194700650c1093f0664ec199370424cc0292f5d04ad4f12700a48c0386f0121ac0386701218c0385f01216c0385701214c0184f0061380184b00611c018430061080383f0120ec038370120cc0282f0120ac1882a00e09c0982600a08c0381f01206c0381701204c00d6f0035ac00d6a00359c00d6600358c00c6f0031b800c6b0031a800c6700319800c6300318808c5f02317808c5d002dbc00b6b002d9c00b63002d7c01b5b022d6801b59006d5c01b56006d4c01b51002d3c00b4d002d2c00b4a002d2400b48006d1c01b46006d1400b43002d0400a6f0029ac00a6700298c08a5f00a96c08a5700a94c08a4f02293402a4b00a92408a4703691402a4300a90401a3f0068ec01a370068cc0096f0025ac0096700258c0895f02256c0895702254c0894f01e5340894b0165240894701e514089430165040193f0064ec019370064cc0292f5cc4ad4d12700a48c0086f0021ac0086700218c0385f01216c0385701214c0384f00e1340484b02212804849012120038470221180384500e110048430121040183f0060f80183b0060dc018330060c80282f0120ac1282a00e09c0982600a08c0381f01206c0381701204c00d6f0035b800d6b0035a801d690075a000d6700359800d6300358800d610031bc00c6b0031a806c6900319c00c6600318c00c6101b17c06c5e01b17400b6f002dac00b67002d8c01b5f006d7400b5b002d6400b57002d5400b53002d4401b4f006d2c01b49002d1c01b43006d0400a6f0029ac00a6700298c06a5f03697402a5b00a96406a5701a95402a5300a94406a4f00a92c06a4700a90c01a3f0068ec01a370068cc0096f0025ac0096700258c0695f01e5740695b0165640695701a554069530165440694f01a52c0694701a50c0193f0064ec019370064cc0292f5c84ad4b12700a48c0086f0021ac0086700218c0385f00e1740485b0121640385700e154048530121440384f01212c0384701210c0183f0060f80183b0060dc018330060c80282f0120ac6e02a00e09c0982600a08c0381f01206c0381701204c00d6f0035ac00d6700358c00c6f0031ac00c6700318c01c5f00716c01c5700714c00b6f002db800b6b002da800b67002d9800b63002d880db5f022d780db5b01ad680db5701ad580db53022d4800b4f002d3801b4b006d2800b47002d1800b43002d0800a6f0029ac00a6a00299c00a6600298c02a5f00a96c02a5700a94c01a4f00693801a4b00291c01a4300690802a3f0368f802a3d0025bc0096b00259c0096303657c0d95b03655c0d95300653c0194b00651c019430364fc0793d0364ec059390364dc079350364cc0593100a4bc0292b00a49c029230021bc0086b00219c0086300e17c0485b00e15c0485300613c0184e00612c0184700610c0184200e0fc0383d0120ec0483900e0dc038350120cc0483100a0bc0282b00a0a80282700a0980282300e07c0481b00e05c048130035bc00d6b00359c00d630031bc00c6b00319c00c6300717c01c5b00715c01c53002dbc00b6e002dac00b6a002d9c00b66002d8c00b6201ed7c07b5e01ed6c06b5a01ed5c06b5601ed4c08b52002d3c00b4e006d2c01b4a002d1c00b46002d0c00b420029bc00a6b00299c00a6302e97c02a5b02e95c02a5300693c01a4b00691c01a4301e8fc0ba3d00a8ec02a3901e8dc07a3500a8cc02a310025bc0096b0025a8009670025980096301e57c0595b01e55c0595300653c0194e00652c0094700650c0194201e4fc0793e01e4f40292f0164ac0792700a48c0086f0021ac0086700218c0385f01216c0385701214c0184f0061380184b00611c018430061080383f00e0f40483b0120e40383700e0d4048330120c40282f0120ac0b82a00e09c0982600a08c0381f01206c0381701204c00d6f0035af1a56900359c00d6300358400c6f0031b800c6d00319c01c6500318c00c6200717c01c5bc5116801c5700715801c53002d9c00b66006d9419b5fc64d7810b5b02ad6819b57c60d5810b53c30d4800b4f002d3800b4d0029bc00a6b00299c00a63a7497c02a5ba5895c02a5300693c01a4b00691c01a430428fe8523d00a8ec02a390668df1723500a8cc02a310025bc0096b00259c0096383c57dfc15b79055dc215300653c0194b00651c019430424fdb313d0664ec059390664df161350424cc0593100a4bd7112b52849c029230021bc0086b00219c0086300e17c0485b00e15c0485300613c0184e00612c0184700610c0184200e0fc0383d0120ec0483900e0dc038350120cc0483100a0bc0482b1b40a8038270260980282300e07c0481b00e05c048130035bc00d6b0235a400d6700358c00d610031bc00c6e0031b400c6b00319c08c6500318c00c6200715c01c5600715400b67002d9801b65022d7c08b5e066d7400b5b01ad5c0cb55022d4c08b52002d3c00b4d022d2c08b4a002d1c00b46002d1400b44002d0c00a6f0029ac00a6700298c08a5f00a96c06a5700a94c06a4f00a92c08a4700a90c10a3f00a8ec19a3700a8cc0096f0025ac0096700258c0895f01a56c0695702254c0694f02252c0894701a50c1093f0664ec199370424cc0292f5c04ad4912700a48c0086f0021ac0086700218c0385f01216c0385701214c0384f01212c0384701210c0383f0120ec038370120cc0282f0120ac6c02a00e09c0982600a08c0381f01206c0381701204c00d6f01b5b800d6d0031bc00c6d0031ac00c6900719c01c6500318c00c6100317c00c5d00316c00c5701b15400c53002dbc00b6d006dac01b69002d9c00b65002d8c00b61002d7c00b5b006d6400b57002d4c00b51006d3c00b4b006d1c01b430229bc0ca6d00a9ac02a6902299c08a6500a98c02a6100297c00a5b00295c00a5302293c02a4b01a91c02a430068fc01a3b0068dc01a330225bc0796d0225ac0596902259c0796502258c0596100257c0095b00255c0095302253c0694b01a51c089430064fc0193b0064dc0193300a4bd6f12b52049c0292300e1bc0386d0121ac0486900e19c0386501218c0486100217c0085b00215c0085300e13c0484b00e11c048430060fc0183e0060ec018370060cc0183200a0bc0482b0620a8038270260980282300e07c0481b00e05c048130035bc08d6b01b59c00d630031bc01c6b00719c00c6300717c01c5b00715c01c53002dbc00b6e022dac14b6a022d9c08b66002d8c00b62006d7c01b5e006d6c01b5a006d5c01b5600ad4c02b52006d3c01b4e006d2c01b4a006d1c01b46006d0c01b420029bc02a6b00a99c00a6300697c02a5b00a96802a5701a95802a5300693c01a4e00692c01a4700690c01a4200a8fc06a3e00a8f40096f0365ac0d96700258c0895f01a56c0695702254c0194f00652c0194700650c0893f01e4f40893b0164e40893701e4d4089330164c40292f00a4ac0292700a48c0086f0121ac0386700218c0385f01216c0385701214c0184f0061380184b00611c018430061080383f00e0f40483b0120e40383700e0d4048330120c40282f00a0ac0282a00a09c0282600a08c0381f01206c0381701204c00d6f0235ac06d6700358c00c6f0071ac01c6700318c01c5f00716c01c5700714c00b6f002db807b6b03eda807b6701ed9800b63002d8801b5f006d7801b5b006d6801b57006d5805b53016d4801b4f006d3801b4b006d2801b47006d1801b43006d0800a6f00a9ac0ba6700298c08a5f00a96c06a5700a94c01a4f00692c01a4700690c07a3f02e8f402a3b00a8e407a3701e8d402a3300a8c40096f0165ac0796700258c0195f01656c0695a01a55c0695601654c0194f0065380194b00651c019430065080693f01a4f80693d00a4bc0592b01e49c029230021bc0486b00e19c0086300e17c0485b00e15c0485300613c0184e00612c0184700610c0184200e0fc0783e00e0f40383c0120ec0483900e0dc038350120cc078320120c40483000a0bc0482b02e0a80382702e0980282300e07c0481b00e05c048130035bc08d6b01b59c00d630031bc01c6bc511a801c6700719800c6300717c01c5e00717401c5700715401c53bdd14800b6f002db806b6b02ada808b67c4cd9800b63002d8801b57006d5801b55006d3c01b4ebdcd3400a6f00a9aec426700298c08a5f00a96c06a5700a94c01a4f00692c01a4700690c06a3fa108f402a3b00a8e408a37c488d402a3300a8c40096f9fc5ae4f16700258c0895f01a56c0695702254c0194f00652c0194700650c0693f6bc4f40893b0164e408937c444d4069330164c40292f5b84ad4612700a48c0086f0121ac0386700218c0385f01216c0385701214c0184f0061380184b00611c018430061080383f00e0f40483b0120e40383700e0d4048330120c40282f0120ac6b02a00e09c3702600a08c0381f01206c0381701204c0db7c00ade002b7400adc002a380368d00387c0121c007b7c016de019b7401edc00593801e4d006e7e0039f400d7e0035f400d6e01b5a400d6200358401c7d0071e401c750031c401c5d01b16801c5600715406b7e022df419b7c002db800b6a002d9800b62006d7801b5d006d3806b4dc3c9f402a7901a9d402a710228f402a390528d402a31c385f40597901a5d4059710224f40593903e4d40593101a1f80387d00e1f00487900e1d4068720121c4048700061380184200e0f40483900e0d40483104a0a8098260035bc00d6b00359c00d630031bc00c6b00319c00c6300717c01c5b02316801c5700715800c53002d9c00b66022d9408b5f022d7808b5d006d3c01b4e022d3400a6f0029ac00a6700298c08a5f00a96c08a5700a94c01a4f00692c01a4700690c08a3f0228f402a3b00a8e408a370368d402a3300a8c40096f0025ac0096700258c0895f02256c0895702254c0194f00652c0194700650c0893f01e4f40893b0164e40893701e4d4089330164c40292f5b44ad4412700a48c0086f0021ac0086700218c0385f01216c0385701214c0184f0061380184b00611c018430061080383f00e0f40483b0120e40383700e0d4048330120c40282f0120ac1282a00e09c0982600a08c0381f01206c0381701204c00b7c00ade000b74002dc002a380368d00387c0121c000b7c016de000b74002dc2f013801e4d008e7e0039f400d7d0075e400d750035c408d6900358400c7d0071e400c750031c401c6900318401c5d02316801c5600715400b7e002df400b7c002db800b6a022da408b68002d8800b61002d8001b5e006d7401b4e022d340cb4cc2c9f402a79ad49d402a710029b6b12650228f402a39bd08d402a31c285f4059798fc5d4059710224f6ef139ba04d4089310261f80387d00e1f00487900e1d4128720121c4048700061380184200e0f40483900e0d40483104a0a80982600b9f008d6c00358002a780369d2ad2540261f01387000e1b004860026170138500369b002a600261b01386000b9f2f557c0331f001c70006df00cb700369b002a60c1c5f30617000e1f0048700261b0138600179f30317801e5d00987cbf01c2ff164c0c9f005a7001e5d2ee1640261f01b870012060038140261b0138600179f2e957c0331f001c70006df00cb70c049f002a7001e5b2fe16000e1f0048700261b2fb060 18 262143 7 127 11 2047 22 4194303
def cc_41_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x54fbe83490a6f7c12303bd16d68a02430421409050a7c8c3dc11e218f002730a39011b030d8006b02354099a20cd00648430c313a9824f20024 0x35bc00d6b00359c00d630031bc00c6b0031a800c6700319800c6300717c01c5e00316c01c5700714c08c52002dbc00b6e002dac00b6a002d9c00b66002d8c00b62002d7c00b5e002d6c00b5a006d5c01b56002d4c00b52006d3c01b4e022d3400a6f0029ac00a6700298c08a5f00a96c08a5700a94c01a4f00692c01a4700690c08a3f0328f402a3b00a8e408a370228d402a3300a8c40096f0025ac0096700258c0895f02256c0895702254c0194f00652c0194700650c0893f01e4f40893b0164e40893701e4d4089330164c40292f5e04ad5612700a48c0086f0021ac0086700218c0385f01216c0385701214c0184f0061380184b00611c018430061080383f00e0f40483b0120e40383700e0d4048330120c40282f0120ac1882a00e09c0982600a08c0381f01206c0381701204c00c6e00318808c5a00715800b6e002da800b66002d8808b5e00ad6802b5600ad4801b4e032d3400a6a00299808a5e00a94802a4d00691402a3d0068e401a350068c40793d0164e4079350164c40184e0061080383d0120e4038350120c40282a00a09800d6f0035ac00d6700358c00c6f0031b800c6b0031a800c6700319800c6300318800c5f00317802c5b00b16800c5700315800c5300314800b6f002dac00b67002d8c01b5f022d6c01b57022d4c01b4f006d340cb4b032d2401b47006d140cb43ce0d0400a6f0029ac00a6a00299c00a6600298c02a5f02297802a5b00295c02a5300a94802a4f02293802a4d00a8fc01a3b0068dc02a330025bc0096b00259c0096302257c0c95b03255c0895303253c0794d03252c0594903251c0794503250c059410364fc0193b0064dc0d93300a4bc0292b00a49c029230021bc0086b00219c0086300e17c0485b00e15c0485300e13c0384d01212c0484900e11c0384501210c0484100e0fc0983e0060ec018370120cc1383200a0bc0282b00a0a80282700a0980282300e07c0481b00e05c048130031b800c6202316801c56002db800b6a002d9800b62022d7805b5a016d5808b52006d3807b4d02e8f402a3902e8d402a310025a80096601e5780895201e5340194501e4f4019390064d4019310061380184200e0f40483900e0d40483102e0a8098260035bc00d6b00359c00d630031bc00c6e0031ac00c6a00319c00c6600318c00c6200317c00c5e01716c05c5a00315c00c5600314c00c52002dbc00b6b002d9c00b63006d7c08b5b006d5c08b53006d3c01b4d01ed2c07b49006d1c01b4501ed0f363410029bc00a6b00299c00a6302297c02a5b02e95c02a5301e93c0ba4d00a92c02a4901e91c07a4500a90c02a4102e8fc01a3b0068dc02a330025bc0096b0025a8009670025980096301e57c0795e01656c0095701654c0895201e53c0794e01e5340793f0064ec019370164cc0292f0164ac0792700a48c0086f0021ac0086700218c0385f01216c0385701214c0384f00e1340484b0121240384700e114048430121040383f0260f80183b0060dc048333240c80282f0120ac0b82a00e09c0982600a08c0381f01206c0381701204c00d6f0035b800d6d00359c0ad6500358c00d6200319c00c6602b19400c5f00317800c5d002dbc00b6bc68da400b67002d8c00b61006d7c08b5b006d5c08b53006d3c01b4d022d2f39349006d1c01b45022d0f0c3410029bc00a6b00299c00a6302297c02a5b03295c02a5302293e9f24d00a92c02a4903291f3724500a90c02a41a1c8fc01a3b0068dc02a330025bc0096b00259c0096302257c0c95b03255c0895302253e1114d03252c0594903251f3514502250c059416d44fc0193b0064dd9a13300a4bd7712b55449c029230021bc0086b00219c0086300e17c0485b00e15c0485300e13c0384d01212c0484900e11c0384501210c0484100e0fc0983e0060ec018370120ccc803200a0bc0482b1d40a8038270260980282300e07c0481b00e05c0481301b15000b44cccd7002b4c00a9200da440261301384000e0f0048300260b01382000a9000da3c00a8c00983c04e0c001c5800b14002b4c00a9400da3c00a8c33114ccc05000384c0121000983c04e0c006c54002d132e35c016d332c14801e5100984cc90103281340169432c24c01690001958016540079440261301b840012060038140260f01383000716006c50016d332a24c00a9019915001e4f32713000e130048400260f32303000a8c32813c002d1005a48c9c9100896c0025932615c01e5300984c06e10006b4004e8f002a300360f002a4000e8f002a3000a5000d93c00a4c008d6900358400c6a00319806c5a00715800b6e002da800b66002d8801b5e002d6800b56002d4801b4e01ad3401a4900a90413a3d00a8e413a3500a8c4019496605072413d06e4e72313506e4c40485d0021540184e0121341784c00e0f80383d00e0f00482ac8809800d6f0035ac08d6900359c00d6300358400c6f0031ac00c6a00319c00c6600318c01c5f00716c06c5a00715c01c5600314c00b6f002db800b6b002da800b67002d9800b63002d8801b5f006d7800b5b002d6800b57002d5800b53002d4801b4f006d3806b4d0029bc00a6b00299c00a6302297c02a5b01a95c02a5300693c01a4b00692401a4700690c02a41cc88fc0da3d00a8ec02a39cbc8dc0da3500a8cc02a310025bc0096b00259c0096302257c0695b01a55c0895300653c0194b0065240194700650d97141cb44fc0793dcac4ec05939ca44dc07935c944cc0593100a4bd7612b54c49c029230021bc0086b00219c0086300e17c0485b00e15c0485300613c0184e00612c0184700610c0184200e0fc0983e00e0f40383c0120ec0483900e0dc038350120cf210320120c40483000a0bc0482b1c80a8038270260980282300e07c0481b00e05c04813002db800b6a002d9800b6200ad7802b5a01ad5802b52006d380db4d0029a800a6600a93401a4500a8f401a390068d401a3101e4f40593901e4d4059310364a4029210061380184200e0f41383a0120e4048380260d80383500e0d00483100a0a802826 17 131071 7 127 11 2047 22 4194303
def cur_41 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_41_25 (Nat.sub p 800)) (cc_41_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_41_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_41_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_41_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_41_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_41_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_41_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_41_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_41_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_41_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_41_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_41_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_41_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_41_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_41_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_41_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_41_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_41_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_41_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_41_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_41_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_41_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_41_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_41_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_41_0 p) (Nat.blt p 32)
def f_41 : Nat → Nat × Nat := unpackForestF 0x3356939c341cd522e6cd073528a00c5bccdae6428ff3029998140c851be5cd732127f9624cc849de549332126f9413cc992264c573212679113dc889ae4409b210658e361c7db4e389b71d6d38e16d0062be2d5a7166bd8b356c591ae2c4d4016b788c6ac45b36228d71126a00b4bc393ee1c5f6e4acf7236ac293ee145f6e46cf7ca6fc18be60c5c2f94cf7c96fc0d3e5f25af014f97c967bfcb65fc9d2f92c77d16dbe8b2df409af90c572366b91a6de71eaf56d179b76bcca6dc88dee446b7827cbb23b5dcd92ec2ed76136b909ddcd1eae96d173376b9926dcc8d6e426f72135005a1dc4d66a38df70359a8e36dbcd26a38c751c61b62bedb15c6d9af96c35ea8db1d90d7ed48d96a35cb21adda39e2d12d964357b3dae597192cb6b966354b2c9a590d4ec827f64137a8db0d8b5cac56fd51b4ba9ebf584d56a7af953d72afabe57d5c2a78e55dc5daee2ad4f1c2a76fd53b7da9dbe56c5f2a76eb5a37ca9db9565182a76cb55c5eaae29556d4aab4dd56024aac3154ed92a88e154264a9d1b546d0ea469752343a8cb680295ea18f94d567a6a3553519a9a6d74e46aa69a4d345140149f44d6aa5f3c512dae896a74836ba41b3d20d9a9027f48137a25a8d12d0e8d48344a66a2527514d0e892ba00a47a06b5d0359e816d540b5aa05a950299a814bc00a3f9ca2dcfa91a7d28d394539c8af4f4d46722ad3914e9ce2dcecd22738a73a45a9cda14e44d8012b73835985637cdcd66158db3634985631c2b18665afb32d7199ebe4cad7a650650ab6394dafcc31b2616b929b5b97b3c4bc9b2536af2e35c96a324b4d72536a729a3f94d1bca8d6a546ad2a02694c1942ad8650ae52837e855a5c735fa4d6ab1cd7c8e6b94935f249ae11cc729162ec8b156450851cc708e5bf472df6396f92027c8e5bac7cdf2396e51e4708e49d4751c23926d0ab438d9a5c6cd0e154db1934b8cdb6464d0e154ab183598aa3e45cd522a6e315c708adb8454d261549f14349886b844cdb2216e311470889be444dc2216a30aa4787ebec2a8fe1d6b30b46d859b0c2cd2e17af90bc7085dbe42cd0e150c40095784e3e3fd59dfe8d4ff4667f9b5c1d1a9fe6930635981a3e414d52066e303c7081db840cd25fe4cf0246c7f92bbfc91601aecff23f7f8253fc1180129ef446b7eca23d114df46c6fb2617d924bec109f42dcfa0627a1333e4d65e82ccf83517a0ab3dad89ed4c4f61667a0a73d314de9684f4136004a5b8b5a9e5cf0e2b6b715a9bbadaddd6cef0062775b33ba8fddd46ee2b51715a1bb4d25d2ae0ec36c749b8ba71c1d36f8e9b7074db23a4d45c54cee83537152eb9d1b1c549ee667a7151fb94d45c52d4e3b6071d20b8a599c529c009476deb3b6f1adb74acdeb6b6f5b1b7ad85bd0c4db9666dcaf3751a9b729cdc3426dc9b00250d9cad6ce567671b5338d99b18ccce35e671ad338d599c6a4d4d7d6aabe3551f1a96bcce26769abb34cdd99c4bed1e7a68dbb33895d9c46ace16a670b33385799d2ccce1520049faf55ad9848ccc0426563832a9f1952f8bd56764237b24d21908c6c80625e93331d1997a4bcc046f62abe315191808d6c457c60233b0d1b184ae8c234860231b031b5818cac00625e8b32fb5997d8ccbd15e5e8ab2f44d801266bc459562b5aed1c558aceb96795ca372e5199588d6b7d7a5be3b2b116d698f4b4c765a62ead29196928cac453561a72c8d2d656f8b2343561332c2d2d61686ac16657e332b05795d6a2ac156566b5ab51c159aceac14e00495aad164d7ad6aa34854638aa4939516e06bd6752f3ca9cd614b8dca636052e331af1ad47af4a3c7651da49af16d456909b47a50db826d1d9368ba9b34a4d9a4a751693a4cc9d02a4ed20274099366909b3464d8a526c518d78a69945b4cd2426514cd76d492460491b0a54d3d2a696965684a9a3a54d0d246c094470491a5a4b1c1256f89234335db3244d20d76bc9025e35dada3c0c91d49c6bb5a46da89aed59184bc8c24d35da9a2c998d76a46bb4e42ab52151a90a8c488368429372149a90d6a08526642d26214988d7686844583ceb5a091c1044f8822703ceb39e7168f34d679a673fda51e6998fd8d079a5f3e9b61f4970f34b67c4583cd2b9ec970f46c87a25c3cd299aed08ec69677b643bd1c1d8d0ced6947623235d331cd16ce96907345339e2d1ccd08d72d46c34b389be1c48e0d86867034a361191b28ecdc4b86e128365199b48e8d92446c15435cb300249ccb29e6594732c929a4910cb09e6803432c2599611ccb0866581b32c0b8020f8c928a3bc5b318b698c1b0778ae5e46d2f5a797ad2cc0ad06015c2f5a397c4d0bd6865e3601dd2b974d207749e3ba472dcab0ee56cad8de56c6d2cda415b18caf6da582382bdb095a1b8ad0d83b9572aa331541107729e5396e29c37146998a32cc5195628c0a0ee52c9fad44f96a27cb30ee51c9d0dc4d96626ca60ee50c992ac3b92b245ad12493c924964924724daa12490c916803b9271e22d91c980788ae3c24b1e1219048fc8247643458218a010c1308246e4192820c121048cc814a03c1561fa368fc980780ae3dc661ed240f013c79ad43c0471dc130020c8398b63a24c1cc1f0e0d84714b23806c0e62b8dcd58396b63646a0e5a58d41b8696cc1cb4319cab07256c656b22cc6d165b08b2d2c5faf82fc7017dbe0b2d0c5a4b22e3681691d8b48cc590d81c95715a330ac1103929e29266148b30a40503929625d6a13f3c096dac4d6cc25b5112cb507251c490dc241660e4a188d59c3927e21c7010cbe07b59c410d81ea660fc3707a5983d2ac1c9330edb007515c3907c0082a009a586c0f0330761a14c0cc1b804d0c286941814c0a0a585050c2c8b4162520a00f853168294b41401300919042d242149011348088a4844520214640104f07c17036d081b09c0e13206c1e00412c146a20bb5005ca88288c8152440a15c008238240b80f6840824003c2700410c0c6bc060520081f81292c0948601b400192400c8c0032bc0224800c2f0040cc0104c0003f 10 11
set_option maxHeartbeats 0 in
theorem rc_41 : dagCheckRootsV4 fullMask g_41 ep_41 826 bds_41 (dagTraceF fullMask rootStock 10 f_41) (cur_41 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_4 : treeBlockF 128 160 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_5 : treeBlockF 160 192 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_6 : treeBlockF 192 224 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_7 : treeBlockF 224 256 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_8 : treeBlockF 256 288 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_9 : treeBlockF 288 320 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_10 : treeBlockF 320 352 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_11 : treeBlockF 352 384 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_12 : treeBlockF 384 416 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_13 : treeBlockF 416 448 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_14 : treeBlockF 448 480 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_15 : treeBlockF 480 512 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_16 : treeBlockF 512 544 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_17 : treeBlockF 544 576 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_18 : treeBlockF 576 608 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_19 : treeBlockF 608 640 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_20 : treeBlockF 640 672 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_21 : treeBlockF 672 704 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_22 : treeBlockF 704 736 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_23 : treeBlockF 736 768 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_24 : treeBlockF 768 800 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_41_25 : treeBlockF 800 826 (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) = true := by decide +kernel
theorem nj_41_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_41_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_41_1 h1 h2)
theorem nj_41_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_1 (fun _ h1 h2 => treeBlockF_at nb_41_2 h1 h2)
theorem nj_41_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_2 (fun _ h1 h2 => treeBlockF_at nb_41_3 h1 h2)
theorem nj_41_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_3 (fun _ h1 h2 => treeBlockF_at nb_41_4 h1 h2)
theorem nj_41_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_4 (fun _ h1 h2 => treeBlockF_at nb_41_5 h1 h2)
theorem nj_41_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_5 (fun _ h1 h2 => treeBlockF_at nb_41_6 h1 h2)
theorem nj_41_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_6 (fun _ h1 h2 => treeBlockF_at nb_41_7 h1 h2)
theorem nj_41_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_7 (fun _ h1 h2 => treeBlockF_at nb_41_8 h1 h2)
theorem nj_41_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_8 (fun _ h1 h2 => treeBlockF_at nb_41_9 h1 h2)
theorem nj_41_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_9 (fun _ h1 h2 => treeBlockF_at nb_41_10 h1 h2)
theorem nj_41_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_10 (fun _ h1 h2 => treeBlockF_at nb_41_11 h1 h2)
theorem nj_41_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_11 (fun _ h1 h2 => treeBlockF_at nb_41_12 h1 h2)
theorem nj_41_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_12 (fun _ h1 h2 => treeBlockF_at nb_41_13 h1 h2)
theorem nj_41_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_13 (fun _ h1 h2 => treeBlockF_at nb_41_14 h1 h2)
theorem nj_41_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_14 (fun _ h1 h2 => treeBlockF_at nb_41_15 h1 h2)
theorem nj_41_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_15 (fun _ h1 h2 => treeBlockF_at nb_41_16 h1 h2)
theorem nj_41_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_16 (fun _ h1 h2 => treeBlockF_at nb_41_17 h1 h2)
theorem nj_41_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_17 (fun _ h1 h2 => treeBlockF_at nb_41_18 h1 h2)
theorem nj_41_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_18 (fun _ h1 h2 => treeBlockF_at nb_41_19 h1 h2)
theorem nj_41_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_19 (fun _ h1 h2 => treeBlockF_at nb_41_20 h1 h2)
theorem nj_41_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_20 (fun _ h1 h2 => treeBlockF_at nb_41_21 h1 h2)
theorem nj_41_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_21 (fun _ h1 h2 => treeBlockF_at nb_41_22 h1 h2)
theorem nj_41_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_22 (fun _ h1 h2 => treeBlockF_at nb_41_23 h1 h2)
theorem nj_41_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_23 (fun _ h1 h2 => treeBlockF_at nb_41_24 h1 h2)
theorem nj_41_25 : ∀ i, 0 ≤ i → i < 826 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := block_join nj_41_24 (fun _ h1 h2 => treeBlockF_at nb_41_25 h1 h2)
theorem nc_41 : ∀ i, 0 ≤ i → i < 826 → (dagCheckNodeV4 fullMask g_41 ep_41 bds_41 826 (dagTraceF fullMask rootStock 10 f_41) cur_41) i = true := nj_41_25
theorem lb_41 : LowerBin fullMask rootStock g_41 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_41 kn_41 sub_41 gl_41 rc_41 nc_41

def wg : List Gate := [⟨GateOp.and, [4, 3]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [4, 3]⟩, ⟨GateOp.and, [6, 5]⟩, ⟨GateOp.or, [2, 9]⟩, ⟨GateOp.or, [6, 7]⟩, ⟨GateOp.and, [0, 8]⟩, ⟨GateOp.and, [1, 10]⟩, ⟨GateOp.and, [5, 3]⟩, ⟨GateOp.or, [13, 12]⟩, ⟨GateOp.or, [11, 14]⟩, ⟨GateOp.and, [15, 16]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4008241856 * 2 ^ 32 + 3941132480) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4008241856 * 2 ^ 32 + 3941132480)) (12 - 1) := by
  rw [show canon fullMask (4008241856 * 2 ^ 32 + 3941132480) = g_41 by decide]
  exact lb_41

end PEqualNP.Outside.L_meta_88297

theorem PEqualNP.Outside.L_meta_88297 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241856 * 2 ^ 32 + 3941132480) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241856 * 2 ^ 32 + 3941132480) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_88297.table2_from_lowerBin (4008241856 * 2 ^ 32 + 3941132480) 12 PEqualNP.Outside.L_meta_88297.root_lb PEqualNP.Outside.L_meta_88297.wg 17 rfl PEqualNP.Outside.L_meta_88297.wfits PEqualNP.Outside.L_meta_88297.weval
