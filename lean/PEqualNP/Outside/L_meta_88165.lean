import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_88165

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

def m_0 : Nat := 0xc000c000c000c00
def s_0 : List Nat := [0x400040004000400, 0xc0000000c00, 0xc000c00]
def g_0 : Nat := 0x40004000c00
def ep_0 : Nat := 0x400080000000400000008000000000000000000000000000000000000000000000000000000040004000000
theorem epk_0 : ep_0 = edgePack 0xc000c000c000c00 g_0 := by decide +kernel
def bds_0 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_0 : KnownBin bds_0 := by intro b hb; simp [bds_0] at hb
theorem sub_0 : ∀ b ∈ bds_0, 0xc000c000c000c00 &&& b.1 = b.1 := by intro b hb; simp [bds_0] at hb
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

def m_3 : Nat := 0xf000f0000000000
def s_3 : List Nat := [0x500050000000000, 0x300030000000000, 0xf0000000000]
def g_3 : Nat := 0x100070000000000
def ep_3 : Nat := 0x600000000000000000000000000000000000000000001000200000000000100040000000000
theorem epk_3 : ep_3 = edgePack 0xf000f0000000000 g_3 := by decide +kernel
def bds_3 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_3 : KnownBin bds_3 := by intro b hb; simp [bds_3] at hb
theorem sub_3 : ∀ b ∈ bds_3, 0xf000f0000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_3] at hb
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

def m_4 : Nat := 0xf0f000000000000
def s_4 : List Nat := [0x505000000000000, 0x303000000000000, 0xf000000000000]
def g_4 : Nat := 0x107000000000000
def ep_4 : Nat := 0x6000000000000000000000000000001020000000000000104000000000000
theorem epk_4 : ep_4 = edgePack 0xf0f000000000000 g_4 := by decide +kernel
def bds_4 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_4 : KnownBin bds_4 := by intro b hb; simp [bds_4] at hb
theorem sub_4 : ∀ b ∈ bds_4, 0xf0f000000000000 &&& b.1 = b.1 := by intro b hb; simp [bds_4] at hb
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

def m_7 : Nat := 0x4444444444444444
def s_7 : List Nat := [0x404040404040404, 0x44004400440044, 0x444400004444, 0x44444444]
def g_7 : Nat := 0x4044404440444
def ep_7 : Nat := 0x440000000000440000000000004004000400040000404000400040000000000000000000000000000000000
theorem epk_7 : ep_7 = edgePack 0x4444444444444444 g_7 := by decide +kernel
def bds_7 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_7 : KnownBin bds_7 := by
  intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_7 : ∀ b ∈ bds_7, 0x4444444444444444 &&& b.1 = b.1 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_7 : ∀ b ∈ bds_7, canon b.1 g_7 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_7, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_7 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_7 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_7 : dagCheckRootsV4 m_7 g_7 ep_7 0 bds_7 (dagTraceF m_7 s_7 4 f_7) (cur_7 0) s_7 4 = true := by decide +kernel
theorem nc_7 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_7 g_7 ep_7 bds_7 0 (dagTraceF m_7 s_7 4 f_7) cur_7 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_7 : LowerBin m_7 s_7 g_7 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_7 kn_7 sub_7 gl_7 rc_7 nc_7

def m_8 : Nat := 0xc0c0c0c0c0c0c0c
def s_8 : List Nat := [0x404040404040404, 0xc000c000c000c, 0xc0c00000c0c, 0xc0c0c0c]
def g_8 : Nat := 0x4040404040c0c
def ep_8 : Nat := 0x400080800000400000008080004000000000000000000000000000000000000000000000004040404040000
theorem epk_8 : ep_8 = edgePack 0xc0c0c0c0c0c0c0c g_8 := by decide +kernel
def bds_8 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_8 : KnownBin bds_8 := by
  intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_8 : ∀ b ∈ bds_8, 0xc0c0c0c0c0c0c0c &&& b.1 = b.1 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_8 : ∀ b ∈ bds_8, canon b.1 g_8 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_8, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_8 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_8 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_8 : dagCheckRootsV4 m_8 g_8 ep_8 0 bds_8 (dagTraceF m_8 s_8 4 f_8) (cur_8 0) s_8 4 = true := by decide +kernel
theorem nc_8 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_8 g_8 ep_8 bds_8 0 (dagTraceF m_8 s_8 4 f_8) cur_8 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_8 : LowerBin m_8 s_8 g_8 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_8 kn_8 sub_8 gl_8 rc_8 nc_8

def m_9 : Nat := 0xcc00cc00cc00cc
def s_9 : List Nat := [0x44004400440044, 0xc000c000c000c, 0xcc000000cc, 0xcc00cc]
def g_9 : Nat := 0x400440044004c
def ep_9 : Nat := 0x40000800000040000000080000000000000000000400000000000800000000000000000004004400440040
theorem epk_9 : ep_9 = edgePack 0xcc00cc00cc00cc g_9 := by decide +kernel
def bds_9 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_9 : KnownBin bds_9 := by intro b hb; simp [bds_9] at hb
theorem sub_9 : ∀ b ∈ bds_9, 0xcc00cc00cc00cc &&& b.1 = b.1 := by intro b hb; simp [bds_9] at hb
theorem gl_9 : ∀ b ∈ bds_9, canon b.1 g_9 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_9] at hb
def cc_9_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_9_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_9_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_9 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_9_2 (Nat.sub p 64)) (cc_9_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_9_0 p) (Nat.blt p 32)
def f_9 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_9 : dagCheckRootsV4 m_9 g_9 ep_9 64 bds_9 (dagTraceF m_9 s_9 5 f_9) (cur_9 0) s_9 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_0 : treeBlockF 0 32 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 64 (dagTraceF m_9 s_9 5 f_9) cur_9) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_9_1 : treeBlockF 32 64 (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 64 (dagTraceF m_9 s_9 5 f_9) cur_9) = true := by decide +kernel
theorem nj_9_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 64 (dagTraceF m_9 s_9 5 f_9) cur_9) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_9_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_9_1 h1 h2)
theorem nc_9 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_9 g_9 ep_9 bds_9 64 (dagTraceF m_9 s_9 5 f_9) cur_9) i = true := nj_9_1
theorem lb_9 : LowerBin m_9 s_9 g_9 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_9 kn_9 sub_9 gl_9 rc_9 nc_9

def m_10 : Nat := 0xcc00cc00cc00cc00
def s_10 : List Nat := [0x4400440044004400, 0xc000c000c000c00, 0xcc000000cc00, 0xcc00cc00]
def g_10 : Nat := 0x40004000c00
def ep_10 : Nat := 0x4000800000004000000080000000000000000000000040004000c0000000000000000000000040004000000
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

def m_11 : Nat := 0xf000f000f000f00
def s_11 : List Nat := [0x500050005000500, 0x300030003000300, 0xf0000000f00, 0xf000f00]
def g_11 : Nat := 0x100070005000f00
def ep_11 : Nat := 0x40008000000060000000a000000000000000000000000000000000001000200000000000100040005000000
theorem epk_11 : ep_11 = edgePack 0xf000f000f000f00 g_11 := by decide +kernel
def bds_11 : List (Nat × List Nat × Nat × Nat) := [(m_0, s_0, 4, g_0)]
theorem kn_11 : KnownBin bds_11 := by
  intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_0
theorem sub_11 : ∀ b ∈ bds_11, 0xf000f000f000f00 &&& b.1 = b.1 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_11 : ∀ b ∈ bds_11, canon b.1 g_11 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_11, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_11 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_11 : dagCheckRootsV4 m_11 g_11 ep_11 0 bds_11 (dagTraceF m_11 s_11 4 f_11) (cur_11 0) s_11 4 = true := by decide +kernel
theorem nc_11 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_11 g_11 ep_11 bds_11 0 (dagTraceF m_11 s_11 4 f_11) cur_11 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_11 : LowerBin m_11 s_11 g_11 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_11 kn_11 sub_11 gl_11 rc_11 nc_11

def m_12 : Nat := 0x5555000055550000
def s_12 : List Nat := [0x1111000011110000, 0x505000005050000, 0x55000000550000, 0x55550000]
def g_12 : Nat := 0x1115000015550000
def ep_12 : Nat := 0x440000000000000000000000004000000400000000400000400000011100000100000000000000000000000
theorem epk_12 : ep_12 = edgePack 0x5555000055550000 g_12 := by decide +kernel
def bds_12 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_12 : KnownBin bds_12 := by
  intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_12 : ∀ b ∈ bds_12, 0x5555000055550000 &&& b.1 = b.1 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_12 : ∀ b ∈ bds_12, canon b.1 g_12 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_12, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_12 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_12 : dagCheckRootsV4 m_12 g_12 ep_12 0 bds_12 (dagTraceF m_12 s_12 4 f_12) (cur_12 0) s_12 4 = true := by decide +kernel
theorem nc_12 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_12 g_12 ep_12 bds_12 0 (dagTraceF m_12 s_12 4 f_12) cur_12 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_12 : LowerBin m_12 s_12 g_12 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_12 kn_12 sub_12 gl_12 rc_12 nc_12

def m_13 : Nat := 0xcccc0000cccc0000
def s_13 : List Nat := [0x4444000044440000, 0xc0c00000c0c0000, 0xcc000000cc0000, 0xcccc0000]
def g_13 : Nat := 0x4000004440000
def ep_13 : Nat := 0x440000000000000000000000004000000400000000400000400000000000000000000000004000004440000
theorem epk_13 : ep_13 = edgePack 0xcccc0000cccc0000 g_13 := by decide +kernel
def bds_13 : List (Nat × List Nat × Nat × Nat) := [(m_1, s_1, 4, g_1)]
theorem kn_13 : KnownBin bds_13 := by
  intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_1
theorem sub_13 : ∀ b ∈ bds_13, 0xcccc0000cccc0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_13 : ∀ b ∈ bds_13, canon b.1 g_13 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_13, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_13 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_13 : dagCheckRootsV4 m_13 g_13 ep_13 0 bds_13 (dagTraceF m_13 s_13 4 f_13) (cur_13 0) s_13 4 = true := by decide +kernel
theorem nc_13 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_13 g_13 ep_13 bds_13 0 (dagTraceF m_13 s_13 4 f_13) cur_13 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_13 : LowerBin m_13 s_13 g_13 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_13 kn_13 sub_13 gl_13 rc_13 nc_13

def m_14 : Nat := 0xf0f00000f0f0000
def s_14 : List Nat := [0x505000005050000, 0x303000003030000, 0xf0000000f0000, 0xf0f0000]
def g_14 : Nat := 0x107000005070000
def ep_14 : Nat := 0x400000000000000000000000006000000020000000000000000000001020000000200000104000005040000
theorem epk_14 : ep_14 = edgePack 0xf0f00000f0f0000 g_14 := by decide +kernel
def bds_14 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_14 : KnownBin bds_14 := by
  intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_14 : ∀ b ∈ bds_14, 0xf0f00000f0f0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_14 : ∀ b ∈ bds_14, canon b.1 g_14 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_14, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_14 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_14 : dagCheckRootsV4 m_14 g_14 ep_14 0 bds_14 (dagTraceF m_14 s_14 4 f_14) (cur_14 0) s_14 4 = true := by decide +kernel
theorem nc_14 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_14 g_14 ep_14 bds_14 0 (dagTraceF m_14 s_14 4 f_14) cur_14 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_14 : LowerBin m_14 s_14 g_14 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_14 kn_14 sub_14 gl_14 rc_14 nc_14

def m_15 : Nat := 0xff000000ff00
def s_15 : List Nat := [0x550000005500, 0x330000003300, 0xf0000000f00, 0xff00]
def g_15 : Nat := 0x170000001f00
def ep_15 : Nat := 0x800000000000000000000000000000000000000060000000e0000001200000010000000140000001000
theorem epk_15 : ep_15 = edgePack 0xff000000ff00 g_15 := by decide +kernel
def bds_15 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_15 : KnownBin bds_15 := by
  intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_15 : ∀ b ∈ bds_15, 0xff000000ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_15 : ∀ b ∈ bds_15, canon b.1 g_15 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_15, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_15 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_15 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_15 : dagCheckRootsV4 m_15 g_15 ep_15 0 bds_15 (dagTraceF m_15 s_15 4 f_15) (cur_15 0) s_15 4 = true := by decide +kernel
theorem nc_15 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_15 g_15 ep_15 bds_15 0 (dagTraceF m_15 s_15 4 f_15) cur_15 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_15 : LowerBin m_15 s_15 g_15 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_15 kn_15 sub_15 gl_15 rc_15 nc_15

def m_16 : Nat := 0xff000000ff0000
def s_16 : List Nat := [0x55000000550000, 0x33000000330000, 0xf0000000f0000, 0xff0000]
def g_16 : Nat := 0x17000000570000
def ep_16 : Nat := 0x40000000000000000000000000000000000000000600000002000000120000000200000014000000540000
theorem epk_16 : ep_16 = edgePack 0xff000000ff0000 g_16 := by decide +kernel
def bds_16 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_16 : KnownBin bds_16 := by
  intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_16 : ∀ b ∈ bds_16, 0xff000000ff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_16 : ∀ b ∈ bds_16, canon b.1 g_16 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_16, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_16 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_16 : dagCheckRootsV4 m_16 g_16 ep_16 0 bds_16 (dagTraceF m_16 s_16 4 f_16) (cur_16 0) s_16 4 = true := by decide +kernel
theorem nc_16 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_16 g_16 ep_16 bds_16 0 (dagTraceF m_16 s_16 4 f_16) cur_16 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_16 : LowerBin m_16 s_16 g_16 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_16 kn_16 sub_16 gl_16 rc_16 nc_16

def m_17 : Nat := 0x5555555500000000
def s_17 : List Nat := [0x1111111100000000, 0x505050500000000, 0x55005500000000, 0x555500000000]
def g_17 : Nat := 0x1115155500000000
def ep_17 : Nat := 0x440000000000004004000000000000404000000000011101000000000000000000000000000
theorem epk_17 : ep_17 = edgePack 0x5555555500000000 g_17 := by decide +kernel
def bds_17 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_17 : KnownBin bds_17 := by
  intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_17 : ∀ b ∈ bds_17, 0x5555555500000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_17 : ∀ b ∈ bds_17, canon b.1 g_17 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_17, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_17 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_17 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_17 : dagCheckRootsV4 m_17 g_17 ep_17 0 bds_17 (dagTraceF m_17 s_17 4 f_17) (cur_17 0) s_17 4 = true := by decide +kernel
theorem nc_17 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_17 g_17 ep_17 bds_17 0 (dagTraceF m_17 s_17 4 f_17) cur_17 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_17 : LowerBin m_17 s_17 g_17 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_17 kn_17 sub_17 gl_17 rc_17 nc_17

def m_18 : Nat := 0xcccccccc00000000
def s_18 : List Nat := [0x4444444400000000, 0xc0c0c0c00000000, 0xcc00cc00000000, 0xcccc00000000]
def g_18 : Nat := 0x4044400000000
def ep_18 : Nat := 0x440000000000004004000000000000404000000000000000000000000000004044400000000
theorem epk_18 : ep_18 = edgePack 0xcccccccc00000000 g_18 := by decide +kernel
def bds_18 : List (Nat × List Nat × Nat × Nat) := [(m_2, s_2, 4, g_2)]
theorem kn_18 : KnownBin bds_18 := by
  intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_2
theorem sub_18 : ∀ b ∈ bds_18, 0xcccccccc00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_18 : ∀ b ∈ bds_18, canon b.1 g_18 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_18, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_18 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_18 : dagCheckRootsV4 m_18 g_18 ep_18 0 bds_18 (dagTraceF m_18 s_18 4 f_18) (cur_18 0) s_18 4 = true := by decide +kernel
theorem nc_18 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_18 g_18 ep_18 bds_18 0 (dagTraceF m_18 s_18 4 f_18) cur_18 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_18 : LowerBin m_18 s_18 g_18 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_18 kn_18 sub_18 gl_18 rc_18 nc_18

def m_19 : Nat := 0xf0f0f0f00000000
def s_19 : List Nat := [0x505050500000000, 0x303030300000000, 0xf000f00000000, 0xf0f00000000]
def g_19 : Nat := 0x107070700000000
def ep_19 : Nat := 0x600000000000006000000000000000000000000000001020202000000000104040400000000
theorem epk_19 : ep_19 = edgePack 0xf0f0f0f00000000 g_19 := by decide +kernel
def bds_19 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_19 : KnownBin bds_19 := by
  intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_19 : ∀ b ∈ bds_19, 0xf0f0f0f00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_19 : ∀ b ∈ bds_19, canon b.1 g_19 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_19, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_19 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_19 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_19 : dagCheckRootsV4 m_19 g_19 ep_19 0 bds_19 (dagTraceF m_19 s_19 4 f_19) (cur_19 0) s_19 4 = true := by decide +kernel
theorem nc_19 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_19 g_19 ep_19 bds_19 0 (dagTraceF m_19 s_19 4 f_19) cur_19 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_19 : LowerBin m_19 s_19 g_19 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_19 kn_19 sub_19 gl_19 rc_19 nc_19

def m_20 : Nat := 0xff00ff00000000
def s_20 : List Nat := [0x55005500000000, 0x33003300000000, 0xf000f00000000, 0xff00000000]
def g_20 : Nat := 0x17005700000000
def ep_20 : Nat := 0x40000000000000000000000000000600020000000000120002000000000014005400000000
theorem epk_20 : ep_20 = edgePack 0xff00ff00000000 g_20 := by decide +kernel
def bds_20 : List (Nat × List Nat × Nat × Nat) := [(m_6, s_6, 4, g_6)]
theorem kn_20 : KnownBin bds_20 := by
  intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_6
theorem sub_20 : ∀ b ∈ bds_20, 0xff00ff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_20 : ∀ b ∈ bds_20, canon b.1 g_20 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_20, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_20 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_20 : dagCheckRootsV4 m_20 g_20 ep_20 0 bds_20 (dagTraceF m_20 s_20 4 f_20) (cur_20 0) s_20 4 = true := by decide +kernel
theorem nc_20 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_20 g_20 ep_20 bds_20 0 (dagTraceF m_20 s_20 4 f_20) cur_20 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_20 : LowerBin m_20 s_20 g_20 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_20 kn_20 sub_20 gl_20 rc_20 nc_20

def m_21 : Nat := 0xff00ff0000000000
def s_21 : List Nat := [0x5500550000000000, 0x3300330000000000, 0xf000f0000000000, 0xff0000000000]
def g_21 : Nat := 0x1100170000000000
def ep_21 : Nat := 0x600000000000000000000000000000006000000000011001200000000001100140000000000
theorem epk_21 : ep_21 = edgePack 0xff00ff0000000000 g_21 := by decide +kernel
def bds_21 : List (Nat × List Nat × Nat × Nat) := [(m_3, s_3, 4, g_3)]
theorem kn_21 : KnownBin bds_21 := by
  intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_3
theorem sub_21 : ∀ b ∈ bds_21, 0xff00ff0000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_21 : ∀ b ∈ bds_21, canon b.1 g_21 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_21, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_21 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_21 : dagCheckRootsV4 m_21 g_21 ep_21 0 bds_21 (dagTraceF m_21 s_21 4 f_21) (cur_21 0) s_21 4 = true := by decide +kernel
theorem nc_21 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_21 g_21 ep_21 bds_21 0 (dagTraceF m_21 s_21 4 f_21) cur_21 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_21 : LowerBin m_21 s_21 g_21 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_21 kn_21 sub_21 gl_21 rc_21 nc_21

def m_22 : Nat := 0xffff0000
def s_22 : List Nat := [0x55550000, 0x33330000, 0xf0f0000, 0xff0000]
def g_22 : Nat := 0x15570000
def ep_22 : Nat := 0x420000000000000402000000000000100200000000000015540000
theorem epk_22 : ep_22 = edgePack 0xffff0000 g_22 := by decide +kernel
def bds_22 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_22 : KnownBin bds_22 := by intro b hb; simp [bds_22] at hb
theorem sub_22 : ∀ b ∈ bds_22, 0xffff0000 &&& b.1 = b.1 := by intro b hb; simp [bds_22] at hb
theorem gl_22 : ∀ b ∈ bds_22, canon b.1 g_22 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_22] at hb
def cc_22_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb41682d05a0b4168292520a41482904a4941282314608c108a00c007c2f81f03a2740e81b1341680c841c001 0xe24c6d20345319280b83c581a2a0b14048912844921e0b0e04858202c9a124f08268303c141a040402249fa3ff91df28df4467993fc89dda4de8267292f8895c249df246f03f741db00dd3066802f34159809ca046381f100d8605c1026000f 11 2047 5 31 10 1023 17 131071
def cc_22_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xb0b0b0b0b0949090909074707070707070545050505034303022202012090801 0x3d299e140ec26741038251b924d8146a09314998240bc265c102c2795934a80c5205270513024900c4605202410234 8 255 3 7 10 1023 17 131071
def cc_22_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x0 0x0 1 1 1 1 1 1 2 3
def cur_22 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (cc_22_2 (Nat.sub p 64)) (cc_22_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_22_0 p) (Nat.blt p 32)
def f_22 : Nat → Nat × Nat := unpackForestF 0x63f063be94ce940e84ce8400637d528d524d428d4240633053f053bba4cba40b84cb8400537a53ca534a418a414053398289824052f8c188c14052b052782340523043f043b664c6640654c65400437503c5034502c5024043345284524042f382c3824042b04272d340423213c2134041f143c1434041b041709240413000f 6 10
set_option maxHeartbeats 0 in
theorem rc_22 : dagCheckRootsV4 m_22 g_22 ep_22 64 bds_22 (dagTraceF m_22 s_22 5 f_22) (cur_22 0) s_22 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_0 : treeBlockF 0 32 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 64 (dagTraceF m_22 s_22 5 f_22) cur_22) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_22_1 : treeBlockF 32 64 (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 64 (dagTraceF m_22 s_22 5 f_22) cur_22) = true := by decide +kernel
theorem nj_22_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 64 (dagTraceF m_22 s_22 5 f_22) cur_22) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_22_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_22_1 h1 h2)
theorem nc_22 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_22 g_22 ep_22 bds_22 64 (dagTraceF m_22 s_22 5 f_22) cur_22) i = true := nj_22_1
theorem lb_22 : LowerBin m_22 s_22 g_22 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_22 kn_22 sub_22 gl_22 rc_22 nc_22

def m_23 : Nat := 0xffff00000000
def s_23 : List Nat := [0x555500000000, 0x333300000000, 0xf0f00000000, 0xff00000000]
def g_23 : Nat := 0x175700000000
def ep_23 : Nat := 0x4000000000000006020000000000001202000000000000145400000000
theorem epk_23 : ep_23 = edgePack 0xffff00000000 g_23 := by decide +kernel
def bds_23 : List (Nat × List Nat × Nat × Nat) := [(m_5, s_5, 4, g_5)]
theorem kn_23 : KnownBin bds_23 := by
  intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_5
theorem sub_23 : ∀ b ∈ bds_23, 0xffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_23 : ∀ b ∈ bds_23, canon b.1 g_23 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_23, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_23 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_23 : dagCheckRootsV4 m_23 g_23 ep_23 0 bds_23 (dagTraceF m_23 s_23 4 f_23) (cur_23 0) s_23 4 = true := by decide +kernel
theorem nc_23 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_23 g_23 ep_23 bds_23 0 (dagTraceF m_23 s_23 4 f_23) cur_23 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_23 : LowerBin m_23 s_23 g_23 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_23 kn_23 sub_23 gl_23 rc_23 nc_23

def m_24 : Nat := 0xffff000000000000
def s_24 : List Nat := [0x5555000000000000, 0x3333000000000000, 0xf0f000000000000, 0xff000000000000]
def g_24 : Nat := 0x1117000000000000
def ep_24 : Nat := 0x6000000000000000600000000000011120000000000001114000000000000
theorem epk_24 : ep_24 = edgePack 0xffff000000000000 g_24 := by decide +kernel
def bds_24 : List (Nat × List Nat × Nat × Nat) := [(m_4, s_4, 4, g_4)]
theorem kn_24 : KnownBin bds_24 := by
  intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_4
theorem sub_24 : ∀ b ∈ bds_24, 0xffff000000000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_24 : ∀ b ∈ bds_24, canon b.1 g_24 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_24, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_24 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x1f 1 1 1 1 4 15 5 31
def f_24 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_24 : dagCheckRootsV4 m_24 g_24 ep_24 0 bds_24 (dagTraceF m_24 s_24 4 f_24) (cur_24 0) s_24 4 = true := by decide +kernel
theorem nc_24 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_24 g_24 ep_24 bds_24 0 (dagTraceF m_24 s_24 4 f_24) cur_24 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_24 : LowerBin m_24 s_24 g_24 5 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_24 kn_24 sub_24 gl_24 rc_24 nc_24

def m_25 : Nat := 0x5555555555555555
def s_25 : List Nat := [0x1111111111111111, 0x505050505050505, 0x55005500550055, 0x555500005555, 0x55555555]
def g_25 : Nat := 0x1115155515551555
def ep_25 : Nat := 0x440000000000440000000000004004000400040000404000400040011101000100010000000000000000000
theorem epk_25 : ep_25 = edgePack 0x5555555555555555 g_25 := by decide +kernel
def bds_25 : List (Nat × List Nat × Nat × Nat) := [(m_7, s_7, 5, g_7)]
theorem kn_25 : KnownBin bds_25 := by
  intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_7
theorem sub_25 : ∀ b ∈ bds_25, 0x5555555555555555 &&& b.1 = b.1 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_25 : ∀ b ∈ bds_25, canon b.1 g_25 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_25, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_25 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_25 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_25 : dagCheckRootsV4 m_25 g_25 ep_25 0 bds_25 (dagTraceF m_25 s_25 5 f_25) (cur_25 0) s_25 5 = true := by decide +kernel
theorem nc_25 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_25 g_25 ep_25 bds_25 0 (dagTraceF m_25 s_25 5 f_25) cur_25 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_25 : LowerBin m_25 s_25 g_25 6 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_25 kn_25 sub_25 gl_25 rc_25 nc_25

def m_26 : Nat := 0xcccccccccccccccc
def s_26 : List Nat := [0x4444444444444444, 0xc0c0c0c0c0c0c0c, 0xcc00cc00cc00cc, 0xcccc0000cccc, 0xcccccccc]
def g_26 : Nat := 0x4044404440c4c
def ep_26 : Nat := 0x4400808000004400000080800040040004000400004040004000c0800000000000000000004044404440040
theorem epk_26 : ep_26 = edgePack 0xcccccccccccccccc g_26 := by decide +kernel
def bds_26 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 6, g_9), (m_8, s_8, 5, g_8), (m_7, s_7, 5, g_7), (m_13, s_13, 5, g_13), (m_18, s_18, 5, g_18), (m_1, s_1, 4, g_1), (m_10, s_10, 5, g_10), (m_0, s_0, 4, g_0), (m_2, s_2, 4, g_2)]
theorem kn_26 : KnownBin bds_26 := by
  intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_9
  · exact lb_8
  · exact lb_7
  · exact lb_13
  · exact lb_18
  · exact lb_1
  · exact lb_10
  · exact lb_0
  · exact lb_2
theorem sub_26 : ∀ b ∈ bds_26, 0xcccccccccccccccc &&& b.1 = b.1 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_26 : ∀ b ∈ bds_26, canon b.1 g_26 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_26, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_26_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xf805f003e007b81f505ea03d00f883f003de07bc07486e901d2039c17380e10dc203800ef81df01ae22a17d400a8015002a004e0c7b4257400550001 0xe0a01f0240705001d12806c4901903401c13003818014050121400444c005c5805914000a4c05490010130050130123400448c01024403c4f0009340181300401c00e0400d0240028d005a4e0169080284a00a1180a03e0100c80381e00e07405b4f016d2c05b47016d0c00a4f01693805a4b00291c05a4301690800a3f0788ec00a370688cc0594f0165380594b01651c059430165081813f05c4ec131370384cc0c12f0024ac0092702c48c0384f00e12c0284a00e11c0284600e10c0383f00c0f80383b00e0dc0383300e0c80382f0020ac0082700e08c0381f0240780381d00a92802a4600e8f803a3d016538059420161380584201c0e4060310140a404021016d7802b5a00ad5805b5200ed3803b4d01697805a520028f406a390028d406a310165780395200e524039410064f4039390064d40393101617804852012124048410060f4048390060d40483100e0740381a00e0580481500c05005c5f01716c05c5701714c00b5f016d7805b5b002d5c05b53016d4800b4f090d2c00b47080d0c03a5f01697803a5b00e95c03a5300e94803a4f00e92c03a4700e90c03a3f0028ec00a3700e8cc0495f0165780495b01255c049530125480494f01252c0494701250c0493f0024ec009370124cc0392f00e4b40392b00e4a80392700e498049250204900385f0161780385b00a1680385700a1580385300e1480384f0081380384b006128038470061180384300e1080383f01a0f80083b0020e8008370020d80383300e0c80382f00e0b80382d00e07c0481e00e0764d34f928d2e443478ecd0c00a4f8e093a3624b00291e3124389490800a3f86c8ec00a378348ce0714f7fc52de814772c50daa13f6984ed9f13766c4cd9612f0024ac0092765048d8504f5f412d660474dc10d0703f40c0ecf20373a00ccdb02f0020ac0082736408cc701f2d006c2601700404c0001f 15 32767 7 127 11 2047 22 4194303
def cc_26_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd217a00b341e582ca038e0f1c06380c407840b0806081a33d46028c0508297152a0a4c148829002e675c01b38913a824042c38501090212000048000 0x1a58412503124c01a4801a4403a40039483f14404850048180481001928038283a150019380383801a4403828039383a250039380481403a340183801828019380383803a4c02b5a02b5604b4e04b4d3d25e3c2523b15e391520194a3814901946371410193a039390193801936039310692e069220885a088563604e350423403a038390383833036038310481e0481d00938038383125c01a5801a5403a5001a48302402f15c039502b05c04810019380383801a440381001938038380381808c5e08c5208b5e08b5208a5e08a5201a4a01a4606a3e06a320895a089562d14e2c1420492e0492d0285a028562b04e0484d0483d048352a02e0482d0381e0481903812048110381000930069200383000a4806a4000a3c00a3800a3403a30039382813404810af45f05c5b05c57aa45300b5fa935e05b5b00b57a33539b35200b4f9634b00b47923439125f8f25e05a5b02a5a05a5702a568d253842528324f7924e7624b01a4a7324701a466d2435a2425923f06a3e00a3b00a3a00a3700a365823306a320595f0395b0895a0595708956039535414f4a14e0394b4714703943441424213f0093b00937039330492f0492e0492d0885f0485b0585a0585705856048533e04f3204e0484b2e04704843290422703f0083b00837048330382f0382e0382d0381f0381e0481b04819038130381204811080101f0141e1240684c008440183c0383825034018301b1241b12403a382323404938221341a1240683c038382103403830 15 32767 7 127 11 2047 20 1048575
def cc_26_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xa40e8c1a3028428181ec67711d427501c83672d942620d8025f057035c017005c016c13d78f403b08c4a2f08b81117438305240c20300003 0x10091004a2560440126970d40349e6c45ed28a59cd7b21a963349c46835c9364922e115e052b40a55af8a93114ebc29a1a4fae89e8693c01274024dad89a809340d264064b8249504926032450413580228381d030320e0540c0880a480d480028d1409a43034180201ad3005a20093c1604002512b02256140012600e0c00d2c5725062498069200d2204a40072a012122a8220381c07020064a024145015003270120e00d22048280907140940241c03814094780ad6815ab03b4e0769b4c97a91295115e9e2a40652a70a4819469a282064e8249c819380326c124c43497069220b0b416159b0272d04298074120e4241c4b036090620e0781c0e8094807090c49700d2c01a54094a00692249204615c900b8121401c0801938090700e0602e2f05c520b6bc16d482d2f05a520349406918351f06a32052b40a55a30a70394d0727a0e4d628970392d0b0b416159a8272c0420705c0e0b41c0f04819070240e0441c0806930012400e080052406a4001478028e0051a04a30090710c0d01c08402440128802502009803840 14 16383 6 63 11 2047 19 524287
def cc_26_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xb42b02b00ac2ac08d08a186272a6c366352a5014e14e04644412cc2c02c02c02442402022001e11451211010c20a1005 0x7f35c02b5400a4c4023c5624c00a3c8235e02b5a02b56813527734e5e34d8025e7e25200a3d06a3900a3506a317d1367c1357b0367a035701440693c009347835c01b544e25c7713c0392c049243805c17020048180381401a58722501601001a48712401501005d687556000b5c743503125c01a486f2402f15c4805c13010120201102072450713407014c100200f0105e35c6f3544d25c6e14c009440193c04928039203705c0e0200381c04810663506b244029446a0440094c6814400a406645002958601500693c65134009440093400a4c06a4000934603500693c009340492403814 12 4095 5 31 11 2047 20 1048575
def cc_26_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xe413804dc12ce9b206c41af0ab42a0367c19e0664590262088609a5d651160d541144350053c13a54e023800dc107c004600040000000000 0x2b5800b5001b489f3408a1500493006920048308915003930069200383005c59a145100b5e00b5d05a5e02a5a05a5902a5802a5605a528e251882507e24e01a4a01a466424206a3ea023a9e23606a320295a029565214e059420593a9d1360492e0492d0285a028563c04e088420883a9c0360382e0382d0381e048190381204811058100693c00a480192004820019200382001a586325006a4c00a4401a3c9a2389923401a30039389813404838970341e0101d0201c01002a589425000a4001a301b01001a586225000a4806a4006a3c952389323406a301a01005a688726002a54089540492c058540382c0581006a3800a3405c5e8745d01b4d9034901b458134105a5e05a5200a4d06a4900a4506a410295a0295608946059455113e059320285a0285605846058453b03e088320381e0481903812048110581004a3c0293c0383c058208e4608736c05b6408a6404a3c0293c0292c04924058640383c05820028180381405a5001944088500582000948009340582004830039305024e05a4205a3a8a2368614e601420093a009360292d089253a04e088420883a890360382e048290382204821058200281a0581600954058208625005c598c45105b5e05b5905b528b3518835005a5d02a5a02a5605a554f24e05a420595e8715d8514e0194a019465f1420693e0093a00936069320292e0292d0492a049260892504924029220885d0285a02856058553904e088420382e048290382204821058200381d0281a0281905816038150381402811782585e25001a443f14455044180107f250 14 16383 6 63 11 2047 20 1048575
def cc_26_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x9780930993008f088e818494840184007420649f3c513b023a8139823882320d31812f842d842b8423901223118111800f840e030c8304900480010700020000 0x3a40be15c049507c05c018580185404850b704c0184404938bc1340684c008440683c00838008340083004a3c02b5a02b5604b4e04b4d08a5e08a520895e0895203939039310885e048520184a01846ba036048350682e048222b0160481500b4408c5e08c5208b5e02b5a02b5608b5204b4e04b4d08a5e08a5200a4d00a4500a3d06a3900a3506a310895e08952b814db71453113d019397c1350193104849048410183d0383901835038310481d0481505b5e05b5205a5e02a5a02a5605a523124e01a4a01a467724206a3e00a3a00a3606a320395a059564614e039420492e0392d0485a058562b04e048420382e0382d0381e0481903812038110381008c5f05c5b05c5708c5300b5f08b5e05b5b00b5708b5308b5200b4fc434b00b47c134305a5f08a5e03a5b05a5703a5308a52bf24f03a4bbd24703a43bb23f00a3b00a3703a330495f0495b0495a0495705956049530494fb914e0494b0494704943049420493f0093b00937049330392f0392e0492d049270492503923039220485f0885e0485b0285a048570285604853048520484fb604e0484b0184a048470184604843048420483f0683e0083b0083a0083700836048330483204827b5026048250381f0381e0381d0693c0093401b4c0194004840019400384001a5cb3258b225401a5001a486c24003958b11540594004858b00540884005810a235001b5002b4000a3c06a3002b406b140049300483002b406a1400393003830a136002a688c26001a58692508124cae248ad2445f2400595003948ac1440885004848ab0440581005c5e00c5d05a5e02a5a02a5605a5200a4e00a4a00a4600a428023e01a3a01a36672320295a029560094a009465313e059320492e0492d0285a028560084a008463d03e088320382e0382d0381e048190381204811058100293c00a5001a48a724002a3006930049200482006930039200382000c6c02a688b26006a4c00a4800a4406a4006a3ca8238a623406a3003938a513404838a40340581001a5866250a2248602400595008850058100295800950 16 65535 7 127 11 2047 20 1048575
def cc_26_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xd180d101c12099cf8a9e644d64006400600860005f815c865c0152144220420041813d093d003d003889388034880c510c000c00080807810780048604800009 0xde014e135e02b5a02b56e035207b4e01b4a01b4607b4200a5e06a5206a4a00a4600a3d00a3900a3500a31df15edd1520794a079460693e0693d0092e009220784e078420083d008390083503831c901d2801507c5f07c5b07c5707c5300b5f00b5e00b5b00b5700b5306b5200b4f00b4b06b4a00b4700b4600b4306a5fe625e06a5b02a5a06a5702a5606a5306a5206a4f07a4e06a4b01a4a06a4701a4606a4306a4200a3f00a3e04a3de515f0895b08957e21530794f0794b07947079430093f0093b00937009330692f0692d0692b0392906927dc12506923039210885f0485b08857048530784f0784e0484b0784704843078420083b0083a0083900837008360083304831008270082600825c801f0481b270170481300b5e06b5208a5e02a5a02a5608a5207a4e01a4a01a4607a4200a3e00a3a00a3600a320895a089560794e079420093e009320492e0492d0784e048420382d008290082500821048190481107c5f07c5b07c5707c5300b5f00b5e00b5b00b5700b5306b5200b4f00b4b00b4700b4308a5f08a5b08a5708a5307a4f07a4b07a4707a4300a3f00a3b00a3700a330495f0495b04957049530494f0794e0494b0494704943049420093f0493d0093b0093a0093700936009350492f0492b04927049230485f0885e0485b0285a048570285604853048520484f0784e0484b0184a048470184604843048420083f0083e0483d0482f0382e0482b0482a04827da02604823038220081f0081e0081d03a38d82340694c009440193c03938d7134019300682c0693c03938d51340393004838d403403a3c02b5a02b5603b4e03b4d05a5e05a520595e039520194a01946d2136039350692e039220585e058520483904831038164601505c5e05c5205b5e02b5a02b5605b5203b4e03b4d05a5e05a5200a4d00a4500a3d06a3900a3506a3103949039410193d0393901935039310585e05852ce04dcb0453103d018397a035018310381a0381600b4403a48cf244ce15c019543114c0194801944039402b014cc25c03a507a15c019580195403950cb14c019440484003a38c92340694c009440693c00938009340093005c5f05c5b05c5705c5300b5f05b5e05b5b00b5705b5305b5200b4fd634b00b47d334303a5f03a5b03a5a03a5705a5603a5303a4fd124e03a4b03a4703a4303a4203a3f00a3b00a3703a330395f0595e0395b0295a039570295603953039520394fd014e0394b0194a039470194603943039420393f0693e0093b0093a009370093603933039320392f0392e0392d0585f0585e0485b058570485305852cd04f0484bca04704843c803f0083b00837048330382b0382a04829038270382603823038210381703816b501504938c61340684c008440183c04838c5034018300682c03a38c32340683c04838c20340483004948c0144b805c018543104c01848018440484046024 16 65535 7 127 11 2047 20 1048575
def cc_26_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xc401c381c380c105bc0abb81bb80bb80bb01bb00ba81ab9e864b8581800b8000788f6a9c55aa54825480479a1c571b020a220706068105030108010000810001 0x194401c1800b161ea2980394001c203f00c005ad0fe5607a12e00e941fa2b80195800caa00e54009030fb01401c24006911ea028f935e015ad00ad59f06a401b4e00da5006d1803684f725e03d290028f40d47200a3503518bd8579e82a40194a00ca30064d80326a0792e03c91006138030843103d01c1c9e80d407062cc01d1780a80717c038bc01c5b0162d00715c038ac01c5380a29006d7c036b601b5700da9806d3c0369c01b4d0052fc009780f4b600a5703d2981e9480149e00a4d00d258069240148e00a4500d2181a9040147e01a3b0051b8068cdfe2be0895b044abbe854c0329ef314d00ca58065240328e0194500ca180e5040327e0193b00c9b8064cc0f25e0092b0049381e48c110be0485b0442b81214c0309e0184e768268060fc0307c0183b00c1c8060cc030640483103c178020ac0104e048236500f81206c5c02e0481300412012521e22882d1241882600e120070880484003c1e0020d007058eb02400daa01e93001488019541609a0124a1de2480784c0042200e0f1d40680382c024141dc0900704008b5e015ad00ad58116a401b4e025a68229780f4a400a3d0351c8028d40d4623113d01c9c9f04d4072620885e024290061280309201846024208060d80306a0782e024110120685602c01b4f03da5806d1c0f68606a4f0452701a92c0d48e06a430352101a8fc0347600a370351982253c1129608947044a181e4fc032760193703c9981a4bc0d256069270349181213c0909604847024218120fc0307601837024198120bc090560082700c1181207c0903604817024098024e00907008b5e045a9022978054b402a56045290c49380349401a463b92101a8f80147400a3603519022568112aceb14e750a10124b80925a0382d00c1480e09403042048190240880717c118bc08c5b00e2b82314c118a400b5f045af01ed6c016ae07b53045a9002d3c0369600b4703da182297c114b608a5704529bc093c0349601a477712181e8fc0147600a3703d1981257c112bc0495b024ab81254c092a40494f024a680652c032940194700ca30125140927e0793e0049d8024dc0926604932024978124ac09254049271489301248c090be0885e0242d80a168090ae02856024298121480909eed04e024268120fc0d07c0483d7601e0020ec01074008370041b0120d40106804833024190120bc0705c0482b0241501209dd204c0482301c1100607c0303c0181d0052600a1000d8bc06c5d00da681ed240368a07b410052f0029640d4a400a51035280029380149a00a4c005248029140948400a410351d0028d9c229a03949738a280e504110ba088550042680a1240108a0084103c1f01e0c801052048217092e0169600b4a806a5001c9437c49001070039286f0920020a007470dd2340349e00e4e1c8268039300240c38c0500705002a48 16 65535 7 127 11 2047 21 2097151
def cc_26_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xe506e500e481e480e480e401e400e381e301e281d49cd480d382d282cf07ce81c219c200c083c080c080bb8ab11588d172ac5fa649ac21511e850e2103160006 0x1dae1f44f2242600485800c2a0cc0500707002b488c00a002930012491d45e0162d00b15a388a401b4d025a4806d14096831b25e8d1290029340d49200a4503520c6457a2e2a47d14e188a6c584fa2a2640092a00493006134070920184501c20b3c0747e02b1314c0049200e4e00107003a4889122338570622980793c0049a4440500947804c5e0262e806d341169408b4600da2c3c974054b402a560452a8069340549402a4600d228069100947c04a3d044af0225480d292069411d826822114070520382102c9c00e0e00706002a4a015230128f80947a0894e044a142c0e6140620582901c1080ad68056ac04b4e025a6822978114a40393901c98822178090ba0184a00c234340d80906a0682e02411012074090350c0160240ac24050038be08c5b00e2bcd914e6a6bf3235e045ad80ad68116ae02b56981a9cb0d480969e04b4e025a680297e564bc07a5b0052b81e94e544a400a4f00d2580291c0f48600a3f0051e81e8ec0d47200a370051a81e8cc0d4632915f044ad82255e4a2a72414f00ca580651e462872113f3c89ec7c4ec072731e1378a09ac404cc072620792f0049580249c0f2460885f8702f01216c110ae048538402900612c030940484900c23806118090860484100c1b8060d80306a0782f03c170020ac0104e0482303c1133407c09036b901a1f00b8c80580902601b4f00da7006d2c0368e01b4302da100293c0b49c05a4b0052381690c0b48400a3f00d1d8028dc034660394f01ca580e51c072860193f00c9d8064dc032660392f0049580249c072460484f0242581211c090860183f00c1d8060dc030660482f0041580209c090460381f01c0d80e05c0702608b5e03da9022978054b402a56045290069380349401a4600d2101a8f80147400a3603519022578112b408956044a9006538032940194600ca101e4f8012740093603c990064b80325a0184e00c2100e0b4090520382502410812074090320481502408806d3c0369601b4700da180293c1149c07a4b0052381e90c0f48400a3f00d1d8028dc034660894f044a582251c112860193f00c9d8064dc032660792f0049580249c0f2460484f0242581211c090860183f00c1f0060ec0306e0183300c190120bc01056008270241181207c09036048170240980717c038bc01c5b00e2b80714c118a400b5f045af01ed6c016ae07b5303da9002d3c0369600b4700da182297c114b608a570452980693c0349601a4700d2181e8fc0147600a3703d1981257c092b604957024a980653c0329c0494d00ca380651403286019420249f8024ec0126e04933024978124ac0924e0492300c2f822178030b60185a00c2b80a158030a60185200c238061180308a0183f0341f0020ec01074008370041b0060cc030640182f01c170060b60c0580182b00c1500609e0a04c018258201200608c030440181f0240f006074036a002b400051e01a8c00506001c5d00e2a806d78036ba01b4e00da5006d180368408a5e03d2c81e9480f4a207a500051e81a8e40146a06a31044acbf8545f027a039398109a80e4c4110ba0885500c2700612403084048410441e80a0e41106a0283103e2f003174036bc02b5a00dab022d480169c00b4a005a3002d080347c01a3d7b89e8064e40326a0393100c1f0220f40305c0182900c11012084038b805c5800e2a3e1141ec29803940 16 65535 7 127 11 2047 21 2097151
def cc_26_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xa402a400a106a100a002a00088305ed3598a560755815482479a470144064381438043013a122c1c1c20178917011681150310890c09068b0601038503010006 0x2806813f2309f1224f44f0012690a04c01c0e012040050513b024045a780ad2c0568e08b43005278229380549600a47045218229080147f4923b0051bd208cc1129e0294b014a382250e8c27f4513ba089bcf04ce7425e0092b00493ce448c0909e0284b0142500a11c0508c048430241fc240f80907604837024198120c80905e0082b0041381208c0903e0581e0140d81205c09026048120462f80b16c058ae08c53005af822d78056b600b57045a9822d480169f6334b005a3d84d0c0b4be02a5b0152b81694ebc49e05a4bad12381690eae47e00a3b0051b8168cc092be0495d014ad80a568052ae02956024aa81253e1029c0494b024a381250c092840493f0049d8024dc092660492f02c970124ac0924e049230249101217c110bc0485d02427d54138090960184a0242380611809086048420241f81a0f8010760083a0041b8020d809066048320241780e0b80905b5202c024158120a80904f4b02602412ce009009046038220140f80a0780503b3446c016320131700569804b48015a2022d000f4c0048389881a022da25e6c002b54025a643c1b0030b804850005aa006d300508008c5e97a2e822d66686a201b4d025a4806d140968208a5e045290029340d49200a4503520c74534072933314501ca0822174110aa0184d014248061140508204839024188028e25e8d808c640262e022d700569931034005aa0028f0116bd2f35d045a7022d34114bc08a520051e81a8e40146a06a314089e80e4e65c26a03931024248121065a06c0883503e2f003174114bc02a5a0152b0229480149c00a4a005230029080947c04a3d4009680e4a63624a039210442f022148010940084600c1d0120e40306c0483100c13006094110343d01603e2c81f144116bc02b5a015ab022d480969c04b4d0052f0029740f49a07a4503d1e81a8e40f46a06a313f09e80e4e63426a039310442f022148030940484900c230121040306c018350341701a088110343c0168e9ae016d600b6a88135001c9c4644d0760b8048500440c00a4e007090039388c09a0060e00749117244940a600e5224e28803940044140120624c02803b4c025a400ed1062680039488b0a20120e2440683601401d244549106229803948024a200e5000f278009341a8120120622202800a38209ae00ed32402907d1449101a44c4d24049803a403e0a20d00900903001814 16 65535 7 127 11 2047 21 2097151
def cc_26_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xaa26a41a8069c19d2a7019b064c89301e5a7901e404fa93814a111c347010853f0c42f10003820e003800c0824308041c107000070000000 0x12522c02880592ca8826012122be0880484001c1653c090030894201401ca000b5a2baac15c15c024a856c170030b0018540242800e0b29a0493b014004940124e2b22680683c0241c5600d0090600382ca6012023178118a408b5e00dad006d58116a404b4e025a6822978114a400a4d005228028f40d47200a3503518d444f4072735613501c98812124090820183d0141c8060d40506205b4f015a580ad1c0b68600a4f02d2700a92c0148e05a4302d210028fea847600a37a991980e53c052960294701ca180e4fc072760393701c9980e4bc012560092701c9181213c0509602847024218120fc0907604837024198120bc01056008270241180e07c07036038170140980a0e29c4880693c0049a0124900327004838a381a00b160092814e130a102601210001250048289d812016d780b6a405a5e0152d00a9580b4a55124e00d2500691aa048406a3e0051d0028d80d4640595e014ad00a5580b2a54f14e02ca55345180b2854c13e0049d0024d80b2640492e0249680a168050ad0c04e0242100e0b80705a0282901c12812088050420282001c0f0120740b038048190240a80e0480902204810024145280900507147034858260120600b029401409f89800b162888a000a4ca19204f84c28409802840 14 16383 6 63 11 2047 21 2097151
def cc_26_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xf1aac951b42aa028a000a0009f02882e732a730072026d0a6b836a826a806903630c630063004e2a4e004e004d02362e09d909010900040a0400010600810001 0x2b4f015a580ad1c0568600a4f0052700a92c0548e02a430052101a8fc0d47606a370351980a53c0529602947014a18164fc0b2760593702c998164bc0b2560592702c9180a13c0509602847014218120fc0907604837024198120bc09056008270241181207c09036048170240980b17c058b602c5701629802d7c056bc02b5b005ab80ad4c056a400b4fc19a5802d1f0068602a5f0152d80a95c054a605a4f02d2581691c0b48605a3f0051d8028dc0b4660295f014af012574052ae02955014a980a5480929e0494b024a381250c0927e0093b0049b8124cc0925e0492b0249501249c0b24c049230142b80a158050aa0284fbf82700a12c030940284700c2300a10c050840283f0341f00a0f6fc0780083b0041d0020dc0106c028350041a00a0cc050640282f01c1700a0ac050540282702c1300a08c050440281f0240f00a0740369e01b4b00da3806d0c0149e02a4e0152580291c0548602a420051f8068ec0146e01a33014a780a52c0528e0294300c9f8064ec0326e0193302c978024ac0124e059230142780a12c0508e0284300c1f8060ec0306e0183303c178020ac0104e0482302c0f81206c0b02e048130162f00b168058ac02c5200daf00ad68056ac01b52015a700ad34054bc02a5200526dd49240148b722410051e81a8e40146a06a3102ca68165240b28a0594102c9e80e4e40b26a039310142f00a1481109a04849044228121041107a018390441a8060c40b03405816024145e40900569e02b4b015a380ad0c0149e02a4e0152580291c0548602a420051fde88ec0146f78233014a780a52c0528e0294302c9f8164ec0b26e0593302c978024ac0124e059230142780a13805096028470142180a1081107e0483b0441b8120cc1105e0082b0041381208c0b03e0481b02c0d01605c0b02c04813015a780ad2c0568e02b43005278029380549602a47015218029080d47e06a3b0351b81a8cc0529e0294b014a380a50c0b27e0593b02c9b8164cc0b25e0592b02c9381648c0509e0284b0142380a10c0f07e0483b03c1b8120cc0d05e0082b0341381208c0b03e0481b02c0b81204c0168000a4c00e365d5180016d806b60ba1360069a0054c801a60b68b65a85800148804828b8012002d300149970350034a85a4140038d972460005b601ad82e24d802a680153201a982d82d968160024145bc0900569e02b4b015a380ad0c0549e02a4b0152380a90c0b47e05a3b02d1b8168cc0129e0294e014a580251c05286029420049f8164ec0126e0593300497db44ac0124f6c1230142780a12c0508e0284302c1f8120ec0b06e04833044178120ac1104e048230440f80206c0102e04813024145a40900569e02b4b015a380ad0c0149e02a4e0152580291c0548602a420051fda88ec0146f68233014a780a52c0528e0294301c9f80e4ec0726e0393301c978024ac0124e039230142780a13805096028470142180a1081107e0483b0441b8120cc1105e0082b0041381208c0703e0381b01c0d00e05c0702c038130162f80b178058ba02b5f015af006d76f86b802b5b015ac80ad5c036aa02b53015a95ecd46ee6a002b4f015a580ad1c0568600a5f0152f002974014b802a5b0152c80295c014aa02a530152901a946ec4a000a4f0152700a92c0148e02a43015210028fee647600a37b711980a57c052bc0595db58ae00a56c052b202957014aa80a54c052a403951b38a800a53c0529602947014a18164fc0b2760593702c998164bc012560092702c9180a17c050bc0885d0142780a13805096028490142180a108090820883f0241d8220dc090660882f0041580209c090460581f0240d8160680b02e0581602409d280500927165134034260021100307804838b201a0060c2a8059490240341e0120e2c406804830a98165200928e02803938 16 65535 7 127 11 2047 21 2097151
def cc_26_12 : Nat → List (Nat × Nat) := unpackCursorV4 0x8f4e426a9f934d15768012fc897d02aea043a79e078a39a51802880934209a004b04258012a048c12460022c090a18850042011f8305f3c2e02140609c084c041e10001e 0x5b5e015ad00ad580b6a401b4e01da68169780b4a400a3d0351c8028d40d4620595e01ca9006528032920194601ca08064d80326a0792e01c910c40f4090727a0350241880e0748c02a01b4f02da5806d1c0b68605a4f02d2701692c0b48e05a4302d2101a8fc0347600a370351980e53c072960394701ca180e4fc032760193701c9980e4bc072560092700c9181613c0b0960584702c2181e0fc030760183703c1981a0bc0d056068270341180e07c070360381701c09816d780b6a40595e014ad00a5580b2a43114e00ca5006518ee2840693e0049d0024d80d2640192e01c9500e498032440585a02c2b444139de0840382e01c1100e0780703a01c5f02e2f01716c038ae05c5302e29002d7c0b6bc05b5b005ab816d4c0b6a400b4f00da5802d1c0f68603a5f02d2f00e96c074ae03a5301d2900e93c0749a01a4b00d2500691c0348c03a4501d1f81e8f80147600a3701d1980e8c8072be0595e01cad80a568072ae0295601ca980e5480729f9e14e01ca680e4fc0d27c0393dce89e0024ec01274009370049b00e4d4012680393301c990064bc0325c0192d02c2f81616c0b0ae058539182780612c0308eee04303c1f8020ec0106e0783301c1780e0b407056038272201280e08c0703e0381d01c0d8120640702f9c01501c0980e044014980294002e2f01b1740369a07b4900da281ed04014bc00a5902d290029440d4a000a4e005268029300149200a4501d210029040d47400a3602cae8165540129a02949004a28025040f27c059320049480e4871009a04849cd0228121040725000b5e035a901ad280168d8825e0152d00a95b304a407a4e00d250069180f48400a3e0051d0028d8014640794e03ca10024b4012520092501c90e1c17ab20a40784a03c230020f8010640682e03416af00688602c07c5f02e2d81715c0f8a600b5f005af002d6c016ae00b53035a9002d3c0169606b4a005a3802d180168606a5fcc92f01696c054b405a570152b01a94c0d4a406a4f03d2701a92c0349406a4700d2301a90c0d48400a3f0051f00e8f40b2be0395b02cab80e54c0f29e0794e01ca581e51c07286079420049d8024e801272009370049b0024cc0726200927004930024970c0be0585b02c2bd5c14c0f09e0784b03c2381e10c0107e0083b0041b8020cc0d05e0682d034158120a40d04f97025034118120840703ebb01b2100b80e04c016bc05b5203d2700e9080b2bc0295a014ab0165480f29c0194a00ca301e5080127c0093a0049b0024c80125c0392a004930024880b0b40585603c2701e1080107c0083201c1700e0880703c0381d02e2f81716c0b8ae05c53005af802d78016b600b57005a9816d480169e00b4b005a3802d0c074be03a5b01d2b80e94c0749e07a4e01d2580e91c0748603a420051f80e8f40147600a3a0051b8028d80146a0395f02caf00e56c052b403957014ab00e54c072a40394f03ca700e52c032940394700ca300e50c072840093f0049f00e4f40125e0092e0049681617c0b0b60585702c2981e13c0f0960784703c218020fc01076008370041980e0bc070560382701c1180e07c0703a0381b0240c80e05f2a02a0381301c08806520016b806b50c992e006960114a801a5002414648093204b806a580452a01a940054918e35c045ac022d51026a05115c01ca80120e31a0680581c00da2007170118b001c54c5a286281300908002948c412e01a960114a806a500241461c090098be04c5e0262e822d7c056b602b57045a9822d3c0369a08b4b045a4822d1c0368a08b43961a080297c114bc02a5b0052b82294c114a400a4f0052682292c0d49200a470052282290c0d48200a3fc891d8028df1e4660595f014ad80a55c0b2a60894f478a681652c0729208947044a281650c072838c13f02c9de244dc0b2678612f0049580249c0b2460285b0142d012164050ae02856024298121440508e02846014228220fe1c07c0483b0441b8120cc110640882f0041580209c090460581f02c0f01206c1102e0481302c090028d00d0980084400c1e00a0e308068018300341e0028d00927182134034260021100d07802838c081a00a0c0058b402c5600daf00ad68056ac01b52015a700ad34054bc02a520051e81a8e40146a06a3102ca48165040b27a0393902c9a80e4c4050bc02852024248121040307a0483900c1a8120c40903405816 17 131071 7 127 11 2047 21 2097151
def cc_26_13 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e9047206203310008741c3a021d01098a7f8abf215f802f9067b033d605eb00f58073ce39e01cd04e3075d68a92b1234c7bac29a894214804235161a408d2004b3c004b 0xb8b207c5102daf00ad68056ac05b5201da700ed34014bc00a5d03d2681e9140f47a06a3903d1a81a8c40b2bc0595200ca500e5240328c0394100c9b0064d40d25c059223f01e8120e75e06a0483102c0e9480540747803c5e01e2e806d340b69405b4600da2ef4974054b402a5602d2a8069340549402a4600d228069100747c03a3d02caf0165480b292069412882681611409052048210449c0120e00906002a4a0152300e8f80747a0594e02ca16e40e770062088290241080ad68056ac03b4e01da68169780b4a40595e01cae8065280328dbb13601c9a81a4b807244048390241880e0740703403816dd00aedc050ae6b804b4c8b09a6d0120f6089ad034da0a6012500982487a04401c16006090096980394800ca21ec0f3580604b01401c9c638d78056b402b56d89a900ed380369401b4601da16c097b5e4a400a3d0351c8028d40d4620193d01c9c8064d4072638d05eb0029488139e20847b03e1881e8020a80104cc001a2a80b6b40f00104804948d60a22e0170620980783c0041a3ac090038be05c5b00e2bf2914f926bfc635e02dad80ad680b6ae02b56e21a9f00d480769e03b4e01da680297f7e4bc05a5b0052b81e94f7c4a400a4f00d2580291c0f48600a3f0051e81e8ec0d47200a370051a81e8cc0d4620595fde0af00e56c0b2ae03953db0a900652c032940394900ca3806518072860394100c9b8064d80326a0792f03c970024ac0124e0392303c9163017c0b0b605857af029c9013c030960184778021ed40fcf207bb303b0241cec80df5c06bab0330241881e0bc010560082703c1180e07da203abf01b2a00b9280540702601b4f00da7006d2c0368e01b4302da100293c0b49c05a4b0052381690c0b48400a3f00d1d8028dc034660394f01ca580e51c072860193f00c9d8064dc032660392f0049580249c072460484f0242581211c090860183f00c1d8060dc030660482f0041580209c090460381f01c0d80e05c0702605b5e02da9006938034840595e014ad00a5580b2a40194e00ca5006518032840693e0049d0024d80d2640392e01c9500e498072440585e02c2d0161580b0a40184e00c25006118030840783e0041d0020d80f0640382e01c1500e098070440181e00c0e806d3c0369601b4700da180293c0b49c05a4b0052381690c0b48400a3f00d1d8028dc034660394f01ca580e51c072860193f00c9f0064ec0326e0193300c9900e4bc012560092701c9181613c0b0960584702c218060fc030760183700c1981e0bc010560082703c1180e07c070360381701c0980717c038bc01c5b00e2b80714c0b8a400b5f02daf016d6c016ae05b5302da9002d3c0369600b4700da180e97c074b603a5701d2980693c0349c03a4d00d238069140348601a4201d1f8028ec0146e03a3300caf816578032b60195a00cab80a558032a60195200ca38065180328a0193f0349f0024ec01274009370049b0064cc032640192f01c970064b40b0be0585b02c2b81614c0309e0184b00c2380610c0f07e0083b0041b81e0cc0705e0382b01c1380e08c0303e0181d00c0d80606809033a901800c0b80605b5002ba701400c09806044036a002b400051e01a8c00526001c5d00e2a806d78036ba01b4e00da5006d180368405a5e02d2c8169480f4a207a500051e81a8e40146a06a3102cae8165540329c0194900ca100e5040b27a0293902c9a80a4c40b0b35d051c581e8120e74a06a0483102e2f003174036bc02b5a00dab016d480169c00b4a005a3002d080347c01a3d00c9f0164f40325c0192900c9100e4874207a0183900c1a8120c407291a245e0162d00b15b168a401b4d00da4806d1403683a125e03d290029340d49200a45035208c4534072927c14501ca08064f8032658a05eae0290061180308a0183a00c1b01e0b80f044be01a2400b00717c038bc01c5b0162d00715c038ac01c53d2229006d7c036b601b5700da9806d3c0369c01b4d0052fe8c9780b4b600a5703d2981e9480149e00a4d00d258069240148e00a4500d2181a9040147e01a3b0051b8068cc0b2be0395b02cab80e54c0329e0194ecf0a68064fc0327c0193b00c9c8064cc032640393103c978024ac0124e03923c482f81616c0b0af5a05300c27e80134030960184900c23806114030860484100c1f8060ec0306e0183303c178020ac0104e0782301c0faf406c8e02e03813 17 131071 7 127 11 2047 21 2097151
def cc_26_14 : Nat → List (Nat × Nat) := unpackCursorV4 0x9aaa9884812f8100800280007f027d837d017c81790779007900780278007506740274005c3032d32d8a2a07298128821b9a1b0118061781170117000e12001c 0x16d3c0569602b4702da180293c0b49c02a4b0052381690c0b48400a3ff011d8028dfbe4660394f014a580a51c072860393f01c9d80e4dc072660392f0049580249c072460484f0142580a11c090860483f0241d8120dc090660482f0041580209c090460381f01c0d80e05c050260693c0049a3f01100702805b5e02da900a968054adba24e01d21016578052b40295602ca94a05380329401946ee8a101a4f801274009360349900a4b8072540492901c9300a488072420292002c2f00a168050ac0585293027022129f608c088427181f0020e80106c0883201c1700e0a8090520882801c1300e088070420382001c0f00e07407251db1240149c4604d3724980382c0441274c103a406002c58eb228002933aa480f514c014a07440c3a6681d2230dc126744513a0078008340241400e08005250de12402da780ad2c0568e05b43005278169380549600a4702d218169080147fda23b0051bf648cc0729e0294b014a500a51c0528c0394301c9fedc4f8072760393701c9980e4c80725e0092b0049380e48c0b09e0284b0142381610fb007fd703bea01bf3c0cf9c05e0082b00413f3408c0503e0381b0440c80e05c070260381102e2f80b16c058ae05c53005af816d78056b600b5702da9816d480169fe534b005a3f8cd0c074be03a5d0152d80a968054ae02a5601d2a80e93f6c49c03a4b01d2380e90c0748403a3f0051d8028dc074660395f02caf00e5740729fe114e01ca58065280728e0194601ca180e5080727e0693e0049d8024e80126e0093601c9980e4c80525e0292e0149681617c050b60285702c29c9413c11096fa04704421b880fc01076008370441980e0bc070560882901c1380e08c070420381f01c0e80e06c0703404819ef00c00e05c0702ddc015e600a00e04c07023c846c0163200f1700569803b48015a2016d000f4c003938e289a016da3866c002b5401da66f45b0032b803950005aa006d300528005c5ee1a2e816d67906a201b4d01da4806d140768205a5e02d290029340d49200a45035208165740b2aa0194d014a4806514052820393901c98e3813409093c7045024208028e3868d805c6401e2e016d7005699c5134005aa0028f00b6bdc335d02da7016d340b4bc05a520051e81a8e40146a06a3101ca480e5078426c059354081e8120e78206a0483102e2f0031740b4bc02a5a0152b0169480149c00a4a005230029080747c03a3d02caf016548012940094600c9d00e4e40326c0393100c930064950005a04829d80128120840b03a53015 16 65535 7 127 11 2047 21 2097151
def cc_26_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xc02aac28ac00ac00ab02942e7f2a7f007e02790a77837682768075036f0c6f006f005a2a5a005a005902422e15d915011500100a10000d060d00001a00000000 0x369e01b4b00da3806d0c0149e02a4e0152580291c0548602a420051f8068ec0146e01a33014a780a52c0528e0294300c9f8064ec0326e0193302c978024ac0124e039230142780a12c0508e0284300c1f8060ec0306e0183303c178020ac0104e0782301c0f81606c0b02e038130162f00b168058ac02c5200daf00ad68056ac01b52015a700ad34054bc02a5200526fdc9240148bf42410051e81a8e40146a06a31014af00a5480b29a0394902ca280e5040b27a0193902c9a8064c41109a08849044228221041107a048390441a8120c40b03a0881501c947ec4900569e02b4b015a380ad0c0149e02a4e0152580291c0548602a420051fff08ec0146ffa233014a780a5380529602947014a180a5080b27e0393b02c9b80e4cc0b25e0092b0049380e48c0509e0284b0142380a10c1107e0883b0441b8220cc1105e0082b0041382208c0703e0581d02c0d81605c1102a03813015a780ad2c0568e02b43005278029380549602a47015218029080d47e06a3b0351b81a8cc0529e0294b014a380a50c0b27e0393b02c9b80e4cc0b25e0092b02c9380e48c0509e0284b0142380a10c0f07e0783b03c1b81e0cc0d05e0682b0341381a08c0703e0581b02c0b80e04c0168000a4c00e367dd180016d806b60fb1360069a0054c801a60f78367b01800148803928f9092002d3001499f2350034a87ac140038d9f4460005b601ad83e64d802a680153201a98007251f1124f70367a81800569e02b4b015a380ad0c1149e08a4b0452382290c0547e02a3b0151b80a8cc0129e0894b004a382250c0127e0293e0149d8024dc052660293200497fbc4ac0124fee12302c2780e12c0b08e038430141f80a0ec0506e0283302c1780e0ac0b04e0382302c0f80206c0102e0381301c947ac4900569e02b4b015a380ad0c0149e02a4e0152580291c0548602a420051ffb08ec0146fea233014a780a5380529602947014a180a5080b27e0393b02c9b80e4cc0b25e0092b0049380e48c0509e0284b0142380a10c0907e0483b0241b8120cc0905e0082b0041381208c0703e0481d0240d81205c0902a038130162f80b178058ba02b5f015af006d77fc6b802b5b015ac80ad5c036aa02b53015a97f4d47f26a002b4f015a580ad1c0568600a5f0152f002974014b802a5b0152c80295c014aa02a530152901a947f04a000a4f0152700a92c0148e02a43015210028ffea47600a37f811980a57c052bc0595d014a780a5380529602949014a180a508072820593f01c9d8164dc072660592f0049580249c072460285f0142f022177da0b80285b0142c80a15c050aa0285301429012147d20a00284f0142580a11c050860883f0441d8220dc110660882f0041580209c110460381f02c0e81606c0b02e0881501c09f6c05007471e7234034a60025100327803938f309a0064c3c0031da0140349e00e4e3c826803930ef80c7640500b8bc05c5202daf006d68036ac05b5201da700ed340b4bc05a52005268029140147a06a390051a81a8c4072920394100c9e80a4e40326a029319401e8120e7c406a04831 16 65535 7 127 11 2047 21 2097151
def cc_26_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x898044c020a38ddcf6ec036e11b700d984654f32a019206c8815ccf2e6017006b781544f20d2d060082813f441fa00f908554f2a4094618a202508126440f67851540051 0x2d7806b5264c97802a5a00a95a1e25200293800a4a00291801a420028f800a3a0028d800a328744b4039292644940392164817965052006128018460020f8008320060b80182d3180689701600717c01c5b00715c01c53002d7c00b5e002d6c00b57002d4c06b52002d3c00b4e002d3400b47002d1400b43006d0801a5f88897801a5b00696801a5700a95801a5300694800a4700291800a450028fc00a3e0068f60a15f81456df515779454c0194f00652c0194700650c0093f01a4f40093b0024dc009350024cc0192f0064b40192b00e4a40192787c494019230064859105f60c16d7305758c14c0184f00612c0184700610c0083f01a0f40083b0020dc008350020cc0182f0060b40182b0120a40182787009401823006084d601f31006c9601709004c01b4c0029321a04c01210001b4c0029321814c00e50006c5e01b17407b5901ed4400b4d002d2401b45002d0400a5e00296406a5200294406a5000293800a4d00293000a4900291401a4200290401a3a0028da0914d00e5261914500e5059004d01212617045012104069240120a21502401a49000b5e01ad4801b4a002d1a0925e00a96802a5685094800a4e00692800a4600290800a3e0028e800a360028ca0415a7c45580794e01e5080093e0024c80692e01a4b61302d0120a493025012084c301908c044039288444900682401a09000b5e01ad4801b4a002d199025e00a96802a5684094800a4e00692800a4600290800a3e0028e800a360028ca0f12d00e4a49312500e4858205a5bc1580784e01e1080083e0020c80682e01a0b4d401e08804801c5f01f16c01c5701f14c00b5f002d7800b5b002d5c00b5301ad4800b4f002d3400b4b006d2800b47002d1800b4501a97e1625e01a96c02a5a01a95c02a5601a94c06a5200293c00a4e00293400a3f0028f801a3d82057e0215b7c055de315301e53c0194b00651c079430024fc0093b0024dc0093301a4bc0692d01a4ac0392901a49e1212501a48c0392163c17d8005b5b815d6105301e13c0184b00611c078430020fc0083b0020dc0083301a0bc0682d01a0ac0482901a09e0e02501a08c0482134c07cc101b24805c2001300652000b5c01ad420c25c00696005a540069400392882c4920925c01696005a5401a94003c5f00f17803c5d016d7c02b5b00ad5c05b53016d3c01b4d016d2c05b49016d1c01b45016d0dc034100297c05a5e00a96c00a5701694c05a5200293c00a4d01692c05a4900291c00a4501690c06a410028fe0a23b0028de0823300a56c0295a00e5640295700a5580395300e5440294700a518029450164fdbc13e00e4ec0593700e4cc059320164bc0092b00249c0392301617c0285b00a15c0585301613c8f04d01612c0484901611c0584501610c048414a40fc0883b3fc0dc088333940bc0082b00209c0882300e07c0581b0220640581700e04c058110028d00694c0025100193c00a4e2061340064c00693c0028d003a388108d00694c0025100693c00a4e20313400a4c002c5a00b15801b5e00ad6802b56006d4802b4e00ad3402a5e00a94800a3d01a8e400a3501a8c40295e00a5480394900e5040193d00e4e40193500e4c4088490221040883d0120e4088350120c40381d02205402b4f00ad2c02b4700ad0c00a4f00293802a4b00a91c02a4300290806a3f01a8ec06a3701a8cc0294f00a52c0294700a50c0393f00e4ec0393700e4cc0392f00e4ac0092700e48c0284f00a12c0284700a10c0783f01e0ec0783701e0cc0682f01a0ac0682701a08c0381f00e06c0381700e04c02c5f00b16c02c5700b14c00b5f00ad7802b5b002d5c02b5300ad4800b4f814d2c00b47808d0c02a5f00a97803a5d00a95c02a5500a94c02a5200e93c03a4b00e91c03a4300e8fc00a3b0028dc03a3300a55c0295600a5540294f8045380294b006528029470065180294300a5080293f01a4f80293d8004f00093b0024e8009370024d8029350024d00293300a4c80292f00e4b80292d00a17c0285b00a15c0285302213c0884b02211c088430220fc0083b0020dc0883300e0bc0382d00e0ac038270220940382300a07c0281d00a06c0481900a05c0881500a04c02811 17 131071 7 127 11 2047 22 4194303
def cc_26_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xc5c3e2e02f6435252a20e4d676444f0da973e639e01ac46d6006251a61650a4c722638c09be10de026d042ad7956008b4045801ad0084a440041f020711038001c00001c 0x716002c50012d322b2600221412d03c0220c001b5e00ad6802b56006d4802b4e006d2804b49006d1802b42022d0402b4002297808a520028f406a390028d406a318f44f4039392b44d403931022178088524c413804849022108048414b40f80883d0020a800826022068ab01600717c01c5d00b16c02c5a00715c02c5600715401b5f006d7801b5d00ad3c02b4e00ad3400a5f8e497802a5b01e96400a5701e94e2f25201e9462a25000293c01a4b00291c07a430028fc00a3d01e8ec06a390028dc00a3501e8cc06a3101657c0295b00a55c0595372853c0194b0165240194701650c0594190c4fdc013d0164ec039399084de401350164cc0393101e4bc0092b00249c0592302217c0285b00a15c088534d813c0184b0221240184702210c088418fc0fd2c03d0220ec048398f80de3c0350220cc0483101e0bc0082b00209c0782301607c0881b2a805c0581300b17800c5d00ad7801b5d002d3800b4a002d1800b4200a96801a5900695801a5100292800a460068d801a350064f4039390164d4019310064a4059210060f4048390220d4018310060a40882100b17800c5d01f17001b5d00ad6802b56006d5400b4a002d1801a5e00697400a4e00292800a4600290802a3e00a8f4059390164c40592d00e4a40592500e484088390220c40882d0120a40882501208400b4f8dcd3800b4d8e893c02a4b00a91e392430028fc00a3b0028dc00a3301653c0294b00a51c059430024fc0093b0024dc009336fc4bc0592b68c49c0592302213c0284b00a11c088430020fc0083b0020dc008334ac0bc0882b40009c0882301607c0881b2a405c0581300ad3c02b4b00ad2402b4700ad0c07b4100293c00a4e00293406a3f01a8ec06a3701a8cc0294f00a52c0294700a50c0593f0164ec059370164cc0592f0164ac0592701648c0284f00a12c0284700a10c0783f01e0ec0783701e0cc0682f01a0ac0682701a08c0581f01606c0581701604c02c5f00b16c02c5900b15c02c5301f14400b5f002d7800b5d002d5c00b55002d4c02b52002d3c00b4b002d1c00b4300295c00a5600295402a4f01e93802a4b00692802a4700691802a4300a90800a3f0028f802a3d8dc8f00295f00a56c0295700a54c0594f01652c0594701650c0093f0024ec009370024cc0292f00a4b40292b00e4a4029270164940292300a4840285f00a16c0285700a14c0784f01e12c0784701e10c0083f0020ec008370020cc0282f00a0b40282b0120a4028270220940282300a0840581f01606c0581701604c00b5e016d4806b4a002d1800a5e00a96800a5600294807a4e00692801a4601e90800a3e0028e800a390028d800a320168c402a3001657805952016528079460024f8009390024c80393101a4b80592d8d40b40482929809404821016074a5015002d7806b5201ad2800b4600297802a5a00295800a5201e93801a4a00691807a420028f800a3a0028e400a360028c806a3100a8c23312d00e4a4a612500e4840885e0221480784a01e1180083e0020e4008320120c40682e01a0b40881a29005807c5f00b16c07c5900b15c07c5301f14400b5f002d7800b5d002d7000b5b00ad6800b57002d5800b55002d3c00b4e002d2c06b4a002d1c00b46002d0c06b4200297c00a5e00297406a4f01e93806a4b00692806a4700691806a4301a90800a3f0028f802a3d01657c0295b00a55c0595301e53c0594b01e51c059430024fc0693d0024ec009390024dc009350024cc0593101a4bc0692d0164ac0392901a49e3412501648c0392102217c0285b00a15c0885301e13c0784b01e11c078430020fc0683d0020ec008390020dc008350020cc0683101a0bc0682d01a0ac0482901a09e3202501a08c0482101607c0881b28c05c0581300ad3c07b4e00ad3407a4f00692c01a4701a90c02a3700a8d807a3501653c0194b00651c0594300a4fc0293b00a4dc029330164bc0592b01649c0592301e13c0184b00611c0784300a0fc0283b00a0dc0283301a0bc0782b01e09c0682301607c0581b01605c0581300717402c5a00b16402c5800b15801c55006d7801b5d00ad3802b4d00297800a5d01e93407a450028f401a390028d406a310165740295900a55405951016524059410164f4039390164d4039310221740285900a1540885101e124088410220f4048390220d404831016d7001c5800b140059500164c008b5c00716002c500221400883000ad3c02b4e00ad3407a4f01e93401a4b00691c07a4501a90c00a3f0028f401a3b01e8dc00a3501a8cc0794f00652c0594900651c059430165062e13f0164ee2d1370164cc0692f0164ac0792701648c0784f00612c0784900611c078430221062c03f0220ee2b0370220cc0682f01e0ac0782701a08c0581f02206ca101701604c05c5901f14400b5e00ad6802b56002d4807b4e006d2801b4601ed0800a5e00297406a4a01e91803a3e00e8f40595e0165480594a01e5180693e0164f40692e00e4a40592200e4862903d0120e49e0350120c40581d27405407c5901f14400b5e00ad6802b56002d4807b4e006d2801b4601ed0800a5e00297406a4a01e91804a3e0128f62713d00e4e49e13500e4c40885e0221480784a01e1180683e01a0f40682e0120a4068220120840881a27005807b4f00ad2e3034900ad1e2f3438a8d0400a4f00293800a4d01e8fc06a3b01e8dc06a3301653c0294b00a51c059436f84fc0593b01e4dc0593301a4bc0592b8a049c0592302213c0284b00a11c088434a80fc0783b01e0dc0883301a0bc0882b89809c0682301607c0881b26c05c0581300ad0000a4c00ad0000a4c00717801c5d006d7401b55002d3401b49002d1400b4100297800a5901a94800a5101a94000a4e00293400a4c00292400a4501a90800a410028f801a32830534039498905140394101a4b40092564c1340484988c1140484101a0b400825002d7806b5283097802a5a00a95a2125200293800a4a00291801a420028f800a3a0028d800a3282c579e7152006528019460024f8009320064b80192d8800b4048292640940482136007498015 17 131071 7 127 11 2047 22 4194303
def cc_26_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x51a026c43360092d0bf93ddf3adaaa58e926eb10d5470ac2dd5116b034ae170609c384e0006420006 0x5c5e00b16802c5601714801b4e006d3401b4c006d2401b4500ed0801b4101697805a5200293406a4900291406a41016578059520065380194d0064e8019390064d80393101e4b805922944134048492c811404841016074b101502317802c5a00b15808c52006d3801b4d006d3001b49006d1404b42006d0408a5e01e94800a4d01a92400a4501a9064f14d00e524b214500e5040885e0221480184e0061340183a0060e4018360120c40782e01e0880881a2c005801c5f93117801c5d006d6c02b5a006d6401b57006d5801b53006d4401b47006d1801b4500297e3a25e00a96c00a5701e94c07a5200293c00a4d00692c06a4900291c00a4500690c01a410028fc01a3b0028dc01a3301657c0295b00a55c0595300653c0194d00652c0394900651e5014500650c019410064fc0193b0064e4019370064cc0593101e4bc0092b00249c0592302217c0285b00a15c0885300613c0184d00612c0484900611e4e04500610c018410060fc0183b0060e4018370060cc0883101e0bc0082b00209c0782301607c0881b2bc05c0581300717402c5a00715801c55006d7801b5d006d3802b4d00a97802a5900a94807a5101e94000a3d01a8e400a3501a8c4019490165040593d00e4e40593500e4c4018490221040883d0120e4088350120c401b4f00ad2c01b4700ad0c00a4f00293801a4b00a91c02a4300290806a3f0068ec00a3701a8cc0294f00a52c0294700a50c0593f0064ec019370164cc0592f0164ac0592701648c0284f00a12c0284700a10c0783f0060ec0183701e0cc0682f01a0ac0682701a08c0581f01606c0581701604c01c5f00b17801c5d00715c01c5500b14c02c52006d5c01b56006d5402b4f930d3802b4d00297c02a5e00a96c02a5900295c02a5300a94807a518c094000a4f00692c00a4701e90c00a3f0028f402a3b00a8e806a3992c8e000a3700a8d800a350028d002a3300a8c40295f00a56c0295700a54c0594f00652c0194701650c0293f00a4f40293b00e4e4029370164d40293300a4c40592f0024ac0092701648c0285f00a16c0285700a14c0884f00612c0184702210c0283f00a0f40283b0120e4028370220d40283300a0c40782f0020ac0082701e08c0581f01606c0581701604c01b4f006d2c01b49006d1c01b43006d0400a4f00293802a4b00a91c02a4300290800a3f0068ec01a370068cc0294f00a52c0294700a50c0193f0064ec019370064cc0592f0164ac0592701648c0284f00a12c0284700a10c0183f0060ec018370060cc0682f01a0ac0682701a08c0581f01606c0581701604c02b4f00ad2c02b4700ad0c01a4f00692c01a4700690c01a3f0068ec01a370068cc0094f01652c0094701650c0093f00a4f80293b0024dc0293300a4c80092f0064ac0092700648c0584f01612c0584701610c0283f00a0ec0283700a0cc0182f0060ac0182700608c0781f00206c0081701e04c01b4f006d3801b4b006d1c01b4300ad0800a4f00a93802a4b00291c02a4300a90800a3f0068ec00a370068cc0294f00a52c0294700a50c0193f0064ec019370064cc0392f0024ac0092700e48c0284f00a12c0284700a10c0183f0060ec018370060cc0782f0020ac0082701e08c0381f00e06c0381700e04c02b4f00ad2c02b4700ad0c01a4f00692c01a4700690c01a3f0068ec01a370068cc0094f01e52c0094701e50c0093f00a4f80293b0024dc0293300a4c80092f0064ac0092700648c0584f01612c0584701610c0283f00a0ec0283700a0cc0182f0060ac0182700608c0581f00206c0081701604c01b4f006d3801b4b006d1c01b4300ad0800a4f00a93802a4b00291c02a4300a90800a3f0068ec00a370068cc0294f00a52c0294700a50c0193f0064ec019370064cc0592f0024ac0092701648c0284f00a12c0284700a10c0183f0060ec018370060cc0482f0020ac0082701208c0481f01206c0481701204c01c5f00717802c5d006d7c01b5e006d7401b4f006d3801b4b006d2401b4300ad0801b4100297c01a5e00297400a5c00696c01a5900295c00a5500694c01a5201a9464925000293c02a4e00a92c00a4700a90c02a420028fc01a3b0028dc01a3300657c0195e0165764815c00656c0195900655c0195500654c0195200e5464715000a53c0294b00a51c029430064fc0193b0064dc019330164bc0092b00249c0592300617c0185e0221764605c00616c0185900615c0185500614c018520121464505000a13c0284b00a11c028430060fc0183b0060dc0183301e0bc0082b00209c0782301607c0581b01605c05813720db005b5c00ed322e260016521c214400716002c5000ed322d260016541c213c0164c001b5e00ad6802b56006d4802b4e006d2803b49006d1802b42016d0402b4001697805a520028f406a390028d406a310165780595271453803949016508039417084f80593d0024a8009269040f4048392b40d404831016074ac0154d0db008b5c012d322c2600221212d044 17 131071 7 127 11 2047 22 4194303
def cur_26 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_26_18 (Nat.sub p 576)) (cc_26_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_26_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_26_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_26_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_26_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_26_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_26_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_26_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_26_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_26_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_26_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_26_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_26_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_26_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_26_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_26_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_26_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_26_0 p) (Nat.blt p 32)
def f_26 : Nat → Nat × Nat := unpackForestF 0x25109b2714593ca6c9c1140169f25b4e92d1c002d2e454a12295c914a848a172450a000b478f09fc784de4107b1e1358f01fc780de3d27b1e035005a1c7293e3948600a4e8dd1e00292e3505b191258cc96c640940148713349899a1c564fe2b26f1583f8ac1bc4cd062907b1312789c9ec4c09c014851194588c22c3897a204a51002d87092c3a94a1d25b0e0250051dc341321728b0c14c85c22c1c97a1504909a5284c16c1c4961124907a5283c96c1c0940146705a5c82c924108ee094b904233004a7c0c4d20069701a3480c9a400d0e0029d0013c004a5bd2d71e96a2fd23b7ec923f48cde96a0f4a507da303ec9b1e9476f8c607c5363e4d41f1248f4a337b895bdc48de90b8f523b7ac923d48cde90a0009477991a3cc4d1cc696f2134731a1bc40d5cc29cefa3b77d19b98061dd284e601576c9239a8edcd466e683f7341dbab141d5480e6837749a03a48c1d0288e803c73419b9a0bdcd046e6014004a1b5714dab6bee3b5171c22b56d79c5268d5b53705aeb824d9c106ad5b526ad2f356949bd4bad595e6dc9b36e055b8072dc0316dc0a356549ab07eda14c6ac1db560ddaf6a4d7a5e6bd293560d5ad078d61446ac198024fda7030d381569c0a0024eda506ad04526812f343179a14bcd004d0049bb385399c278ce01500499b34115974bccc25265c128024bd9502a009236492e32409186476c825c61919b1ad718d068c313f62a283141318626ec3a5c61c1230c4bc0109ec20345f9a5b024d181068bf3435f8272fc0f001096b3b5c59da8af08ed79048bc23359da82ce941748c0ba26c59d1dadf1816f4d8b83505bc122ce8cd6c256b612359cae2d08ed69048b423359ca800211d64268b20344e1a5ac40d138686af94457c2227093d5bac0ad95c56c2e27091d58268ac0344e11faac4d53809ca9a3b54d19a700b14c49ca6242530a729c4c14c28ca613e4e013294091394769ca3351c1a2724fd39276a1450509202841313926e9fb404fd1827a9113d2789c9334ec122724bd392469c02400421a1114d086be99b514cca2a10d7931068843534b5aea5a4d52d06c843524212f210949082be9314c498a224c051082a68414f420a1a440d10827e9024c4209da104dd158bc8ac524552f22a949152bc8c014454a922a4f9152648413544ca6222911110288413343d2ea101790906c848164281ca140c509028840520041fa080b10404c820240041da044d4f38a479a5e3ccaf9f7580fb2b87e0303ec0a1e654cf46bc7a3523d12f1e8578f50287a1523cca68020dcf128874a4f3bc921d290ce909c7483c3a8a71d4508e904c0083339ca29b8978dc2be7193438c0a1b854cdd6bc6eb52374af1bc050dd2a46e125004179b4098010466ba3435c9a190d2cd42686a034321a19a44d8c849c6414e3392219c570c809e65a5c32ca619011cc94686403f0040f98a4d0c50685ab4b3091a1840d0b5686601442d52797c570b548e5e1342d51f9740d8b529c5b94d2dca296a138b504c0081b2c12c160950b02a85805409e2f956920ab488559442ac2204f14c276bc5223829d201488d0a42685203409da99449209c8a24e23a27da01388d89c26c4e03609da912e8e0974684b93425c1a04ed2c934704a25024d1a04ed0c274be4834909d2f11d180274a642c51215a89128d88906c42b50214ae90c9408529c13a5209d278f4d787a6a43d25e1fdae0f49487a26c3d1351e81b0f40d42749c3bb5c1dc9e04e92c74ac03a35009d238e1140706803814c1b9aa0dc530274862dc5e1a9220d41105b8a43414416daf0cb140652682db5216da48b6d045b2bc3035016ca90b65345b27a2e35016c9a84e9082747e13a33155280ac500550881394f12d2f0969484b2bc2825012ca90965244b2822583a12c1b04e538484802405c09ca388a5384525c1394210c1a04e4fc3f4a0201300fca204e13c334bc19a520ccaf074940332a4199490cca0866138330841983a0cc1b04e1382f4b817a400bcae04e11c2a29c151420a8270540b8270841413409c1f80205c250680134b0851a0424d0210680134307c120128ec1b2500e14006c920128cc190680493f0249d829140144800a04c0249b822d001146007a4403c9e0124cc0d0480492f024918140f80903c011240101c8080c4040520202100c0a004138010260001f 10 11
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
def g_27 : Nat := 0x107070705070f0f
def ep_27 : Nat := 0x40008080000060000000a080006000000020000000000000000000001020202000200000104040405040000
theorem epk_27 : ep_27 = edgePack 0xf0f0f0f0f0f0f0f g_27 := by decide +kernel
def bds_27 : List (Nat × List Nat × Nat × Nat) := [(m_8, s_8, 5, g_8), (m_11, s_11, 5, g_11), (m_14, s_14, 5, g_14), (m_19, s_19, 5, g_19)]
theorem kn_27 : KnownBin bds_27 := by
  intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_8
  · exact lb_11
  · exact lb_14
  · exact lb_19
theorem sub_27 : ∀ b ∈ bds_27, 0xf0f0f0f0f0f0f0f &&& b.1 = b.1 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_27 : ∀ b ∈ bds_27, canon b.1 g_27 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_27, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x3601 0x74f3a59d1ce86e4f725b91dc8663f31d98dcc6754faa5d51ea8653f29d94dca66d2f696b4ada4f525691f13f897c47e2190fc87643a21b90d8866c2f615b09d84741fa0dd05e82601f 7 127 6 63 10 1023 13 8191
def f_27 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxHeartbeats 0 in
theorem rc_27 : dagCheckRootsV4 m_27 g_27 ep_27 1 bds_27 (dagTraceF m_27 s_27 6 f_27) (cur_27 0) s_27 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_27 : treeBlockF 0 1 (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1 (dagTraceF m_27 s_27 6 f_27) cur_27) = true := by decide +kernel
theorem nc_27 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_27 g_27 ep_27 bds_27 1 (dagTraceF m_27 s_27 6 f_27) cur_27) i = true := fun _ h1 h2 => treeBlockF_at nb_27 h1 h2
theorem lb_27 : LowerBin m_27 s_27 g_27 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_27 kn_27 sub_27 gl_27 rc_27 nc_27

def m_28 : Nat := 0xff00ff00ff00ff
def s_28 : List Nat := [0x55005500550055, 0x33003300330033, 0xf000f000f000f, 0xff000000ff, 0xff00ff]
def g_28 : Nat := 0x1700570057005f
def ep_28 : Nat := 0x40000800000040000000080000000000000000000600020002000a00120002000200000014005400540050
theorem epk_28 : ep_28 = edgePack 0xff00ff00ff00ff g_28 := by decide +kernel
def bds_28 : List (Nat × List Nat × Nat × Nat) := [(m_9, s_9, 6, g_9), (m_16, s_16, 5, g_16), (m_20, s_20, 5, g_20), (m_6, s_6, 4, g_6)]
theorem kn_28 : KnownBin bds_28 := by
  intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_9
  · exact lb_16
  · exact lb_20
  · exact lb_6
theorem sub_28 : ∀ b ∈ bds_28, 0xff00ff00ff00ff &&& b.1 = b.1 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_28 : ∀ b ∈ bds_28, canon b.1 g_28 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_28, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cc_28_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x910a3c28e063808c0a2c18b022c0861614185021407f19f425b896c05b016c05b016c05615580560140650013c14f013424b08b5e01b0001 0x58d0509a09924028a00592006940d9240b0b801930612200d281724808090069e0063a00c6c285284ca30043a0086c16510060c0f35a1d6ac38978692d0ca56164a40193803250064600c84058f80b1e8054a00a8c074b40e9500d2901a502a4980e928912401a42221780a290044a0088c050e80a1c8103602862040980a128141a0382c1ad7003a80615c01aa016170032604a4402c68034a020920202402ca00894006280053c018301ed7839ad05356076a401d3803a50074600e840c968152b0163e02c7a0152802a301d3d01a72074d406988145a030ac0112802230103e0287a040b80a1481422028420307806090074f00e9601d1c03a1ce24f93496f491d4d218063f00c76018dc0319a714f01a969051c06a18053f00a76014e8029b8053600a66724bc06959512701a464a13c0a258f84702886010fc021d8043a0086e010d802198802f028560209c0a1180c1f028360705c06098001f 14 16383 6 63 10 1023 19 524287
def cc_28_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xa00a7c19f027c09919de27701dc07701dc07701c857201c806c19b006b05ac069099c2497924049012404414a1c28009c126048842008020 0x1a8a20281805258f0929d9230093a0126c020e8041b4735a8c6ad1497a192d422567e4a402938052500a4601484068f80d1ebe15e032a40252804a30193a03272ac4d80c98ab1260324a0212804230382d070540a0a414143d0260704ae809014108181d0702ad8d7005a83515c680b80a14005263224403468b4490141431024034a0b494014280093c05030e0d79b9ad33356606a402d3805a500b4601684bc969712b01a3e0347a0656960ab0094a0128cac4f80c9eab12e03252064880c908084a0108c0e0f4141c83835050620a0640c08a835c016a09c5700ca80b05c058bc0b17405a680b490168a02d047926a92494c48a589041ca6819490728a06504049d00936050b40a165002b028514008c0a114041d008362205c0a0880c0f018120804806d70051e80a35010540209805ae01850058bc0b17405ae80b59016aa02d45212e9a259144aa8c94510af0395d422b8065641caa83952032a206540049d00936400bc0a175002702849050840a104041d00836050540c098140d03816 14 16383 6 63 11 2047 19 524287
def cc_28_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8b022c086161808602180801a00080020007a195a4560158056014453570d403404c823104b440d802c20908201080018205041400500005 0x2932f12203928ba2481009004a65b144ac2780a4b2d00c59014ac49554918049d0093601074020dba1aee735af06add8d57a92f7425d0149c02934052600a4a0148dcc917512200a42d247d9c8f404a5009467e25b944a80c9481928c624d88496f892019210109402118b016dc02a050520a0a2c01357025a80480a08689ae00b506a2b940170142801c5e038ba02d3405a480b4501682e09369124cf2457e482065680caccb156032a32c5180ca28093a0126cf84b80c910384d050920e11414208083a0106c0a0640c08ad124016b80a140162e00a4d0148a020a8041301c5e038ba02d7405ac80b55016a334976192cb3255984a32c5780caecb14e03292065080ca08093a0126c064a960934a05e070bb24170142c83855070a40a14414280083a0106c060741c0a81a347806806541d81201a480505110091a8ae00a4c82488b4490141440024 14 16383 6 63 11 2047 19 524287
def cc_28_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xbe25f02f816855d62e01508a8050128013047c73e01f00f807c03c09e00f007412a41500a804442200c146001860c00600300006 0xa4d00a450082a008267d35c00b507c15c039500b05c8a45e6945d9235e00b5d8c35c00b5900b5500b5200b5100b5000b4d00b458b25e7525d8b24e8a249782427624100a3a00a368815e8715d8615c01959331558415201951019500093a009364612d2e1258005e7f05d7e05c028590a0557b05202851028500083a008361d02d050257925c7123460124550247725c7024400a54722447225c00a4c6823c66128641245e0285b0246c0246c0247224d6824a71246702456f13a6e1366d03a6b0366824400a34611245602400a4c662442d124038285a0240094c641446113c0192c5d018590146124a602460093a009360083a00836 13 8191 6 63 11 2047 20 1048575
def cc_28_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xd00cc299a9619419408868807c67c07c041e3653413403403213202a42812612601c51c01441400a50a00a00a0005000 0x9e14c019409645e7445d00b5d00b5500b4d00b4900b4500b419b25a9a2598b256742518b246982453814d019499f145019410093a009360f04d028499d045028410083a0083679244772549935c00b503515c019500b05c0285000a4c97244019282d12402828040249b35e9a35d8a3556735200b4a00b46982568a25500a4e00a4a00a4600a429623e6723d0094a009464713d2f1354312d0192995125019210084a008461e03d060351a02d02829940250282100b5c8915c851508305c7d0508f03c8f03c9113e901328e03e8d03200b5c00a5c01c5c8925c00a508205c7c05000a4d00a450082a008268535c00b503515c8105c0385002c5c8325c00a508205c81050 12 4095 5 31 11 2047 20 1048575
def cc_28_5 : Nat → List (Nat × Nat) := unpackCursorV4 0x82 0xa04c02c0 4 15 2 3 7 127 16 65535
def cur_28 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_28_5 (Nat.sub p 160)) (cc_28_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_28_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_28_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_28_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_28_0 p) (Nat.blt p 32)
def f_28 : Nat → Nat × Nat := unpackForestF 0x2804c9d516794c9d114064f94d7a535d99d72525697912523e9449650250192def5e8d4fa35328f0f2343e8d0c9ef5c7b939ee4989971ed5e7b575ed5c85d71ed5281972045c81141ec5e7b175ec5c7cd71f15c7b148064779971535677971535554979525d54915ae4d6b919ae456b4e9ad366b0e9b0246b0d95244548f9a244548f59a44544a991445449951256092982465449176445d491502a59511641859051502654095564a5591950240190d3e4950d71405c4f914054f49975265149539245e4917005473ad68eb563a97910243a968ea564091100243a948e95e3a098ee4a3b918e824014bcaf5e2bd68d35c34570d05c2bd58c64431090af522b968ae562d940ad562b4b80527269249f5c275709a450113c825d20944815e20570804e0111c475a11d58465e1b490465a119585e44174904652114984d4a13518452411178042f02d780b5a0bd702d5c0b1700b5608910212402d480a5a02958125002158082e0109c001f 8 10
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

def m_29 : Nat := 0xff00ff00ff00ff00
def s_29 : List Nat := [0x5500550055005500, 0x3300330033003300, 0xf000f000f000f00, 0xff000000ff00, 0xff00ff00]
def g_29 : Nat := 0x1100170015001f00
def ep_29 : Nat := 0x40008000000060000000a0000000000000000000000060004000e0011001200100010001100140015001000
theorem epk_29 : ep_29 = edgePack 0xff00ff00ff00ff00 g_29 := by decide +kernel
def bds_29 : List (Nat × List Nat × Nat × Nat) := [(m_10, s_10, 5, g_10), (m_11, s_11, 5, g_11), (m_15, s_15, 5, g_15), (m_21, s_21, 5, g_21)]
theorem kn_29 : KnownBin bds_29 := by
  intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl
  · exact lb_10
  · exact lb_11
  · exact lb_15
  · exact lb_21
theorem sub_29 : ∀ b ∈ bds_29, 0xff00ff00ff00ff00 &&& b.1 = b.1 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_29 : ∀ b ∈ bds_29, canon b.1 g_29 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_29, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl <;> decide +kernel
def cur_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x3701 0x1d3ce967473a1b93dc96e4772198fcc76637319d53ea97547aa194fca76537299b4bda5cd2b693b48da45c4fe25f11f88643f21d90e886e436219b0bd85cc2b613b08d84541fa0dd05e82601f 7 127 6 63 10 1023 13 8191
def f_29 : Nat → Nat × Nat := unpackForestF 0x1f 1 5
set_option maxHeartbeats 0 in
theorem rc_29 : dagCheckRootsV4 m_29 g_29 ep_29 1 bds_29 (dagTraceF m_29 s_29 6 f_29) (cur_29 0) s_29 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_29 : treeBlockF 0 1 (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 1 (dagTraceF m_29 s_29 6 f_29) cur_29) = true := by decide +kernel
theorem nc_29 : ∀ i, 0 ≤ i → i < 1 → (dagCheckNodeV4 m_29 g_29 ep_29 bds_29 1 (dagTraceF m_29 s_29 6 f_29) cur_29) i = true := fun _ h1 h2 => treeBlockF_at nb_29 h1 h2
theorem lb_29 : LowerBin m_29 s_29 g_29 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_29 kn_29 sub_29 gl_29 rc_29 nc_29

def m_30 : Nat := 0xffff0000ffff0000
def s_30 : List Nat := [0x5555000055550000, 0x3333000033330000, 0xf0f00000f0f0000, 0xff000000ff0000, 0xffff0000]
def g_30 : Nat := 0x1117000015570000
def ep_30 : Nat := 0x440000000000000000000000006000000420000000600000402000011120000100200001114000015540000
theorem epk_30 : ep_30 = edgePack 0xffff0000ffff0000 g_30 := by decide +kernel
def bds_30 : List (Nat × List Nat × Nat × Nat) := [(m_22, s_22, 6, g_22), (m_13, s_13, 5, g_13), (m_14, s_14, 5, g_14), (m_16, s_16, 5, g_16), (m_12, s_12, 5, g_12), (m_1, s_1, 4, g_1), (m_24, s_24, 5, g_24), (m_4, s_4, 4, g_4)]
theorem kn_30 : KnownBin bds_30 := by
  intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_22
  · exact lb_13
  · exact lb_14
  · exact lb_16
  · exact lb_12
  · exact lb_1
  · exact lb_24
  · exact lb_4
theorem sub_30 : ∀ b ∈ bds_30, 0xffff0000ffff0000 &&& b.1 = b.1 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_30 : ∀ b ∈ bds_30, canon b.1 g_30 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_30, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_30 : Nat → List (Nat × Nat) := unpackCursorV4 0x25c0449c8900f479e80361c6c00ba797012d825a04b2096012c005608aa095011fe92b522da40360001 0x56ba4b5a15ab0ad54369c1b42152f0a974349c5a4a2d2306908547c4a3d149cb04c4725b41291c929848410bc48522c2502118105a0829041282084b8bc1c5225ad0ad58369c1b4d15a286d08b4bc4a5a252b16948348c2a450d1f068f45272b1311c96c84a4724a5121042f16148309408460416820a4104a08211d2e9296874ac3a550d2706908747ca2321caf0e574329c594a2ca30650a027c293a149b184c8725c492d042f12148b0940846040e82064102a08112e2f0714894b43a560d2706934748a1a421d1f248c8b2bc495a24ab16548328c3945709f0a4e8526c51320c97064b410bc58520c2502118103a0819040a82044746839341d1a064d054682924151a06490109868400ca61c510d0300814340c02050d090084415af30d4966942b461d2f2894924943a461d1e8a8e8546c2a35151a2057892b4495630a906538a29441460ca10a4f8727a292e149682178f0a4784a0423020e410620829041082074f0340819340c02058102a0814040892d3c36964b470da18a93c94962a472521868fcb4762a370d198e53c9296394724a1864fcb27639370c998e4bc525629273c918213c109c084d0c1f960ecb07458372c1b060ccd05e282b14139a08cd03e381b1c0b9a04c369e1b4b0da386d0c549e4a4b15239690c347e1a3b0d1b868cc729e494b1ca39650c327e193b0c9b864cc725e292b14939e48cb09e584e24259211cb0865842041b820d8106a682f14158a09cd046681f1c0d8e05cd0265b4f0da592d1c36862a4f25258a91e64861a3f891d8a8dc3466394f24a58e51de286193f689d8e4dc3266392f14958a49c6246084f04270212c108e08431021020fc1076103a041b820d81066082f04158209c1046081f040d8205c1026001f 15 32767 6 63 11 2047 17 131071
def f_30 : Nat → Nat × Nat := unpackForestF 0x51290c8724a431dc13e0a86e4f829d935226944948925115e3a8845488a511460a46110821d001f 5 10
set_option maxHeartbeats 0 in
theorem rc_30 : dagCheckRootsV4 m_30 g_30 ep_30 21 bds_30 (dagTraceF m_30 s_30 7 f_30) (cur_30 0) s_30 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_30 : treeBlockF 0 21 (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 21 (dagTraceF m_30 s_30 7 f_30) cur_30) = true := by decide +kernel
theorem nc_30 : ∀ i, 0 ≤ i → i < 21 → (dagCheckNodeV4 m_30 g_30 ep_30 bds_30 21 (dagTraceF m_30 s_30 7 f_30) cur_30) i = true := fun _ h1 h2 => treeBlockF_at nb_30 h1 h2
theorem lb_30 : LowerBin m_30 s_30 g_30 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_30 kn_30 sub_30 gl_30 rc_30 nc_30

def m_31 : Nat := 0xffffffff
def s_31 : List Nat := [0x55555555, 0x33333333, 0xf0f0f0f, 0xff00ff, 0xffff]
def g_31 : Nat := 0x15571f5f
def ep_31 : Nat := 0xa0800000000004200400000000004020e0a00000000100210000000000015541050
theorem epk_31 : ep_31 = edgePack 0xffffffff g_31 := by decide +kernel
def bds_31 : List (Nat × List Nat × Nat × Nat) := [(m_22, s_22, 6, g_22)]
theorem kn_31 : KnownBin bds_31 := by
  intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl
  · exact lb_22
theorem sub_31 : ∀ b ∈ bds_31, 0xffffffff &&& b.1 = b.1 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
theorem gl_31 : ∀ b ∈ bds_31, canon b.1 g_31 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_31, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl <;> decide +kernel
def cur_31 : Nat → List (Nat × Nat) := unpackCursorV4 0x1 0x3f 1 1 1 1 5 31 6 63
def f_31 : Nat → Nat × Nat := fun _ => (0, 0)
set_option maxHeartbeats 0 in
theorem rc_31 : dagCheckRootsV4 m_31 g_31 ep_31 0 bds_31 (dagTraceF m_31 s_31 6 f_31) (cur_31 0) s_31 6 = true := by decide +kernel
theorem nc_31 : ∀ i, 0 ≤ i → i < 0 → dagCheckNodeV4 m_31 g_31 ep_31 bds_31 0 (dagTraceF m_31 s_31 6 f_31) cur_31 i = true := fun _ _ h => absurd h (Nat.not_lt_zero _)
theorem lb_31 : LowerBin m_31 s_31 g_31 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_31 kn_31 sub_31 gl_31 rc_31 nc_31

def m_32 : Nat := 0xffffffff00000000
def s_32 : List Nat := [0x5555555500000000, 0x3333333300000000, 0xf0f0f0f00000000, 0xff00ff00000000, 0xffff00000000]
def g_32 : Nat := 0x1117175700000000
def ep_32 : Nat := 0x640000000000006004000000000000606020000000011121202000000001114145400000000
theorem epk_32 : ep_32 = edgePack 0xffffffff00000000 g_32 := by decide +kernel
def bds_32 : List (Nat × List Nat × Nat × Nat) := [(m_17, s_17, 5, g_17), (m_18, s_18, 5, g_18), (m_19, s_19, 5, g_19), (m_20, s_20, 5, g_20), (m_21, s_21, 5, g_21), (m_23, s_23, 5, g_23), (m_24, s_24, 5, g_24), (m_2, s_2, 4, g_2)]
theorem kn_32 : KnownBin bds_32 := by
  intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_17
  · exact lb_18
  · exact lb_19
  · exact lb_20
  · exact lb_21
  · exact lb_23
  · exact lb_24
  · exact lb_2
theorem sub_32 : ∀ b ∈ bds_32, 0xffffffff00000000 &&& b.1 = b.1 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_32 : ∀ b ∈ bds_32, canon b.1 g_32 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_32, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cur_32 : Nat → List (Nat × Nat) := unpackCursorV4 0x82b29600d0001 0xad745ad0b5616aa6d38da10a5e54ba693bd257a46348428f851eb92d9252e496490d82dd0536097410fc5e38a42d685ab1b4e369aad14da17a5e14b4295bd291a46548a68f8d1eb92d9252e496490d82dd0536097410fb4f16962d1cda1aa4f1496291d1219a3f2476a8dcd19b94f1296251e4a1993f9276e4dcc99b92f5256a49e491d84f1096211f421983fd07760dcc19d82f5056a09f411c81f7036e05e409801f 13 8191 6 63 11 2047 15 32767
def f_32 : Nat → Nat × Nat := unpackForestF 0x190f1d81f 1 10
set_option maxHeartbeats 0 in
theorem rc_32 : dagCheckRootsV4 m_32 g_32 ep_32 3 bds_32 (dagTraceF m_32 s_32 7 f_32) (cur_32 0) s_32 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_32 : treeBlockF 0 3 (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 3 (dagTraceF m_32 s_32 7 f_32) cur_32) = true := by decide +kernel
theorem nc_32 : ∀ i, 0 ≤ i → i < 3 → (dagCheckNodeV4 m_32 g_32 ep_32 bds_32 3 (dagTraceF m_32 s_32 7 f_32) cur_32) i = true := fun _ h1 h2 => treeBlockF_at nb_32 h1 h2
theorem lb_32 : LowerBin m_32 s_32 g_32 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_32 kn_32 sub_32 gl_32 rc_32 nc_32

def m_33 : Nat := 0x5a5a5a5a5a5a5a5a
def s_33 : List Nat := [0xa0a0a0a0a0a0a0a, 0x1212121212121212, 0x5a005a005a005a, 0x5a5a00005a5a, 0x5a5a5a5a]
def g_33 : Nat := 0x1012125210521a5a
def ep_33 : Nat := 0x4008080000024000000a080002004000420040000000000000000010121202100210000000000000000000
theorem epk_33 : ep_33 = edgePack 0x5a5a5a5a5a5a5a5a g_33 := by decide +kernel
def bds_33 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_33 : KnownBin bds_33 := by intro b hb; simp [bds_33] at hb
theorem sub_33 : ∀ b ∈ bds_33, 0x5a5a5a5a5a5a5a5a &&& b.1 = b.1 := by intro b hb; simp [bds_33] at hb
theorem gl_33 : ∀ b ∈ bds_33, canon b.1 g_33 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_33] at hb
def cc_33_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xb005802c014c5a605206901480a015002801400a0050026093009804c025832c09604b025811c48e046063011808a0ab680d4001 0x401300f84403c0f00e8340380700d0380300b00b81c028170098540240f00883401a0c00585c0141500484c010110018240060501995a0645581814a05c5181693e0564c80292d0044a81492604e4941285e048168108560361480c84e02c1280a8460201080783e01c0e80603600e0c80302e00a0b40201e00407642b4f8dcd2e2fb47898d0e20a4f86092e13a477f690df423f79e8edcfa377048cdba94f6cc52dad94766050d8993f5ee4ed711375724cd4d12f5024ad2a12746248d1504f43e12ced04a39e11cb60462b610ca583f2560ec8b8371fc0cc7282f19e0ac5b02712608c3981f0ba06c1a81700204c0001f 13 8191 6 63 10 1023 22 4194303
def cc_33_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc1782c1d80ac3582a0d21a02768e01632c058091120202400800c2180284500811001082004008000800000 0x1f9507c521e850764e1c82c060b0182cb697ad25aaa95a9a52a293a824a9a91a6242928fa423a8c8da2a328453a09426c4b8212d80169e05674139c0426e0b8302d6e079b0195204938116849110544c051892434051784c584906814540b1402c4c1211844461511048 11 2047 5 31 10 1023 18 262143
def cc_33_2 : Nat → List (Nat × Nat) := unpackCursorV4 0xb00a614026144488110220440690d01622c0504718e01c0288500a0140188300600821002004000400000000 0xe456b8956e053b7942dc4bb692d6c4941122d817b585ad215b4052ce13b304aca11b2042c60fb103ac20db0032be099b025bc078101db8111f054a8042cb5cb0d42ba5cac942a0187e0529034889321924760527a4c9c9025a4c94912383c885221938 11 2047 5 31 10 1023 18 262143
def cc_33_3 : Nat → List (Nat × Nat) := unpackCursorV4 0xc8588710620c4178af05a2b03586b01fc344680c0961282484710e01c0288408800c21041082000200000000 0x80298fe5111c1e2e05c7a088f0090e40a2904c470492293a41214795e8e2b51a55a20a94394e862950a51a08a14093e7e274fa4d9f0992f12e0525af6169e42b3b84a7608cea0f9d0193702a6d0526e09814109b8165f02ad4550700a178341702854050a0120e0482308846151a8241301c430482e100680e0681c 11 2047 5 31 10 1023 19 524287
def cc_33_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc1792f05c1b81702d0da0ac5582a0a1a400784e0982300508a0140280500528810c21042004000400000000 0x2845ca01527c2c9e0927040030d034202c0400c14b556ad156b353ac942984f6513ab04dab935744b8ad22ac17aac5aa915a8c52a213a744a9b11a6842990fa603d970b9802a960981c229507a501d920e0612454121704454161e8448c5322d448a4f225343f05148343b0506140844f20d34 11 2047 5 31 9 511 18 262143
def cc_33_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0140280500a0130a50c813ac608c01802c2580a0940242480710e01c0288500a01402805000500000000000 0xbb4a1749200c9e0183ccd6bd98d6b1dab63352c569d88d2b01a35fb42b747d2a8f6f89ebf1394626b7a4c6f02d5c856b807d320f6e0175b829b00455c086a82a568149c029620f2bc1e568482308846152a8245404ca70894c0b294125201c 11 2047 5 31 10 1023 19 524287
def cc_33_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8140a70ce09c138241c80901202214408811022019630058491120240480900a40c4180300600c018001800 0x8c2a6f048ad039b40b364124e01cd60b9aa15390ad71956e227dc24f6dc9aca132e00bdbe16b742b6e052db09db012b5c236a042d306d6e0d748173102ad104c1c08b400f4a01dce08974151501065b5cca6a19257320a82a028bb0498653308a06084c 11 2047 5 31 10 1023 19 524287
def cc_33_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xd3590b20602c0180300600acb582b0560ac1392704e094528240c8090110a20402800368410800c210401000 0x8b15a8a9568314d7f94a89946889457313e591323792a1c1268785e8605a85056840528384e8304d8283e6a03a820364d0328182e3202a81026080228081e7f81d2a048670442a058750447d24c7ca447c1287b9245d8247994c791406084c7403c78128779242383c6715c7514474144609347ea5e7e25a7da567b2527aa4e7a24a78a46772426823e4c23d2492d76929761253e1217585a748567384e730427103a708395c0364c0315c026698253a81e168126f1545201458824578345204811844 11 2047 5 31 10 1023 20 1048575
def cc_33_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xb81702e05c0b05586a0a58404801001e13c0704e0182300600a1140204400708e01823005088110010820002 0x2386a11b3480192600c1324a8bd2445a91a2b48914a3069d0134d90926bd09258048b202418f8a6a185249a28b1e1418e82d46815a3209d0704d8c81f4600e626065110313b00f0b804a160a9100148a02644813220090230448701e4340d0460a90b0488480e00c11138060170180c01610c0920024803014 11 2047 5 31 11 2047 21 2097151
def cc_33_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xe41c8342e80d01a0340661cc1983115c3b05602c0580b0131a6015c280500a01402802943106004408010001 0xa003c9f8349f02c9e8248801c218249b04a9a8460d0203c01c188100c02c8001c9884a980469783e800323c01e97012a515aa4956a414ea394d8c1457f9423b92e18122a305ea185aa08569e0529d8468c0459d03e6c03a9c8364e8329c02e9b82d9a02c3302a9982699025968240b0229601e7f81d9524894a449414893944930448d8542a0302a0388e03429034 11 2047 5 31 10 1023 20 1048575
def cc_33_10 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a19a09626d56826806806806806045c25a15a05815615605605605221fa1641220e20c1082080080042040002000000 0x181411846ae845b315daf15ab5156b4155b385eb305db284e9e04ab204684042b183e6e03ab103651832b082e3402ab00260d822af81eaf01dae01c2a04893044aca38ac234ab938ab1342a058a68448e0346084c1d8149325ca6a44ad35eaab5aaa356a9b529634e8334d62a3da9239a8a35772312893da8139a793541131a705aa6056a404aa38498c846830418c8369d8357382e598223801a1d016a11549b12c98924848149a81c980148a03497814890448484811844a282ca202411854a1048 12 4095 5 31 10 1023 20 1048575
def cc_33_11 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc2dc0dc0d42d40d40d40d40d40c44c40c40c40c40bc2bc0bc0b421a71801411400c2081041040040040040040040001 0xc025cbfa54be85cbe054bc84cbc044bb82cbb024b9258b8a50b784cb7044e734fe6b4eae34de524fe2a4be2247e1a43dea3fdd23bdca37dba33db14fda94bd8147d7943d693fd613bd5937d1133cf92fce12bcb927cb123ca84fca04bc7847c5843c483fc403bc3837c0833bf02fbd82bbd027ba823ba01fb981bb8017b6813b585cb485cae81c1184401854ae954 12 4095 6 63 10 1023 20 1048575
def cc_33_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xc0c0b2b0b0b0b094909089818080794e48483a31302928282828282828050000 0xcf14cce944cdb58cd350cc83ccc0303d044c7040c68401f35cc9a5cc9250c895cc8150c6040c724cc6940c6154c535cc305cc283cc2034c182cc1024 8 255 3 7 10 1023 20 1048575
def cc_33_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xe0bdb8b8aaa8a8a1a09998989898757070696861525050494848484116101002 0xe135ce0938e0134df838df034de128dd924dc25c751445d35cda25cd9a50d905cd8850d735cd5130d412cd2014d4134d2134d5244d495cd393cd3134d2818d1814d0a4cd0244 8 255 3 7 10 1023 20 1048575
def cc_33_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xc20e0070017826f3b701b80d03660b205882c015c12d056022a214008084002000c106003001800c001140020000000000000000 0x1a8151dc01077049022054868d3e1734b858d1e1534385093e1324b84891e0d2438308fe0b23b8188de0523381053e0314b80851dfd1437e84fdf713b7d84ddf31337c84bdf112b7b849ded12373811dec046734115eb03f7a00ede70377900cde302f7880ade102778008ddf01f77806ddd01776c04dd9148760511260444700d0ce0442ec0905c0440f40903f01400cd700305c7411795f45d75cd755535948cd55d6351754974fc25931c955d425174c5748e159154555d21517441796705d744139ce04a740125cd0485a8109680415300f94903a4680d9150323a40b8e302a2e4098b40221e40787101a0f00583201208c1385404d7300e1cb034534911c9128720491c70287180911b35c 13 8191 6 63 11 2047 22 4194303
def cc_33_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xb89590908280807270707062606060605250424040402b282828131009080100 0x40253200288ff93c7f89a314051fc070fd8347e40c3f0051f5278fa1347c01e3de0c15d69c2a34d5082a3d40b1e9048858547981e3ca0d0de0a855054 8 255 3 7 10 1023 21 2097151
def cc_33_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x98989898757070626059515050505050502d2828282828280c08010000000000 0x43c9221d4890e14886ca2370112194710c2347081a352112114990824483c9441c491ae0490514c824a041013207080c3044 8 255 3 7 10 1023 21 2097151
def cc_33_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xc606302f897c0bc0de02e83740b80dc02d836c0b6043621810c086043021810c05caad05584a81520a8053829814a0a309102022 0x24015c8fc5523e0188f40523b1408e44f00313400c4925324e94890a3623d8d08ea502369388d64b15e92856a4915690854a4114e8f052a3a1468e050a3713e8d84f63512e8d04b5ed05a5b41587c01d8cc0663201501c0462045e5991752534d8c0d262f34554cd04cd24d8b89262d2453d89045b14d8b05262b1452205062905a8a0165d1056598145d104689c115ec0445ac1115d1545a41515d0484240e1100402900a0ad030070060260200d00405401c8a457a2815d738559d01557345515e1525385394a14a474519161423ac4f8e413a2f04d8b51321ec4b87212a1004983312289c159d00558981394304a8941190c0428900f8df03a88c0d8ab0328880b86b02a884098240228800795e01d 13 8191 6 63 11 2047 22 4194303
def cc_33_18 : Nat → List (Nat × Nat) := unpackCursorV4 0xd01cc1c81c80c80c02bc1bc0bc0b423603403013002c12c02812802801c31c0181180180180180180180006000000000 0x193c00c9e01a8f1724952d24611c1e3de12a5608d3f35e9f5ad4f0d5a736a53734e9b5a54d2d1a6868533a5a9952b4c892a6248d2ea3e8d51ecc256a5f2ad2f13e8dc9ecbc4ba5d2532812293890bdc169700ad2e03e96c1ecb20f06207223035960194ae0c6550611d9249449e49e4f16f0a926848930222dc11248299239449189e48a4b24403121814 12 4095 6 63 10 1023 21 2097151
def cc_33_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xbaaaa8a8a8a88c888888885e585858583c383838382319181811101009080801 0x1400489fc222e40b1ef0413e35c9eda84f4172790a13ba4c9d9224cc8d2602493a8289d0124e4d72716a9380389bc1a4d85326b0993504098d1a4cc9426348130250 8 255 3 7 10 1023 21 2097151
def cc_33_20 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c08a18a08a053c5015004e14c14c04c04634604604604604604603c53c03c03c0363360341302300300300018000000 0x29e2695c35aaddab56cd2ab468d58a5eac12d55e95aaa4a55424ea9d2554891aa14854223e8d91ed3e53a9d2854b93aa589ccbc4da362632f126a1492be4169740ac2482da7014d3609460043229249449249e4d2452914a848a50225205328f28933134a380c51a0523b25945018a240a4c64d04707806830a652d53095a9747d4b23d9751ac688ca932bd4915aa44ab51854a8b29d4414aa1ca350c50a8526d2e935a10974684b5f10b4b98561f80ed060668202a07011 12 4095 5 31 10 1023 21 2097151
def cc_33_21 : Nat → List (Nat × Nat) := unpackCursorV4 0xe42e40dc2d81d805a05415404c24c04814804803c33c03c03c03c03c03c0285280202200200200104100100082080002 0x2e0603b02801924af4120300b2e14b570256b3126d7892ade48d6e245a751f4a48cad82bd6a95ab50ab59c54acd29d6614db2c9f5944f6c92794313ab189b58a4d6bf2691c132af8975784b5f30b4ba856240168820948203b5d819ae80a8200464646954b4c8e51a56a5024649159848ac82255c932ad48930124ab014556092a94911ca389b0a65404f2a609952840a8c14544092a028936134 12 4095 6 63 10 1023 21 2097151
def cc_33_22 : Nat → List (Nat × Nat) := unpackCursorV4 0x806007c5f07c1f06d1b06c1926058060180601804d512405003c4d2340d025081200802008020008 0xb7d4cb754cb6d485e454b6848b6444b5d3cb59345e044b4d4cb493cb4534b4018b3c14068381483400d4498d347d44a5dc468ed30a792cb203cb1c308e53cb114ab0d46a792eb09227d04a5d846b042eb0022 10 1023 4 15 9 511 20 1048575
def cc_33_23 : Nat → List (Nat × Nat) := unpackCursorV4 0x9008c28828808808808044da4c04c04c04c04c04254204204204203c33c03c03a13a03a0381361360360078022001000 0x7e412afe046af40b01701cbe84fabd132be41297c046c4893b1124db94916bc242c3857b0b15ac2855b05152c1051ae5145c0c4fa8813ac084da3c132c044babc12d7dc1697b0562180770001abfc066fd018bf005afb015be005016011bd8922f5244bd0512f3048bc8112ea344bb80e2ed034ba8d400324c00c532f145ebc116aef456bb114aeb35aba4d5ae534eaf8d36e824da9c92669245b9c906e614eb34536e613eb944e6de132b704c5f605a5e815ae404d1981244d045b8c106c4134b6c492c3124 12 4095 5 31 11 2047 22 4194303
def cc_33_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc1fc0f81f41ec2ec0dc4d81d80d80d024a24023c13c03c03423403402c22422402402402400c60c00c00c0042001000 0x9b0532f425c1480d09212c10c091fc04ac641189201d4b80541a23cc549297f246cbd16b2e456ca4d7b2435ac8cd5b20352c04d3acc34d9b88f71f239c788d6a1231c7456b1c156c4852b11149b9851acc141b984db04135a7c4ba531227e81697e0561440f71b03ac680e718038c5c0db16035c500d06403124407442015b7c4d2fa014b7451310048c3c1130d018c30051f90585f0152ea144c244f308134b6c4b307018c180523913c98c4d03b014 12 4095 6 63 11 2047 22 4194303
def cc_33_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xfc0fc0fc0fc0e85e80e02e00e00e00e00cc5cc0c423e2381380380380380380206200200200200104082080080002000 0x67c5333d2899e13ccec9a07e0505409411846cdc2666c113350799a0340700e0a81282308daaa5dcfd2d6b295b574abab15ed54aeea853b5329ba894cc14a56a051b4f28ba7144b38a169a4fb4a27ba493ca309d6904db4526ba1934908996844bb3f25afe85a6042b1100773a0359c819ce00c66605b3202b9881406c08da6d12d369196a48cb1225e85132b09195044ca11c64e8d326071928347f02c2fe1532207190834 12 4095 6 63 10 1023 21 2097151
def cc_33_26 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c18c08c059a5805235205014c24a14a03e63e03643602c52822802802801e51a21a01a01a00e60e0064060060060003 0x315cd7917b4245dd8cd7724359bbcd5762351d84976b02599e095760251d7c57b5615dd7c53b5e149d6450b57141c704fae0132a604aa5f126d741746b0591541575c05180812987046d685735213cd104935815c0981205c04400c552ea144d304f347134d044b33e018cdc0534114ad4851a0104a61411ad314cd2c4f346134cf40633601480012984046d305334b1449984d33c018cd4051ff04a60c11b4714cd185124613cd004b33b018cd00534014ad10519fe04a60811b4114cd004d003124 12 4095 5 31 11 2047 22 4194303
def cc_33_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x9a09a09a09819809429219208e25ba5815615605605605225014e14e04e04a23e63e03e00ba0a00a0043040040021001 0x5c04415012823046098d305434a08cd1b6945ed55176f134ddfcd277e345c80d067e24ddf49277c245aa89077415adcc5675f156d545475f146dc85160405a6241585b04ddec12b7a049de412378046ddc117760441a01075a144d6055371038dc00d2db1409144a36c03cdac0c2d314cba85124613c9984d01c0180fc0537425edcc9775e255cfc94b1d24eb8490a9923a9848db72156d785576f14ec2c52b6e146b5450b6d13ea484eb6a1369284cb6912ecfc4b60305a6201588e01dda006767015090046f4144d94123640449804900335c 12 4095 5 31 11 2047 22 4194303
def cc_33_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xa0340270ce098330250ca094128221c408430821042084108210385700d85b0341680d01a03400b010020002 0x1cba34e752e73693399499cba48e582472a11393479c824ce3c9471c4938d051c602400d220068d39e6b5ce356e25a6f0ed2b9a68dcc345e512f72496b914adc5a52e29277129378847dc3a3da8496f0c4a78524b1c1218142d32c158ee05bc2029e0c1293408781471c0234 11 2047 5 31 10 1023 21 2097151
def cc_33_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c14602205100860c3021810c0801bf05f02ec37603b01d80dc4681b209708b805c02b0d580ac052129014809834c02601204024 0xefc8e3b114cef4d43b013ceecd23b924cee08f3b712400c9300324c8ecd33ab04ce94103b124aec091a0a04a66411a6c14cea8133a4040ad48f263134ad44b6c212582412998046270d33ab04cea81019b34ae9cd1ba514ce90500c104c81c12ba1046f2517bc845af0d15bc0452ef8d6bbc356ed0d3b8834dee897bb6252ed493b8a24ded48fbb4239e688cb98231ecc53bb214debc532881499a4517ae142eb4507ac140ad04b66212581816997056ea413ba804de98130d8049300117a3042e88107a0040 13 8191 6 63 11 2047 22 4194303
def cc_33_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xe01b0b606c0d81b0303584b01586b0560a45482901fa3c0780f01e03c0514718e01c0380700640c018001800 0xe4d2833a113bd489cba3cf70947b6493da051ec8249b0a6476500c10984e0408e49e7a80b3d3041f3b5ef91a97c6d3be269bda345e1da17be97bde4b5eea56f61297ae91bb448beb23ee1d1ed6c4f66426b5392df5494fa44963c2430585a6702b1e80b7d1053e802527410f9c913cd291e6144f2c24794113bb468cd83c81c1878e573c62a1e285cf102877ad13c2071e0834 11 2047 5 31 10 1023 21 2097151
def cc_33_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xae2d702a84c64600b001800c00600300148ea014e0a701380942480a3051808c046023004b420110008002861010608300180003 0x804299004510520964000187fe028150528118a342135d82c6b5094d5a119aabe434a76c68d08897a1092ec2024e83e49b070931ec12541b24683448b064911c592141823e82c47aaa84b60989541212982225103849a06892c0a124484242834168d102b0f602d80a0550100a6018143fe0267fa04aff009051810b90344720690f38911fc0a43f71443420a8fd8121fa8223bb234340088fc40e1f801a3b923479c4b8fe9169fca2b3f435e7e66b4fc8d59f79a93d634e71269afb8969f692b3e324a7c4492ed4919c4920bb52367ae46a9b84f5f609cbeb13550c262830168cf82b0c503d7d4072fa40d46a018b9d2447cc498e4c8d1f289239b234732488678151f08243e0044 13 8191 6 63 11 2047 23 8388607
def cc_33_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xacd625d2882bc9e0f06db61b0b55828940a03b1c0e0691f0e070381c0542002000000000 0x3500d20ba4a83c91a0ea3a7708d90884a34e119c824c8284a2079248100a200824420128d304682e93001a348184920aa4c8289113012480e0a20002441e128d2846820532079448184f12292c80c061ff8143480d20624a816919f2a3a76e8d90704a34611a04a4c8109120392880c4905d8240a812811846 9 511 3 7 10 1023 22 4194303
def cc_33_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xae0ae0ae0ae0ae0ae0a459869619609609229209205fa5c15c05a158158056156056023a2201a41a01811421210c3006 0xe5c9021e0a643b1408740990e4101c81263bd24448a250980490520140bb02448c2790d40b21a01044035e87e6bb0b0d560b1a93ee34e73c6850f895a1612ac3d24e7bc4950e0919c912143723e82c47aae04f53389aab012d86c2530cc49525090a1305a3580ac3f00b619014c31025156042f38910019ae00325c4cc2690b117a0c22ec2f35d7e66b2f0cd56171a8c2d25e8444bb0b493a16124c25242846482fb48f9ce11942b15d5242b29e0556150a8ab712d4ca24b0a41746f82c8c70558500a2848128d582342625c83c47902c490d502242425c15a0903381100192a3e6248770488e4c8e1de92241723c82a25104049204814402024 12 4095 5 31 11 2047 23 8388607
def cc_33_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xa20a01a009e19269018c28a18a08a08a08a08818808428218207e24ba4814804804804614604224014003c205c021001 0x45e35c8b86b8e5c921e71222db1485e828844012093022003354726470eec8d0019a211c0340a809408c1188491e05424a04648d1651762ba2d45d4568b68ab168d7a2c9aec5834e8ae69afbc8f62b11cc55235716462c804f62a09cc5313559c262854168db82b15303d8a40751440e62801c44f03689c06b1340d084018bbb23419c088150128118230ad34c0a869408cd1a1ba2f42145d79269b12cd26251a2bef3418804b50fc9661692b42125185a48d0f8915f391d3ba2364fc29b124526240a2a8c1414280b46b415866826c4704a88c0931141222202344304588408837010613122424254 12 4095 5 31 11 2047 23 8388607
def cc_33_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xa41a029849619609609229209208a48a08a084384084084049e4804804234014003e13e03e03a23a03a034334034001a 0xeec8d1df9a239024c83a47aefc8d50c8251bc0467264791e80f23c81821804a37608d1dc0ba3b0112d314c8e80311cc0524122f48145d8d48ab15d14a401ab46a3558fe69d15cd35fd126bbe2457e647b1f88ea3e91cc7c2388f646d1e08d63a91a39223165e29abac5159209ec721398e226ab544c50b82d1ba0562aa07b1c00e63781a90c0310066b91b48d23609a00335c77a48919c1623302a2ea1448c827918c4d23522f45845d8d66bd168d76359a746a3498ba68516cd063492ebde2597864ab1a0945fc91ebbc2358ca2bac2c565778aac6215165c27aba44d63082e9430592460ab1801450b0251b9046 12 4095 5 31 11 2047 23 8388607
def cc_33_36 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e24702381085840400a0010007433a01b08d806c03601b00c456202f09780bc05e02f0150aa8050106883001800618204100002 0x121092a3692321d04a38008d2749224e1222f41449220912281110e0251bf0465b66991b08d24c09c4971349200712240d24192546c2464360946f811a499244922449222912405109302205404a04608c440d324609c48b1349140712240d02a1a50233468fe8bd165176411ad4813598d66ad164d46359a348034579249b28c92a51124ca124894048d27c9164f1223d82415e229b26c52a4d0a4c9914892c28d2545164a0a23051414340b46f415892826c8f04a91c0932341224402348704590c0884f01062f1a2484244906289170d508481c11c034 13 8191 6 63 11 2047 23 8388607
def cc_33_37 : Nat → List (Nat × Nat) := unpackCursorV4 0x4580c8300 0x1e724493a5224c1449261224604443c128e084672ed3236a349384e24b9349240e245834 7 127 3 7 10 1023 22 4194303
def cur_33 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_33_37 (Nat.sub p 1184)) (cc_33_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_33_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_33_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_33_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_33_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_33_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_33_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_33_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_33_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_33_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_33_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_33_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_33_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_33_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_33_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_33_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_33_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_33_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_33_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_33_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_33_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_33_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_33_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_33_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_33_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_33_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_33_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_33_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_33_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_33_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_33_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_33_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_33_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_33_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_33_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_33_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_33_0 p) (Nat.blt p 32)
def f_33 : Nat → Nat × Nat := unpackForestF 0x90c92a4324990c9224324690c916432449389224e24490c52a4314990c5224b93892e4d24314690c51643144920922482449205224814490c12a4304990c122449389124d2448389120d24304690c11643044002d3e41a4490651237c5e8df17637b568ded3a37a3a8de8e637a388de8da3c83c8f20c237a358ec0ba3b0228de8d2398188e6052379398de4d6378398de0d400b4b8d88d2361348c0d3a303498c0976302518cc162330548c05763193c8c64d2301518c017630051002d1e2f35c89b15a2e35c89b15626b5e89ad7626b4e89ad3626a3989a8d62693989a4d62683a89a0e62683889a0da2683589a0d000b43884d26213458845262114588412a21049884122210468841162104400293e18b5e862d7618a5686293a1c94c8725021c84c87210218a468628fa189298680b21a0208624961882986209400a4b850d761435185093a14249850576141518501761405100291e1325c7f8d5a1225c7f8d55fe25e7f8975fe24e7f89360ea4683a8e9fe24c7f8919fe2457f8911fe23e82e931fe23d8289320a2447f84a9fe1297f84a20794c81e511fe1267f849605a4a816919fe12480c9320324480c4a2031247f80a9fe0297f80a1ff94c7fe511ff8187fe051fe0267f8095fe02400290df4c5a7d3159fa9487ea511fa8487ea111f4b5e7d2d69f4b567e00e1f80347d2d49f4a5a7d2959f49397d24d5f48397d20d400a3f7a0d79f2a4c7ca491e83527a0d39e834d7c0121f00447a0979e825a7a0959ec9287b2491ec8287b2091e82527a0919e823e7a04a5e982c7a6081e81257a00a5e80250028ede5244794521e5144794121e5044741179d045a788571e2150788171e2050741159e08387820d1d045277e8e1d035a77ad41d0356776d21d025e76e931dba3c76e491d02527408f9d0239740539d014d760929d8246740531d0142740505d0140754131d5040740139d004d74ed19d004c748531d2140740109d0041742119d00400028ddc1b5a73a971c1b56736931c1b46732931c1b4572a921ca84872a111c1a5e7268f1c1a5a706959c624c7184a1c61247180a1c6024706949c1a4e706935c1a3e7068f5c1929706495c182970609400a337008e1c02346ecd25bb3456ec925bb2456ec129bb0496ec121bb0466ec115bb04400253db3a5e6ce975b39566e00e1b80346ce539b39466ce4f9b583c6d60c1b39366ce4b9b38196ce0540094b6c8121b20446b8d75ae3516b8975ae2516b8539ae1496b8175ae05100251dad15c662959ac15c6629559895e6625759894e662535a914666253198946662515989446624f9a594c6965119893d6624f19893668c531a31446624d5a21466624d19892e680531a01346624b59d94c6765119d93c6764d19881a662065988186681319a0446680f19a03466205998815662050009436291698a4566549219524465412195044628d7992a3864a8d19283864a0d18a35a628d59908386420d18a3526288e58a2356285698a1566280e98a0396321198a0386280d98a03562a9298a0340024fd7c24e5f09358784861e1117c15e618061860145f05697c15660c4f18313460c061830145f05497c1465f04f97c1365f04b97c01a5f00657f0465f00617c0165f00557c93e5f21297c0140024ed792485e4911791445e4121790445c717971c5a5c7159768385da0d171c525c6d69753505c6d5971a4d5c69057193e5c64e57184d5c6104009375749695d2565be5315d2465ba5315d2455b25216c8485b21115d15e5ac4f16b1345745695d15659e5316793c59e4d16781859e0515d1525745395d14d5744f95d13d5744f16383c58e0c15d1365744d56014a580519601225800b9600225744d15d12e57a0915d12d5740655d0150024cd4db5a536d594db4a56a5014db46564121590445369794da5a53695955a4c556911558285560914da525529214da4e5369295284c54a1014da465440a151024536909501445365394f1345365094d8295360940092f504969412565048f94123d5281214a0445045794115a5045594694c51a5114681851a05141152504539448185120514114a504519411425044d94112e504065410150024ad3f8484fe1112ab5e4aad693cb5c4f2d413c85c4f21412ab564e89313a2444e80a13a0244aad4937b5c4ded51378384de0d12ab4e4aad293514c4d4131350404aad192ab424aa969332504aa9592aa4a4c69012aa464aa569302504aa5592a92e4aa4a52a83e4aa0f52d2464aa0f12a8324aa0c52b0464aa0c000927464939192424a24f11923649e4f119235498121260444645791915a4645592194c4865112193c4864b121818486051191524645391e95c47a5511e81847a0511914a476501191464724f1191424644f91913d4644b91912d4640651901500248d15b49456d1515a49456915159494565140084f4405791015d4401591004e4401191003e4400d91002e4400991001e00212d0da484369110d948436510edb4f4308e10c2343b6d2cedb473b6d0ceda4f3b692ceda4741c9310724441c4a1071243b690ceda3f3b68ed0394c40e5010384c40e100eda373b68cced94f3b652ced9473fc530ff1443fc4f0ff1343b650cfd8383f60d0ed93f3f0060fc0143b64eced9373e84f0fa1343b64cced92f3b64acf783c3de0c0ed9273b648ced8463b60fcf482c3d2090ed83b3b60dcf283c3ca0d0ed8333b60bced82b3b609ced8233b607ced81b3b605cee1243b604c0084a3b0520ec1443a0d74e83513a0974e82513a0574e81513a0138e804900211cb6b4f2dad38e58383960d0b6a4f38c4a0e312438c0a0e30242da92cb6a472da90cdf35c37c4e0df13437c0e0df0342da8fcdd928376490b6a3b2da8dcdc25c2da8ccb694f2da52cd8a5c362940d885c362140b69472da50cd735c2da4fcb693b2da4dcd1a44346570d41343464f0d1934346060d2134346050b6933340930d02442da4bcce94c33a510b692b330d60cc3503300f0cc0302da49cb69232da13cb684b320970c8250320570c81502da11cc6a4c31a500c61542da10cc535c2da0fcb683b2da0dcc105c3040f0c10343040b0c10242da0ccbfa5c2fe950b682f2f8170be0542da0acb68272ec130bb0442ec0b0bb0242da08cb681f2da06cb8a582e2940b68172dc130b70442da04c008462d6170ae1562d2170ae1552b8178ae05d2b8138ae0462b80f8ae0362b80b8ae0262b8078ae01d2ba114ae01c00210ca635e2ac8e0ab2342ac4e0ab134298d68a6356298d48a62392988d4a61392984d4a605a29a910a60560020fc9615a2585589614e2585349605e2880b0a2024258168a10482581589e83c27a0d09e82c27a090960522581189603e2580d89602e2580b49a84a26a1189602c2580989602525c1289704625c0f8970122580909601e0020ec9324824c9109314824c510930442311788c45a2311588c4522309348c2412305348c1412301688db50236d208c0562300f88c0390020dc7f95a1fe5588a04c1fe5188904c1fe514880481fe1788683c21a0d07f85a2161207f8562120707f8521fe1387f84d1fe0f87f8361fe0b87f8261fe078801241fe074008331cc9787325a1cc9587ba4c1ee9107b9281ee490732521cc9387324a1e4530791401cc918779281de490732421cc4a4731251cc168751441cc158741441cc138730420020bc6815a1a05586813e1a04f46805e1a01686f0481a0158680521a01386c82c1b20906804a1a01186a85c1aa150680421a00d86802e1a00986801e0020ac6704416ed785bb5a190d70643501905706415016ed585bb5216ed385bb4a182530609401821305bb4616ed085b93d16e4c45b85a1749405d24816e1585b82e16e0a4008271285684a1561285384a1421620f04a13615e0f04a13515a1204a05e128168550481281585204c1481105202c1480905201c1281484a04e13c1704f05413c0b04f0241281284e0401281184a0421280f84a03d1280b84a0261280784a01d00208c490380e89383a2420e85783a15a0e85584494c1125104493c1124d03a1520e85383a14a0e85184193c1064d03a1420e84f83f94c0fe5103a13a0e84d83a1320e81683d0440e81583c0240e81283a0460e80f83a03200207c2f15a0bc5582f14e0bc5082f12e0bc4b42f05e0bc168350480bc1582f0520bc1382f04a0bc1182f0420bc0f82f03a0bc0d82f0320bc0982f01e00206c2e04406c9781b25a0acd702b3500ac9702b25006c9582a01806c9482903406c9381b24a09c9302724006c9181b2420949302524406c8f81b23a08e0f01b23606c8c8219480864e01b14e06c5081b05a07a5401e94807a1401b0560764e01b04e0720b01b04206c0781b01900205c1a124004568011560624900114a05e130011460044f8161240044c81502c0044981402c004494130480041780105a044150110480041580e04c0381100e03c0380d00e01c0041480d0380041380b82c02e0700104a0041180885c0221500883c0220d0010420040f80103a01a0c00103601017004054010130040440040c80102e0040b40101e0060500101d00204c0001f 11 11
set_option maxHeartbeats 0 in
theorem rc_33 : dagCheckRootsV4 m_33 g_33 ep_33 1188 bds_33 (dagTraceF m_33 s_33 7 f_33) (cur_33 0) s_33 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_0 : treeBlockF 0 32 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_1 : treeBlockF 32 64 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_2 : treeBlockF 64 96 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_3 : treeBlockF 96 128 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_4 : treeBlockF 128 160 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_5 : treeBlockF 160 192 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_6 : treeBlockF 192 224 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_7 : treeBlockF 224 256 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_8 : treeBlockF 256 288 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_9 : treeBlockF 288 320 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_10 : treeBlockF 320 352 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_11 : treeBlockF 352 384 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_12 : treeBlockF 384 416 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_13 : treeBlockF 416 448 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_14 : treeBlockF 448 480 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_15 : treeBlockF 480 512 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_16 : treeBlockF 512 544 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_17 : treeBlockF 544 576 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_18 : treeBlockF 576 608 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_19 : treeBlockF 608 640 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_20 : treeBlockF 640 672 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_21 : treeBlockF 672 704 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_22 : treeBlockF 704 736 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_23 : treeBlockF 736 768 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_24 : treeBlockF 768 800 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_25 : treeBlockF 800 832 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_26 : treeBlockF 832 864 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_27 : treeBlockF 864 896 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_28 : treeBlockF 896 928 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_29 : treeBlockF 928 960 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_30 : treeBlockF 960 992 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_33_37 : treeBlockF 1184 1188 (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) = true := by decide +kernel
theorem nj_33_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_33_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_33_1 h1 h2)
theorem nj_33_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_1 (fun _ h1 h2 => treeBlockF_at nb_33_2 h1 h2)
theorem nj_33_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_2 (fun _ h1 h2 => treeBlockF_at nb_33_3 h1 h2)
theorem nj_33_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_3 (fun _ h1 h2 => treeBlockF_at nb_33_4 h1 h2)
theorem nj_33_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_4 (fun _ h1 h2 => treeBlockF_at nb_33_5 h1 h2)
theorem nj_33_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_5 (fun _ h1 h2 => treeBlockF_at nb_33_6 h1 h2)
theorem nj_33_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_6 (fun _ h1 h2 => treeBlockF_at nb_33_7 h1 h2)
theorem nj_33_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_7 (fun _ h1 h2 => treeBlockF_at nb_33_8 h1 h2)
theorem nj_33_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_8 (fun _ h1 h2 => treeBlockF_at nb_33_9 h1 h2)
theorem nj_33_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_9 (fun _ h1 h2 => treeBlockF_at nb_33_10 h1 h2)
theorem nj_33_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_10 (fun _ h1 h2 => treeBlockF_at nb_33_11 h1 h2)
theorem nj_33_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_11 (fun _ h1 h2 => treeBlockF_at nb_33_12 h1 h2)
theorem nj_33_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_12 (fun _ h1 h2 => treeBlockF_at nb_33_13 h1 h2)
theorem nj_33_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_13 (fun _ h1 h2 => treeBlockF_at nb_33_14 h1 h2)
theorem nj_33_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_14 (fun _ h1 h2 => treeBlockF_at nb_33_15 h1 h2)
theorem nj_33_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_15 (fun _ h1 h2 => treeBlockF_at nb_33_16 h1 h2)
theorem nj_33_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_16 (fun _ h1 h2 => treeBlockF_at nb_33_17 h1 h2)
theorem nj_33_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_17 (fun _ h1 h2 => treeBlockF_at nb_33_18 h1 h2)
theorem nj_33_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_18 (fun _ h1 h2 => treeBlockF_at nb_33_19 h1 h2)
theorem nj_33_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_19 (fun _ h1 h2 => treeBlockF_at nb_33_20 h1 h2)
theorem nj_33_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_20 (fun _ h1 h2 => treeBlockF_at nb_33_21 h1 h2)
theorem nj_33_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_21 (fun _ h1 h2 => treeBlockF_at nb_33_22 h1 h2)
theorem nj_33_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_22 (fun _ h1 h2 => treeBlockF_at nb_33_23 h1 h2)
theorem nj_33_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_23 (fun _ h1 h2 => treeBlockF_at nb_33_24 h1 h2)
theorem nj_33_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_24 (fun _ h1 h2 => treeBlockF_at nb_33_25 h1 h2)
theorem nj_33_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_25 (fun _ h1 h2 => treeBlockF_at nb_33_26 h1 h2)
theorem nj_33_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_26 (fun _ h1 h2 => treeBlockF_at nb_33_27 h1 h2)
theorem nj_33_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_27 (fun _ h1 h2 => treeBlockF_at nb_33_28 h1 h2)
theorem nj_33_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_28 (fun _ h1 h2 => treeBlockF_at nb_33_29 h1 h2)
theorem nj_33_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_29 (fun _ h1 h2 => treeBlockF_at nb_33_30 h1 h2)
theorem nj_33_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_30 (fun _ h1 h2 => treeBlockF_at nb_33_31 h1 h2)
theorem nj_33_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_31 (fun _ h1 h2 => treeBlockF_at nb_33_32 h1 h2)
theorem nj_33_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_32 (fun _ h1 h2 => treeBlockF_at nb_33_33 h1 h2)
theorem nj_33_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_33 (fun _ h1 h2 => treeBlockF_at nb_33_34 h1 h2)
theorem nj_33_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_34 (fun _ h1 h2 => treeBlockF_at nb_33_35 h1 h2)
theorem nj_33_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_35 (fun _ h1 h2 => treeBlockF_at nb_33_36 h1 h2)
theorem nj_33_37 : ∀ i, 0 ≤ i → i < 1188 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := block_join nj_33_36 (fun _ h1 h2 => treeBlockF_at nb_33_37 h1 h2)
theorem nc_33 : ∀ i, 0 ≤ i → i < 1188 → (dagCheckNodeV4 m_33 g_33 ep_33 bds_33 1188 (dagTraceF m_33 s_33 7 f_33) cur_33) i = true := nj_33_37
theorem lb_33 : LowerBin m_33 s_33 g_33 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_33 kn_33 sub_33 gl_33 rc_33 nc_33

def m_34 : Nat := 0x5555aaaa5555aaaa
def s_34 : List Nat := [0xaaaa0000aaaa, 0x1111222211112222, 0x5050a0a05050a0a, 0x5500aa005500aa, 0x5555aaaa]
def g_34 : Nat := 0x1115020215550a0a
def ep_34 : Nat := 0x4400808000000000000000000040000004000000004020204000a0a11100202100000000000000000000000
theorem epk_34 : ep_34 = edgePack 0x5555aaaa5555aaaa g_34 := by decide +kernel
def bds_34 : List (Nat × List Nat × Nat × Nat) := [(m_12, s_12, 5, g_12), (m_1, s_1, 4, g_1)]
theorem kn_34 : KnownBin bds_34 := by
  intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl
  · exact lb_12
  · exact lb_1
theorem sub_34 : ∀ b ∈ bds_34, 0x5555aaaa5555aaaa &&& b.1 = b.1 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
theorem gl_34 : ∀ b ∈ bds_34, canon b.1 g_34 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_34, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl <;> decide +kernel
def cur_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xf80f02f00f00f00ec1e42e40e40e40e40e40dc2dc0dc0dc0dc0c46c40c40c40c40bc206e001 0x538b9349844a04c90406a4c62400c5c5054483c4034042c38240c5c10540f4f0f4b0f470f430e4f0e4b0e4a0e470e460e43b23faa3b8a378233054f054b05470543053f053b05370533052f052d052b0527052505230c4f0c4b0c4a0c470c460c43783f703b58373033282f202b18270823041f041b04170413001f 12 4095 6 63 10 1023 16 65535
def f_34 : Nat → Nat × Nat := unpackForestF 0xba6818fc31dc84c9889210031b8633087e10ed9263240086e7150e1e1c34384810cc217842b084e2150211801f 5 10
set_option maxHeartbeats 0 in
theorem rc_34 : dagCheckRootsV4 m_34 g_34 ep_34 24 bds_34 (dagTraceF m_34 s_34 6 f_34) (cur_34 0) s_34 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_34 : treeBlockF 0 24 (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 24 (dagTraceF m_34 s_34 6 f_34) cur_34) = true := by decide +kernel
theorem nc_34 : ∀ i, 0 ≤ i → i < 24 → (dagCheckNodeV4 m_34 g_34 ep_34 bds_34 24 (dagTraceF m_34 s_34 6 f_34) cur_34) i = true := fun _ h1 h2 => treeBlockF_at nb_34 h1 h2
theorem lb_34 : LowerBin m_34 s_34 g_34 7 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_34 kn_34 sub_34 gl_34 rc_34 nc_34

def m_35 : Nat := 0xf0f0f0f00f0f0f0f
def s_35 : List Nat := [0x5050505005050505, 0x3030303003030303, 0xf0f0f0f, 0xf000f0000f000f, 0xf0f000000f0f]
def g_35 : Nat := 0x1010105005070f0f
def ep_35 : Nat := 0x4000000a080000004000020000000000000000000010101000000200001010105005040000
theorem epk_35 : ep_35 = edgePack 0xf0f0f0f00f0f0f0f g_35 := by decide +kernel
def bds_35 : List (Nat × List Nat × Nat × Nat) := []
theorem kn_35 : KnownBin bds_35 := by intro b hb; simp [bds_35] at hb
theorem sub_35 : ∀ b ∈ bds_35, 0xf0f0f0f00f0f0f0f &&& b.1 = b.1 := by intro b hb; simp [bds_35] at hb
theorem gl_35 : ∀ b ∈ bds_35, canon b.1 g_35 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp [bds_35] at hb
def cc_35_0 : Nat → List (Nat × Nat) := unpackCursorV4 0xd20690320b900c416203101880c405d16e81740b80dc02e016c1ae25702b815c0ae0570290b480a40500a8014009e0a9980d0001 0x1085c0401500f84c03c1100e8340364c00892c0321700c05402e1300b0440120f0099300204d00a13a0244d80892e01e4880685c0181500584c0141100483c00c150018240060503725e0da9483624a0d491834a3e0ce8c80292d0044a8329260c44943085e0c01742f85c0b21682b0560aa154248540841482004e07a1341d04c06812819846060114178440521081403e0460f41103c0380e80d03602a0d4070340100c80382e00a0b40201e0040767634f9bad2e67b47948d0e4aa4f90e92e382478bc90e2723f86c8ee10a377e68cdf414f79a52dde94775450dc993f6fa4eda91376624cd8d12f5fa4ad6c92753a48d4604f4f212d2a04745210cff83f3bc0ecdc0373300ccbe82f2960ac870271be08c6201f13806c3881700204c0001f 13 8191 6 63 10 1023 22 4194303
def cc_35_1 : Nat → List (Nat × Nat) := unpackCursorV4 0xd8b5b0b0a2a0a0a0a0a07d787878555050505050502d28282828280500000000 0xfc5cf854dc44943c5c34f13aed36e45ce054dc44d83cd434c85cc454b04c903c5834b85cb454b04cac3ca8349c5c9854944c90447434 8 255 3 7 9 511 16 65535
def cc_35_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x8822088220881d5741d068d46501314c1304c1214812044510404882008020080200800982000800 0x2f0a9744cb8225b0f2d0696150a6a65750240b8f84c6222260f0c068182ca89c504c26a692d20a6a75250a8a753d369c974c488303b2815902e471323089143c881a430b1da890538 10 1023 4 15 9 511 17 131071
def cc_35_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c08c08828048008007c27c07c07827617607223fa3c13c03633222c32822041c21a11431401211011000a30a0005000 0x1cd1e3e93c7a494ec919cc14b20217a460f24b1dca83b12003058e68c00c164ca5e984b52495a452946a4e8c4950e91a192142a3e84475048e6051c3fa367e464f88c5ed183c15a752ace44b81096ba02e0705ae8079c80cb281262022a8111c124298546f088ae15160122885414068820914022098246b4809e150ec1e090244e0a8220d13422342444c0a83609198162584464460941518c162f0543f098641109c1e0c834 12 4095 5 31 10 1023 19 524287
def cc_35_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc56993d2604c0889102204408811022030a584b01602c040c80100200400800841001843006008210020002 0x7d238832304805c5e0542c04c370440903c1d034c225ec1252c024abe246bd23ebb232ba12eb912d7212502122b805eb705ab2056ad052aa04ea704aa6046a5042a403ea103aa00369f0329e026720259d01e0201d9b2489a2449735c963509525c942509315c77124902388f2348e1348b4588a4508924c882408323c8313c7d23c8013c 11 2047 5 31 11 2047 20 1048575
def cc_35_5 : Nat → List (Nat × Nat) := unpackCursorV4 0xb2a9a8a199919090909090906d686868684540402b28281a18181818180a0100 0xbf4811c13200125e24466028c6092d9ae5ab50b44b9669424cae5884cb00895e0f2b81a3b824ac471568d2389a5483ca80694613288224013c 8 255 3 7 10 1023 19 524287
def cc_35_6 : Nat → List (Nat × Nat) := unpackCursorV4 0xa8348690520987302604c098109610420841082104207c4f81f0383700d85b03606c0c883b06004400400000 0x86491bcae6e248db4888652364a66c144d7279ac4d160966824ccf4819a4f3309a2092c1b2598e53318a26f25add4adb457b54ad6a156d32a5a453b44a567146cb285944fb249d64136c52653a4b81496dd02ab9052e80981410ba0169e02b869224c223c824 11 2047 5 31 10 1023 19 524287
def cc_35_7 : Nat → List (Nat × Nat) := unpackCursorV4 0xb45682d05a0b41682a1d40a81502a054094b28240c808c3182304608c1181f23e0782f01d0ba0740d89a081a 0x802307f83c7db5c7d3507ca507b84c7b0447a83c7a02c7982478a387783c7605c758547502c748240183441a307184c710440181485b5e8535284b4a83b4682a3981a317313d7013a809367f1357e85e7e05a7c056790527804e7704a76846740427383e7303d7282e4f82a72026040227081e7001d 11 2047 5 31 10 1023 20 1048575
def cc_35_8 : Nat → List (Nat × Nat) := unpackCursorV4 0xf83f03d0e6acc198311620c0370ad0d81b01586a0ce327c480900e2182284500811001843002204000400000 0x99240812491a4a902468fa3e8f2328e93d8e1358c92d0792589829800218d23c8c9308b9340ea308b1200193c8883c891248892089a308804c0183ca435ea3b5aa0b56a03529e34e9db4a9b3469ab4299a5a982569724e95a4287a3e70a3d9513e9493d9413c649393f93593932921318d9308c12d8a9258a03e7383d8a02e87829808227f02186a48860447c834788348404c8302482244418248103c 11 2047 5 31 10 1023 20 1048575
def cc_35_9 : Nat → List (Nat × Nat) := unpackCursorV4 0xf8f8e3d9d8d8d8d8bcb8b8aaa1a08b887a78715b515050424039151010090100 0x4fc8d27c2713d1349791a4e9162728a13814c9b8a04d08f24626121120991a84c4942402412f2388f89004c4825a4791e1309609206c4f2264788013c8b8924648f22c4692614c928a20744d24424921240 8 255 3 7 11 2047 21 2097151
def cc_35_10 : Nat → List (Nat × Nat) := unpackCursorV4 0xe81c8790720e03c03806e1dc16aab1560a8350290ce29c13066011e200400610c0180300600c018009400800 0xad924ad924ac134b024eafa42af23aaea36ae13aad136ac929ab921ab02d8802571044978347184c7184c4013c0d9303ea38bdb5ebd352bcb4abc346bba39baa31ba13eb993d8793570132b905eb785ab7056b4852b204eb184daa84caa04aa9846a9045a8844a8042a783687835a702e5082aa68260e022a601e7001da5148a4944a335ca2b50a225ca195ca115098a34 11 2047 5 31 10 1023 20 1048575
def cc_35_11 : Nat → List (Nat × Nat) := unpackCursorV4 0x8004da4a14434023c23823423212c32a1262260260260222201200200200200165141140140121085042040021001000 0xcbb5acab56ca34ec9342c7a5ec525ac4a56c4252c3a4ec324ac2a46c1242a623e7323dc093dc01354292dbf929bf12562921ba03ab98398a036730318a026a7825b083cbe248a2044b003caf84c9a034af04c968349f84cb403cac84c3e824ac03cbb244ab84c8d02481024ab04c7f834b884cb8044a225cb684cb604498834b582cb5024b3124b3124af248b42449fa34b3938b29347104488034b1124b0938 12 4095 5 31 10 1023 20 1048575
def cc_35_12 : Nat → List (Nat × Nat) := unpackCursorV4 0xc01803005c2b055855b28150090910a203c4780f0183300600c01801ca380700e01c0304600c00c610410801 0xce91c6708c1de0792f0340180a6d917b688a5a114dcc8a56c851b6028baf05ed702d6a815b460a5a204ed0826e800faa00759f036740196780b94a0559b0261481166807b3203af5234cb1a843097210468ef234c98923d49232229190144c7126634911f24798c128c58923bc901e247984128c18920248d20c4780913c 11 2047 5 31 11 2047 21 2097151
def cc_35_13 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc198320e21c417893e260482901012003c2780e09c0380700e01c02c6580b01602c0580b00a604800400000 0x6f4d40064980304cdd01e77517bb88b5d6456e8a2973cd6b986adb934ecd1a6f2c9370c49336245e5120f248e78e463c614d688a4a1c51786283c213ddf89aef816b780adbb04ed1026eec0fb72073b2032d8018edc1136a289ad044d98266c41335a6a1ac25cd59286a413350079a7034d301669409348038f12389f91a1044e11c26803044 11 2047 5 31 11 2047 21 2097151
def cc_35_14 : Nat → List (Nat × Nat) := unpackCursorV4 0xbf2e0b82e0b82e0b82e0916409024090186601615816048901400e1380c1300c0300631806018003 0x7f917bf88a5fb15afc8ab7e053bee29bb9145cc8a17d817be60b5f2056f68297b011b7208beb03ef501ef940f2a8075e4036f181af880d1dc065e102e5381578009868045df01ecc80ef6cd73b44b9d9250ec0ae75c5439c689d5238ea11a74c4e3a4269bd034e81a6738d439a4a0e2344711267204906e289c513ce209a0dcd0382481c0040 10 1023 5 31 11 2047 21 2097151
def cc_35_15 : Nat → List (Nat × Nat) := unpackCursorV4 0xd2c9b3a9a8a1998a81808072696868686845404032303029280c080100000000 0xed844f483cf402cfe944e8044f383cd2014fd350d9834d8844f303cd2048fa83cfa034edb5ce7044f883cf8034f782cf7024dd04497834f4034f4b4ef3b42f303ddd0357783c 8 255 3 7 10 1023 20 1048575
def cc_35_16 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e047023811c0842c106080fc2781bc01e00e436e13701988cc06213005782b035802c014869c24e02509280940441a201100022 0x21e2388748d21c13886c4d1bd034844d10e32448604913f2348284e2041343c49320912880c490e33408448e21123e5748ca0f12d8304942c34483c911582345608c20d2408308d2061388288e2092342384d2062440b05303c13d8184d44124c8104a2031248a116a26456894d7a2035a87cd5a1a35277cd39a134d864926172414f08f61623a8548e61423884c8da122358408d1822318385360b1452344f60813a81c4e6051388084da011358004d0cb1317e0129f70496ec119a10416ec0d9ec035 13 8191 6 63 11 2047 22 4194303
def cc_35_17 : Nat → List (Nat × Nat) := unpackCursorV4 0xe05e00e00e00e00e00e00cc5cc0cc0cc0cc0cc0cc0b46b40b40ac2ac0ac0a42260201200182141140140140140005000 0x12004c8fc221ea0f238059188248ec26474112390791c0341dc1245e17234099198448c81e4620d0430591784d8b822c56110030292715d8a8ad4a455a502ab2785e9382ec9a13a4c09b2584c7b42549411a4908b2384468c2148c0fa4307b2103c5a41d4820da3e06b1e8343c8194780ba3705b1b02c2b41546a09a3004b168241081145807a2a03ad4b446ddae44e941a9690d6b4c8911c4468d22227110934 12 4095 6 63 10 1023 21 2097151
def cc_35_18 : Nat → List (Nat × Nat) := unpackCursorV4 0x920490220b0828014001f82f817a0bc04c486002c11600a04500241120068a3401a007183801420a005002800050000000000000 0x26035c97cd425e25c9749409315c9649705e154964534521459645405e45000cd700305c95517a2c45d9e0d7a7735d9d8d7220359758d56753529d0d46723509bc97a6e25d9b49718a2595049566a2529a49466825098c57a6215d984570d51592485565c15296c5465a1509605365714595817a4f05d95813a5504994810a500417e40e9bc03694c172480349441722e02400c1522f0247381124503c9000d23b02c8d0091a904c9100f23f0348e80b2330248ac0722b04a92011a4504c910111310348e40b232024 13 8191 6 63 11 2047 22 4194303
def cc_35_19 : Nat → List (Nat × Nat) := unpackCursorV4 0xec1d83b0722ccced982b00600995112203c4780f0145280500a014014a280500a01402805000500000000000 0x4fa8e27c460d484c738221ea0f1310682182c1dc1251657a8a2bb2a9558a8a93f6529be28d448569542ad08139f3095418466b8215040f96f0753f8363f0194fc0b8b70553d826164114f407a2a03ad6b5c9c52e4d8942672b93015076dae4e09726b4a13315c97ca83f4121bd068fd03a9cc1b1f2d72714b938250994ae4bc5426c6b935b505112e4c85725d2a02c35c99d2e4cc942652b932150 11 2047 5 31 10 1023 21 2097151
def cc_35_20 : Nat → List (Nat × Nat) := unpackCursorV4 0xa212f89780bc05e02d09680b405a02b09502a805402a01500a804a2a5007ac3811a087183801c00e0070010a0800400200100002 0x8313006c482d835ab54d5ad334eb44d0ad025ab3c95aa323da808eacd236b2c8d6c815eb1056ac3156af854abd14eaf0536bb14cae452ab6146ad4516aa144a9850aa513ea8c4f6a212ea804b57503940c0c4bb02919c084c501da7c0669e0150200469b25ca689429735ca58d40484541205729214ca445129013ca3c4d27a45e939175dd34da70d2699345868d054824da60926952456209069415da4c5549914da385268d14534c5068b05aa281665605693814656046a2411653044944151db35c6b4d414425c3e49409315c16054288238a1c8d286138a144d1a4038a044f280130 13 8191 6 63 11 2047 22 4194303
def cc_35_21 : Nat → List (Nat × Nat) := unpackCursorV4 0x812007c5f07c1e1781d168d735c170585605815154150541501f8701c07010c40100220802000800 0xb08a6582512c00315f814ae8a2574512b02495c240ac51e56e8c2a92995213ca8496566902b02495a24aac9235628faaf4655714aab4a35484b6a125556126aac92aec0a5040425e0191a008d52532a82795392ca90a20064d2a128801924 10 1023 4 15 10 1023 21 2097151
def cc_35_22 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc5b0750ea0d02c71612a154090d202023c260ca1121240388700a2140280310600c01800180000000000000 0x170240b7c9a0064f0032780e834be9af5f2d6af46ad79b52bc1a75ded2aed68d76342ba12f5cc94ae449571246b711f5448f6e12956f146b749f54a4f6dd25d6e129b3491596486db07a508391fc1adb40c58005a8a825ad0a25944d2b32696bb50b58ae5644d2b12896a134ac09a5a48d2b72895c134ab8a2592492ad26956144b389e556512cc27965248b24a458e532c62896293c 11 2047 5 31 10 1023 21 2097151
def cc_35_23 : Nat → List (Nat × Nat) := unpackCursorV4 0xbc29f13026044480500200400800c2180300600a1140280484710e01c0304410800c21802084000400000000 0x1f49c632d6b176ad8b34ec51a162692b1048d87a3ec391edb88d6a04658695ec28ad61255b082a58394ec10a560651b0228580936b709ae004baa025abb83941418992076ff0337f01507008df8912fb28975a34be1ae5eed42f60b97a850bc81c5e20d2ee49971a34b80925d44d2eb49174948b9d1e5ca8f2e34816f934 11 2047 5 31 10 1023 21 2097151
def cc_35_24 : Nat → List (Nat × Nat) := unpackCursorV4 0xe81d0371ec163cb85702a24c498111201400800e11a1302584b0160206400708c11803004106108210001000 0x31e0998e8440241e1004b32f6bd97352cb5a5658d1b2b4bd9525ac9d2b64c94b2549d9224ac8d2364490b0047d51a3dc80ad63e55b0f27587139b749b5464c6dd24d809256041ea300d48505b8e029c6c1293e084bd03234811b9c9a630d42fc2b988a44bb89a62a8d2e526953924c49206228f2ce24966134bf1226185330b28975934b249654e4e3062b982954bb9265c64d2a92995d144 11 2047 5 31 10 1023 21 2097151
def cc_35_25 : Nat → List (Nat × Nat) := unpackCursorV4 0xc03803005a3b41682d0524a41482714e09c07e0f01a2302584a0921240480900c31422043086008210010801 0x171934ce8a65504f3352599d13dcd49d6724db3826b9a93400c9268093734495a8246d3922e9a57b492b5a4156d08a968253b4029b9f93ecf89ee7a4f3022759e136cec9ae6e4d2a62659b12ecd09699607733033990150a408dac9133029162a34aa11a5a8932fb28994b5cca1a858a942ca47954238ae11e5c0493212697d95c 11 2047 5 31 10 1023 21 2097151
def cc_35_26 : Nat → List (Nat × Nat) := unpackCursorV4 0xf80f80f41e83e80e80e80dc3d81d41d01c823a43803023002822802802802801c31c01c01c01c01c01c0085080002000 0xd744c35f240d784f35c124d68d4359340d604c00324c00c5308e14470051037044de917b7945add115b73452dc4d7b6d352d54d3b3634ddb093b6b24dda893324249bb491769242da090763240d848f760235d6c56b57156d5853b4114dd584fb55139d404cb4e131c404aade126d50134a704921c1175304182c0f5bf0352f80646a011d4453339124d3c53338134d305334b13cd284d34713cd184d34512cd100634301400c5133a134 12 4095 6 63 11 2047 22 4194303
def cc_35_27 : Nat → List (Nat × Nat) := unpackCursorV4 0x8a357a5605605225015005005005004844424404023e13e03c13443213203203012842802802422210ac0a0062022001 0xe009c6fe4c041241c8a5ae412b71e93b8e49baaa45cd1216268eae146dc595ee20ad70e55b862a5c2946d54a2f084fb04275c1936ae4997044bb3425a600291b0109a207781033bf0150d008ef89237b489b9344de12e6ee943760b9ba850d64aa6b44d372691b3a30acd186cc4c365481b8234dbc9c6dc0d2b84997724cd89a65749131227170124acd1a6cc0d2b0269b3b4ed95a16c48f6af46baf94ad60a36244ab6424d0683d7041a97e0646b023b1240c4494574d02df249ae924 12 4095 5 31 10 1023 21 2097151
def cc_35_28 : Nat → List (Nat × Nat) := unpackCursorV4 0xcc1982e2da1b41606c0580b0148e901fa3c0688d01812c2580b0103200400518a01401882084000400000000 0x3a0238e7c8d35a134e780e39d034aa4d12a924c0b01339703ce580d3a945ee9914ba535ee90d6ba1356e70d4b8234ed00d379b24de68916f023de648e798235c888c78f14ae3852756146d0050756136e144d60e04d7081148d03de540e7940352940c792134d1449351134d3c5138d248e3091345148dc85138a13ce244d2ee24cae0902a7128aa04f2e3134 11 2047 5 31 11 2047 22 4194303
def cc_35_29 : Nat → List (Nat × Nat) := unpackCursorV4 0x8e657c5605415405214e24c14c04c04c04824804804043e13e03e03e03830d60c00c00c0063060060060060003000000 0x5e054f08133c1044f000f3bf0341dc093c445eec1177cc35de90d6774355f24d47c825dca8966f4255f1c947c515eee0577c514ef10527bb142ee45079013ad5c4db1f12eb3c48bc305d2dc16492055ef81469304d95c114dd01d1d4057bc15cee8572ca248bf091003154ed4933b4240d3053372144b144f2eb13400c493ad138eb04c058120edc977af25aeec95bb9255ee057bb715ded853b8614aecc51b42142ec84fb0813aec44dabe132ec04bbaf12d3040a46d02134c077ae019eac05442011d30d13a8234e9c0d34c350e8c973a2250 12 4095 5 31 11 2047 22 4194303
def cc_35_30 : Nat → List (Nat × Nat) := unpackCursorV4 0xdc3dc0dc0dc0dc0d03d00c82c80c80bc3bc0b81a84a80a41a401e21c01c01c01030c10c00c0042001000000000000000 0x34c299ed13cf549a7b6533da28975934b24986424b3d6299ea944b149e7a64d392275ae136c84977a448843059f325ef952ef88957af4a5c8a4ad6d236408fad0465f2156f10aafc653be229bf014ce20a57be51bde28bee944d24a17b84fbd927bec13cc289d7ae4dbd426be8934b10997a04bbaf25a6f02d1e0129aa077cf033e701516408f968e3ca469ad134beca2006d73c62700195c 12 4095 6 63 10 1023 21 2097151
def cc_35_31 : Nat → List (Nat × Nat) := unpackCursorV4 0xc606207083840c206103081840a67510a880be25e02f01684b405222805400a004e0a60453828010107043801420418200004000 0xff80d1ae89c3ff34e7fa684ff0939fd9213fa23d7f2474fe08d9fb91ab151296c82428600f4e401a99302d25804a38c1307781e42045e83c8a506cd7a0d1a940734d80a695060d1a0b1a2c1525e8244b503c95a0492940824e80e49b0188fa0291eb141395a2262c884b60209540312980425100449a00092bf612454c24285c134e382299203d25606a6080b5fa814bf40251d0042bf0911e30a23e714a78c28c30c06438008aca35c0900b824c531e822f3b745d6f469afc8d25f89a2b9c3415f449afc0929f7924bee2487da48cfb0915f59223262417cc2b4f94565e28ab3b715178a28cf905154a02ea5805513209afa8125f48228ad0411840321b8045f39243bc1447742a8d78511a289c3721447b6278f584d1f089d35e136 13 8191 6 63 11 2047 23 8388607
def cc_35_32 : Nat → List (Nat × Nat) := unpackCursorV4 0xf3f0e9d3c2c0b2b0a2a0a0a09290908280808080805d584a483a3130301b0300 0x208a447fa4920f8446ba4920ea44838521fe1248208d1fd924832931fc12482e931fb9248284a209924822d420825081c8f2069288184920582881409001a447f449001a347f2491701247f4531fc93c54e4b15c23062a4e169130 8 255 3 7 10 1023 22 4194303
def cc_35_33 : Nat → List (Nat × Nat) := unpackCursorV4 0xa209e29c19c09a19a09a094359e5805805425405405405024e14e04c14c04c04a14624414214203e23c13c005c021001 0x2a71285c0248aa04f0710220f12308722590e048226a2f44a4528926b511cd5a231a744534d84c68b014d0a2112f44125a8804ad0fc94a1f12342624587a47d0148f59689eae413564825b0f04a61d892ab912143209a724114bc81c90903130c05b0e80a61b8128ee02186a2910d0512189ae43025c8564690b49321509242b3508524a000c930019262ba1445c62684fc91219a2f43245a85e8ad0b914a131a740634d8584b50a095a1392740824d84e47d0988e60c11941623184a29ac10525768a2c2414173427ad804d596096ae212584609a5501249b022c220412f005241c085ff8923fe014 12 4095 5 31 11 2047 23 8388607
def cc_35_34 : Nat → List (Nat × Nat) := unpackCursorV4 0xdb5b0350e81d01a0340680bcb782d1581ac350690d20378604c0180284484900e2182284500a008608400800 0x8d2d7632b5a8dad5a35b558a6d3a0d3428d497a34a5d8d093a1fa4a8ce91a04a428cc8fa32a3d65c4f57313564c4b6321298c64955f1212f40e4850313100b6310298be09479021822d321825c8568d22d1388b24d22c0388ae0d2182448aa52216a345525317723c25e0d22eb5e8b8d6a2db568acd4a1eb4e80ed362a25e8a694a2324a88a92613a4680e90613a3687c8d5cd94d6c25157813d8a44e6289356044c58b1295a64849e03d8a00e6278352a00c4ca02d25c09618a44898d122584481c8d22435083a9720ca3482e91207248888522219448208f218b5c 11 2047 5 31 10 1023 22 4194303
def cc_35_35 : Nat → List (Nat × Nat) := unpackCursorV4 0xf81f03d0e6ac8390310e01b47606b0d60ac1504cf180300508a01211c4304600a1140204308600c018030003 0x23e89247a24e8de4851208ea3f91b47e13a8f826cc604a56b89099602d26404b1e04e23c8924782400066b91e89423b89c00325c5f84a84c40d23aa2f46645d90c6bd214d76421ae45c35985e6ab20cd4a401a8c7b3508ec4bd1a89763b1274752498da4851ac9062391d4282368e82bac285657a0aac7315162e252b544863902e96f0592820ab1c4144ca8169300258de6a11b89723612e2c91485f628800c9520812000323458a2783e48c230896460120 11 2047 5 31 11 2047 23 8388607
def cc_35_36 : Nat → List (Nat × Nat) := unpackCursorV4 0xb25b20b019ca9a19a09a09a09815de5c05825615225015005005004e14e04e048348015a1211201200e20e00c1025001 0x19811e2e923494029927c5117589a3d31249284951dc91a2a91f41c23293a27b2704d598096bd21252f8052434085649a614424c91c8bd1a5176199a6ca334994468b158d064992d4922598ec4ad1a49463b1234912458a847d06c8c97d0a6ca114a93c29326c5224d0a3499145930288c2050597896ae812529009b25c1264b0229690412f605242c086371224941488d84a90c4d72089a840e23859446122c132450220f503c9266bd248d763a9aac653528926950b0d1a4892b47525592049d10492a4792341224291c47d1948f58c89cad813165425b2344a646092ac412132e07a4cc0d4c5016c8902991004a3f0086089ae43135c8f44b90a84d2241244292448564692084e24089a47d124 12 4095 5 31 11 2047 23 8388607
def cc_35_37 : Nat → List (Nat × Nat) := unpackCursorV4 0x9e04a164051828c0460208b04082041020810408203c15e00f007803c01e00f006c3330d980cc0640aa2024c1000608108080001 0x12fc8e25f11a35a1349660712b00d1b792234c14c7c227adbc4d5a291e4ba1289722492c80a2558124b52389684692cc4e25909a1bd0349504986908f2570944ad1249580512ac090d69a01fd04836a08129c502541a54a63463fa4729cc8c62589cc1f13174e07adb80d66422ecc645a9988ad329156649af4c835d98e69d318d3625124c1e2418ac47b3148ea6211ccc323898446d3048d66011a40923174c29adb4515ce09ecbd13a9782732ec4e25c09b4b713596c268d084c4fe0249b404143407b2c40ea5801ccaf03895406d2a40d65281a1a30318604b91dc9117d8a22ea124 13 8191 6 63 11 2047 23 8388607
def cc_35_38 : Nat → List (Nat × Nat) := unpackCursorV4 0xa607b67627417217207206e26e06e066466066066064131a3002e12832802612602412402021651601600c5082004000 0x13ad17a7522ecdb45598c8a53a4d5a6d9aace834e98c69b1708f67391cce6235824462e904f67289cce21356922628a0134e7822a2003d9be0733780d4d701880335c9aa4a000cd720822e4d535c8604b9354d3a669a122703d39a06a7381126da2f4c745d9b86bd324d766e1a74db349998685328d066d12f4d925d9b04b91049661792acd72529ac4a3350942698aeb881596e82ab3485466882e9f30593ac0ab3401451301e9cc03594e069338d72669284a60349966b800cd50019a24a80348564692fc4e25d09a4b503895c0690388f25f0944b91249680512b4092089a044c2488984731fc8c5d409eb70135 12 4095 5 31 11 2047 23 8388607
def cc_35_39 : Nat → List (Nat × Nat) := unpackCursorV4 0x320621c41882e1dc0b81702e05c0b81494fd1c1342588530a0140280500a00c418030003 0x2189a63721449ec2793d44d0ed9a64f124c9e04813bc532770a04e845e9908bb3acd6a751accdc3569906a3370d1a749a2c3324d9f04933dc9161f920c4d239840462de85367a0a4cf314570c282ea44f5b889a9dd04d9e40933b4114f68209fe03936c063338d12659aa43025c8204a10388e21591a3451386b42686900e0de81a4e423c9c64606a41327081e4e0034 11 2047 5 31 11 2047 23 8388607
def cur_35 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_35_39 (Nat.sub p 1248)) (cc_35_38 (Nat.sub p 1216)) (Nat.blt p 1248)) (cc_35_37 (Nat.sub p 1184)) (Nat.blt p 1216)) (cc_35_36 (Nat.sub p 1152)) (Nat.blt p 1184)) (cc_35_35 (Nat.sub p 1120)) (Nat.blt p 1152)) (cc_35_34 (Nat.sub p 1088)) (Nat.blt p 1120)) (cc_35_33 (Nat.sub p 1056)) (Nat.blt p 1088)) (cc_35_32 (Nat.sub p 1024)) (Nat.blt p 1056)) (cc_35_31 (Nat.sub p 992)) (Nat.blt p 1024)) (cc_35_30 (Nat.sub p 960)) (Nat.blt p 992)) (cc_35_29 (Nat.sub p 928)) (Nat.blt p 960)) (cc_35_28 (Nat.sub p 896)) (Nat.blt p 928)) (cc_35_27 (Nat.sub p 864)) (Nat.blt p 896)) (cc_35_26 (Nat.sub p 832)) (Nat.blt p 864)) (cc_35_25 (Nat.sub p 800)) (Nat.blt p 832)) (cc_35_24 (Nat.sub p 768)) (Nat.blt p 800)) (cc_35_23 (Nat.sub p 736)) (Nat.blt p 768)) (cc_35_22 (Nat.sub p 704)) (Nat.blt p 736)) (cc_35_21 (Nat.sub p 672)) (Nat.blt p 704)) (cc_35_20 (Nat.sub p 640)) (Nat.blt p 672)) (cc_35_19 (Nat.sub p 608)) (Nat.blt p 640)) (cc_35_18 (Nat.sub p 576)) (Nat.blt p 608)) (cc_35_17 (Nat.sub p 544)) (Nat.blt p 576)) (cc_35_16 (Nat.sub p 512)) (Nat.blt p 544)) (cc_35_15 (Nat.sub p 480)) (Nat.blt p 512)) (cc_35_14 (Nat.sub p 448)) (Nat.blt p 480)) (cc_35_13 (Nat.sub p 416)) (Nat.blt p 448)) (cc_35_12 (Nat.sub p 384)) (Nat.blt p 416)) (cc_35_11 (Nat.sub p 352)) (Nat.blt p 384)) (cc_35_10 (Nat.sub p 320)) (Nat.blt p 352)) (cc_35_9 (Nat.sub p 288)) (Nat.blt p 320)) (cc_35_8 (Nat.sub p 256)) (Nat.blt p 288)) (cc_35_7 (Nat.sub p 224)) (Nat.blt p 256)) (cc_35_6 (Nat.sub p 192)) (Nat.blt p 224)) (cc_35_5 (Nat.sub p 160)) (Nat.blt p 192)) (cc_35_4 (Nat.sub p 128)) (Nat.blt p 160)) (cc_35_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_35_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_35_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_35_0 p) (Nat.blt p 32)
def f_35 : Nat → Nat × Nat := unpackForestF 0x276a499da9167a93c9ea4d2769499da516768499dc932772409dc532771409da11400b4f9bd17a6f45d9bcd5a6f34e9bc8e66f2359bc4e671a3c9c68c26f1359c00f2700349bc0e66f035002d2e6834e9a0d266825e9a09766825c9a094a682519aad3a682509a0576681519a017668051002d1e66b5c99a94252c56996d7252c5594ad7a52b5d94ad3a52b4d94a8ea52a3994a8e252a3694a8d652a3497c8e25f23494a4ea5293994a4e25c9289724925293694a4d6529349648e2592349644e25913494a0ea5283994a0e255928956492558289560925283694a0d65334a94e5025334694a0d000b4392cd264b34592c52a4f94c93e5124b1499384f64e13592c5224b14692c5164b14492c1264b04500293e4a148910d7a4435d91095a4424e91091a4423e9104a644125914132450449100a64402500292e38b5e8e2d7638b5c8e2d4a409389024d238b518f88da3e13a8fa4923e1368e2d423ba508f24923c2408ee4e238a4e8e29263895d8e25463885d8e214400a478dcd423725c8bed5a3625c8bed562fa5e8be9762fa4e8be91a2fa3e8be8f62f9298be4962f8298c04b2301208be09400a4389ed7a27b5a89ed5a2b9388ae4d22b8388ae0d227b528aa52227a5e89e94a2793989e4d62783989e0d400a3f86f17a25b448961121bc5286ed6a2435086ed5a1bb4e86ed36219488865121ba5e86e96a1ba5686e94a1ba4686e8fa1b92986e4961b8298704b21c12086e09400a3b8685221a14484517a1145a860d721825c84515a1145285a9321125a852d4215124852942112568448fa1123984453611141844136110410028ddfa45e83e111fa4528389120e1487e8d79fa352832931fa34682e931fa3457e897a09928826491fa25a820d42082507e895a0523c8144a2051248140a2050247e8949fa24e7e8935fa23e7e88f5fa12a7e84a5fa1287e8499fa1257eed39ff0347eed09fba4e7ee909fba3d7ee8e9fba367ee8d5fa1247e80a5fa0250028cdf4b497d2d15f4a4a7d2925f4a487d2919f4a457d2911f48497d21140094f7ce921e725e79c975e715679c539e714d7c24e9e714c79c519e714579c511e713e7b4531ed14479c4f5e713c79c4d9ea94c7aa511e71357a64d1e912279c4d1e712e79c065e701500252ddf35d7948e1e523477cd45df25d77c945e313877c539df14977c175df84c77e111df83c77e0d1df05100251dde15c756959dd15c756955d595e756575d594e768931da240756519d593e7564d9d592e7564b5d58197584e1d613075605400943729179d3a3474e0d1ca452728d79ca35a744971d1250728d59cea3873a8d1ce83873a0d1ca352728935ca2457288e5ca23572c0f1cb0347280e5ca0350024fdc91346fc969bf2566fc939bf24d718921c62446fc579c493c7124d1bf15a6fc559bf1526fc519bf13e6fc4d9bf12e6fc065bf9386fe4c1bf0150024edbda486f6911a9c5e6a7169baa5c6ea941ba85c6ea141a9c566a7149b93486a6d79b72346dc4e1b70346a6d49a9a4e6a6935a9a4c6a6909a9a416c8d39b30346c8d09b21266a6901b12406a68f5a9a356b8901ae13c6ba4c1ae1246a6569ac3506b0d01ac1306a6559a993e6a64e5a984d6a6104009376a25319924669e53199245664579a514c6944f1a5134664569991566864f1a19346864b1a1818686051991526645399914d6644f99913d6644f1991366644d59c13d6704d99c1356644d19912e66a4d19912d664065990150024cd98148636d798db52636d298db466369798da5a650d71943506369598da526369398da4a6369198da426424d18d95a6365598e84c63a1118d8296360940092f5fcd698c3505fcd597f34e62a8d17f3425fc92988a406228f17f2465fc8f97f23d5fc5798594c6165117f15a5fc5597f1525fc5398295c60a5517f14a5fc5197f1425fc4d97f12e5fc0657f0150024ad7da445f65116d35e5b4d697ab5c5ead417a85c5ea1416d3565b4d49788385e20d16d34e5b4d297724c5b4d196d3425d2921751345d25216d25e5ce8f16d2525ca8f16d24a5c69016d2465b45296fa405be4d16d1465b44b96d1295b40f56d03100249d4f35a5acd416b15c53cd596a13453cd396923453cd094f25a53c9596713c53c8d96613c53c8d564a485925214f15e58a5316294458a4f14f15a53c5595f94c57e5115f81857e0514f15253c5394f14d53c5315d14453c5295ba4056e8c14f14653c51555a4a56690155a465568f9581245568c95594a556519559265564954f14454e5315393c54e4b14f14253c4f95214453c4f54f12e5425114f12d53c0654f01500248d46b495349714d25051ad1546a4952cd714b35051a9154695d51a5554794c51e5114793c51e4d14694951a5140084f4f45793d15d4f415942a3850a8d14293850a4d13d04e4f41193d03e5004f1401304f40d93d02e4f88e13e2304f40993d01e00212d2ab5e4aad752ab5c4aad492ab514e60d92ab504e0971382504aa9792aa5d4aa97135b5c4d6d412aa524aa9452aa504c8971322504c8571321504aa5792a95d4aa5712eb5c4bad412ea5c4ba9412a9524aa5452a9504b25412a94d4aa5152a84e4aa124008474a6171151564a2171151554541791505d4541391504d45413115046454115240464541111503e488131220444540f51503c4540d91f84c47e111150354540d11502e4701311c0444700f11c0344540b51502c4540991884c4621111883c4620d11502545c135170454540911501e4561111501d00210d0045a44e94100456400d7910a384428d1109384424d10035a400d590da384368d10d9384364d1003524009250c1244009050023a4008e5002384008d9002354228f90023441e9110014d4189010623440051504a384128d10013a4004e5031354004e101928406491001364004d5001340020fcefc5e3fa510efc523be568fd3503be558ef94e3be534ef85e3e80f0fa0343be168ef8563dc0f0f70343dc0b0f70243be148ef8463be0f8ef83d3ccd38f40343ccd08f303d3be0f0ef8363be0d4ef8343be0b8ef8263be0780083b373178dcc5a3aed70eba5c3ae940eb95c3ae540dcc563a48e0e92343a44e0e9134373148e834c372d68e6b5039a940dcb56372934dca413728e4e41243728c4dc94d3884f0e2134372504dc93d380900e00403724d4dc85a37ad40dc8563720f8dd03c3720e40083736e110ccc5e36a510ccc52366130cc946362130cc945332178cc85a356d40d5a5c356940cc856348130d203c3480d0d202c348090d201c332148cc84e332134cc83e3320d8cc82e3388e0ce230332098cc81e332074008332fcd68cb3502fcd58bf34e326490bf342320520c81442fc978c5a4c316910c5928316490bf25a2fc958bf2522fc938bf24a2fc918c1928306490bf2422fc4f4bf1352fc4a4bf1250020bcbe248298d78a6352298d28a63462988e4bb2442988c4a613e2984f4a605e2e0130b8044298168a60562d4130b50442d40b0b5024298148b2a442ca4e0b31242ca4d0a604e298134b11242c24e0ab24e2ac908ab23a2ac8d8ab13a2b6490ab1362ac4a4ac1342ac484ab02d298130a604a298118a6045298110a60422980d8a602e298098a601e0020aca494829251087b5e21ed68a135c284d40a125c284570a115021ed5887b5227a8d09e93827a4d087b4e21ed289bc5826f1409b94c26e50087b4621ed089a23c21e96898b5026294087a5625e8e087a4e2588f09612421e9088793e21e4f48793c21e4c89294c24a51087931238928911242429008e2462388f88e2322384f48e13521e4c08ca3c2324c08792d22e4d08b12021e4948782e2208c0891242224808804c21e0a400827218920860441c0d78703521c0d288404c1c0d18830241c08e4822441c08c48103c1c04d87fa301fe0f0701351c01787005a1f2d707cb501f2940700561e6130798441e60f07982c1e6090700521e28e07004e1de0f07004a1c01187485c1d21507482c1d2090700421c00f87003d1c00b8700261c4130710441c00787001d00208c62a5a18a9586da481b69106295e1ac5306b1441ac4f06b13418a5686295618a5486294e18a52867a4c19e900629461984f06613418a5086293e18a4e86293618c5306314418a4c80081f1869204ea5e13a9484ea4a17e9004ea4613a8f85e24413a8c84e92e13a4b44e85e13a16859b5c166d4059a5c1669404e85615c1305704415c0f05703413a14855a381568d04e84e1500f05403413a1284e84613a1084e83e1441305104413a0e84e83613a0c84e82613a0780081b1349204d2440e49783925a126d7049b5012697049a50126570392560e49484723811c8d0471340e49383924a11116044450110930442400e4918392420e48f83923a1064f0392390e48e04013c0e48d8392320fa4f0392310e48c03ca300f24b03915a0ec5403b1200e45583901e0e68c03901900205c37a480de1100125e0049480124a0d6900012460048f8342440048c83302c00449831a300c60b0011250041780105d0041702d0540b41302d0440b40f02d0340041682b9500ae500010560041542a138094538251420944e8281300944d82512e09a4d025122096480250150041502185c086130218440860f0218340860b0010520824e00104e07c1701f0540041341d93a0764d80104c06a1701a85406a1101a83c06a0d00104a0041181885c062150010450041101505c0541501504c0540f0150340041080103e04817012054048130120440040f40103c03a1700e85403a1300e84403a0d00103a0364c00103602c1700b05402c1300b0440040d40793a0264c00793601e4b80813401e4880103401217004854012130048440120f0010320040b8030540040b40101e0060500101d00204c0001f 11 11
set_option maxHeartbeats 0 in
theorem rc_35 : dagCheckRootsV4 m_35 g_35 ep_35 1273 bds_35 (dagTraceF m_35 s_35 7 f_35) (cur_35 0) s_35 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_0 : treeBlockF 0 32 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_1 : treeBlockF 32 64 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_2 : treeBlockF 64 96 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_3 : treeBlockF 96 128 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_4 : treeBlockF 128 160 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_5 : treeBlockF 160 192 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_6 : treeBlockF 192 224 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_7 : treeBlockF 224 256 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_8 : treeBlockF 256 288 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_9 : treeBlockF 288 320 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_10 : treeBlockF 320 352 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_11 : treeBlockF 352 384 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_12 : treeBlockF 384 416 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_13 : treeBlockF 416 448 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_14 : treeBlockF 448 480 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_15 : treeBlockF 480 512 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_16 : treeBlockF 512 544 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_17 : treeBlockF 544 576 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_18 : treeBlockF 576 608 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_19 : treeBlockF 608 640 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_20 : treeBlockF 640 672 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_21 : treeBlockF 672 704 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_22 : treeBlockF 704 736 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_23 : treeBlockF 736 768 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_24 : treeBlockF 768 800 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_25 : treeBlockF 800 832 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_26 : treeBlockF 832 864 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_27 : treeBlockF 864 896 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_28 : treeBlockF 896 928 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_29 : treeBlockF 928 960 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_30 : treeBlockF 960 992 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_31 : treeBlockF 992 1024 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_32 : treeBlockF 1024 1056 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_33 : treeBlockF 1056 1088 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_34 : treeBlockF 1088 1120 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_35 : treeBlockF 1120 1152 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_36 : treeBlockF 1152 1184 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_37 : treeBlockF 1184 1216 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_38 : treeBlockF 1216 1248 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_35_39 : treeBlockF 1248 1273 (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) = true := by decide +kernel
theorem nj_35_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_35_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_35_1 h1 h2)
theorem nj_35_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_1 (fun _ h1 h2 => treeBlockF_at nb_35_2 h1 h2)
theorem nj_35_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_2 (fun _ h1 h2 => treeBlockF_at nb_35_3 h1 h2)
theorem nj_35_4 : ∀ i, 0 ≤ i → i < 160 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_3 (fun _ h1 h2 => treeBlockF_at nb_35_4 h1 h2)
theorem nj_35_5 : ∀ i, 0 ≤ i → i < 192 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_4 (fun _ h1 h2 => treeBlockF_at nb_35_5 h1 h2)
theorem nj_35_6 : ∀ i, 0 ≤ i → i < 224 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_5 (fun _ h1 h2 => treeBlockF_at nb_35_6 h1 h2)
theorem nj_35_7 : ∀ i, 0 ≤ i → i < 256 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_6 (fun _ h1 h2 => treeBlockF_at nb_35_7 h1 h2)
theorem nj_35_8 : ∀ i, 0 ≤ i → i < 288 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_7 (fun _ h1 h2 => treeBlockF_at nb_35_8 h1 h2)
theorem nj_35_9 : ∀ i, 0 ≤ i → i < 320 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_8 (fun _ h1 h2 => treeBlockF_at nb_35_9 h1 h2)
theorem nj_35_10 : ∀ i, 0 ≤ i → i < 352 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_9 (fun _ h1 h2 => treeBlockF_at nb_35_10 h1 h2)
theorem nj_35_11 : ∀ i, 0 ≤ i → i < 384 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_10 (fun _ h1 h2 => treeBlockF_at nb_35_11 h1 h2)
theorem nj_35_12 : ∀ i, 0 ≤ i → i < 416 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_11 (fun _ h1 h2 => treeBlockF_at nb_35_12 h1 h2)
theorem nj_35_13 : ∀ i, 0 ≤ i → i < 448 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_12 (fun _ h1 h2 => treeBlockF_at nb_35_13 h1 h2)
theorem nj_35_14 : ∀ i, 0 ≤ i → i < 480 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_13 (fun _ h1 h2 => treeBlockF_at nb_35_14 h1 h2)
theorem nj_35_15 : ∀ i, 0 ≤ i → i < 512 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_14 (fun _ h1 h2 => treeBlockF_at nb_35_15 h1 h2)
theorem nj_35_16 : ∀ i, 0 ≤ i → i < 544 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_15 (fun _ h1 h2 => treeBlockF_at nb_35_16 h1 h2)
theorem nj_35_17 : ∀ i, 0 ≤ i → i < 576 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_16 (fun _ h1 h2 => treeBlockF_at nb_35_17 h1 h2)
theorem nj_35_18 : ∀ i, 0 ≤ i → i < 608 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_17 (fun _ h1 h2 => treeBlockF_at nb_35_18 h1 h2)
theorem nj_35_19 : ∀ i, 0 ≤ i → i < 640 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_18 (fun _ h1 h2 => treeBlockF_at nb_35_19 h1 h2)
theorem nj_35_20 : ∀ i, 0 ≤ i → i < 672 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_19 (fun _ h1 h2 => treeBlockF_at nb_35_20 h1 h2)
theorem nj_35_21 : ∀ i, 0 ≤ i → i < 704 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_20 (fun _ h1 h2 => treeBlockF_at nb_35_21 h1 h2)
theorem nj_35_22 : ∀ i, 0 ≤ i → i < 736 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_21 (fun _ h1 h2 => treeBlockF_at nb_35_22 h1 h2)
theorem nj_35_23 : ∀ i, 0 ≤ i → i < 768 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_22 (fun _ h1 h2 => treeBlockF_at nb_35_23 h1 h2)
theorem nj_35_24 : ∀ i, 0 ≤ i → i < 800 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_23 (fun _ h1 h2 => treeBlockF_at nb_35_24 h1 h2)
theorem nj_35_25 : ∀ i, 0 ≤ i → i < 832 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_24 (fun _ h1 h2 => treeBlockF_at nb_35_25 h1 h2)
theorem nj_35_26 : ∀ i, 0 ≤ i → i < 864 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_25 (fun _ h1 h2 => treeBlockF_at nb_35_26 h1 h2)
theorem nj_35_27 : ∀ i, 0 ≤ i → i < 896 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_26 (fun _ h1 h2 => treeBlockF_at nb_35_27 h1 h2)
theorem nj_35_28 : ∀ i, 0 ≤ i → i < 928 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_27 (fun _ h1 h2 => treeBlockF_at nb_35_28 h1 h2)
theorem nj_35_29 : ∀ i, 0 ≤ i → i < 960 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_28 (fun _ h1 h2 => treeBlockF_at nb_35_29 h1 h2)
theorem nj_35_30 : ∀ i, 0 ≤ i → i < 992 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_29 (fun _ h1 h2 => treeBlockF_at nb_35_30 h1 h2)
theorem nj_35_31 : ∀ i, 0 ≤ i → i < 1024 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_30 (fun _ h1 h2 => treeBlockF_at nb_35_31 h1 h2)
theorem nj_35_32 : ∀ i, 0 ≤ i → i < 1056 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_31 (fun _ h1 h2 => treeBlockF_at nb_35_32 h1 h2)
theorem nj_35_33 : ∀ i, 0 ≤ i → i < 1088 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_32 (fun _ h1 h2 => treeBlockF_at nb_35_33 h1 h2)
theorem nj_35_34 : ∀ i, 0 ≤ i → i < 1120 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_33 (fun _ h1 h2 => treeBlockF_at nb_35_34 h1 h2)
theorem nj_35_35 : ∀ i, 0 ≤ i → i < 1152 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_34 (fun _ h1 h2 => treeBlockF_at nb_35_35 h1 h2)
theorem nj_35_36 : ∀ i, 0 ≤ i → i < 1184 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_35 (fun _ h1 h2 => treeBlockF_at nb_35_36 h1 h2)
theorem nj_35_37 : ∀ i, 0 ≤ i → i < 1216 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_36 (fun _ h1 h2 => treeBlockF_at nb_35_37 h1 h2)
theorem nj_35_38 : ∀ i, 0 ≤ i → i < 1248 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_37 (fun _ h1 h2 => treeBlockF_at nb_35_38 h1 h2)
theorem nj_35_39 : ∀ i, 0 ≤ i → i < 1273 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := block_join nj_35_38 (fun _ h1 h2 => treeBlockF_at nb_35_39 h1 h2)
theorem nc_35 : ∀ i, 0 ≤ i → i < 1273 → (dagCheckNodeV4 m_35 g_35 ep_35 bds_35 1273 (dagTraceF m_35 s_35 7 f_35) cur_35) i = true := nj_35_39
theorem lb_35 : LowerBin m_35 s_35 g_35 8 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_35 kn_35 sub_35 gl_35 rc_35 nc_35

def g_36 : Nat := 0x1117175715571f5f
def ep_36 : Nat := 0x44008080000064000000a0800060040004200400006060204020e0a11121202100210001114145415541050
theorem epk_36 : ep_36 = edgePack fullMask g_36 := by decide +kernel
def bds_36 : List (Nat × List Nat × Nat × Nat) := [(m_26, s_26, 9, g_26), (m_30, s_30, 8, g_30), (m_32, s_32, 8, g_32), (m_28, s_28, 8, g_28), (m_33, s_33, 8, g_33), (m_27, s_27, 7, g_27), (m_25, s_25, 6, g_25), (m_29, s_29, 7, g_29), (m_31, s_31, 7, g_31), (m_22, s_22, 6, g_22), (m_15, s_15, 5, g_15), (m_34, s_34, 7, g_34), (m_11, s_11, 5, g_11), (m_35, s_35, 8, g_35), (m_17, s_17, 5, g_17), (m_12, s_12, 5, g_12), (m_3, s_3, 4, g_3), (m_4, s_4, 4, g_4), (m_8, s_8, 5, g_8), (m_16, s_16, 5, g_16), (m_20, s_20, 5, g_20), (m_7, s_7, 5, g_7), (m_1, s_1, 4, g_1), (m_2, s_2, 4, g_2), (m_23, s_23, 5, g_23)]
theorem kn_36 : KnownBin bds_36 := by
  intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lb_26
  · exact lb_30
  · exact lb_32
  · exact lb_28
  · exact lb_33
  · exact lb_27
  · exact lb_25
  · exact lb_29
  · exact lb_31
  · exact lb_22
  · exact lb_15
  · exact lb_34
  · exact lb_11
  · exact lb_35
  · exact lb_17
  · exact lb_12
  · exact lb_3
  · exact lb_4
  · exact lb_8
  · exact lb_16
  · exact lb_20
  · exact lb_7
  · exact lb_1
  · exact lb_2
  · exact lb_23
theorem sub_36 : ∀ b ∈ bds_36, fullMask &&& b.1 = b.1 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem gl_36 : ∀ b ∈ bds_36, canon b.1 g_36 = b.2.2.2 ∧ b.2.2.2 ≠ 0 := by intro b hb; simp only [bds_36, List.mem_cons, List.not_mem_nil, or_false] at hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def cc_36_0 : Nat → List (Nat × Nat) := unpackCursorV4 0x9f0853ac6a74c1cc3cc91ed319d4220a640aed7a1e8e69b5b1f6b2c6f5f1ceb5f095ae22b1884f4de9b4691b76a006d397d268f40be671466d20ffa341bc610e08de90aeda07fbc005f00001 0x2e7e02e7d00d7d00d7900d7500d7105c7d05c7904c7505c7103b7d03b7903b7503b7103b4e03b4d03b4505b4208a7e05a7d2027c04a7a04a7904a7806a7605a7506a7405a7205a7105a701f26e04a6a06a6605a6200a5e00a5a00a5600a5203a4603a4503a3e05a3d0997d0197908975019710793d039350592d0192909925019210887e0287d0886e0286902862028610085a008560282d0282902825028210281a0881604d6e02d6a02d6602d6200c5d00c5900c5500c5103b5d03b5904b5503b5103a5d03a5903a5503a510995d0195909955019510285d0285902855028510084a0084610d7c0885c0285002e7e02e7d00d7d00d7900d7500d7105c7d08c7904c7510c7103b7e03b7d03b7c03b7903b7507b7203b7107b7003b6e07b6200b5a00b5603b4d05b4a03b4603b4508a7e07a7d1d27c06a7a07a7906a7806a7607a7506a7407a7207a7107a701c26e06a6a06a6604a6200a5e00a5a00a5600a5203a4e03a4d03a3e05a3d0997d0197908975019710792d0192909925019210887e0287d0886e0286902862028610085a008560282d0282a0282902828078260282508824028210281a0881602d6f02d6e02d6d00c6f00c6d00c6b00c6900c6700c6500c6300c6100c5f00c5b00c5700c5308b6f05b6d06b6b08b6906b6704b6508b63243612335f06b5b06b572235300b4f00b4b00b4700b4303a6f03a6d06a6b07a6903a6703a6508a6307a6103a5f06a5b03a572125300a4f00a4b00a4700a4303a3f1e23b03a371b2330896f0996d0196b01969069670896501963019610995f0195b06957019530094f0094b00947009430993f0193b09937019330992f0192b03927019230286f0886e0286d0285f0885e0285b028590285302852028510084f0084b0084a0084700846008430283f0283b02837028330282f0282b02827028230181f0281b0281a02817088160181305d7e05d7d04d7504d7200d6a00d6604c7e08c7d04c7c02c7a06c7608c7506c7404c7200c6e00c6a00c6600c6202c5e02c5d04b7604b7500b6e00b6a00b6600b6204b5e04b5d04b4e04b4d04b4c02b4a02b4902b4802b4602b4502b4402b4202b4102b4003a5d03a5503a4d07a4903a4507a4103a3d07a3903a3507a310894d0194909945019410993d0193909935019310887e028720086a008660285a02859058560285105846028450283d0283a0283902838088360283508834028310882e028220281a0881604d7d04d7a04d7604d7504c7e04c7d04c7c04c7a06c7608c7510c7402c7200c6e00c6a00c6600c6202c5e02c5d05b7e04b7d00b6e00b6a00b6600b6205b5e04b5d08b4e04b4d06b4c02b4a02b4902b4802b4602b4502b4402b4202b4102b4003a4d07a4903a4507a4103a3d07a3903a3504a310894d0194909945019410493d0193909935019310887e028720086a008660285a02859058560285105846028450283d0283a0283902838048360283508834028310882e028220281a0881604d6f04d6e04d6d00c6f00c6b00c6700c6300c5f00c5d00c5b00c5900c5700c5500c5300c5102b6f04b6b04b6904b6704b6304b6102b5f02b5d02b5b02b5904b5704b5502b5302b5100b4f00b4b00b4700b4303a6f0ea6b03a6710a6303a5f03a5d10a5b07a5903a5703a5510a5307a5100a4f00a4b00a4700a4303a3f05a3b03a3710a330996f0196b09967019630995f0995d0195b01959099570995501953019510094f0094b00947009430993f0193b05937019330992f0192b03927019230286f0286d0286b0286702865028630285f0285d0285b02859028570285502853028510084f0084b0084a0084700846008430083f0283b02837028330282f0282b02827028230181f0281b028170181306d6f06d6e06d6d00c6f00c6d00c6b00c6900c6700c6500c6300c6100c5f00c5b00c5700c5305b6f04b6d02b6b02b6902b6702b6502b6302b6105b5f06b5b06b5902b5706b5310b5100b4f00b4b00b4700b4303a6f03a6d06a6b06a6903a6703a6506a6307a6103a5f06a5b03a5706a5300a4f00a4b00a4700a4303a3f05a3b03a3710a330696f0996d0196b01969069670696501963019610695f0195b06957019530094f0094b00947009430993f0193b05937019330992f0192b03927019230286f0686e0286d0486c0286b0286902867028650286302862028610285f0685e0285d0285b028570285502853028520084f0084b0084a0084700846008430083f0283b02837028330282f0282b02827028230181f0281b0281a02817088160181300d6f00d6b00d6700d6305c6f1946b05c671846300c5f00c5b00c5700c5308b6f1736e08b6b08b6a08b671636608b6304b6200b5f00b5e00b5b00b5a00b5700b5600b5300b5202b4f02b4e02b4d03a6f10a6b03a6710a6300a5f00a5b00a5700a5303a4f05a4b03a4710a4303a3f03a3d08a3b07a3903a3703a3508a3307a310996f0196b09967019630095f0095b00957009530994f0194b05947019430893f0893d0193b01939089370993501933019310992f0192b03927019230286f0886e0286b0286702863028620085f0085b0085a0085700856008530284b0284a02849028470584602843028410283705836028350282f0882e0282b0282702823028220181f0281b0281a02817088160181300d6f00d6b00d6700d6304c6f04c6d02c6b04c6704c6504c6300c5f00c5b00c5700c5304b6704b6604b6500b5f00b5e00b5b00b5a00b5700b5600b5300b5204b4f04b4e02b4b02b4a02b4702b4602b4302b4203a6f06a6b03a6706a6300a5f00a5b00a5700a5303a4f05a4b03a4705a4303a3f03a3d06a3b07a3903a3703a3506a3306a310696f0196b06967019630095f0095b00957009530594f0194b05947019430693f0693d0193b01939069370993501933019310992f0192b03927019230286f0286d0286b0286702865028630085f0085b0085a0085700856008530284f0284b00847028430283f0283d0283b02839028370283502833028310282f0282b02827028230181f0281b028170181300d6f00d6b00d6700d6305c6f05c6d05c6b05c6705c6502c6300c5f00c5b00c5700c5305b6f05b6e05b6d00b5f00b5e00b5b00b5a00b5700b5600b5300b5205b4f04b4e02b4b02b4a02b4702b4602b4302b4203a6f0ca6b03a670ca6300a5f00a5b00a5700a5303a4f05a4b03a4705a4303a3f03a3d0ca3b07a3903a3703a350ca3307a310996f0196b09967019630095f0095b00957009530594f0194b05947019430993f0993d0193b01939099370993501933019310992f0192b03927019230286f0286d0286b0286702865028630085f0085b0085a0085700856008530284f0584e0284b0084702843028420283f0283d0283b02839028370283502833028310282f0282b02827028230181f0281b028170181300d6f00d6b00d6700d6305c6f05c6e05c6b1446a05c6704c6605c631346200c5f00c5e00c5b00c5a00c5700c5600c5300c5205b6f05b6b05b6705b6300b5f00b5b00b5700b5302b4f02b4e02b4d03a6f0ca6b03a670ca6300a5f00a5b00a5700a5303a4f03a4d05a4b05a4903a4703a4505a4307a4103a3f05a3b03a3705a330996f0196b09967019630095f0095b00957009530594f0994d0194b01949059470594501943019410593f0193b05937019330992f0192b03927019230286f0286b02867028630085f0085b0085a0085700856008530284f0584e0284d0283f0583e0283b028390283302832028310282f0282b02827028230181f0281b02817018130cd7e05d7d04d7504d7200d6a00d6604c7604c7500c6e00c6a00c6600c6204c5e04c5d03b4d03b4903b4503b410ea7e06a7a06a7607a7200a6e00a6a00a6600a620ca5e05a5a05a5607a5206a4e07a4d06a4c07a4a07a4907a480ea4607a4514a4406a4207a4106a4002a3e02a3d0994d0194909945019410792d0192909925019210086a008660885e028520284d0284902845028410283a028390383602831038260282504d7d04d7a04d7604d7505c7e04c7d00c6e00c6a00c6600c620cc5e04c5d03b4d04b4a03b4907b4803b4603b4503b4403b410f27e06a7a06a7607a7200a6e00a6a00a6600a620ca5e05a5a05a5607a5204a4e04a4d04a4c04a4a07a4907a4804a4607a4514a4404a4204a4104a4002a3e02a3d0494d0194909945019410792d0192909925019210086a008660885e028520284d0284902845028410283a028390383602831038260282504c6805c6405b6c04b6805b6404b6007a3803a3407d6f07d6e07d6d00c6f00c6b00c6700c6300c5f00c5d00c5b00c5900c5700c5500c5300c510cb6f0eb6b0cb670f3630cb5f05b5d14b5b04b590cb5705b5514b5304b5100b4f00b4b00b4700b4302a6f03a6b03a6903a6703a6303a6102a5f02a5d02a5b02a5903a5703a5502a5302a5100a4f00a4b00a4700a4303a3f03a3b03a3703a330996f0196b09967019630995f0995d0195b01959099570995501953019510094f0094b00947009430993f0193b09937019330392f0192b03927019230286f0286d0286b0286702865028630285f0285d0285b02859028570285502853028510084f0084b0084a0084700846008430283f0883e0283b0283702833028320082f0282b02827028230181f0281b028170181306c6a06c6604b6e06b6a06b6604b6200b5e00b5a00b5600b5206b4e06b4d03a3d03a3903a3503a310993d0193909935019310085a008560283d02839028350283106d6f06d6e06d6d00c6f00c6d00c6b00c6900c6700c6500c6300c6100c5f00c5b00c5700c5306b6f04b6d06b6b06b6906b6704b6506b630d36106b5f06b5b06b5706b5300b4f00b4b00b4700b4303a6f03a6d02a6b02a6902a6702a6502a6302a6103a5f03a5b03a5902a5703a5303a5100a4f00a4b00a4700a4303a3f03a3b03a3703a330696f0996d0196b01969069670696501963019610695f0195b06957019530094f0094b00947009430993f0193b09937019330392f0192b03927019230286f0286d0286b02869028670286502863028610285f0285d0285b0285702855028530084f0084b0084a0084700846008430283f0283b02837028330082f0282b02827028230181f0281b028170181300d6f00d6b00d6700d6305c6f0cc6b05c670cc6300c5f00c5b00c5700c530cb6f04b6e0cb6b06b6a0cb6706b660cb6304b6200b5f00b5e00b5b00b5a00b5700b5600b5300b5207b4f07b4e07b4d03a6f03a6b03a6703a6300a5f00a5b00a5700a5302a4f03a4b03a4903a4703a4303a4102a3f02a3d02a3b02a3903a3703a3502a3302a310996f0196b09967019630095f0095b00957009530994f0194b05947019430993f0993d0193b01939099370993501933019310392f0192b03927019230286f0286b02867028630085f0085b0085a0085700856008530284f0284d0284b0284702845028430283f0283d0283b02839028370283502833028310082f0282b02827028230181f0281b028170181300d6f00d6b00d6700d630cc6f1146b0cc671046300c5f00c5b00c5700c5303b6f03b6b03b6703b6300b5f00b5b00b5700b5303b4f03b4b03b4703b4307a6f0e26e07a6b07a6a07a670c26607a6307a6200a5f00a5e00a5b00a5a00a5700a5600a5300a5207a4f0b24e07a4b05a4a07a4705a4607a4307a4202a3f02a3e02a3d0996f0196b09967019630095f0095b00957009530994f0194b09947019430393f0193b03937019330792f0792d0192b01929079270992501923019210286f0286b02867028630085f0085b0085a0085700856008530284f0884e0284b0284702843028420283b0283a02839028370383602833028310282703826028250181f0281b02817018130ed7e05d7d04d7504d7200d6a00d6604c7604c7500c6e00c6a00c6600c6204c5e04c5d03b4d07b4903b4507b4108a7e06a7a06a760ea7200a6e00a6a00a6600a6208a5e05a5a05a5611a5206a4e08a4d06a4c0ea4a08a4911a4808a4608a4508a4406a4208a4106a4007a3e03a3a03a3607a320197a069761195e019520694e0194d0a94c01949019450194201941019400292e0192d0287a068760086a008660885e028520684e0284d0884c02849028450284202841028400182e0182d0181e02819018120181104d7d04d7a04d7604d7505c7e04c7d00c6e00c6a00c6600c620ec5e04c5d03b4d07b4903b4504b4108a7e06a7a06a7611a7200a6e00a6a00a6600a6208a5e05a5a05a5611a5204a4e04a4d04a4c04a4a08a4911a4804a4608a4508a4404a4204a4104a4007a3e03a3a03a3607a320197a0e9761195e019520194d0194a019490194804946019450a944019410292e0192d0287a088760086a008660885e028520284d0284a0284902848048460284508844028410182e0182d0181e02819018120181100d6f00d6b00d6700d6306c6f06c6b06c6706c6300c5f00c5b00c5700c5303b6f06b6b03b6706b6300b5f00b5b00b5700b5303b4f0ab4b03b470ab4301a6f01a6d01a6b01a6701a6501a6300a5f00a5b00a5700a5301a4f01a4b01a4701a4301a3f01a3b01a3701a330696706966069650095f0095e0095b0095a009570095600953009520694f1194e0694b0494a069470494606943069420693f0793e0393b0393a039370393606933069320192f0192e0192b0192a019270192601923019220286f0286d0186b0286702865028630085f0085b0085a0085700856008530284f0284b02847028430283f0283b02837028330182f0182b00827018230181f0181d0281b028190181701815018130181100d6f00d6b00d6700d6311c6f0ec6b0ec6711c6300c5f00c5b00c5700c5303b6f0ab6b03b670ab6300b5f00b5b00b5700b5303b4f0ab4b03b470ab4301a6f01a6d01a6b01a6a01a670ea6601a6501a6300a5f00a5b00a5700a5301a4f11a4e01a4b01a4701a4301a4201a3f01a3b01a3701a330896f0896e0896d0095f0095e0095b0095a009570095600953009521194f0494e1194b0594a119470594611943049420a93f0793e0393b0393a03937039360a933079320192f0192e0192d0192b0192a0192701926029250292401923019220286f0286d0286b0286a028670886602865018630085f0085b0085a0085700856008530284f0884e0284b0284702843028420283f0283b02837028330182f0182e0182b0082701823018220181f0181d0281b0281a0281901817018160181501814018130181100d6f00d6b00d6700d6305c6f11c6b05c6711c6300c5f00c5b00c5700c5303b6f0ab6b03b670ab6300b5f00b5b00b5700b5303b4f05b4b0ab4903b470ab430ab4101a6f01a6b01a6701a6300a5f00a5b00a5700a5301a4f01a4d01a4b01a4701a4501a4301a3f01a3b01a3701a331196f0496e1196b0696a119670696611963049620095f0095e0095b0095a009570095600953009520894f0894e0894d0a93f0793e0393b0393a03937039360a933079320192f0192e0192b0192a019270192601923019220286f0286b02867028630085f0085b0085a0085700856008530284f0284d0284b0284702845018430283f0283b02837028330182f0182b00827018230181f0181d0281b028190181701815018130181106c6a06c6600c5e00c5201b6a01b6606b4e06b4d0aa490aa410896e0e9620095a0095608939089310286a068660085a008560884e028420883e0283902832028310181e0181d01d6f01d6e01d6d00c6f00c6b00c6700c6300c5f00c5b00c5700c530ab6f06b6b0ab6906b670ab63043610eb5f06b5b06b570eb5300b4f00b4b00b4700b4303a6f06a6b03a670aa6303a5f06a5b03a570aa5300a4f00a4b00a4700a4303a3f0aa3b03a370aa330896f0896e0296b0296902967029630296202961029600895f0895e0695b0895902957089530e952089510094f0094b0094a0094700946009430893f0893b08937089330892f0392b03927089230286f0886e0286b02869028670286302862028610285f0285b0285a0285706856028530084f0084b0084a0084700846008430283f0883e0283b0283702833028320282f0282b02827028230181f0181e0181d00d6f00d6b00d6700d6305c6f11c6b05c6711c6300c5f00c5b00c5700c530ab6f0ab6b0ab6a0ab670eb660ab6300b5f00b5b00b5700b5301b4f01b4e01b4d03a6f0aa6b03a670aa6300a5f00a5b00a5700a5303a4f05a4b03a470aa4303a3f0aa3b03a370aa330896f0896e0896b0896708963119620095f0095b0095a0095700956009530294f0594b0594a08949059470594608943089410293f0293b0293a0293902938059370593602933029310892f0792e0392b0392708923079220286f0286b0286a0286708866028630085f0085b0085a0085700856008530284f0884e0284b0284702843028420283f0283b0283a02839028370883602833028310282f0282b02827028230181f0181e0181d00d6f00d6b00d6700d6311c6f0946b11c670846300c5f00c5b00c5700c5303b6f0ab6b03b670ab6300b5f00b5b00b5700b5303b4f0ab4b03b470ab4308a6f08a6e08a6b0726a08a6708a6608a630626200a5f00a5e00a5b00a5a00a5700a5600a5300a5208a4f08a4e08a4b05a4a08a4705a4608a430524208a3f07a3e03a3b03a3a03a3703a3608a3307a320196f0196b0196a0196703166019630095f0095b00957009530194f0214e0194b0194701943019420193f0193b01937019330192f0292e0192d0286f0286b0286a0286708866028630085f0085b0085a0085700856008530284f0884e0284b0284702843028420283f0283b02837028330182f0182e0182d0181f0181e0181b0281901813018120181100c5f00c5b00c5700c538935f8535b7d3577a35300b4f00b4b00b4700b4303a5f7525b03a576d25300a4f00a4b00a4700a4303a3f6723b03a37592335515f0195b44157019530094f0094b00947009433b13f0193b38137019332e12f0192b03927019232505f0285b1a057028530084f0084b0084a0084700846008431503f0283b12037028330a02f0282b03827028230181f0281b01017018130003f 19 524287 7 127 11 2047 20 1048575
def cc_36_1 : Nat → List (Nat × Nat) := unpackCursorV4 0x8c2f51761e1533bf2ef778dae13bda8b3b2b4c60c94c08216577abaa0501e8917d91e492066d39dde6a330c1e514c6f248a0484187ea40fa061ae8c287ac343984bb90606e046f4005100001 0xdade1b5b836b680c6f018da031ac063480c67018ca0318c063080c5f018b60315c062985b6f096da06dac0db481b67036ca06d8c0db085b5f0d6b61ad640dab86b53236a202d3c05a580b47016860e9bc353703a6d074d81a9ac353483a67074ca1a98c353107a610f4c00e97c352d83a570d4a60293c052580a47014860e8fc2d1d83a3715466065bc34b70196d092d8065ac0cb481967032ca0658c0cb101961032be1a5780cae8195b032ae065540ca9819520129e0252c04a5009470128c0250c049f8193b0326e064cc0c978192b0324e0648c34378886d050d60a1a4343386865050c60a184342f8285b0d0ae0a14c04278084b010940211c0423008431307e0a0ec2c1b828331305e0a0ac1c13828230303e060740c0d818171d02a0604c2e3206b74096c8169b00d3206a3c03468075bc0eb701d6d018de031ac063380c63018be03174062d80c57018aa0314c2db78fb6b0b6cef4d8c2daf85b5d156b62ad682dab8ab560b6aa2ad4c05a780b4b0168e02d0c55378aa6d154d61a9a8553386a66154ca2a98c2d2f85a5d154b61a968552b8aa560b4aa12950552980a4f014960291c052181a3f0347c068f41cb78a96b072ce2a58c1caf8a95b0f2b20e55c54a9879510129e0252c04a3809430727e164ec1c9b8a9330725e2a4ac1c938a923130de0a1ac4c3382863130be22174142d89857110aa0a14c04278084b010940211c0423008431307e0a0ec2c1b828331305e0a0ac4c13828231303e0a06c1c0b8281301ade035ac06b380d630b8df0d1ac2e33c2463018be0316c062b80c53236df04db855b5bf36a236cef8d9855b184b62016be02d7805ad80b5a016ae02d5805a980b520369e06d380da683a6f154d60e99c553180a5f014b60295c052983a4f0b4960e91c552183a3f0747a2a8ec3d1c83a370746a2a8cc3d188196f782dc065ac0cb381963032c40257c04ad8095a012ae0255804a98194b03294065240ca38594603286065040c9b859360326a064bd78970192b0324e0648c0c910986f050d62619c14318085f010b602168042b80856010a62613c14258584705086260fc441e8283b05072260dc441a8283305062260bc141583827050460607c0c0e8181b0302e080540c0980d6f01ad60359c06b184c6f098da071ac263384c65098c60317c062d80c57018a612d9c25b304b65016be02d7805ad80b5a016ae02d5805a980b520969e12d380da581b4a0368e06d180da181b42074de1a9ac1d3386a63014be0296c052b80a530749e1692c1d2385a430747e0e8f4351d87a390746e0e8d4351986a31032de065b40cb581967032ca0658c04af8095b012ae0254c0ca78194b0128e0650c0c9f8193d03276064e40c9b8193503266064c40c978192b0324e0648c34378286b0d0ce0a18c042f8085b010b40215c042b008530b09e0a12c2c23828430d07e1a0f4141d828390d06e220d41419828311305e0a0ac1c13828230303e0606c0c0b8181301ade035ac06b380d630b8de171b42e3585c670b8ca0718c062f80c5b018ae0314c2db785b6e0b6da02d7c05af00b5b016b402d5c05ab00b53016a416d3c25a701b4b0369406d1c0da301b43036840e9bc553583a67154c60297c052d80a57014a60e93c2d2583a470b4860e8fc1d1e8aa3b0f4720e8dc1d1a8aa330f462065bc0cb68196b032ce065940cb18095f012b60255c04a98194f0b29c0652c04a38194303284064fc0c9e8193b03272064dc0c9a8193303262064bc0c958192703246261bc143589867050c60217c042d8085a010ae0215804298584f050961611c14218983f1107a0a0ec141c898371106a0a0cc14188982f050560e09c14118181f030360605c0c0980d6f01ad60359c06b185c6f0b8dc171add23505c67098cc1718dca3100c5f018bc0316c062d00c57018ac0314c062905b6f0b6d616d9c2db180b5f016b602d5c05a981b4f0369c06d341d378aa6b074ce2a98c052f80a5b014ae0294c1d2783a4d0b496169241d2383a450b4861e9041d1f85a3b0746e168cc0cb78196b032ce0658c04af8095b012ae0254c0ca78594e0329a064fc2c9f0193b03272064cc0c99019310325e064ac0c9381923130de0a1ac4c3382863010be0216c042d00857010ac0214c2c278884d050960a1242c2385845050860a1042c1f8283b0b06e0a0cc4c178282b0704e0a08c0c0f8181b0302e0604c66bf05d7d09aea135c806b500d66098ec131d4063700c6a018cc03188262f04c5d076fc1edc805b500b660b6b40ed581da687b4a076921ed201da303b45076880ed047d3f06a7a0d4ec1e9c8053700a6a014cc02988652f05a5a0b4ac1e948352707a4d0d4981e9283d2487a481f48c1e9149d2206a420f4821a9000d1f01a3d192bc065480ca6819490328a065040c9d019390726c064c41c9301925010d4021984426828491108a0a1043c16828291104a0a08426be84d7a09aec135d42e3f04c7d018dc031a8063300c62198bc131741dbf07b72016d402d982dad03b560769a12d281da487b480768c0ed141da203b416a4fc1a9e8353b07a72014dc029a8053300a62194bc169682d2b07a520949c12934252604a4a0f4921e920252307a452748812908252084a400347c068f464af019520329a065240ca28194103274064e41c9b019310724c064940435008660909a0a1244422828410f05a0a0a4441282821098d0171902db604b680b6c812d803d1c03a340fade1f5b83eb680c6f018d60319c063180c5f018ba0316c062c80c57018aa0314c06288cb6f1f6d632d9da9b18cb5f0b6ba4ed6c25ac8cb570b6aa4ed4c25a880b4f0169602d1c05a181a6f074d60e9a41d3383a63074c20697c0d2e81a5b034b20e95c1d2a81a53034a20293c052580a47014860e8fc1d1d83a3707466065bc0cb68196b032ce065940cb18195f032ba0656c0cac81957032aa0654c0ca88094f012960251c04a18193f6027c064ec0c9b8193303264024bc0c958192703246261bc143589867050c62617c442e8285b050b22615c442a82853050a20213c04258084a0108e0211804218983f05076260dc14198382f050560e09c14118181f030360605c0c0986c6a0d8cc12db835b506b66096c402d7805ad00b56016a41ad3835a683a6e0d4c402968052b03a3d074720e8d41d188194903282064f40c9c819350326202168042b0883d05072220d4141886d6f0dadc1b5b4063780c6d018d6031a4063380c65018c603184062f80c5b018ae0314c35b784b6d0d6d61ada435b384b650d6c6ccd8435af86b5b0d6ae1ad4c05a780b4b0168e02d0c1d3783a6e074da069ac0d3481a67034ca0698c0d3101a61034c00e97c1d2f03a5b074b20695c1d2986a52074a20293c052580a4a0148e02918052183a3f074760e8dc1d198196f032da065ac0cb481967032ca0658c0cb08195f032ba0656c0cab81955032a60253c04a58094701286064fc0c9d8193703266024bc0c9581927032461a1bc44368286b050d21a19c343282863050c21a17c142d86857050a60213c04258084a0108e0211804218983f05076260dc14198382f050560e09c14118181f030360605c0c0980d6f01ad60359c06b185c6f198d61719c663180c5f018b60315c06298cb6f096dc32dac35b50cb670d6cc32d8c25b100b5f016bc02d6c05ad00b57016ac02d4c05a907b4f0f69c1ed341d3783a6e074d60e99c1d3187a62014be0296c052d00a57014ac0294c0d2783a4b0b4940e9241d2383a46074860e9040d1f81a3d03476068e80d1c81a380746e0e8d81d1a81a3303462065bc0cb581967032c60257c04ad80957012a60653c0ca68194b0328e065140ca18193f0327a064ec0c9c819370326a064cc0c988092f032560649c0c918986f050d62619c14318085f010b602168042b80856010a62613c14258584705086260fc441e8283b05072260dc441a82833050620e0bc141583827050460607c0c0d81817030261f5b83eb680c5d018aa16d742daa83a5d154aa068f80d1e83969072c2065640ca88885d110aa02128042300d6f01ad60359c06b185c6f198d61719c663180c5f018b60315c06298ab6f156d62ad9c55b180b5f016b602d5c05a981b4f0369c06d341d3783a6e074d60e99c1d3187a62014be0296c052d00a57014ac0294c1d2783a4b0b4940e91c1d2303a430747e0e8f41d1d87a3a0746e0e8d81d1a83a330f2dec05b83cb5879670f2c61e58804af8095b012b40255c04ab009530f29e1e5342ca58594a0b28e165183ca2839430727e0e4f42c9d8593a0726e0e4d81c9a8393407266064bc0c970192d130de0a1ac4c3382863010be0216c042d00857010ac0214c4c278284b0b08e0a10c4c1f8283b1306e0a0cc1c178282b0704e0a08c3c0f8781d050361e05c440a8281301ade035ac06b380d63198dedd1ac6633b6463018be0316c062b80c53076de0edb81db583b67076c61ed8805af80b5b016b402d5c05ab00b530769e0ed2c3da503b470768c0ed0c3d37b426e0f4d61e9a83d33b22660f4c61e988052f80a5e014b602968052b80a56014a6029483d27b124e0f496169283d2385a460f4861e9080d1f81a3e0347a065bc0cb581967032c60257c04ad80957012a60653d78a70194b0328e0650c0ca10193b03274064e40c9b8393603266064c40c93839260324a261bc143589867050c60217c042d8085a010ae0215804298984f050962611c14218383f050760e0dc14198782f0f05a0a0ac1414878271104a0a08c14108181f030360605c0c0982e7e05cfa135f826be84d6e09ada135b016b502d6905ad00b59816b282d6405ac40b58416b000c6d018d203194063080c5d018b203154062886b7a0b6f212dd825b882b6d116d412da425b405b660b6ca16d9025b084b56096aa0e9b43d3483a650f4c20e9743d2c83a550b4a2265f44cba8896d032d2265940cb08595d032b2265540ca88287a050f21a1d8143886866050ca0a174142d02859050b016158142a88854050a20212804230583e05064060780c0902e7e05cfa035b406b480d6501ac2131f4263d04c76098ea131b4263504c69098d0231982e3285c64058c216df825be85b6e096da16db015b502b69056d00ad9815b282b64056c40ad8415b000b5e016b402d5805a906b4e0969a0e9b43d3483a650f4c20e8f43d1c83a3509462225b40cb489965032c2124f40c9c89935032620a1e8143c86876050e21a19814328085a010ac2213814210283d050740a0e4141c048360506a220d014188181e03024035bc06b580d6701ac6131bc263702c6b098ce1318c263100c5f018b603168062b80c56018a60adbc15b702b6b056d412d9c25b302b63056c402d7c05af00b5b016b402d5c05ab00b53016a412d3c25a704b4d074de3a9ac1d338ea63014be0296c052b80a530749e1692c1d2390a430747e0e8f4751d87a390746e0e8d4751987a31132de065ac4cb381963012be0256c04ab809531329e0652c2ca3819431327e264f40c9d819391326e264d40c99819311325e064ac1c9381923010de0a1ac143382863010be0216c042d00857010ac0214c14278284d050960a11c1422828430507e0a0f4141d828390506e0a0d41419828310505e0a0ac1413828230303e0a06c140b8181305cfc0b9f406b680d6901aca035842e368ec690b8ca131841dbe86b7a076ec0edd41db687b6a076d21eda01db303b65076c80ad8405af00b520769c1ed081d3f03a7d074dc0e9b41d3602a6a054d20a9a0153302a65054c80a988153082a60014bc02968052b00a522149c169282d2304a420747c1a8f444b681969132ca065843c9e839350f25a064a44c9281921050f40a1e4343b028710d0cc0a194042d008561109c0a10814168282a050520a0a03c1302825110480a0840c0f018120bad80b5a016b202d60050b022150173f02e7d01ada035a406b280d610b8da171a42e3284c61076da0eda41db283b610769c0ed341da285b42524fc129e8353b05a72114dc169b4453605a6a0b4d2169a0453305a651d4c8169882d3085a60014bc02968052b00a520748c0e9141d1f05a3d112da065a44cb2819610f27a0e4d42c96819291324a06484143d02879110ec0a1c4443302865010b4021582c27028420505a0a0a81414828280b04c0a0944412028210303c0604826b602d6805ac80b580142c0885405cfc0b9f406b680d6901aca035842e3690c690b8ca131841dbf07b72076da0eda41db283b61016b402d581da685b4a0768c0ed15393f06a7a0d4ec129c8453707a6d114d81e9a83d3487a68114cc1e994753204a62094c212980052f00a5a014ac029481d2703a4d0747c168f444b681969132ca065843c96819291324a06484143d02879110ec0a1c4443302865010b4021584427028420505a0a0a41412828210303c0604816b782d6e05ada031bc063580c67018c60317c062e80c5b018b20315c062a80c53018a2b4dbc75b58eb67586c622d7c2dae88b5b566b222d5c2daa88b53096a202d3c05a580b47016860e9bc753583a67544c60e97c1d2e88a5b0f4b20e95c1d2a88a530f4a20293c052580a47014860e8fd411d83a374c466265bc0cb589967032c62257c44ae8195b032b22255c4caa81953032a20253c04a58094701286264fc0c9d8993703266264bc0c9583927032460a1ac143502869050ce22198143182861050ae22158142a8084f0109602128042380846010860a0fc441f0283b0506e0a0cc14190282f050560a09c14118181f0303c0a06c140b8181303024035bc06b580d6701ac6171bc363586c6a0b8ce1b198163180c5f018bc0316c062b80c53018a416dbc25b702b6b056d40ad9c15b302b63056c402d7c05af00b5b016b402d5c05ab00b53016a41ad3c35a706b4d074de1a9ac1d3390a63014be0296c052b80a530749e1692c1d2390a430747e0e8f4851d87a390746e0e8d4851987a31132de065ac34b381963012be0256c04ab809531329e0652c2ca3819431327e264f40c9d819391326e264d40c99819311325e064ac1c9381923050de221b8143580867050c60a188042f8085b010b40215c042b008530509e0a1341425828470508a0a10c141f8283d050760a0e4141b82835050660a0c414178282b0504e0a08c0c0f8281b050340a05c440b0181305cfc0b9f436bf05d7d1baf8135b826b680c7d018f2031d4063880c5d018b203154062882b7d0b6f212dd42db886b6a0b6d212d9825b084b56096aa0e9f4353c83a750f4e20e9743d2c83a550b4a2265f40cbc86975032e2265b434b28595d032b2265540ca88687e050fa1a1b8143482862050c20a174142c82855050a20212804230281a1102c0b9f8173e80d7d01af2035d406b884c7d098f2131d4163884c6d098d413198263286b7e096fa42df02db704b6d016bc02d6805ab00b520d69c12d341d3e86a79074ea1e9c41d1e87a390746a128c44cbe819790d2ea065c4249e819391326a064c4343f0287d0d0dc0a1a4143102861010b402158141e828390506a0a0c4140d0881605cfc0b9f406be80d7901aea035c42e3e86c79098ea431c41dbe83b79076ea0adc41db686b6a076cc0ed9405af00b520769c1ed08353f07a7d294f80e9b81d3680a5e014b402958052910a4e0b49416918252103a3e0d47a265f40cbc86975032e21e4f41c9a8792d03252264940c908687e050fa1a1b8143482862050c202168042b0282d050520a09414108281a1102c175b816b502d6605ac403174062c80c55018a20ed742dac83b55076a20e9741d2c83a55074a20e8f82d190995d032b2265540ca88792d0724a221b814310285d050b20a15414288084a0108c0a068440b10d7c 19 524287 7 127 11 2047 19 524287
def cc_36_2 : Nat → List (Nat × Nat) := unpackCursorV4 0x85413096261201c11a57aaf2e7fadbce6355c863cdeba7a563632a3474cfee95a891b20a17bd4192c77b70e6d11b9a830cce5e468b60d14d3e272504179c67378a5520fc9c11fb41a5300069 0x3b540f6900ed101d265f248074880e90054a6019400f6900ed100d2803a4c174900e9101d2001948152880a4b00c0c07814154dc2a9b4052f00a5a014ac02948252701a4a0348c069081d1f01a3a0346c068c80cb68196a152cc0659454a7019420325a064a80c94879260324a124900c908085a010ac220b4c41502829050517009844128882405042035bc06b580d6701ac6171bef23585c67ba8c60317c062d80c57018a60edbc1db703b6b076ce0ed8c3db100b5f016b602d6805ab80b56016a60ed3c1da585b4a0768e0ed1805a18aa6f154dc2a9ac35350aa670d4cc2a98ed93100a5f014bc0296c052d00a57014ac0294c052903a4f0749c0692c0d2501a470348c0690c0d2103a3f0747c068ec0d1d01a370346c068cc0d190196f032d6065a80cb38a966032c60257c04ad8095a012ae0255804a98194f1529c0652c0ca38194303284064fc1c9f0193b0326e064cc0c990192f0f25c064b44c378286b130ce0a18c042f8085b010b40215c042b008531309e0a12c2c23828430707e0a0ec1c1b828331305e220b41415828291304e220941411828210303e0606c140c81817030260604406b780d6b01ace0358c2e37e646b0b8cf9518c062f80c5b018ae0314c1db783b6e076d60ed9c1db187b62016be02d6c05ad00b57016ac02d4c1da783b4d0769616d281da383b460768a1e9bf113707a6b0f4d41e99f013307a63094c40297c052f00a5b014b40295c052b00a53014a40e93c1d2703a4d0747e0e8f82d1e8a96f032d62a59c0cb18095f012b60255c04a98a94f032961651c0ca18393f032760e4dc0c998792f0f25a064ac0c9487927b424a0648c0c90a606f050d66c19c14318085f010b602168042b80856010a64213c142585847050860e0fc141d83837050661e0bc3c168282b050521e09c441282823050420607c140d8a81703026079f80f3e84d7e09afa135b826b684d6c03ad4075a40eb401d6603aca075900eb101d6103ac0031f4063a80c6d018d203194063080c5d018b203154062886b7a0b6f212dd825b881b6d1f6d412da425b405b660b6ca16d9025b084b56096aa0e9b43d3483a650f4c20e9743d2c83a550b4a2065e80cbc86976032e21a5980cb28195d032b4065640cac05956032aa2a5500ca88593e03264261f44c3a8886d050d22219414308585d050b22215414288084a0108c079f80f3e80d6d01ad20359406b084c7d098f4131d8263a84c6d098d4131a426340fc660b8ca171900e3085b7e096fa16db825b685b6c036d406da40db401b66036ca06d900db101b61036c002d7805ad00b56016a41ad3825a683a6d0f4d20e9943d3083a3d0f4720e8d425188197a032f21a5d80cb886966032caf45380ca10193d03274064e40c9c049360326a2a4d00c988886d050d22219414308085a010ac120f4141c8883505062035bc06b580d6701ac6131bc263701c6b098ce1318c263100c5f018b603168062b80c56018a606dbc0db701b6b036d412d9c25b301b63036c402d7c05af00b5b016b402d5c05ab00b53016a412d3c25a704b4d074de2a9ac1d338aa63014be0296c052b80a530749e1692c1d238aa430747e0e8f4551d87a390746e0e8d4551987a31012de065ac0cb381963012be0256c04ab809530329e065340ca5819470328a0650c0c9f8193d03276064e40c9b8193503266064c40c978192b0324e0648c4c378286b130ce0a18c042f8085b010b40215c042b008531309e0a12c2c23828431307e220f4141d828391306e220d41419828311305e0a0ac1c13828230303e0606c0c0b8181303ade075b80eb680c6f018d60319c063180c5f018ba0316c062c80c57018aa0314c0628d836f1f6d63ed9eb9b18ab5f0b6ba3ed6eb1ac8fb570b6aa2ad4c25a880b4f0169602d1c05a183a6f154d60e99c553183a5f074ba2a96c3d2c83a57074aa2a94c3d2880a4f014960291c052183a3f154760e8dc55198196b032d4065a40cb3cd166032c6065840cabcd156032aa0253c04a58094701286064fde09f0193b0326e064cc0c990192f032560649c0c918986f050d62619c14318985f110ba0a16c142c89857110aa0a14c14288084f010960212804238084601086260fc141d8983705066260bc141583827050460607c0c0d8181703026079f80f3e86d7e0bafb015f026b701d6a03acc07588063e80c79018ea031c4062e80c59018aa0314435bd05b790d6f012dd825ba84b740b6e21ada825b304b56096aa02d3805a103a7d0d4f20e9d4553883a5d0f4b20e9542d2885a39154621a5f80cbe8696e032d2065880cb08195d032b2065540ca88094a0128c064f40c9a8687e130fb301f0143c868750d0e40a1c484380585d050b22215414288084a0108c06074540a81e7e03cfa035f406bc80d7501ae2171f4363d06c790d8f01b1d82e3a86c740d8d41b198062f00c520b6fc16df425be05b6e036d406d980db100b5e016b402d5805a906b4e0d69a0e9f4353c83a75154e22a924552083a3d0f4720e8d43d188697e032fb385f034b701969032c40658404ad009560329a065140c9e819390326a064c4343f0987d960f80a1e4343a86872050e3181c0042d008561107a0a0e4441a828310303a2a05406b780d6b01ace0358c2e3786c6b0d8d41719c363301c63018be03178062d80c57018a6031482db784b6e036d606da80db381b66036c606d8805af80b5e016b602d6805ab80b56016a602d4835a786b4e0d69a0e9bc353583a67154c60297c052d80a57014a60e93c2d258aa490748e2a90c552083a3f0747a2a8ec3d1c83a370746a2a8cc3d188196f9c2dc065ac04b381963032c40257c04ad8095a012ae0255804a98194f0329a0652c0ca38194503286064fc0c9e8193b03272064dc0c9a8193303262064bc0c958192703246261bc143586867050c60217c042d8085a010ae0215804298984f050961611c14218983f1107a0a0ec141c898371106a0a0cc14188982f050560e09c14118181f0303a0606c0c0b84015030261b1a8263300b6e036d402d980db100b5e016b402d5805a905b4e0369406d180da103a3d0f4720e8d43d188696e032c40256804ab0193d03272064d40c988085a010ac220f4141c888350506206074740a81e7e03cfa1b5f82ebed157c09adc135b4063e80c79018ea031c4063680c65018ba03164062a80c51036fa16de425ba85b710d6d416da425b304b61096ac12d541d3e86a79074ea1e9c41d2e87a59074aa1694434bf0197d0d2dc065a40cb101961032ba065640caa819510129402518343f0887d920f80a1e4343a86872050e20a1c04c36868650b0ba0a164442a8285101094021180c0e8e81503cfc079f406be80d7901aea035c4263e84c79098ea071c4263684c6a098cc1319435bf04b7d236f816db825b680b5e016b402d5805a906b4e0969a0e9f4353c83a750f4e20e8f43d1c83a35094621a5f80cbe8696e032d2065880cb08095a012ac064f40c9c81935032621a1f8443ec807c050f21a1d4343902871050e002168042b0483d05072220d414188181d1d02a075b80eb680c5d018aa1ada835b30ab5a156ac02d3805a101a6a034cc069680d2b06a3e0d47a2a4e454988885d110aa02128042301d6f03adc075b4063780c6e018da031b00e2f81c5e038ba02dbc05b580b67016c602d7c05ad80b57016a602d3c05a680b4b0168e02d1405a186a6f0d4d61a9a4353386a639c4c21a97c352d86a570d4a62a93c55258aa4715486028fc051d80a37014660e5bc34b5839670d2c60e57c34ad839570d2a60e53c54a58394715286024fc049d80937012660e4bc549583927152461a1bc34370286b0d0ce0a18c34310685f050b61a15c14298984f1109a0a12c4c238884505086020fc041d8083a0106e020d804198982f050562609c14118981f050360e05c140988c6e058d4271982e3104c5e038b4071580e2900b6d016ca02d3405a480b4501682269a82d3306a5a094ac12918252280a3e014640e5343ca4839450b282164a454908184d03092061140c208182d0304a031b4063289b6a136cc1ad6835ab00b4e01684169b8153509a66114c4169780d2d01a56034a402938052500a46014841a8f8351e8a939152620e4b43c94839250f242221b80c310685e030a40212804230183d0306a060b40c1481825030420b5bc16b702d6d05ad8071bc0e3701c6d038be0b16c0e2b81c53016de02db405b580b69016ce02d9405b180b61016be02d7405ad80b57016aa02d4c05a780b4b0168e02d0c3537cc26d0d4d61a9a4353386a650d4c72c984452f89a5b134ae2294c352786a4b0d48e1a90c051f80a3b0146e028cc1cb78396d0d2d61a5a41cb3839650d2c62a5841caf8995b072ae2254c1ca78694b0728e1a50c049f8093b0126e024cc1c978a92b0724e2a48c0c378686e030da0617c442f0185b030ae0614c0c290184f0d09c0612c0c24818430308406104041f8083b01074020dc041b008330305e060ac0c13818230303e0606c0c0b81813118dc0b1a8463305c62098bc1317405b680b650169a02d2405a280b410d4b416964252b04a510948c129141ca6879490728a165040c26818490308a06104063680c65096ba12d6825ab04b55114dc0a9a8453304a620b4bc12974052700a4a0148c02908351f04a3d0725a1e4a41c92849210305a060a40c1281821038be0b16c0e2b81c53016be02d7405ad80b57016aa02d4c05a780b4b0168e02d0c452f88a5b114ae2294e492786a4b0d48f2090c051f80a3b0146e028cc1caf8895b072ae2254c1ca78694b0728e2a50c049f8093b0126e024cc1c978a92b0724e2a48c0c2f8185b030ae0614c0c278184b0108e0610c041f8083b0106e020cc0c178182b0304e0608c0c0f8181b0302e0604c363506c66018bc031482db701b6a036cc06d8805af00b5a016ac02d4835a706b4d154922a9041d1e87a390746a1e8c434b701962012b4025580ca6819450327a064e40c9a81931010b4021581426828450507a0a0e4141a828310303a0a0540eb781d6e03ada031bc063680c6b018d20319c063280c63018c20317c062d80c57018a61adbc85b686b6b0d6d21ad9c35b286b638c6c21ad7c35ad86b570d6a602d3c05a580b47016860e9bc1d3686a6b0d4d20e99c1d3286a63154c20e97c352d83a570d4a60293c052580a47014860e8fc551d83a3715466065bc34b70196d032be1a5780cad81959032a6065480ca88094f012960252804a38094601286064fc0c9d8193703266064bc0c9581927032460a1bc34370286d110d80a17c0c2d81857030a60213c04258084a0108e0211804218283f050760a0dc14198282f050560a09c14118181f0303a0606c0c0b8281503026075bc0eb701d6d018de031b4063580c69018ce03194063180c61018be0316c062b80c53a86de16db435b5bf3690d6ce12d9699b1d2361a06be1ad6c35abcf3530169e02d2c05a380b43074de0e9b4353587a69074ce0e994553187a61074be1a96c1d2b8aa530149e0292c052380a430747e2a8ec1d1b8aa33032df345b80cb68195f9a2bc0656c0cac81953032a40654404a78094b012940251c04a3009430327e064ec0c9b819330325e064ac0c9381923130df281b84436c706c050d60a1a4343388865050c714188143082860130be0a16c342b828530109e0212c0425008470108c0210c4c1f8283b1306e0a0cc4c178282b0704e0a08c0c0f8181d030360605c180a818130bafc175f426ba84d7201ad403598263f11c7d098f8071e8363b0fc750d8e8131c8063700c6a018cc031880e2f01c5d096ec12dd405b700b6a016cc02d8825af04b5d0969c12d3425a601b4a0369206d200da301b450368806d080da081b40074ba0e9541d2687a490748a1e9041d1e87a390746a1e8c47cbf01972012d4025980cad019590b2ac065442ca3019450327a064e80c9c819381f26c064d4549a019311925c064880435008661109a0a1244422828411107a0a0e4441a828310303a4605426be84d7a09aec135d4263f04c7d098f8131e8363b11c75238e8071c8063700c6a018cc031880e2f01c5d0b6fc12df405b700b6a016cc02d882daf04b5d1569c12d3435a601b4a0369206d200da301b450368806d080da081b400749a1e9241d2287a410747a1e8e41d1a84a317a2fc065c804b500966032b4065642cab019510b28c065140c9e8193a03272064e0249b0193515268064c4649701922010d4021984426828491108a0a104241e828391106a0a0c40c0e9181509ade135b826b680c6f018d60319c063180c5f018ba0316c062c80c57018aa0314c062881b6f096d612da425b384b63096c206d7c0dae81b5b036b212d5c25aa81b53036a202d3c05a580b47016860e9bc553583a67154c60e97c1d2e8aa5b0f4b20e95c1d2a8aa530f4a20293c052580a47014860e8fc2d1d83a3715466065bc0cb68196b032ce065940cb18195f032ba0656c0cac81957032aa0654c0ca88094f012960251c04a18093f03276064dc0c998192f032560649c0c918986f050d62619c14318985f110ba0a16c142c89857110aa0a14c14288084f010960212804238084601086260fc141d8583705066260bc141583827050460607c0c0d8181703026071a8263300c5e018a412db80db501b66036c402d7805ad00b56016a402d3805a685a49154820e8f43d1c83a350f4621a5b80cb10095a012ac025340ca28193d03272064d40c988085a010ac220f4141c888350506206074540a80d6f01ad60359c06b185c6f038d61319c263180c5f018b60315c062986b670d6cc1ad9405af80b5e016b602d6805ab80b56016a602d4835a7c034e0d69a0e9bc353583a670d4c60297c052d80a57014a60e93c2d2583a47154860e8fc1d1e86a3b0f4720e8dc1d1a86a330d462065bc34b70196b032ce0658c0cb10095f012b60256804ab80956012a60253c0ca58194703286064dc349b019350325e064ac0c93819230d0de0a1ac343382863010be0216c042d00857010ac0214c4c278284b0b08e0a10c341f8683d050761a0e8141c828380d06e1a0d8441a88834050660a0c44c178282b0704e0a08c0c0f8181d030360605c540a81813 19 524287 7 127 11 2047 19 524287
def cc_36_3 : Nat → List (Nat × Nat) := unpackCursorV4 0x8fe7d10be60734bd4f3742cee4481ba5cb3c71601eeb31a55bd4a96434de9c8d7cd18c421caa3c6e66b3b4d5421a9032e1e24e9b480798cc6914b9a1ff303ec207c03089de0f24000fb00003 0x6c5f02c5b06c5708c5300b5f00b5d00b5b00b5700b5500b5300b4f00b4b00b4700b4305a5f02a5b05a5705a5304a4f04a4b00a4704a4300a3f00a3b00a3700a330395f0895b03957089530394f0694b039470c9430093f0093b00937009330392f0592b03927059230885f0185b08857018530984f0184b06847018430083f0083b00837008330582f0182b05827018230981f0181b038170181304d6f04d6e7c56d00c6f04c6e00c6d8246c00c6b00c6900c6700c6500c6300c6200c6100c6000c5f00c5b00c5700c5304b6f04b6e05b6d04b5f04b5e04b5b04b5904b5304b5204b5100b4f00b4b00b4a00b4700b4600b4303a6f04a6e03a6d03a6c04a6b04a6903a6703a6504a6304a6207a618126003a5f06a5b03a570ca5300a4f00a4b00a4700a4303a3f05a3b03a3705a330496f0496e8016d7f16c0196b019690496704965019630496201961019600f95f0195b06957019530094f0094b00947009430593f0193b05937019330c92f0192b03927019230486f0486e0886d7e06c0286b028690486704865028630486202861028600e85f0285b06857028530084f0084b0084a0084700846008430583f0283b05837028330c82f0282b03827028230181f0281b118170181300d6f00d6b00d6700d6304c6f04c6e04c6d04c6704c6500c6300c6200c5f00c5b00c5a00c5700c5600c5304b6704b6604b6500b5f00b5e00b5b00b5a00b5700b5600b5300b5200b4f00b4e00b4d03a6f06a6b03a6706a6300a5f00a5b00a5700a5303a4f05a4b03a4705a4303a3f03a3d06a3b07a3903a3703a3506a3306a310696f0196b06967019630095f0095b00957009530594f0194b05947019430693f0693d0193b01939069370a93501933019310c92f0192b03927019230686f0286b06867028630085f0085b0085a0085700856008530584f0284b05847028430683f0683d0283b02839068370883502833028310c82f0282b03827028230181f0281b0e8170181300d6f00d6b00d6700d6304c6f04c6b04c6700c6300c5f00c5b00c5700c5305b6f05b6e01b6b01b6a01b6701b6601b6301b6200b5f00b5e00b5b00b5a00b5700b5600b5300b520ab4f06b4e01b4b01b4a01b4701b4601b4301b4203a6f0aa6b03a670aa6300a5f00a5b00a5700a5303a4f05a4b03a470aa4303a3f03a3d0aa3b07a3903a3703a350aa3307a310196f0a96e0196b0196701963019620095f0095b0095a0095700956009530194f0a94e0194b0194701943019420193f0493e0193d0192f0192b0192a0192703926019230986f0286b09867028630085f0085b0085a0085700856008530984f0284b05847028430983f0883d0283b02839098370883502833028310982f0282b03827028230181f0181d0181b018170a8150181300d6f00d6b00d6700d6304c6f04c6d04c6b04c6a04c6704c6604c6500c5f00c5b00c5700c5304b6f05b6e04b6d00b5f00b5e00b5b00b5a00b5700b5600b5300b5204b4f7c34e04b4d03a6f7826b03a677226300a5f00a5b00a5700a5303a4f05a4b03a476524303a3f03a3d04a3b07a3903a3703a3504a3304a315716f0196b4f167019630095f0095b00957009534214f0194b05947019430493f0493d0193b01939049377b13501933019313612f0192b03927019232c06f0286b22067028630085f0085b0085a0085700856008531804f0284b05847028430483f0483d0283b02839048370883502833028311002f0282b03827028230181f0281b080170181304c6a04c6603b6e00b6a03b6600b6200b5e00b5a00b5600b5203b4e04b4a03b4603b4203a6e06a6200a5a00a5603a3d03a3903a3503a310a93d019390a935019310085a008560883d02839088350283100e7900e7104d7d04d7a04d7604d7505c7e04c7d00c6e00c6a00c6600c6206c5e04c5d03b7e03b7d03b7506b7200b6a00b6603b4d03b4903b4503b4103a7603a7500a6e00a6a00a6600a6203a5e04a5a04a5604a5204a4606a457924403a3e06a3d0494d019490a945019410692d019290f925019210086a008660484d0284908845028410682d02829088250282100d6f00d6b00d6700d6305c6f06c6b06c6a05c6706c6603c6300c5f00c5b00c5700c5305b6f04b6e03b6b03b6a03b6703b6603b6303b6200b5f00b5e00b5b00b5a00b5700b5600b5300b5206b4f06b4e06b4d03a6f03a6e00a6b03a6703a6307a6200a5f00a5b00a5a00a5700a5600a5303a4f03a4b03a4903a4703a4303a4103a3f03a3d03a3b03a3903a3703a3503a3303a310a96f0196b06967019630095f0095b00957009530a94f0194b05947019430a93f0a93d0193b019390a9370a93501933019310392f0192b03927019230e86f0286b06867028630085f0085b0085a0085700856008530c84f0284b05847028430c83f0883d0283b028390c8370883502833028310382f0282b03827028230181f0281b0a8170181300d6f00d6b00d6700d630cc6f06c6b06c670fc6300c5f00c5b00c5700c5303b6f03b6e00b6b03b6703b6307b6200b5f00b5b00b5a00b5700b5600b5303b4f03b4b03b4703b4301a6f01a6e01a6b01a6a03a6703a6601a6301a6200a5f00a5e00a5b00a5a00a5700a5600a5300a520aa4f0aa4e0aa4b05a4a0aa4705a460aa430fa4203a3f03a3e01a3b01a3a01a3701a3601a3301a320196f0196b0196a0196706966019630095f0095b0095a0095700956009530194f0a94e0194b0194701943019420193f0393e0193b0193701933019320192f0692e0192d0986f0286b06867028630085f0085b0085a0085700856008530984f0284b09847028430383f0283b03837028330982f0882d0282b02829098270882502823028210181f0181b0281901817018130181100d6f00d6b00d6700d630cc6f06c6b06c677846300c5f00c5b00c5700c5303b6f03b6e03b6d03b6703b6503b6307b6200b5f00b5b00b5a00b5700b5600b5303b4f03b4b03b4703b4303a6703a6603a6500a5f00a5e00a5b00a5a00a5700a5600a5300a5207a4f7724e06a4b04a4a07a4705a4606a4307a4203a3f03a3e07a3d0a96f0196b06967019630095f0095b00957009530a94f0194b0a947019430393f0193b03937019330692f0792d0192b01929079277612501923019210e86f0286b06867028630085f0085b0085a0085700856008531084f0284b0c847028430383f0283b03837028330682f0782d0282b02829078270882502823028210181f0281b0a8170181306c6e04c6200c5a00c5603b6e00b6a03b6600b6200b5e00b5a00b5600b5203b4e05b4a03b4603b4206a6a03a6600a5e00a5203a4e07a4203a3e03a3d03a3903a3506a3203a3104a300a93d019390a935019310792d039250085a008560883d02839088350283100e7900e7106d7e05d7d04d7504d7200d6a00d6604c7604c7500c6e00c6a00c6600c6204c5e04c5d03b7d06b7a03b7603b7500b6e00b6203b5e07b5203b4e03b4d03b4c03b4903b4506b4203b4106b4003a7e03a7d00a6e00a6a00a6600a6203a5e05a5a05a5604a5206a4607a457424403a3e06a3d0694d019490a945019410793d039350792d019290f925019210086a008660684d0284908845028410782d02829088250282100e7900e7104d7d04d7a04d7604d7505c7e04c7d00c6e00c6a00c6600c6206c5e04c5d03b7d06b7a03b7603b7500b6e00b6203b5e07b5203b4d04b4a03b4907b4803b4603b4503b4403b4103a7e03a7d00a6e00a6a00a6600a6204a5e04a5d04a5c04a5a05a5607a5505a5403a5203a4e03a4d03a4c04a4a05a4905a4803a4603a4503a4403a4203a4103a4003a3e06a3d0494d019490a945019410793d039350792d0192970125019210086a008660484d0284908845028410782d02829088250282100d6f00d6b00d6700d6304c6f04c6e03c6b04c6704c6304c6200c5f00c5b00c5a00c5700c5600c5303b6f03b6e03b6b03b6a04b6704b6603b6303b6200b5f00b5e00b5b00b5a00b5700b5600b5300b5204b4f04b4e04b4d03a6f03a6b03a6700a6300a5f00a5b00a5700a5303a4f03a4b03a4903a4703a4303a4103a3f03a3d03a3b03a3903a3703a3503a3303a310a96f0196b0a967019630095f0095b00957009530a94f0a94d0194b059470a945019430a93f0a93d0193b019390a9370a93501933019310392f0192b03927019231086f0286b10867028630085f0085b0085a0085700856008530c84f1084d0284b058470c845028430c83f0883d0283b028390c8370883502833028310382f0282b03827028230181f0281b0a8170181307b4803b4403a4c11a4803a4403a40019480a94404a6e01a6a01a6601a6200a5e00a5a00a5600a520aa4e0aa4d03a3e07a3d01a3a01a3601a3501a3401a320a96e019620095a009560194d0194a05946019450393e019320192d0192a01929079260192504924019210085a008560882d0282908825028210181d0a81500d6f00d6b00d6700d630cc6f0fc6b0cc677046300c5f00c5b00c5700c5303b6f03b6b03b6700b6300b5f00b5b00b5700b5303b4f03b4b03b4703b4303a6f03a6e01a6b01a6a01a6701a6601a6301a6200a5f00a5e00a5b00a5a00a5700a5600a5300a520aa4f0aa4e0aa4b05a4a0aa4705a460aa436f24203a3f03a3e01a3b01a3a01a3701a3601a3301a320196f0a96e0196b0196701963019620095f0095b0095a0095700956009530194f0194b0194a019470a946019430193f0393e0193b0193701933019320192f0792e0192d0986f0286b09867028630085f0085b0085a0085700856008530984f0284b09847028430383f0283b03837028330982f0882d0282b02829098270882502823028210181f0181d0181b018170a8150181300d6f00d6b00d6700d630cc6f7346b0cc677246300c5f00c5b00c5700c5303b6f03b6d03b6b07b6a03b6703b6603b6500b5f00b5e00b5b00b5700b5300b5203b4f03b4e03b4b03b4703b4307b4203a6f03a6e03a6d00a5f00a5e00a5b00a5a00a5700a5600a5300a5207a4f7124e07a4b05a4a07a4705a4607a4304a4203a3f03a3e07a3d0a96f0196b0a967019630095f0095b00957009530a94f0194b0a947019430393f0793d0193b0393703935019330792f0792d0192b01929079276e12501923019212a06f0286b21067028630085f0085b0085a0085700856008531084f0284b0c847028430383f0283b03837028330782f0782d0282b02829078270882502823028210181f0281b0a8170181310d7c02d6c028680886402d6c0885c0285005d6f05d6e05d6d00c6f00c6b00c6700c6300c5f00c5d00c5b00c5900c5700c5500c5300c5105b6f05b6d05b6b05b6705b6503b6303b5f03b5d05b5b04b5903b5703b5503b5303b5100b4f00b4b00b4700b4303a6f03a6b03a6903a6703a6303a6103a5f03a5d03a5b03a5903a5703a5503a5303a5100a4f00a4b00a4700a4303a3f03a3e00a3b03a3703a3305a320a96f0196b0a967019630a95f0a95d0195b019590a9570a95501953019510094f0094b00947009430593f0193b05937019330392f0792d0192b0392703925019232906f0286b1f067028636c05f0885d0285b028596b0570885502853028510084f0084b0084a0084700846008430583f0283b05837028330382f0282b03827028230181f0281b0a8170181304d6f04d6e04d6d00c6f00c6d00c6b00c6900c6700c6500c6300c6100c5f00c5b00c5700c5303b6f03b6d03b6b03b6903b6703b6504b6304b6104b5f04b5d03b5b04b5704b5504b5300b4f00b4b00b4700b4303a6f03a6d03a6b03a6903a6703a6503a6303a6103a5f03a5b03a5903a5703a5303a5100a4f00a4b00a4700a4303a3f00a3b03a3703a330696f0a96d0196b01969069670696501963019610695f0195b06957019530094f0094b00947009430593f0193b05937019330392f0192b03927019230686f0886d0286b02869068670686502863028610685f0285b06857028530084f0084b0084a0084700846008430583f0283b05837028330382f0282b03827028230181f0281b0a8170181300d6f00d6b00d6700d6305c6f05c6b05c6705c6300c5f00c5b00c5700c5303b6f03b6b03b6703b6300b5f00b5b00b5700b5303b4f00b4b03b4703b430aa6f0aa6e0aa6b06a6a0aa6706a660aa6311a6200a5f00a5e00a5b00a5a00a5700a5600a5300a5201a4f01a4e01a4b01a4a03a4703a4601a4301a4203a3f03a3e01a3b01a3a01a3701a3601a3301a320196f0a96e0196b0196701963019620095f0095b0095a0095700956009530194f0194b0194a0194705946019430193f0393e0193b0193701933019320192f0592e0192d0986f0286b09867028630085f0085b0085a0085700856008530584f0284b05847028430383f0283b03837028330982f0882d0282b02829098270882502823028210181f0181d0181b018170a8150181300d6f00d6b00d6700d6305c6f05c6b05c6705c6300c5f00c5b00c5700c5303b6f03b6b03b6703b6300b5f00b5b00b5700b5303b4f03b4e03b4d03b4703b4503b4305b4205a6f6a26e05a6b04a6a05a676926605a6305a6200a5f00a5e00a5b00a5a00a5700a5600a5300a5203a4703a4603a4503a3f03a3e05a3d0a96f0196b0a967019630095f0095b00957009530594f0194b05947019430393f0793d0193b0393703935019330592f0592d0192b01929059276812501923019212806f0286b1e067028630085f0085b0085a0085700856008530584f0284b05847028430383f0283b03837028330582f0582d0282b02829058270882502823028210181f0281b0a8170181305d7e05d7d04d7504d7200d6a00d6604c7604c7500c6e00c6a00c6600c6204c5e04c5d03b7e07b7200b6a00b6603b5d05b5a03b5603b5503b5403b4d07b4a03b4907b4803b4603b4503b4403b4104a7e07a7d04a7c03a7a06a7607a7506a7404a7200a6e00a6a00a6600a6203a5e03a5d03a4e03a4d03a4c04a4a04a4904a4803a4603a4503a4403a4203a4103a4003a3e05a3d0a94d019490a945019410792d019295e125019210086a008660884d0284908845028410782d02829088250282104d7d04d7a04d7604d7505c7e04c7d00c6e00c6a00c6600c6205c5e04c5d03b7e07b7200b6a00b6603b5d05b5a03b5603b5503b4d04b4a03b4907b4803b4603b4503b4403b4104a7e04a7d04a7c04a7a06a7607a756127403a7200a6e00a6a00a6600a6203a5e03a5d03a4e03a4d03a4c04a4a07a4906a4803a4603a4503a4403a4203a4103a4003a3e05a3d01959019510494d019490a945019410792d019295d125019210086a008660484d0284908845028410782d02829088250282110d7c02d6c028680886402d6c0885c0285004d6f04d6e04d6d00c6f00c6d00c6b00c6700c6500c6300c5f00c5d00c5b00c5900c5700c5500c5300c5103b6f04b6b04b6904b6704b6304b6103b5f03b5d03b5b03b5904b5704b5503b5303b5100b4f00b4b00b4700b4303a6f03a6b03a6903a6703a6303a6103a5f03a5d03a5b03a5903a5703a5503a5303a5100a4f00a4b00a4700a4303a3f03a3b03a3700a330a96f0196b0a967019630a95f0a95d0195b019590a9570a95501953019510094f0094b00947009430a93f0193b05937019330392f0192b03927019232706f0286b1c067028636405f0885d0285b02859630570885502853028510084f0084b0084a0084700846008431083f0283b05837028330382f0282b03827028230181f0281b0a8170181304c6d03c6506b6e04b6d00b5a00b5605b4e04b4d03a6e04a6200a5a00a5603a3903a310085a0085606d6f06d6e06d6d00c6f00c6d00c6b00c6900c6700c6500c6300c6100c5f00c5d00c5b00c5700c5500c5305b6f04b6d03b6b03b6903b6703b6503b6303b6105b5f06b5b06b5903b5706b536135100b4f00b4b00b4700b4303a6f03a6e03a6d03a6b03a6903a6703a6503a6306a6203a6104a6003a5f03a5e03a5b03a5903a5703a5306a5203a5100a4f00a4b00a4a00a4700a4600a4303a3f03a3b03a3700a330696f0a96d0196b01969069670696501963019610695f0195b06957019530094f0094b00947009430a93f0193b05937019330392f0192b03927019230686f0886d0286b02869068670686502863028610685f0285b06857028530084f0084b0084a0084700846008430e83f0283b05837028330382f0282b03827028230181f0281b0a81701813049240282808824 19 524287 7 127 11 2047 20 1048575
def cc_36_4 : Nat → List (Nat × Nat) := unpackCursorV4 0xe039e339ec3ad41c085b6b5ba572769bbb3e5f176f83efa003e 0x4d6f04d6e01d6b01d6a01d6701d6601d6301d6200c6f00c6b00c6700c6300c5f00c5d00c5b00c5900c5700c5500c5300c5100b6f05b6b04b6704b6301b5f01b5d01b5b01b5904b5704b5501b5301b5100b4f00b4b00b4700b4303a6f0aa6b03a670aa6303a5f03a5d0aa5b07a5903a5703a550aa5307a5100a4f00a4b00a4700a4303a3f05a3b03a3705a330196f0a96e0196b0196701963019620195f0595e0195d0094f0094b0094a0094700946009430193f0193b0193a0193705936019330192f0a92e0192b0192701923019220986f0286b09867028630985f0885d0285b02859098570885502853028510084f0084b0084a0084700846008430583f0283b05837028330982f0282b03827028230181f0181d0181b018170a8150181304d6f04d6e04d6d00c6f00c6b00c6700c6300c5f00c5d00c5b00c5900c5700c5500c5300c5105b6b8836a05b6904b6704b6604b6304b6104b5704b5604b5500b4f00b4b00b4700b4303a6f0ca6b03a670ca6303a5f03a5d05a5b07a5903a5703a5505a5305a5100a4f00a4b00a4700a4303a3f05a3b03a3705a335816f0196b50167019630595f0595d0195b01959059578a15501953019510094f0094b00947009430593f0193b05937019330c92f0192b03927019232d06f0286b23067028630585f0585d0285b02859058570885502853028510084f0084b0084a0084700846008430583f0283b05837028330c82f0282b03827028230181f0281b118170181304d6f04d6e04d6d00c6f00c6b00c6700c6300c5f00c5d00c5b00c5700c5500c5304b6704b6604b6504b5704b5604b5504b5400b4f00b4b00b4700b4303a6f06a6b03a6706a6303a5f05a5b03a5705a5300a4f00a4b00a4700a4303a3f06a3b03a3706a330696f0196b06967019630595f0195b05957019530094f0094b00947009430693f0193b06937019330c92f0192b03927019230686f0286b06867028630585f0285b05857028530084f0084b0084a0084700846008430683f0283b06837028330c82f0282b03827028230181f0281b0e8170181306d7e05d7d04d7504d7200d6a00d6604c7604c7500c6e00c6a00c6600c6204c5e04c5d06b7a03b7600b6e00b6203b5e07b5203b4e03b4d03b4c03b4506b4203b4106b4003a7e04a7a03a7603a7200a6e00a6a00a6600a6203a5e03a5a03a5604a5203a4603a4503a4403a3e06a3d0694d019490a945019410793d039350792d019290f925019210086a008660684d028490e845028410782d02829088250282100d6f00d6b00d6700d6305c6f00c6b04c6704c6300c5f00c5b00c5700c5301b6f01b6e01b6b01b6a04b6704b6601b6301b6200b5f00b5e00b5b00b5a00b5700b5600b5300b5204b4f04b4e01b4b01b4a01b4701b4601b4301b4203a6f06a6b03a670aa6300a5f00a5b00a5700a5303a4f05a4b03a470aa4303a3f03a3d0aa3b07a3903a3703a350aa3307a310196f0196b0196a0196706966019630095f0095b00957009530194f0a94e0194b0194701943019420193f0693e0193d0192f0192b01927019230986f0286b06867028630085f0085b0085a0085700856008530984f0284b05847028430983f0883d0283b02839098370883502833028310982f0282b03827028230181f0181b018170181300d6f00d6b00d6700d6305c6f8846e05c6d04c6704c6504c6304c6200c5f00c5b00c5a00c5700c5600c5304b6704b6604b6500b5f00b5e00b5b00b5a00b5700b5600b5300b5204b4f04b4e04b4d03a6f06a6b03a677326300a5f00a5b00a5700a5303a4f05a4b03a476624303a3f03a3d8723b07a3903a3703a3506a3307a310f96f0196b06967019630095f0095b00957009534314f0194b05947019430693f3f13d0193b019390f9378613501933019313712f0192b03927019230e86f0286b06867028630085f0085b0085a0085700856008531904f0284b05847028430683f0883d0283b028390e8370883502833028311102f0282b03827028230181f0281b090170181300c5f06c5b00c5700c5315b5f06b5b06b5708b5302b4f02b4e02b4d04a5f04a5b00a5704a5305a4f00a4b00a4700a4305a3f05a3b05a3705a330395f0695b039570c9530394f0c94b039470c9430393f0c93b03937089330392f0592b03927059230f85f0185b06857018531284f0184b12847018430883f0183b09837018330582f0182b05827018230c81f0181b038170181300c5f06c5b00c5700c5304b5f04b5b00b5704b5305b4f00b4b00b4700b4303a5f06a5b03a570ca5303a4f0ca4b03a470ca4303a3f05a3b03a3705a330e95f0195b06957019531194f0194b11947019430593f0193b05937019330c92f0192b03927019230285f0285b02857028530284f1284e0284d0283f0283b02837028330282f0282b02827028230181f0281b028170181300c5f06c5b00c5700c5304b5f04b5b00b5704b5305b4f00b4b00b4700b4303a5f06a5b03a570ca5303a4f0ca4b03a470ca4303a3f05a3b03a3705a330f95f0195b06957019531694f0194b12947019430593f0193b05937019330c92f0192b03927019230e85f0285b06857028531784f8404e0284b1284702843830420583f0283b05837028330c82f0282b03827028230181f0281b118170181300c5f00c5b00c5700c5304b5f04b5b00b5704b5300b4f00b4b00b4700b4303a5f06a5b06a5707a5300a4f00a4b00a4700a4303a3f05a3b05a3705a330a95f0195b06957019530094f0094b00947009430593f0193b05937019330792f0192b07927019230e85f0285b06857028530084f0084b0084a0084700846008430583f0283b05837028330782f0282b07827028230181f0281b0a8170181306d6f06d6d01d6b01d6901d6701d6501d6301d6100c6f00c6d00c6b00c6900c6700c6500c6300c6100c5f00c5b00c5700c5305b6f05b6d01b6b01b6901b6701b6501b6301b6104b5f04b5b00b5704b5300b4f00b4b00b4700b4303a6f03a6d0aa6b07a6903a6703a650aa6307a6103a5f06a5b03a570aa5300a4f00a4b00a4700a4303a3f05a3b03a3705a330196704966019650195f0a95e0195b0195a019570695601953019520094f0094e0094b0094a009470094600943009420193f0593e0193b0193a019370593601933019320192f0a92e0192b0192a019270392601923019220986f0886d0286b02869098670886502863028610985f0285b06857028530084f0084b0084a0084700846008430583f0283b05837028330982f0282b03827028230181f0181d0181b02819018170a815018130181106c5f01c5b06c570ac5300b5f00b5b00b5700b5300b4f00b4b00b4700b4305a5f01a5b05a5705a5304a4f04a4b00a4704a4300a3f00a3b00a3700a330395f0a95b039570a9530394f0694b039470a9430093f0093b00937009330392f0592b03927059230a85f0285b0f857028530e84f0284b06847028430083f0083b0083a0083700836008330582f0282b05827028230a81f0281b0381702813 17 131071 7 127 11 2047 20 1048575
def cur_36 : Nat → List (Nat × Nat) := fun p => Bool.rec (Bool.rec (Bool.rec (Bool.rec (cc_36_4 (Nat.sub p 128)) (cc_36_3 (Nat.sub p 96)) (Nat.blt p 128)) (cc_36_2 (Nat.sub p 64)) (Nat.blt p 96)) (cc_36_1 (Nat.sub p 32)) (Nat.blt p 64)) (cc_36_0 p) (Nat.blt p 32)
def f_36 : Nat → Nat × Nat := unpackForestF 0x11455405afc346e864770c4d405adc184e83084fd1b1f9303f16d7e2d8fc1b005abbdb4e7b26a02d4de5223b4637649cec494052dba2446e8d6dd18db92737c636f484dc4940529b585f6b0aed09b9a1333412501476b51ad6a31b185f630aeb49b985a8ad2665f490b71ad6e31ae0265b4c4b44940519ab36f566c6acd6404afa2b6f456c68ad8546be22b5f456a69c98514af25a6d4b4c28a1b92127a4243450d88cd851431009573c8d67918cf1b72034e3c6d478d98f5b19e16e0127e731a8e631009372f8d65f18cd5b197a6e336c25e998bd271816e2f29c024bc99b793363266b24c98ca53f1323b274fc4c8cc042f8db611b6be36d4c6d298fa7c1f4dc368ec713e0e26e1b4660215c5a358b463166dc2cd98041f89c6a138c4020dc2e3585c630f6c6169b835b085a660b49c020bc0a3581463024d404988092102361022cc04538040b8003f 8 11
set_option maxHeartbeats 0 in
theorem rc_36 : dagCheckRootsV4 fullMask g_36 ep_36 139 bds_36 (dagTraceF fullMask rootStock 10 f_36) (cur_36 0) rootStock 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_0 : treeBlockF 0 32 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 139 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_1 : treeBlockF 32 64 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 139 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_2 : treeBlockF 64 96 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 139 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_3 : treeBlockF 96 128 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 139 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem nb_36_4 : treeBlockF 128 139 (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 139 (dagTraceF fullMask rootStock 10 f_36) cur_36) = true := by decide +kernel
theorem nj_36_1 : ∀ i, 0 ≤ i → i < 64 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 139 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join (fun _ h1 h2 => treeBlockF_at nb_36_0 h1 h2) (fun _ h1 h2 => treeBlockF_at nb_36_1 h1 h2)
theorem nj_36_2 : ∀ i, 0 ≤ i → i < 96 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 139 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_1 (fun _ h1 h2 => treeBlockF_at nb_36_2 h1 h2)
theorem nj_36_3 : ∀ i, 0 ≤ i → i < 128 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 139 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_2 (fun _ h1 h2 => treeBlockF_at nb_36_3 h1 h2)
theorem nj_36_4 : ∀ i, 0 ≤ i → i < 139 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 139 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := block_join nj_36_3 (fun _ h1 h2 => treeBlockF_at nb_36_4 h1 h2)
theorem nc_36 : ∀ i, 0 ≤ i → i < 139 → (dagCheckNodeV4 fullMask g_36 ep_36 bds_36 139 (dagTraceF fullMask rootStock 10 f_36) cur_36) i = true := nj_36_4
theorem lb_36 : LowerBin fullMask rootStock g_36 11 :=
  lowerDagV4 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) epk_36 kn_36 sub_36 gl_36 rc_36 nc_36

def wg : List Gate := [⟨GateOp.and, [5, 4]⟩, ⟨GateOp.or, [5, 4]⟩, ⟨GateOp.and, [1, 7]⟩, ⟨GateOp.and, [3, 2]⟩, ⟨GateOp.or, [9, 6]⟩, ⟨GateOp.and, [0, 8]⟩, ⟨GateOp.and, [1, 10]⟩, ⟨GateOp.and, [3, 4]⟩, ⟨GateOp.or, [2, 11]⟩, ⟨GateOp.or, [13, 14]⟩, ⟨GateOp.or, [12, 0]⟩, ⟨GateOp.and, [15, 16]⟩]
theorem wfits : Monotone2 ⟨wg, 17⟩ := by
  intro g hg; simp only [wg, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
theorem weval : ∀ x : Fin 6 → Bool, Circuit.eval ⟨wg, 17⟩ (List.ofFn x) = Nat.testBit (4008241320 * 2 ^ 32 + 3936936096) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  decide +kernel
theorem root_lb : LowerBin fullMask rootStock (canon fullMask (4008241320 * 2 ^ 32 + 3936936096)) (12 - 1) := by
  rw [show canon fullMask (4008241320 * 2 ^ 32 + 3936936096) = g_36 by decide]
  exact lb_36

end PEqualNP.Outside.L_meta_88165

theorem PEqualNP.Outside.L_meta_88165 : ∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (4008241320 * 2 ^ 32 + 3936936096) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (4008241320 * 2 ^ 32 + 3936936096) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) :=
  PEqualNP.Outside.L_meta_88165.table2_from_lowerBin (4008241320 * 2 ^ 32 + 3936936096) 12 PEqualNP.Outside.L_meta_88165.root_lb PEqualNP.Outside.L_meta_88165.wg 17 rfl PEqualNP.Outside.L_meta_88165.wfits PEqualNP.Outside.L_meta_88165.weval
