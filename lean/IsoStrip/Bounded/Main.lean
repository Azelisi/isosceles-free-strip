import IsoStrip.Triangles.Types
import IsoStrip.Bounded.AddComb

/-!
# Paper B, Theorem 4 — `T(n,k) ≤ n + C_k` for every `k`

Only triangles of type (α) are used: two points `(a,y),(b,y)` of one row and a point of another
row in the midpoint column `(a+b)/2`.
-/

open Finset Pointwise

namespace IsoStrip

lemma alpha_mid {S : Set Pt} (hS : IsoFree S) {a b m y y' : ℤ} (hab : a ≠ b) (hm : a + b = 2 * m)
    (hy : y' ≠ y) (ha : (a, y) ∈ S) (hb : (b, y) ∈ S) : (m, y') ∉ S :=
  fun hm' => hS _ ha _ hb _ hm' (types_I hab hm hy)

/-- `S` contains no triangle of type (α). -/
def AlphaFree (S : Set Pt) : Prop := ∀ a b m y y' : ℤ, a ≠ b → a + b = 2 * m → y' ≠ y → (a, y) ∈ S → (b, y) ∈ S → (m, y') ∉ S

lemma IsoFree.alphaFree {S : Set Pt} (hS : IsoFree S) : AlphaFree S :=
  fun _ _ _ _ _ hab hm hy ha hb => alpha_mid hS hab hm hy ha hb

/-- Sets without three-term progressions and with at least `C0` elements have doubling larger than `K`. -/
def Doubling (K C0 : ℕ) : Prop := ∀ Z : Finset ℤ, ThreeAPFree (Z : Set ℤ) → C0 ≤ #Z → K * #Z < #(Z + Z)

/-- Empty columns of `S` in the strip `[1,n] × [0,k-1]`. -/
def emptyCols (n k : ℕ) (S : Finset Pt) : Finset ℤ :=
  (Icc 1 (n : ℤ)).filter (fun x => #((Ico 0 (k : ℤ)).filter (fun y => (x, y) ∈ S)) = 0)

/-- Columns of `S` containing at least two points. -/
def multiCols (n k : ℕ) (S : Finset Pt) : Finset ℤ :=
  (Icc 1 (n : ℤ)).filter (fun x => 2 ≤ #((Ico 0 (k : ℤ)).filter (fun y => (x, y) ∈ S)))

theorem core_alpha {k C0 : ℕ} (hC0 : Doubling (2 * (k * k) + 1) C0) (n : ℕ) (S : Finset Pt)
    (hSin : ∀ P ∈ S, InStrip n k P) (hS : AlphaFree (S : Set Pt)) :
      ∃ m : ℕ, #S + #(emptyCols n k S) ≤ n + k * k * m ∧ #(multiCols n k S) ≤ k * k * m ∧
        (2 * C0 ≤ m → #S < n) := by
  classical
  have hC0pos : 0 < C0 := by
    rcases Nat.eq_zero_or_pos C0 with h | h
    · have := hC0 ∅ (by simp [ThreeAPFree]) (by omega); simp at this
    · exact h
  unfold emptyCols multiCols
  rw [filter_congr (q := fun x => ∀ y ∈ Ico 0 (k : ℤ), (x, y) ∉ S)
    (fun x _ => by rw [card_eq_zero, filter_eq_empty_iff])]
  set cols : Finset ℤ := Icc 1 (n : ℤ) with hcols
  set rows : Finset ℤ := Ico 0 (k : ℤ) with hrows
  set P : Finset (ℤ × ℤ) := (rows ×ˢ rows).filter (fun p => p.1 < p.2) with hP
  let X : ℤ × ℤ → Finset ℤ := fun p => cols.filter (fun x => (x, p.1) ∈ S ∧ (x, p.2) ∈ S)
  set E : Finset ℤ := cols.filter (fun x => ∀ y ∈ rows, (x, y) ∉ S) with hE
  -- counting: #S + #E ≤ n + Σ_p #X_p
  have hcol : ∀ x ∈ cols, #(rows.filter (fun y => (x, y) ∈ S)) +
      (if ∀ y ∈ rows, (x, y) ∉ S then 1 else 0) ≤
      1 + #(P.filter (fun p => (x, p.1) ∈ S ∧ (x, p.2) ∈ S)) := by
    intro x _
    set R := rows.filter (fun y => (x, y) ∈ S) with hR
    rcases R.eq_empty_or_nonempty with hRe | hRne
    · rw [hRe, card_empty]
      split_ifs <;> omega
    · have hne : ¬ ∀ y ∈ rows, (x, y) ∉ S := by
        obtain ⟨y, hy⟩ := hRne
        rw [hR, mem_filter] at hy
        exact fun h => h y hy.1 hy.2
      rw [if_neg hne]
      set y0 := R.min' hRne
      have hy0 : y0 ∈ R := min'_mem R hRne
      have hy0' : y0 ∈ rows ∧ (x, y0) ∈ S := by
        have := hy0; rw [hR, mem_filter] at this; exact this
      have hsub : (R.erase y0).image (fun y => (y0, y)) ⊆
          P.filter (fun p => (x, p.1) ∈ S ∧ (x, p.2) ∈ S) := by
        intro p hp
        rw [mem_image] at hp
        obtain ⟨y, hy, rfl⟩ := hp
        rw [mem_erase] at hy
        have hyR := hy.2
        have hyR' : y ∈ rows ∧ (x, y) ∈ S := by
          have := hyR; rw [hR, mem_filter] at this; exact this
        have hlt : y0 < y := lt_of_le_of_ne (min'_le R y hyR) (Ne.symm hy.1)
        rw [mem_filter, hP, mem_filter, mem_product]
        exact ⟨⟨⟨hy0'.1, hyR'.1⟩, hlt⟩, hy0'.2, hyR'.2⟩
      have h1 := card_le_card hsub
      rw [card_image_of_injective _ (fun a b h => by simpa using h),
        card_erase_of_mem hy0] at h1
      omega
  have hSsum : #S = ∑ x ∈ cols, #(rows.filter (fun y => (x, y) ∈ S)) := by
    have h1 : S = (cols ×ˢ rows).filter (fun q => q ∈ S) := by
      ext ⟨x, y⟩
      rw [mem_filter, mem_product]
      constructor
      · intro h
        obtain ⟨h1, h2, h3, h4⟩ := hSin _ h
        exact ⟨⟨by rw [hcols, mem_Icc]; exact ⟨h1, h2⟩, by rw [hrows, mem_Ico]; exact ⟨h3, h4⟩⟩, h⟩
      · exact fun h => h.2
    rw [show #S = #((cols ×ˢ rows).filter (fun q => q ∈ S)) from congrArg card h1,
      card_filter, sum_product]
    refine sum_congr rfl (fun x _ => ?_)
    rw [card_filter]
  have hXsum : ∑ p ∈ P, #(X p) =
      ∑ x ∈ cols, #(P.filter (fun p => (x, p.1) ∈ S ∧ (x, p.2) ∈ S)) := by
    simp only [X, card_filter]
    exact sum_comm
  have hEsum : #E = ∑ x ∈ cols, (if ∀ y ∈ rows, (x, y) ∉ S then 1 else 0) := by
    rw [hE, card_filter]
  have hn : ∑ x ∈ cols, (1 : ℕ) = n := by
    rw [sum_const, smul_eq_mul, mul_one, hcols, Int.card_Icc]; omega
  have hcount : #S + #E ≤ n + ∑ p ∈ P, #(X p) := by
    calc #S + #E = ∑ x ∈ cols, (#(rows.filter (fun y => (x, y) ∈ S)) +
          (if ∀ y ∈ rows, (x, y) ∉ S then 1 else 0)) := by
          rw [hSsum, hEsum, sum_add_distrib]
      _ ≤ ∑ x ∈ cols, (1 + #(P.filter (fun p => (x, p.1) ∈ S ∧ (x, p.2) ∈ S))) :=
          sum_le_sum hcol
      _ = n + ∑ p ∈ P, #(X p) := by rw [sum_add_distrib, hXsum, hn]
  -- (α): midpoints of a pair-set are empty columns
  have halpha : ∀ p ∈ P, ∀ a ∈ X p, ∀ b ∈ X p, ∀ m : ℤ, a ≠ b → a + b = 2 * m → m ∈ E := by
    intro p hp a ha b hb m hab hm
    simp only [X, mem_filter] at ha hb
    rw [hP, mem_filter, mem_product] at hp
    have hac := ha.1
    have hbc := hb.1
    rw [hcols, mem_Icc] at hac hbc
    rw [hE, mem_filter, hcols, mem_Icc]
    refine ⟨⟨by omega, by omega⟩, fun y _ hmy => ?_⟩
    by_cases h1 : y = p.1
    · rw [h1] at hmy
      exact hS _ _ _ _ _ hab hm (ne_of_lt hp.2) ha.2.2 hb.2.2 hmy
    · exact hS _ _ _ _ _ hab hm h1 ha.2.1 hb.2.1 hmy
  have hmulti : #(cols.filter (fun x => 2 ≤ #(rows.filter (fun y => (x, y) ∈ S)))) ≤
      ∑ p ∈ P, #(X p) := by
    rw [card_filter, hXsum]
    refine sum_le_sum (fun x hx => ?_)
    have := hcol x hx
    split_ifs at this ⊢ <;> omega
  rcases P.eq_empty_or_nonempty with hPe | hPne
  · rw [hPe, sum_empty] at hcount hmulti
    refine ⟨0, ?_, by simpa using hmulti, fun h => by omega⟩
    simp only [mul_zero, add_zero]
    convert hcount using 3
    ext x; simp [hE]
  obtain ⟨p, hpP, hpmax⟩ := exists_max_image P (fun p => #(X p)) hPne
  have hPcard : #P ≤ k * k := by
    calc #P ≤ #(rows ×ˢ rows) := card_filter_le _ _
      _ = k * k := by rw [card_product, hrows, Int.card_Ico]; simp
  set m := #(X p) with hmdef
  have hsumP : ∑ q ∈ P, #(X q) ≤ k * k * m := by
    calc ∑ q ∈ P, #(X q) ≤ ∑ _q ∈ P, m := sum_le_sum hpmax
      _ = #P * m := by rw [sum_const, smul_eq_mul]
      _ ≤ k * k * m := Nat.mul_le_mul_right _ hPcard
  -- the larger parity class, halved
  obtain ⟨e, -, hXe⟩ : ∃ e : ℤ, (e = 0 ∨ e = 1) ∧
      m ≤ 2 * #((X p).filter (fun x => x % 2 = e)) := by
    have h := card_filter_add_card_filter_not (s := X p) (fun x => x % 2 = 0)
    have h2 : (X p).filter (fun x => ¬ x % 2 = 0) = (X p).filter (fun x => x % 2 = 1) := by
      apply filter_congr; intro x _; omega
    rw [h2] at h
    by_cases hc : #((X p).filter (fun x => x % 2 = 1)) ≤ #((X p).filter (fun x => x % 2 = 0))
    · exact ⟨0, Or.inl rfl, by omega⟩
    · exact ⟨1, Or.inr rfl, by omega⟩
  set Xe := (X p).filter (fun x => x % 2 = e) with hXedef
  set Z := Xe.image (fun x => x / 2) with hZdef
  have hrepr : ∀ x ∈ Xe, x = 2 * (x / 2) + e := by
    intro x hx; rw [hXedef, mem_filter] at hx; omega
  have hZcard : #Z = #Xe := by
    apply card_image_of_injOn
    intro x hx y hy h
    have h1 := hrepr x (mem_coe.mp hx)
    have h2 := hrepr y (mem_coe.mp hy)
    simp only at h
    omega
  have hZmem : ∀ z ∈ Z, 2 * z + e ∈ Xe := by
    intro z hz
    rw [hZdef, mem_image] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    rw [← hrepr x hx]; exact hx
  have hXeX : ∀ x ∈ Xe, x ∈ X p := fun x hx => (mem_filter.mp hx).1
  set W := ((Z ×ˢ Z).filter (fun q => q.1 ≠ q.2)).image (fun q => q.1 + q.2 + e) with hWdef
  have hWE : W ⊆ E := by
    intro w hw
    rw [hWdef, mem_image] at hw
    obtain ⟨⟨z1, z2⟩, hq, rfl⟩ := hw
    rw [mem_filter, mem_product] at hq
    exact halpha p hpP (2 * z1 + e) (hXeX _ (hZmem z1 hq.1.1)) (2 * z2 + e)
      (hXeX _ (hZmem z2 hq.1.2)) _ (by have := hq.2; simp only at this; omega) (by ring)
  have hWcard : #W ≤ #E := card_le_card hWE
  have hZZ : #(Z + Z) ≤ #W + #Z := by
    have hsub : Z + Z ⊆ W.image (fun w => w - e) ∪ Z.image (fun z => 2 * z) := by
      intro s hs
      rw [mem_add] at hs
      obtain ⟨z1, hz1, z2, hz2, rfl⟩ := hs
      by_cases h : z1 = z2
      · subst h
        exact mem_union_right _ (mem_image.mpr ⟨z1, hz1, by ring⟩)
      · refine mem_union_left _ (mem_image.mpr ⟨z1 + z2 + e, ?_, by ring⟩)
        rw [hWdef, mem_image]
        exact ⟨(z1, z2), mem_filter.mpr ⟨mem_product.mpr ⟨hz1, hz2⟩, h⟩, rfl⟩
    calc #(Z + Z) ≤ #(W.image (fun w => w - e) ∪ Z.image (fun z => 2 * z)) := card_le_card hsub
      _ ≤ #(W.image (fun w => w - e)) + #(Z.image (fun z => 2 * z)) := card_union_le _ _
      _ ≤ #W + #Z := add_le_add card_image_le card_image_le
  have hp1 : p.1 ∈ rows := by
    have := hpP; rw [hP, mem_filter, mem_product] at this; exact this.1.1
  have hZ3 : ThreeAPFree (Z : Set ℤ) := by
    intro z1 hz1 z2 hz2 z3 hz3 h123
    by_contra hne
    have hm := halpha p hpP (2 * z1 + e) (hXeX _ (hZmem z1 (mem_coe.mp hz1))) (2 * z3 + e)
      (hXeX _ (hZmem z3 (mem_coe.mp hz3))) (2 * z2 + e) (by omega) (by linarith)
    have hx2 := hXeX _ (hZmem z2 (mem_coe.mp hz2))
    simp only [X, mem_filter] at hx2
    rw [hE, mem_filter] at hm
    exact hm.2 p.1 hp1 hx2.2.1
  have hmZ : m ≤ 2 * #Z := by rw [hZcard]; exact hXe
  have hfin : #S + #E ≤ n + k * k * m := hcount.trans (Nat.add_le_add_left hsumP n)
  refine ⟨m, by convert hfin using 3; ext x; simp [hE], hmulti.trans hsumP, fun hm2 => ?_⟩
  have hbig : C0 ≤ #Z := by omega
  have h1 := hC0 Z hZ3 hbig
  have h2 : k * k * m ≤ 2 * (k * k) * #Z := by
    calc k * k * m ≤ k * k * (2 * #Z) := Nat.mul_le_mul_left _ hmZ
      _ = 2 * (k * k) * #Z := by ring
  have h3 : (2 * (k * k) + 1) * #Z = 2 * (k * k) * #Z + #Z := by ring
  omega

theorem core_bound (k : ℕ) :
    ∃ C0 : ℕ, ∀ (n : ℕ) (S : Finset Pt), (∀ P ∈ S, InStrip n k P) → IsoFree (S : Set Pt) →
      ∃ m : ℕ, #S + #(emptyCols n k S) ≤ n + k * k * m ∧ #(multiCols n k S) ≤ k * k * m ∧
        (2 * C0 ≤ m → #S < n) := by
  obtain ⟨C0, hC0⟩ := large_doubling (2 * (k * k) + 1)
  exact ⟨C0, fun n S h1 h2 => core_alpha hC0 n S h1 h2.alphaFree⟩

/-- Explicit form: bounded excess and few special columns for sets without triangles of type (α). -/
theorem alpha_bound {k C0 : ℕ} (hC0 : Doubling (2 * (k * k) + 1) C0) (n : ℕ) (S : Finset Pt)
    (hSin : ∀ P ∈ S, InStrip n k P) (hS : AlphaFree (S : Set Pt)) :
    #S ≤ n + 2 * (k * k) * C0 ∧ (n ≤ #S → #(emptyCols n k S) ≤ 2 * (k * k) * C0 ∧ #(multiCols n k S) ≤ 2 * (k * k) * C0) := by
  obtain ⟨m, h1, h2, h3⟩ := core_alpha hC0 n S hSin hS
  have h4 : m < 2 * C0 → k * k * m ≤ 2 * (k * k) * C0 := fun hm => by
    calc k * k * m ≤ k * k * (2 * C0) := Nat.mul_le_mul_left _ hm.le
      _ = 2 * (k * k) * C0 := by ring
  rcases Nat.lt_or_ge m (2 * C0) with hm | hm
  · have := h4 hm; exact ⟨by omega, fun _ => ⟨by omega, by omega⟩⟩
  · have := h3 hm; exact ⟨by omega, fun h => by omega⟩

/-- **Theorem (bounded excess).** For every number of rows `k` there is `C` with
`T(n,k) ≤ n + C` for all `n`. -/
theorem bounded_excess (k : ℕ) :
    ∃ C : ℕ, ∀ (n : ℕ) (S : Finset Pt), (∀ P ∈ S, InStrip n k P) →
      IsoFree (S : Set Pt) → #S ≤ n + C := by
  obtain ⟨C0, hC0⟩ := core_bound k
  refine ⟨2 * (k * k) * C0, fun n S hSin hS => ?_⟩
  obtain ⟨m, h1, -, h3⟩ := hC0 n S hSin hS
  by_cases hm : 2 * C0 ≤ m
  · have := h3 hm; omega
  · have h2 : k * k * m ≤ 2 * (k * k) * C0 := by
      calc k * k * m ≤ k * k * (2 * C0) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (k * k) * C0 := by ring
    omega

/-- **Structure.** If `|S| ≥ n`, then `S` has a bounded number of empty columns and of columns
with at least two points. -/
theorem few_special_columns (k : ℕ) :
    ∃ C : ℕ, ∀ (n : ℕ) (S : Finset Pt), (∀ P ∈ S, InStrip n k P) → IsoFree (S : Set Pt) →
      n ≤ #S → #(emptyCols n k S) ≤ C ∧ #(multiCols n k S) ≤ C := by
  obtain ⟨C0, hC0⟩ := core_bound k
  refine ⟨2 * (k * k) * C0, fun n S hSin hS hn => ?_⟩
  obtain ⟨m, h1, h2, h3⟩ := hC0 n S hSin hS
  have hm : m < 2 * C0 := by
    by_contra h; have := h3 (by omega); omega
  have h4 : k * k * m ≤ 2 * (k * k) * C0 := by
    calc k * k * m ≤ k * k * (2 * C0) := Nat.mul_le_mul_left _ hm.le
      _ = 2 * (k * k) * C0 := by ring
  exact ⟨by omega, by omega⟩

end IsoStrip