import IsoStrip.Four.Tight
import IsoStrip.Three.Odd
import IsoStrip.Four.Cert0
import IsoStrip.Four.Cert1
import IsoStrip.Four.Cert2
import IsoStrip.Four.Cert3
import IsoStrip.Four.Cert4
import IsoStrip.Four.Cert5
import IsoStrip.Four.Cert6
import IsoStrip.Four.Cert7
import IsoStrip.Four.Cert8
import IsoStrip.Four.Cert9
import IsoStrip.Four.Cert10
import IsoStrip.Four.Cert11

/-! # Four rows: `T(n,4) ≤ n + 2` for `n ≥ 2` -/

namespace IsoStrip
namespace Four

theorem cert_all : ∀ i < NSTATES, ∀ c < 16, okI i c = true := by
  intro i hi c hc
  have hb : blockOk (i / 256) = true := by
    rw [start.1] at hi
    obtain ⟨K, r, hr, hK, e⟩ : ∃ K r, r < 25 ∧ K < 12 ∧ i / 256 = 25 * K + r :=
      ⟨i / 256 / 25, i / 256 % 25, by omega, by omega, by omega⟩
    rw [e]
    interval_cases K
    exacts [cert0 r hr, cert1 r hr, cert2 r hr, cert3 r hr, cert4 r hr, cert5 r hr, cert6 r hr, cert7 r hr, cert8 r hr, cert9 r hr, cert10 r hr, cert11 r hr]
  unfold blockOk at hb
  simp only [List.all_eq_true, List.mem_range] at hb
  have := hb (i % 256) (Nat.mod_lt _ (by norm_num))
  rw [show 256 * (i / 256) + i % 256 = i by omega] at this
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
  rcases this with h | h
  · exact absurd hi h
  · simp only [List.all_eq_true, List.mem_range] at h; exact h c hc

/-- `T(n,4) ≤ n + 2` for `n ≥ 2`. -/
theorem card_le (n : ℕ) (hn : 2 ≤ n) (S : Finset Pt) (hstrip : ∀ P ∈ S, InStrip (n : ℤ) 4 P)
    (hS : IsoFree (S : Set Pt)) : S.card ≤ n + 2 :=
  card_le_of_cert cert_all n hn S hstrip hS

/-- `T(n,4) = n + 2` for even `n ≥ 6`: the three-row sets of `wu` attain the bound. -/
theorem even_eq (n : ℕ) (hn : 6 ≤ n) (he : n % 2 = 0) :
    (∃ S : Finset Pt, (∀ P ∈ S, InStrip (n : ℤ) 4 P) ∧ IsoFree (S : Set Pt) ∧ S.card = n + 2) ∧
    ∀ S : Finset Pt, (∀ P ∈ S, InStrip (n : ℤ) 4 P) → IsoFree (S : Set Pt) → S.card ≤ n + 2 := by
  obtain ⟨⟨S, hs, hf, hc⟩, -⟩ := Three.wu n (by omega)
  refine ⟨⟨S, fun P hP => ?_, hf, by simpa [he] using hc⟩, fun S hs hf => card_le n (by omega) S hs hf⟩
  have := hs P hP
  simp only [InStrip] at this ⊢
  omega

end Four
end IsoStrip
