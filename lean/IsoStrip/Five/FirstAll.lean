import IsoStrip.Five.First0
import IsoStrip.Five.First1

/-! # Five rows: the ranges of the search for the first run -/

namespace IsoStrip
namespace Five

theorem first_all (k : ℕ) (hk : k < 1237940039285380274899124224) : ∃ lo hi, lo ≤ k ∧ k ≤ hi ∧ chunkF lo hi = true := by
  rcases Nat.lt_or_ge k 136023653509897398775709697 with h | h0
  · exact ⟨0, 136023653509897398775709696, by omega, by omega, first0⟩
  rcases Nat.lt_or_ge k 350666482902411146418000001 with h | h1
  · exact ⟨136023653509897398775709697, 350666482902411146418000000, by omega, by omega, first1⟩
  rcases Nat.lt_or_ge k 522879325477002206653710337 with h | h2
  · exact ⟨350666482902411146418000001, 522879325477002206653710336, by omega, by omega, first2⟩
  rcases Nat.lt_or_ge k 706324659511618181041098883 with h | h3
  · exact ⟨522879325477002206653710337, 706324659511618181041098882, by omega, by omega, first3⟩
  rcases Nat.lt_or_ge k 933446721870307743920849953 with h | h4
  · exact ⟨706324659511618181041098883, 933446721870307743920849952, by omega, by omega, first4⟩
  rcases Nat.lt_or_ge k 1085693381189788768458129409 with h | h5
  · exact ⟨933446721870307743920849953, 1085693381189788768458129408, by omega, by omega, first5⟩
  exact ⟨1085693381189788768458129409, 1237940039285380274899124223, by omega, by omega, first6⟩

end Five
end IsoStrip
