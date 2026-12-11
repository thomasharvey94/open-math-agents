import FiveTable

namespace OMA.S_arxiv_2407_20217.FiveSites.Arithmetic

attribute [local instance] Fintype.decidableForallFintype

set_option maxHeartbeats 2000000 in
theorem comparison (a b c d e f g h i j l : ℕ)
    (sum : a+b+c+d+e+f+g+h+i+j+l=10) (hab : a≤b) (hbc : b≤c) (hcd : c≤d)
    (degree : a+b+c+d≤4) : outcome a b c d e f g h i j l := by
  have row : Row a b c d := by
    have values : (a=0 ∧ b=0 ∧ c=0 ∧ d=0) ∨
      (a=0 ∧ b=0 ∧ c=0 ∧ d=1) ∨
      (a=0 ∧ b=0 ∧ c=0 ∧ d=2) ∨
      (a=0 ∧ b=0 ∧ c=0 ∧ d=3) ∨
      (a=0 ∧ b=0 ∧ c=0 ∧ d=4) ∨
      (a=0 ∧ b=0 ∧ c=1 ∧ d=1) ∨
      (a=0 ∧ b=0 ∧ c=1 ∧ d=2) ∨
      (a=0 ∧ b=0 ∧ c=1 ∧ d=3) ∨
      (a=0 ∧ b=0 ∧ c=2 ∧ d=2) ∨
      (a=0 ∧ b=1 ∧ c=1 ∧ d=1) ∨
      (a=0 ∧ b=1 ∧ c=1 ∧ d=2) ∨
      (a=1 ∧ b=1 ∧ c=1 ∧ d=1) := by
      have ba : a ≤ 1 := by omega
      have bb : b ≤ 1 := by omega
      have bc : c ≤ 2 := by omega
      have bd : d ≤ 4 := by omega
      interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;> first | decide | omega
    rcases values with ⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩|⟨rfl,rfl,rfl,rfl⟩
    · exact row0000
    · exact row0001
    · exact row0002
    · exact row0003
    · exact row0004
    · exact row0011
    · exact row0012
    · exact row0013
    · exact row0022
    · exact row0111
    · exact row0112
    · exact row1111
  have ok := row
    ⟨e,by change e < 11-a-b-c-d; omega⟩
    ⟨f,by change f < 11-a-b-c-d-e; omega⟩
    ⟨g,by change g < 11-a-b-c-d-e-f; omega⟩
    ⟨h,by change h < 11-a-b-c-d-e-f-g; omega⟩
    ⟨i,by change i < 11-a-b-c-d-e-f-g-h; omega⟩
    ⟨j,by change j < 11-a-b-c-d-e-f-g-h-i; omega⟩
  change outcome a b c d e f g h i j (10-a-b-c-d-e-f-g-h-i-j) at ok
  rwa [show 10-a-b-c-d-e-f-g-h-i-j=l by omega] at ok

end OMA.S_arxiv_2407_20217.FiveSites.Arithmetic

#print axioms OMA.S_arxiv_2407_20217.FiveSites.Arithmetic.comparison
