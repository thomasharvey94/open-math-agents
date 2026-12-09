import TwoStripWords

namespace OMA.S_mo_360554.Twelve

theorem hitWords_card : (WordCount.hitWords 2 1 10 12 WordCount.canonical).card = 620 := by
  rw [TwoStripWords.hitWords_card, PhaseWords.hits_twelve]

#print axioms hitWords_card

end OMA.S_mo_360554.Twelve
