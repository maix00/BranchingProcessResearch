module

public import LiteratureProofTest.Mallein2018Stable.SurvivalLower.Challenge
public import LiteratureProofTest.Mallein2018Stable.SurvivalLower.Solution

-- The independently written source statement is the target, not the type of
-- an alias to the finished Core theorem. There are no Challenge placeholders.
example : LiteratureProofTest.Mallein2018Stable.SurvivalLower.Statement :=
  LiteratureProofTest.Mallein2018Stable.SurvivalLower.solution

#print axioms LiteratureProofTest.Mallein2018Stable.SurvivalLower.solution
