/-
Adapted from Siyuan Li, "A Binary Counterexample to Schützenberger's Factorization
Conjecture", https://github.com/SatoriYoukai/schutzenberger-counterexample at commit
23a117132fbbf41099a13ebc510beecc0a87f773, file lean/Schutzenberger/Witness.lean.
Copyright (c) 2026 Siyuan Li. Released under the MIT License; the full license text
is in FourWordCompletion/Li/LICENSE-MIT.txt. Modifications: module paths and the
enclosing namespace were renamed (Schutzenberger -> FourWordCompletion.Li), and
Lean module-system headers (`module`, `public import`, `@[expose] public section`)
were added.
-/
module

public import FourWordCompletion.Li.Definitions

/-! The binary witness, in increasing length and lexicographic order.
The symbols a and b are represented by false and true. -/

@[expose] public section

namespace FourWordCompletion.Li

abbrev a : Bool := false
abbrev b : Bool := true

def words : List (Word Bool) :=
  [ [a, a],  -- aa
    [a, a, a, b],  -- aaab
    [a, a, b, a],  -- aaba
    [a, a, b, b],  -- aabb
    [a, b, a, b],  -- abab
    [a, b, b, b],  -- abbb
    [b, b, a, b],  -- bbab
    [b, b, b, b],  -- bbbb
    [a, b, b, a, a],  -- abbaa
    [a, b, b, a, b],  -- abbab
    [b, a, b, a, b],  -- babab
    [b, b, b, a, a],  -- bbbaa
    [b, b, b, a, b],  -- bbbab
    [b, a, a, b, a, a],  -- baabaa
    [b, a, b, b, a, a],  -- babbaa
    [a, a, b, a, b, a, a],  -- aababaa
    [a, b, b, a, a, a, b],  -- abbaaab
    [a, b, b, a, a, b, b],  -- abbaabb
    [a, b, b, a, b, b, b],  -- abbabbb
    [b, b, b, a, a, a, b],  -- bbbaaab
    [b, b, b, a, a, b, b],  -- bbbaabb
    [b, b, b, a, b, b, b],  -- bbbabbb
    [a, b, b, a, a, b, a, b],  -- abbaabab
    [a, b, b, a, b, b, a, b],  -- abbabbab
    [b, a, a, b, a, a, a, b],  -- baabaaab
    [b, a, a, b, a, a, b, b],  -- baabaabb
    [b, a, a, b, a, b, b, b],  -- baababbb
    [b, a, b, b, a, a, a, b],  -- babbaaab
    [b, a, b, b, a, a, b, b],  -- babbaabb
    [b, a, b, b, a, b, b, b],  -- babbabbb
    [b, b, b, a, a, b, a, b],  -- bbbaabab
    [b, b, b, a, b, b, a, b],  -- bbbabbab
    [a, a, b, a, b, a, a, a, b],  -- aababaaab
    [a, a, b, a, b, a, a, b, b],  -- aababaabb
    [a, a, b, a, b, a, b, b, b],  -- aabababbb
    [b, a, a, b, a, a, b, a, b],  -- baabaabab
    [b, a, a, b, a, b, b, a, b],  -- baababbab
    [b, a, b, b, a, a, b, a, b],  -- babbaabab
    [b, a, b, b, a, b, b, a, b],  -- babbabbab
    [a, a, b, a, a, b, a, b, a, b],  -- aabaababab
    [a, a, b, a, a, b, b, b, a, b],  -- aabaabbbab
    [a, a, b, a, a, b, b, b, b, b],  -- aabaabbbbb
    [a, a, b, a, b, a, a, b, a, b],  -- aababaabab
    [a, a, b, a, b, a, b, b, a, b],  -- aabababbab
    [a, a, b, a, b, b, a, b, a, b],  -- aababbabab
    [a, a, b, a, b, b, b, b, a, b],  -- aababbbbab
    [a, a, b, a, b, b, b, b, b, b],  -- aababbbbbb
    [a, a, b, a, a, b, a, a, b, a, a],  -- aabaabaabaa
    [a, a, b, a, a, b, a, b, b, a, a],  -- aabaababbaa
    [a, a, b, a, a, b, b, a, b, a, b],  -- aabaabbabab
    [a, a, b, a, a, b, b, b, b, a, a],  -- aabaabbbbaa
    [a, a, b, a, a, b, b, b, b, a, b],  -- aabaabbbbab
    [a, a, b, a, b, b, a, a, b, a, a],  -- aababbaabaa
    [a, a, b, a, b, b, a, b, b, a, a],  -- aababbabbaa
    [a, a, b, a, b, b, b, a, b, a, b],  -- aababbbabab
    [a, a, b, a, b, b, b, b, b, a, a],  -- aababbbbbaa
    [a, a, b, a, b, b, b, b, b, a, b],  -- aababbbbbab
    [a, a, b, a, a, b, b, a, a, b, a, a],  -- aabaabbaabaa
    [a, a, b, a, a, b, b, a, b, b, a, a],  -- aabaabbabbaa
    [a, a, b, a, b, b, b, a, a, b, a, a],  -- aababbbaabaa
    [a, a, b, a, b, b, b, a, b, b, a, a],  -- aababbbabbaa
    [a, a, b, a, a, b, a, a, b, a, a, a, b],  -- aabaabaabaaab
    [a, a, b, a, a, b, a, a, b, a, a, b, b],  -- aabaabaabaabb
    [a, a, b, a, a, b, a, a, b, a, b, b, b],  -- aabaabaababbb
    [a, a, b, a, a, b, a, b, b, a, a, a, b],  -- aabaababbaaab
    [a, a, b, a, a, b, a, b, b, a, a, b, b],  -- aabaababbaabb
    [a, a, b, a, a, b, a, b, b, a, b, b, b],  -- aabaababbabbb
    [a, a, b, a, a, b, b, b, b, a, a, a, b],  -- aabaabbbbaaab
    [a, a, b, a, a, b, b, b, b, a, a, b, b],  -- aabaabbbbaabb
    [a, a, b, a, a, b, b, b, b, a, b, b, b],  -- aabaabbbbabbb
    [a, a, b, a, b, b, a, a, b, a, a, a, b],  -- aababbaabaaab
    [a, a, b, a, b, b, a, a, b, a, a, b, b],  -- aababbaabaabb
    [a, a, b, a, b, b, a, a, b, a, b, b, b],  -- aababbaababbb
    [a, a, b, a, b, b, a, b, b, a, a, a, b],  -- aababbabbaaab
    [a, a, b, a, b, b, a, b, b, a, a, b, b],  -- aababbabbaabb
    [a, a, b, a, b, b, a, b, b, a, b, b, b],  -- aababbabbabbb
    [a, a, b, a, b, b, b, b, b, a, a, a, b],  -- aababbbbbaaab
    [a, a, b, a, b, b, b, b, b, a, a, b, b],  -- aababbbbbaabb
    [a, a, b, a, b, b, b, b, b, a, b, b, b],  -- aababbbbbabbb
    [a, a, b, a, a, b, a, a, b, a, a, b, a, b],  -- aabaabaabaabab
    [a, a, b, a, a, b, a, a, b, a, b, b, a, b],  -- aabaabaababbab
    [a, a, b, a, a, b, a, b, b, a, a, b, a, b],  -- aabaababbaabab
    [a, a, b, a, a, b, a, b, b, a, b, b, a, b],  -- aabaababbabbab
    [a, a, b, a, a, b, b, a, a, b, a, a, a, b],  -- aabaabbaabaaab
    [a, a, b, a, a, b, b, a, a, b, a, a, b, b],  -- aabaabbaabaabb
    [a, a, b, a, a, b, b, a, a, b, a, b, b, b],  -- aabaabbaababbb
    [a, a, b, a, a, b, b, a, b, b, a, a, a, b],  -- aabaabbabbaaab
    [a, a, b, a, a, b, b, a, b, b, a, a, b, b],  -- aabaabbabbaabb
    [a, a, b, a, a, b, b, a, b, b, a, b, b, b],  -- aabaabbabbabbb
    [a, a, b, a, a, b, b, b, b, a, a, b, a, b],  -- aabaabbbbaabab
    [a, a, b, a, a, b, b, b, b, a, b, b, a, b],  -- aabaabbbbabbab
    [a, a, b, a, b, b, a, a, b, a, a, b, a, b],  -- aababbaabaabab
    [a, a, b, a, b, b, a, a, b, a, b, b, a, b],  -- aababbaababbab
    [a, a, b, a, b, b, a, b, b, a, a, b, a, b],  -- aababbabbaabab
    [a, a, b, a, b, b, a, b, b, a, b, b, a, b],  -- aababbabbabbab
    [a, a, b, a, b, b, b, a, a, b, a, a, a, b],  -- aababbbaabaaab
    [a, a, b, a, b, b, b, a, a, b, a, a, b, b],  -- aababbbaabaabb
    [a, a, b, a, b, b, b, a, a, b, a, b, b, b],  -- aababbbaababbb
    [a, a, b, a, b, b, b, a, b, b, a, a, a, b],  -- aababbbabbaaab
    [a, a, b, a, b, b, b, a, b, b, a, a, b, b],  -- aababbbabbaabb
    [a, a, b, a, b, b, b, a, b, b, a, b, b, b],  -- aababbbabbabbb
    [a, a, b, a, b, b, b, b, b, a, a, b, a, b],  -- aababbbbbaabab
    [a, a, b, a, b, b, b, b, b, a, b, b, a, b],  -- aababbbbbabbab
    [a, a, b, a, a, b, b, a, a, b, a, a, b, a, b],  -- aabaabbaabaabab
    [a, a, b, a, a, b, b, a, a, b, a, b, b, a, b],  -- aabaabbaababbab
    [a, a, b, a, a, b, b, a, b, b, a, a, b, a, b],  -- aabaabbabbaabab
    [a, a, b, a, a, b, b, a, b, b, a, b, b, a, b],  -- aabaabbabbabbab
    [a, a, b, a, b, b, b, a, a, b, a, a, b, a, b],  -- aababbbaabaabab
    [a, a, b, a, b, b, b, a, a, b, a, b, b, a, b],  -- aababbbaababbab
    [a, a, b, a, b, b, b, a, b, b, a, a, b, a, b],  -- aababbbabbaabab
    [a, a, b, a, b, b, b, a, b, b, a, b, b, a, b] ]  -- aababbbabbabbab

def code : Language Bool := fun w => w ∈ words

instance : DecidablePred code := fun w => inferInstanceAs (Decidable (w ∈ words))

theorem word_count : words.length = 111 := by decide

theorem code_finite : FiniteLanguage code := ⟨words, fun _ => Iff.rfl⟩

theorem code_nonempty_words : ¬ code [] := by decide

end FourWordCompletion.Li
