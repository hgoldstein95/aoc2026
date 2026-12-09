module

public import AoC.Solution
public import AoC.Day01

/-!
# Registry of implemented days

Import each `AoC.DayNN` module here and add its `solution` to the list.
-/

@[expose] public section

namespace AoC

def solutions : List Solution := [Day01.solution]

end AoC
