module

public import AoC.Solution
public import AoC.Day01
public import AoC.Day02
public import AoC.Day03
public import AoC.Day04
public import AoC.Day05
public import AoC.Day06
public import AoC.Day07
public import AoC.Day08
public import AoC.Day09
public import AoC.Day10
public import AoC.Day11
public import AoC.Day12

/-!
# Registry of implemented days

Import each `AoC.DayNN` module here and add its `solution` to the list.
-/

@[expose] public section

namespace AoC

def solutions : List Solution := [Day01.solution, Day02.solution, Day03.solution, Day04.solution, Day05.solution, Day06.solution, Day07.solution, Day08.solution, Day09.solution, Day10.solution, Day11.solution, Day12.solution]

end AoC
