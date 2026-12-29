// SPDX-License-Identifier: AGPL-3.0-or-later
module Mutex {
  var owner: int
  var p1: int
  var p2: int
  var p3: int
  // Transition identity disambiguates Reset from Exit-to-initial.
  var last: int

  action init = all { owner' = 0, p1' = 0, p2' = 0, p3' = 0, last' = 0 }

  action step = any {
    all { p1 == 0, p1' = 1, owner' = owner, p2' = p2, p3' = p3, last' = 1 },
    all { owner == 0, p1 == 1, owner' = 1, p1' = 2, p2' = p2, p3' = p3, last' = 2 },
    all { owner == 1, p1 == 2, owner' = 0, p1' = 0, p2' = p2, p3' = p3, last' = 3 },
    all { p2 == 0, p2' = 1, owner' = owner, p1' = p1, p3' = p3, last' = 4 },
    all { owner == 0, p2 == 1, owner' = 2, p2' = 2, p1' = p1, p3' = p3, last' = 5 },
    all { owner == 2, p2 == 2, owner' = 0, p2' = 0, p1' = p1, p3' = p3, last' = 6 },
    all { p3 == 0, p3' = 1, owner' = owner, p1' = p1, p2' = p2, last' = 7 },
    all { owner == 0, p3 == 1, owner' = 3, p3' = 2, p1' = p1, p2' = p2, last' = 8 },
    all { owner == 3, p3 == 2, owner' = 0, p3' = 0, p1' = p1, p2' = p2, last' = 9 },
    all {
      owner != 0 or p1 != 0 or p2 != 0 or p3 != 0,
      owner' = 0,
      p1' = 0,
      p2' = 0,
      p3' = 0,
      last' = 10
    }
  }
}
