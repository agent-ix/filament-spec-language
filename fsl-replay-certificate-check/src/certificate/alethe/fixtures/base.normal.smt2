(set-logic QF_LIA)
(declare-const y Int)
(assert
  (or
    (and (<= y 0) (not (or (<= y 0) (<= 1 y))))
    (and (not (<= y 0)) (not (<= 1 y)))
    (and (<= 0 y) (<= y (- 1)))
    (and (not (<= 0 y)) (<= 0 (- 1)))))
(check-sat)
