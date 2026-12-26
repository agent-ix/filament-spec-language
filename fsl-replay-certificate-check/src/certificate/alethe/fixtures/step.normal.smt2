(set-logic QF_LIA)
(declare-const x Int)
(declare-const y Int)
(assert
  (or
    (and (<= 0 x) (= y (+ x 1))
         (or (<= x 0) (<= 1 x)) (not (or (<= y 0) (<= 1 y))))
    (and (<= 0 x) (= y (+ x 1))
         (or (and (<= 0 x) (<= 0 y) (<= y x))
             (and (<= 0 x) (not (<= 0 y)) (<= 0 x))
             (and (not (<= 0 x)) (<= 0 y) (<= y 0))
             (and (not (<= 0 x)) (not (<= 0 y)) (<= 0 0)))) ))
(check-sat)
