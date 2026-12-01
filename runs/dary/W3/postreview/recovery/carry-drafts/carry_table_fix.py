from pathlib import Path
p=Path('formal/Dary/CarryTable.lean')
s=p.read_text()
if 'theorem sum_append_nat' not in s:
 s=s.replace('theorem balancedStep_score','''theorem sum_append_nat (xs ys : List ℕ) : (xs++ys).sum = xs.sum+ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,add_assoc]

theorem sum_replicate_nat (n x : ℕ) : (List.replicate n x).sum = n*x := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ,ih,Nat.succ_mul,add_comm]

theorem balancedStep_score''').replace('List.sum_replicate','sum_replicate_nat').replace('List.sum_append','sum_append_nat').replace(',smul_eq_mul','').replace('columnState,sum_replicate_nat,add_assoc','columnState,sum_append_nat,sum_replicate_nat,add_assoc').replace('marks_unmarked,marks_replicate,sum_replicate_nat]\n','marks_unmarked,marks_replicate,sum_replicate_nat]\n    simpa using marks_replicate n k 1 1\n').replace('Nat.mod_eq_of_lt klt,marks_replicate,sum_replicate_nat]\n','Nat.mod_eq_of_lt klt,marks_replicate,sum_replicate_nat]\n      simpa using marks_replicate d k 1 1\n')
 p.write_text(s)