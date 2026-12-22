theory Double_Reverse_Seed196_Nested_Period
  imports Double_Reverse_Seed196_Nested_Binding.Double_Reverse_Seed196_Nested_Binding
begin

corollary seed196_cut151_period384:
  "rail_digit False 151 ((reflected_physical_word 2 ^^ (3005+k+384)) [6,9,1]) (k+384) =
   rail_digit False 151 ((reflected_physical_word 2 ^^ (3005+k)) [6,9,1]) k"
  by (simp only: add.assoc seed196_cut151_future[THEN conjunct2] mod_add_self2)

ML \<open>
  val checked = @{thms seed196_cut151_period384};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted cut151 period";
\<close>
end
