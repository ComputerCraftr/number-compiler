theory Double_Reverse_Height_Scale
  imports Double_Reverse_Height_Bracket.Double_Reverse_Height_Bracket
begin

local_setup \<open>fn lthy =>
 let val ctxt = Local_Theory.target_of lthy
     val th = Height_Decimal.power ctxt 2004
     val pending = @{thm tighter_root} OF [@{thm bracket_square},th]
     fun discharge t = Thm.implies_elim t
       (Goal.prove ctxt [] [] (Thm.term_of (Thm.cprem_of t 1)) (fn {context,...} => simp_tac context 1))
     val result = discharge (discharge pending)
 in snd (Local_Theory.note ((@{binding exact_bracket}, []), [result]) lthy) end\<close>

lemma common_bracket:
  "bracket_T^2 < 2*10^2004 \<and> 2*10^2004 < (bracket_T+1)^2"
  unfolding bracket_T_def by (rule exact_bracket)

ML \<open>
val checked = @{thms common_bracket};
val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
        then () else error "Untrusted common bracket";
\<close>
end
